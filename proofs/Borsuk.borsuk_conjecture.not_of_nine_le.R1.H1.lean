import OMAReductions.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
The rank-one projector construction of OpenAI, A nine-dimensional counterexample
to Borsuk's covering assertion, separates into three assertions. Coordinate
geometry realizes projective three-space on a sphere in nine dimensions.
A putative ten-set cover then gives a family of triples and tetrahedra on ten
labels. A finite obstruction rules out that incidence system.

The incidence axioms below come from openai/math, Lean module
OAI.Geometry.Borsuk.TenLabels.Labels, commit adc7f1241b42e322a6451854ab7e4b4c146bf78a,
used under Apache-2.0. The squared-distance formulation and reduction are adapted
to the extended-diameter definition of a Borsuk cover.
-/
namespace OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1
open Metric Borsuk Finset
open scoped RealInnerProductSpace Classical
def H1 : Prop := ∃ f : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 9)),
  (∀ x, ‖x‖ = 1 → ‖f x‖^2 = 3/4) ∧
  ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → dist (f x) (f y)^2 = 2*(1-⟪x,y⟫^2)

def H2 : Prop := ∀ U : Fin 10 → Set (EuclideanSpace ℝ (Fin 4)),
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
    ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2)) ∧ ∃ S, Q S

def H3 : Prop := ∀ T Q : (Finset (Fin 10) → Prop), (
    (∀ S, Q S → S.card = 4) ∧
    (∀ S U, Q S → U ⊆ S → U.card = 3 → T U) ∧
    (∀ U, T U → ∃ S, Q S ∧ U ⊆ S) ∧
    (∀ S U, Q S → U ⊆ S → U.card = 3 →
    ∃ S', Q S' ∧ U ⊆ S' ∧ S' ≠ S) ∧
    (∀ S U, Q S → U ⊆ Sᶜ → U.card = 3 →
    (T U ↔ ¬ T (Sᶜ \ U))) ∧
    (∀ S P, Q S → P ⊆ Sᶜ → P.card = 2 →
    ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2)) → ¬ ∃ S, Q S

theorem main : H1 → H2 → H3 → OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1.H1 := by
  rintro ⟨f,hs,hd⟩ topological finiteObstruction
  let X := f '' {x : (EuclideanSpace ℝ (Fin 4)) | ‖x‖=1}
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hsquare := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hdX : ediam X = ENNReal.ofReal (Real.sqrt 2) := by
    apply le_antisymm
    · apply ediam_le
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [hd x y hx hy,sq_nonneg ⟪x,y⟫,dist_nonneg (x:=f x) (y:=f y)]
    · let u : (EuclideanSpace ℝ (Fin 4)) := EuclideanSpace.single 0 1
      let v : (EuclideanSpace ℝ (Fin 4)) := EuclideanSpace.single 1 1
      have hu : ‖u‖=1 := by simp [u]
      have hv : ‖v‖=1 := by simp [v]
      have hi : ⟪u,v⟫=0 := by simp [u,v,EuclideanSpace.inner_single_left]
      have hh := hd u v hu hv
      rw [hi] at hh
      have hdist : dist (f u) (f v) = Real.sqrt 2 := by nlinarith [dist_nonneg (x:=f u) (y:=f v)]
      rw [←hdist,←edist_dist]
      exact edist_le_ediam_of_mem (show f u∈X from ⟨u,hu,rfl⟩) ⟨v,hv,rfl⟩
  refine ⟨X,ediam_pos_iff.mp (hdX ▸ ENNReal.ofReal_pos.mpr hsqrt),?_,hdX,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact hs x hx
  rintro ⟨C,hcover,hsmall⟩
  have hU (x : (EuclideanSpace ℝ (Fin 4))) (hx : ‖x‖=1) : ∃ i, x∈ f ⁻¹' C i := by
    change ∃ i, f x∈C i
    exact Set.mem_iUnion.mp (hcover (show f x∈X from ⟨x,hx,rfl⟩))
  apply False.elim
  obtain ⟨T,Q,h,hQ⟩ := topological (fun i => f ⁻¹' C i) hU (by
    intro i
    have hii := hsmall i
    rw [hdX] at hii
    have hne := (hii.trans_le le_top).ne
    have hlt := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr hii
    rw [ENNReal.toReal_ofReal hsqrt.le] at hlt
    change diam (C i) < Real.sqrt 2 at hlt
    refine ⟨diam (C i)^2,by nlinarith [diam_nonneg (s:=C i)],?_⟩
    intro x hx y hy hxu hyu
    rw [←hd x y hxu hyu]
    exact pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem' hne hx hy) 2)
  exact finiteObstruction T Q h hQ
end OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1


namespace OMACombCase1


/-! Explicit coordinates for the trace-free rank-one projector, as in the
nine-dimensional Borsuk construction of OpenAI. The three diagonal coordinates
are the nonconstant rows of the order-four Hadamard matrix, divided by two. -/
open Real Finset
open scoped RealInnerProductSpace
/-- Three orthonormal trace-free diagonal coordinates, followed by the six
off-diagonal coordinates of the symmetric rank-one projector. -/
private noncomputable def projector (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 9) :=
  !₂[(x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2)/2,
     (x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2)/2,
     (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2)/2,
     sqrt 2 * (x 0*x 1), sqrt 2 * (x 0*x 2), sqrt 2 * (x 0*x 3),
     sqrt 2 * (x 1*x 2), sqrt 2 * (x 1*x 3), sqrt 2 * (x 2*x 3)]

private lemma projector_inner (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪projector x,projector y⟫ = ⟪x,y⟫^2 - ‖x‖^2*‖y‖^2/4 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp [projector,PiLp.inner_apply,Fin.sum_univ_succ]
  ring_nf
  norm_num

theorem Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_case1Proof : OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1.H1 := by
  have norm_on_sphere (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1) :
      ‖projector x‖ ^ 2 = 3 / 4 := by
    have h := projector_inner x x
    norm_num [real_inner_self_eq_norm_sq, hx] at h ⊢
    exact h
  refine ⟨projector, norm_on_sphere, ?_⟩
  intro x y hx hy
  rw [dist_eq_norm, norm_sub_sq_real, norm_on_sphere x hx, norm_on_sphere y hy,
    projector_inner, hx, hy]
  ring

end OMACombCase1


namespace OMACombCase2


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

theorem Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_case2Proof : OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1.H2 :=
  OMA_BorsukH2.h2

end OMACombCase2


namespace OMACombCase3


/-!
The incidence lemmas and the finite obstruction certificate are adapted from OpenAI,
github.com/openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a,
lean/OAI/Geometry/Borsuk/TenLabels and FiniteCases, used under Apache-2.0.

A triple or quadruple is indexed by its ten-bit set mask and one tag bit. Each
starting clause follows from an incidence rule. For each later clause, assume all
its literals false and propagate the listed earlier clauses to a contradiction.
The final clause is empty. Each propagation check is independently kernel reduced.
-/

namespace OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction

abbrev Labels := Fin 10
abbrev Family := Finset Labels → Prop

open scoped Classical

structure TenSystem (T Q : Family) : Prop where
  tetra_card : ∀ S, Q S → S.card = 4
  down : ∀ S U, Q S → U ⊆ S → U.card = 3 → T U
  pure : ∀ U, T U → ∃ S, Q S ∧ U ⊆ S
  no_boundary : ∀ S U, Q S → U ⊆ S → U.card = 3 →
    ∃ S', Q S' ∧ U ⊆ S' ∧ S' ≠ S
  complementary : ∀ S U, Q S → U ⊆ Sᶜ → U.card = 3 →
    (T U ↔ ¬ T (Sᶜ \ U))
  pair_count : ∀ S P, Q S → P ⊆ Sᶜ → P.card = 2 →
    ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2

variable {T Q : Family}

lemma filter_card_eq_two_three_pos {s r : Finset Labels} {p : Labels → Prop}
    [DecidablePred p] (hs : s.card = 4) (hr : r.card = 3) (hrs : r ⊆ s)
    (hp : (s.filter p).card = 2) : ∃ x ∈ r, p x := by
  by_contra hn
  have hsub : s.filter p ⊆ s \ r := by
    intro x hx
    obtain ⟨hxs, hpx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxs, ?_⟩
    intro hxr
    exact hn ⟨x, hxr, hpx⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hrs, hs, hr, hp] at hc
  norm_num at hc

lemma filter_card_eq_two_three_neg {s r : Finset Labels} {p : Labels → Prop}
    [DecidablePred p] (hr : r.card = 3) (hrs : r ⊆ s)
    (hp : (s.filter p).card = 2) : ∃ x ∈ r, ¬ p x := by
  by_contra hn
  have hsub : r ⊆ s.filter p := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨hrs hx, ?_⟩
    by_contra hnp
    exact hn ⟨x, hx, hnp⟩
  have hc := Finset.card_le_card hsub
  rw [hr, hp] at hc
  norm_num at hc

lemma three_pos (h : TenSystem T Q) (S P R : Finset Labels)
    (hS : Q S) (hP : P ⊆ Sᶜ) (hcP : P.card = 2)
    (hR : R ⊆ Sᶜ \ P) (hcR : R.card = 3) :
    ∃ w ∈ R, T (insert w P) := by
  classical
  apply filter_card_eq_two_three_pos (s := Sᶜ \ P) (r := R) ?_ hcR hR
    (h.pair_count S P hS hP hcP)
  rw [Finset.card_sdiff_of_subset hP, Finset.card_compl, h.tetra_card S hS, hcP]
  decide

lemma three_neg (h : TenSystem T Q) (S P R : Finset Labels)
    (hS : Q S) (hP : P ⊆ Sᶜ) (hcP : P.card = 2)
    (hR : R ⊆ Sᶜ \ P) (hcR : R.card = 3) :
    ∃ w ∈ R, ¬ T (insert w P) := by
  classical
  exact filter_card_eq_two_three_neg hcR hR (h.pair_count S P hS hP hcP)

lemma tetra_extension {S U : Finset Labels} (hU : U ⊆ S)
    (hcS : S.card = 4) (hcU : U.card = 3) :
    ∃ v, v ∉ U ∧ S = insert v U := by
  have hcard : (S \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hU, hcS, hcU]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hm : v ∈ S \ U := by rw [hv]; simp
  refine ⟨v, (Finset.mem_sdiff.mp hm).2, ?_⟩
  have he := Finset.sdiff_union_of_subset hU
  rw [hv] at he
  simpa using he.symm

@[simp] lemma map_compl (e : Equiv.Perm Labels) (S : Finset Labels) :
    Sᶜ.map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
  ext x
  simp

@[simp] lemma map_symm_map (e : Equiv.Perm Labels) (S : Finset Labels) :
    (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
  ext x
  simp

@[simp] lemma symm_map_map (e : Equiv.Perm Labels) (S : Finset Labels) :
    (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
  ext x
  simp

lemma TenSystem.relabel (h : TenSystem T Q) (e : Equiv.Perm Labels) :
    TenSystem (fun U => T (U.map e.toEmbedding))
      (fun S => Q (S.map e.toEmbedding)) := by
  constructor
  · intro S hS
    simpa using h.tetra_card _ hS
  · intro S U hS hUS hcU
    exact h.down _ _ hS (Finset.map_subset_map.mpr hUS) (by simpa using hcU)
  · intro U hU
    obtain ⟨S, hS, hUS⟩ := h.pure _ hU
    refine ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
    · simpa using hS
    · have hh := (Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hUS
      simpa using hh
  · intro S U hS hUS hcU
    obtain ⟨S', hS', hUS', hne⟩ := h.no_boundary _ _ hS
      (Finset.map_subset_map.mpr hUS) (by simpa using hcU)
    refine ⟨S'.map e.symm.toEmbedding, ?_, ?_, ?_⟩
    · simpa using hS'
    · have hh := (Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hUS'
      simpa using hh
    · intro he
      have hh := congrArg (Finset.map e.toEmbedding) he
      exact hne (by simpa using hh)
  · intro S U hS hUS hcU
    have hh := h.complementary _ _ hS
      (show U.map e.toEmbedding ⊆ (S.map e.toEmbedding)ᶜ by
        rw [← map_compl]
        exact Finset.map_subset_map.mpr hUS)
      (by simpa using hcU)
    simpa [Finset.map_sdiff] using hh
  · intro S P hS hPS hcP
    have hh := h.pair_count _ _ hS
      (show P.map e.toEmbedding ⊆ (S.map e.toEmbedding)ᶜ by
        rw [← map_compl]
        exact Finset.map_subset_map.mpr hPS)
      (by simpa using hcP)
    rw [← map_compl, ← Finset.map_sdiff, Finset.filter_map, Finset.card_map] at hh
    simpa only [Function.comp_apply, Finset.map_insert] using hh

end BorsukNine.FiniteObstruction

end OAI

open OAI.BorsukNine.FiniteObstruction
namespace BorsukCert

abbrev Face := Finset Labels
def face (m : ℕ) : Face := Finset.univ.filter (fun i => m.testBit i.val)
def fixed : Face := {0,1,2,3}
def family (T Q : Family) (t : Bool) := if t then Q else T
noncomputable def faceValue (T Q : Family) (t : Bool) (s : Face) : Bool :=
  @decide (family T Q t s) (Classical.propDecidable _)
noncomputable def coloring (T Q : Family) (n : ℕ) : Bool :=
  faceValue T Q (decide (n%2=1)) (face (n/2))

def Hits (a : ℕ → Bool) (u : ℕ) : Prop := a (u / 2) = decide (u % 2 = 1)
def Valid (a : ℕ → Bool) (ls : List ℕ) : Prop := ∃ u ∈ ls, Hits a u
def litC (tag : Bool) (m : ℕ) (sign : Bool) : ℕ := 2 * (2 * m + tag.toNat) + sign.toNat
def taut : List ℕ := [0, 1]

theorem taut_ok (a : ℕ → Bool) : Valid a taut := by
  cases h : a 0 with
  | true => exact ⟨1, by simp [taut], by simp [Hits, h]⟩
  | false => exact ⟨0, by simp [taut], by simp [Hits, h]⟩

theorem flip_hits {a : ℕ → Bool} {u : ℕ} : Hits a (u ^^^ 1) ↔ ¬ Hits a u := by
  have hxor : u ^^^ 1 = if u % 2 = 0 then u + 1 else u - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero]
      have h10 : (1 : ℕ).testBit 0 = true := by decide
      rw [h10]
      split_ifs with h
      · have h1 : (u + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, h, h1]
      · have h1 : (u - 1) % 2 = 0 := by omega
        have h2 : u % 2 = 1 := by omega
        simp [Nat.testBit_zero, h1, h2]
    | succ k =>
      rw [Nat.testBit_xor]
      have h1 : (1 : ℕ).testBit (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      split_ifs with h
      · rw [show (u + 1) / 2 = u / 2 by omega]
      · rw [show (u - 1) / 2 = u / 2 by omega]
  rw [Hits, Hits, hxor]
  split_ifs with h
  · rw [show (u + 1) / 2 = u / 2 by omega, show (u + 1) % 2 = 1 by omega, h]
    cases a (u / 2) <;> decide
  · rw [show (u - 1) / 2 = u / 2 by omega, show (u - 1) % 2 = 0 by omega, show u % 2 = 1 by omega]
    cases a (u / 2) <;> decide

theorem hit_litC {T Q : Family} {tag sign : Bool} {m : ℕ} :
    Hits (coloring T Q) (litC tag m sign) ↔
      (if sign then family T Q tag (face m) else ¬family T Q tag (face m)) := by
  classical
  have h1 : litC tag m sign / 2 = 2 * m + tag.toNat := by
    cases tag <;> cases sign <;> simp [litC, Bool.toNat] <;> omega
  have h2 : (litC tag m sign % 2 = 1) ↔ sign = true := by
    cases tag <;> cases sign <;> simp [litC, Bool.toNat]
  have h3 : (2 * m + tag.toNat) / 2 = m := by
    cases tag; · simp [Bool.toNat]
    · simp [Bool.toNat]; omega
  have h4 : ((2 * m + tag.toNat) % 2 = 1) ↔ tag = true := by
    cases tag <;> simp [Bool.toNat]
  rw [Hits, coloring, h1, h3]
  cases tag <;> cases sign <;> simp_all [faceValue, family]

def pop10 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) +
  ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) + ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1)

theorem bit_and_one (m k : ℕ) : ((m >>> k) &&& 1) = if m.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  have : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  split_ifs <;> omega

theorem face_card (m : ℕ) : (face m).card = pop10 m := by
  rw [face, Finset.card_filter]
  have h0 : (m &&& 1) = if m.testBit 0 then 1 else 0 := by simpa using bit_and_one m 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, pop10, bit_and_one, h0]
  omega

theorem testBit_1023 (i : Labels) : (1023 : ℕ).testBit i.val = true := by
  fin_cases i <;> decide

theorem face_compl (s : ℕ) : face (1023 ^^^ s) = (face s)ᶜ := by
  ext i; simp [face, Nat.testBit_xor, testBit_1023]

theorem face_subset {u s : ℕ} (h : u &&& s = u) : face u ⊆ face s := by
  intro i hi
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := congrArg (fun x => x.testBit i.val) h
  rw [Nat.testBit_and, hi, Bool.true_and] at this; exact this

theorem face_sdiff {u a : ℕ} (h : u &&& a = u) : face (a ^^^ u) = face a \ face u := by
  ext i
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Nat.testBit_xor]
  have := congrArg (fun x => x.testBit i.val) h
  rw [Nat.testBit_and] at this
  cases ha : a.testBit i.val <;> cases hu : u.testBit i.val <;> simp_all

theorem face_or_bit (u : ℕ) (i : Labels) : face (u ||| (1 <<< i.val)) = insert i (face u) := by
  ext j
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, Fin.ext_iff]
  tauto

theorem face_xor_bit {s : ℕ} {i : Labels} (hi : s.testBit i.val = true) :
    face (s ^^^ (1 <<< i.val)) = face s \ {i} := by
  ext j
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_singleton, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Fin.ext_iff]
  by_cases he : i.val = j.val
  · rw [← he]; simp [hi]
  · simp [he, Ne.symm he]

def tailLitsGo (tag sign : Bool) (u w : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | i + 1, acc =>
    match w.testBit i with
    | true => tailLitsGo tag sign u w i (litC tag (u ||| (1 <<< i)) sign :: acc)
    | false => tailLitsGo tag sign u w i acc

def tailLits (tag sign : Bool) (u w : ℕ) : List ℕ := tailLitsGo tag sign u w 10 []

theorem mem_tailLitsGo {tag sign : Bool} {u w : ℕ} (k : ℕ) (acc : List ℕ) (x : ℕ) :
    (x ∈ acc ∨ ∃ i < k, w.testBit i = true ∧ x = litC tag (u ||| (1 <<< i)) sign) →
    x ∈ tailLitsGo tag sign u w k acc := by
  induction k generalizing acc with
  | zero =>
    rintro (h | ⟨i, hi, _⟩)
    · exact h
    · omega
  | succ k ih =>
    rintro (h | ⟨i, hi, hw, rfl⟩)
    · unfold tailLitsGo
      cases w.testBit k
      · exact ih _ (Or.inl h)
      · exact ih _ (Or.inl (List.mem_cons_of_mem _ h))
    · unfold tailLitsGo
      by_cases hk : i = k
      · subst hk; rw [hw]; exact ih _ (Or.inl List.mem_cons_self)
      · cases w.testBit k
        · exact ih _ (Or.inr ⟨i, by omega, hw, rfl⟩)
        · exact ih _ (Or.inr ⟨i, by omega, hw, rfl⟩)

theorem tail_ok {T Q : Family} {tag sign : Bool} {u w : ℕ} {i : Labels}
    (hw : w.testBit i.val = true)
    (hh : if sign then family T Q tag (insert i (face u)) else ¬family T Q tag (insert i (face u))) :
    Valid (coloring T Q) (tailLits tag sign u w) := by
  refine ⟨litC tag (u ||| (1 <<< i.val)) sign,
    mem_tailLitsGo 10 [] _ (Or.inr ⟨i.val, i.2, hw, rfl⟩), ?_⟩
  rw [hit_litC, face_or_bit]; exact hh

def ruleComp (sign : Bool) (x : ℕ) : List ℕ :=
  let s := x &&& 1023; let u := x >>> 10; let sc := 1023 ^^^ s
  match ((u &&& sc) == u) && (pop10 u == 3) with
  | true => [litC true s false, litC false u sign, litC false (sc ^^^ u) sign]
  | false => taut

def ruleThree (sign : Bool) (x : ℕ) : List ℕ :=
  let s := x &&& 1023; let u := (x >>> 10) &&& 1023; let j := x >>> 20
  let sc := 1023 ^^^ s; let d := sc ^^^ u
  match ((u &&& sc) == u) && (pop10 u == 2) && Nat.blt j 10 && d.testBit j && (pop10 s == 4) with
  | true => litC true s false :: tailLits false sign u (d ^^^ (1 <<< j))
  | false => taut

theorem ruleComp_sound {T Q : Family} (h : TenSystem T Q) (sign : Bool) (x : ℕ) :
    Valid (coloring T Q) (ruleComp sign x) := by
  classical
  unfold ruleComp; dsimp only
  set s := x &&& 1023; set u := x >>> 10
  cases hc : (((u &&& (1023 ^^^ s)) == u) && (pop10 u == 3))
  · exact taut_ok _
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hus, hu3⟩ := hc
    by_cases hs : Q (face s)
    · have hsc : face (1023 ^^^ s) = (face s)ᶜ := face_compl s
      have hsub : face u ⊆ (face s)ᶜ := hsc ▸ face_subset hus
      have hd : face ((1023 ^^^ s) ^^^ u) = (face s)ᶜ \ face u := by rw [← hsc]; exact face_sdiff hus
      have he := h.complementary _ _ hs hsub (by rw [face_card, hu3])
      cases sign
      · by_cases hu : T (face u)
        · exact ⟨litC false ((1023 ^^^ s) ^^^ u) false, by simp,
            by rw [hit_litC, hd]; simpa [family] using he.mp hu⟩
        · exact ⟨litC false u false, by simp, by simpa [hit_litC, family] using hu⟩
      · by_cases hu : T (face u)
        · exact ⟨litC false u true, by simp, by simpa [hit_litC, family] using hu⟩
        · exact ⟨litC false ((1023 ^^^ s) ^^^ u) true, by simp,
            by rw [hit_litC, hd]; simpa [family] using (not_iff_not.mpr he).mp hu⟩
    · exact ⟨litC true s false, by simp, by simpa [hit_litC, family] using hs⟩

theorem ruleThree_sound {T Q : Family} (h : TenSystem T Q) (sign : Bool) (x : ℕ) :
    Valid (coloring T Q) (ruleThree sign x) := by
  classical
  unfold ruleThree; dsimp only
  set s := x &&& 1023; set u := (x >>> 10) &&& 1023
  cases hc : ((((u &&& (1023 ^^^ s)) == u) && (pop10 u == 2)) && Nat.blt (x >>> 20) 10 &&
      ((1023 ^^^ s) ^^^ u).testBit (x >>> 20) && (pop10 s == 4))
  · exact taut_ok _
  · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨hus, hu2⟩, hj⟩, hdj⟩, hs4⟩ := hc
    set j : Labels := ⟨x >>> 20, hj⟩
    by_cases hs : Q (face s)
    · have hsc : face (1023 ^^^ s) = (face s)ᶜ := face_compl s
      have hsub : face u ⊆ (face s)ᶜ := hsc ▸ face_subset hus
      have hcU : (face u).card = 2 := by rw [face_card, hu2]
      have hd : face ((1023 ^^^ s) ^^^ u) = (face s)ᶜ \ face u := by rw [← hsc]; exact face_sdiff hus
      have hr : face (((1023 ^^^ s) ^^^ u) ^^^ (1 <<< j.val)) = ((face s)ᶜ \ face u) \ {j} := by
        rw [← hd]; exact face_xor_bit hdj
      have hjmem : j ∈ (face s)ᶜ \ face u := by
        rw [← hd]; simp only [face, Finset.mem_filter, Finset.mem_univ, true_and]; exact hdj
      have hcD : ((face s)ᶜ \ face u).card = 4 := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_compl, h.tetra_card _ hs, hcU]; decide
      have hcR : (((face s)ᶜ \ face u) \ {j}).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hjmem), hcD, Finset.card_singleton]
      cases sign
      · obtain ⟨w, hw, ht⟩ := three_neg h _ _ _ hs hsub hcU Finset.sdiff_subset hcR
        rw [← hr] at hw
        have hwb : (((1023 ^^^ s) ^^^ u) ^^^ (1 <<< j.val)).testBit w.val = true := by
          simpa only [face, Finset.mem_filter, Finset.mem_univ, true_and] using hw
        obtain ⟨l, hl, hlt⟩ := tail_ok (T := T) (Q := Q) (tag := false) (sign := false) hwb ht
        exact ⟨l, List.mem_cons_of_mem _ hl, hlt⟩
      · obtain ⟨w, hw, ht⟩ := three_pos h _ _ _ hs hsub hcU Finset.sdiff_subset hcR
        rw [← hr] at hw
        have hwb : (((1023 ^^^ s) ^^^ u) ^^^ (1 <<< j.val)).testBit w.val = true := by
          simpa only [face, Finset.mem_filter, Finset.mem_univ, true_and] using hw
        obtain ⟨l, hl, hlt⟩ := tail_ok (T := T) (Q := Q) (tag := false) (sign := true) hwb ht
        exact ⟨l, List.mem_cons_of_mem _ hl, hlt⟩
    · exact ⟨_, List.mem_cons_self, by simpa [hit_litC, family] using hs⟩

def fastRule (k x : ℕ) : List ℕ :=
  match k with
  | 0 =>
    let s := x &&& 1023; let i := x >>> 10
    match Nat.blt i 10 && s.testBit i && (pop10 s == 4) with
    | true => [litC true s false, litC false (s ^^^ (1 <<< i)) true]
    | false => taut
  | 1 =>
    let s := x &&& 1023; let i := x >>> 10
    match Nat.blt i 10 && s.testBit i && (pop10 s == 4) with
    | true => litC true s false :: tailLits true true (s ^^^ (1 <<< i)) (1023 ^^^ s)
    | false => taut
  | 2 =>
    match pop10 x == 3 with
    | true => litC false x false :: tailLits true true x (1023 ^^^ x)
    | false => taut
  | 3 => ruleComp true x
  | 4 => ruleComp false x
  | 5 => ruleThree true x
  | _ => ruleThree false x

theorem fastRule_sound {T Q : Family} (h : TenSystem T Q) :
    ∀ k x, Valid (coloring T Q) (fastRule k x)
  | 0, x => by
    classical
    simp only [fastRule]; set s := x &&& 1023
    cases hc : (Nat.blt (x >>> 10) 10 && s.testBit (x >>> 10) && (pop10 s == 4))
    · exact taut_ok _
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
      obtain ⟨⟨hi, hsi⟩, hs4⟩ := hc; set i : Labels := ⟨x >>> 10, hi⟩
      by_cases hs : Q (face s)
      · have hu : face (s ^^^ (1 <<< i.val)) = face s \ {i} := face_xor_bit hsi
        have him : i ∈ face s := by simp [face, i, hsi]
        have hcu : (face (s ^^^ (1 <<< i.val))).card = 3 := by
          rw [hu, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr him),
            face_card, hs4, Finset.card_singleton]
        have ht := h.down _ _ hs (hu ▸ Finset.sdiff_subset) hcu
        exact ⟨litC false (s ^^^ (1 <<< i.val)) true, by simp [i], by simpa [hit_litC, family] using ht⟩
      · exact ⟨litC true s false, by simp, by simpa [hit_litC, family] using hs⟩
  | 1, x => by
    classical
    simp only [fastRule]; set s := x &&& 1023
    cases hc : (Nat.blt (x >>> 10) 10 && s.testBit (x >>> 10) && (pop10 s == 4))
    · exact taut_ok _
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
      obtain ⟨⟨hi, hsi⟩, hs4⟩ := hc; set i : Labels := ⟨x >>> 10, hi⟩
      by_cases hs : Q (face s)
      · have hu : face (s ^^^ (1 <<< i.val)) = face s \ {i} := face_xor_bit hsi
        have him : i ∈ face s := by simp [face, i, hsi]
        have hcu : (face (s ^^^ (1 <<< i.val))).card = 3 := by
          rw [hu, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr him),
            face_card, hs4, Finset.card_singleton]
        obtain ⟨S', hS', huS', hne⟩ := h.no_boundary _ _ hs (hu ▸ Finset.sdiff_subset) hcu
        obtain ⟨v, hv, rfl⟩ := tetra_extension huS' (h.tetra_card _ hS') hcu
        have hvs : v ∉ face s := by
          intro hvs; apply hne
          have hvi : v = i := by
            by_contra hvi; exact hv (hu ▸ Finset.mem_sdiff.mpr ⟨hvs, by simp [hvi]⟩)
          subst hvi; rw [hu]; ext y; simp [him]
        have hw : (1023 ^^^ s).testBit v.val = true := by
          have : v ∈ (face s)ᶜ := by simpa using hvs
          rw [← face_compl] at this; simpa [face] using this
        obtain ⟨l, hl, hlt⟩ := tail_ok (T := T) (Q := Q) (tag := true) (sign := true) hw hS'
        exact ⟨l, List.mem_cons_of_mem _ hl, hlt⟩
      · exact ⟨_, List.mem_cons_self, by simpa [hit_litC, family] using hs⟩
  | 2, x => by
    classical
    simp only [fastRule]
    cases hc : (pop10 x == 3)
    · exact taut_ok _
    · simp only [beq_iff_eq] at hc
      by_cases hu : T (face x)
      · have hcu : (face x).card = 3 := by rw [face_card, hc]
        obtain ⟨S, hS, huS⟩ := h.pure _ hu
        obtain ⟨v, hv, rfl⟩ := tetra_extension huS (h.tetra_card _ hS) hcu
        have hw : (1023 ^^^ x).testBit v.val = true := by
          have : v ∈ (face x)ᶜ := by simpa using hv
          rw [← face_compl] at this; simpa [face] using this
        obtain ⟨l, hl, hlt⟩ := tail_ok (T := T) (Q := Q) (tag := true) (sign := true) hw hS
        exact ⟨l, List.mem_cons_of_mem _ hl, hlt⟩
      · exact ⟨_, List.mem_cons_self, by simpa [hit_litC, family] using hu⟩
  | 3, x => ruleComp_sound h true x
  | 4, x => ruleComp_sound h false x
  | 5, x => ruleThree_sound h true x
  | _ + 6, x => ruleThree_sound h false x

inductive Store where
  | emp
  | lf (c : List ℕ)
  | nd (c0 c1 c2 c3 : Store)

def Store.get : ℕ → Store → ℕ → List ℕ
  | _, .emp, _ => taut
  | _, .lf c, _ => c
  | 0, .nd .., _ => taut
  | d + 1, .nd c0 c1 c2 c3, i =>
    let j := i >>> 2
    match i.testBit 0, i.testBit 1 with
    | false, false => c0.get d j
    | true, false => c1.get d j
    | false, true => c2.get d j
    | true, true => c3.get d j

def Store.set : ℕ → Store → ℕ → List ℕ → Store
  | 0, _, _, c => .lf c
  | d + 1, t, i, c =>
    let j := i >>> 2
    let (c0, c1, c2, c3) := match t with
      | .nd c0 c1 c2 c3 => (c0, c1, c2, c3)
      | _ => (.emp, .emp, .emp, .emp)
    match i.testBit 0, i.testBit 1 with
    | false, false => .nd (c0.set d j c) c1 c2 c3
    | true, false => .nd c0 (c1.set d j c) c2 c3
    | false, true => .nd c0 c1 (c2.set d j c) c3
    | true, true => .nd c0 c1 c2 (c3.set d j c)

def Store.AllValid (a : ℕ → Bool) : Store → Prop
  | .emp => True
  | .lf c => Valid a c
  | .nd c0 c1 c2 c3 => c0.AllValid a ∧ c1.AllValid a ∧ c2.AllValid a ∧ c3.AllValid a

theorem Store.get_valid {a : ℕ → Bool} : ∀ d (t : Store) i, t.AllValid a → Valid a (t.get d i)
  | 0, .emp, _, _ => taut_ok a
  | _ + 1, .emp, _, _ => taut_ok a
  | 0, .lf _, _, h => h
  | _ + 1, .lf _, _, h => h
  | 0, .nd .., _, _ => taut_ok a
  | d + 1, .nd c0 c1 c2 c3, i, ⟨h0, h1, h2, h3⟩ => by
    unfold Store.get; dsimp only
    cases i.testBit 0 <;> cases i.testBit 1
    · exact get_valid d c0 _ h0
    · exact get_valid d c2 _ h2
    · exact get_valid d c1 _ h1
    · exact get_valid d c3 _ h3

theorem Store.set_valid {a : ℕ → Bool} :
    ∀ d (t : Store) i c, t.AllValid a → Valid a c → (t.set d i c).AllValid a
  | 0, _, _, _, _, hc => hc
  | d + 1, t, i, c, ht, hc => by
    unfold Store.set; dsimp only
    have h4 : ∀ (x0 x1 x2 x3 : Store),
        x0.AllValid a → x1.AllValid a → x2.AllValid a → x3.AllValid a →
        (match i.testBit 0, i.testBit 1 with
        | false, false => Store.nd (x0.set d (i >>> 2) c) x1 x2 x3
        | true, false => .nd x0 (x1.set d (i >>> 2) c) x2 x3
        | false, true => .nd x0 x1 (x2.set d (i >>> 2) c) x3
        | true, true => .nd x0 x1 x2 (x3.set d (i >>> 2) c)).AllValid a := by
      intro x0 x1 x2 x3 h0 h1 h2 h3
      cases i.testBit 0 <;> cases i.testBit 1
      · exact ⟨set_valid d x0 _ c h0 hc, h1, h2, h3⟩
      · exact ⟨h0, h1, set_valid d x2 _ c h2 hc, h3⟩
      · exact ⟨h0, set_valid d x1 _ c h1 hc, h2, h3⟩
      · exact ⟨h0, h1, h2, set_valid d x3 _ c h3 hc⟩
    cases t with
    | nd c0 c1 c2 c3 => exact h4 c0 c1 c2 c3 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    | emp => exact h4 .emp .emp .emp .emp trivial trivial trivial trivial
    | lf _ => exact h4 .emp .emp .emp .emp trivial trivial trivial trivial

def loadWord (k bits mask : ℕ) : ℕ → ℕ → Store × ℕ → Store × ℕ
  | 0, _, st => st
  | f + 1, n, (t, idx) =>
    match n == 0 with
    | true => (t, idx)
    | false => loadWord k bits mask f (n >>> bits) (t.set 6 idx (fastRule k (n &&& mask)), idx + 1)

def loadSeeds (k bits : ℕ) (ns : List ℕ) (st : Store × ℕ) : Store × ℕ :=
  let mask := (1 <<< bits) - 1
  ns.foldl (fun s n => loadWord k bits mask 24 n s) st

structure StValid (a : ℕ → Bool) (st : Store × ℕ) : Prop where
  ok : st.1.AllValid a

theorem loadWord_valid {T Q : Family} (h : TenSystem T Q) (k bits mask : ℕ) :
    ∀ f n st, StValid (coloring T Q) st → StValid (coloring T Q) (loadWord k bits mask f n st)
  | 0, _, _, hs => hs
  | f + 1, n, (t, idx), hs => by
    unfold loadWord
    cases n == 0
    · exact loadWord_valid h k bits mask f _ _ ⟨Store.set_valid 6 t idx _ hs.ok (fastRule_sound h k _)⟩
    · exact hs

theorem loadSeeds_valid {T Q : Family} (h : TenSystem T Q) (k bits : ℕ) (ns : List ℕ) :
    ∀ st, StValid (coloring T Q) st → StValid (coloring T Q) (loadSeeds k bits ns st) := by
  unfold loadSeeds
  induction ns with
  | nil => intro st hs; exact hs
  | cons n ns ih =>
    intro st hs; exact ih _ (loadWord_valid h k bits _ 24 n st hs)

def loadAll : List (ℕ × ℕ × List ℕ) → Store × ℕ → Store × ℕ
  | [], st => st
  | (k, bits, ns) :: rest, st => loadAll rest (loadSeeds k bits ns st)

theorem loadAll_valid {T Q : Family} (h : TenSystem T Q) :
    ∀ ss st, StValid (coloring T Q) st → StValid (coloring T Q) (loadAll ss st)
  | [], _, hs => hs
  | (k, bits, ns) :: rest, st, hs =>
    loadAll_valid h rest _ (loadSeeds_valid h k bits ns st hs)

def decodeClause : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, c =>
    match c == 0 with
    | true => []
    | false => ((c &&& 4095) - 1) :: decodeClause f (c >>> 12)

def loadRupList (cs : List ℕ) (st : Store × ℕ) : Store × ℕ :=
  cs.foldl (fun (t, i) c => (t.set 5 i (decodeClause 25 c), i + 1)) st

def loadRups : List (List ℕ) → Store × ℕ → Store × ℕ
  | [], st => st
  | cs :: rest, st => loadRups rest (loadRupList cs st)

def scanClause (bad : ℕ) : List ℕ → ℕ → ℕ
  | [], found => found
  | u :: us, found =>
    match bad.testBit u with
    | true => scanClause bad us found
    | false =>
      match found == 0 with
      | true => scanClause bad us (u + 1)
      | false => 4096

theorem scanClause_ne_zero (bad : ℕ) : ∀ l f, f ≠ 0 → scanClause bad l f ≠ 0
  | [], _, hf0 => hf0
  | x :: xs, f, hf0 => by
    unfold scanClause
    cases bad.testBit x
    · dsimp only; cases f == 0
      · dsimp only; decide
      · exact scanClause_ne_zero bad xs (x + 1) (by omega)
    · exact scanClause_ne_zero bad xs f hf0

theorem scanClause_mono (bad : ℕ) : ∀ l f, f ≠ 0 → scanClause bad l f = f ∨ scanClause bad l f = 4096
  | [], _, _ => Or.inl rfl
  | x :: xs, f, hf0 => by
    unfold scanClause
    cases bad.testBit x
    · cases h2 : (f == 0)
      · exact Or.inr rfl
      · simp [hf0] at h2
    · exact scanClause_mono bad xs f hf0

theorem scanClause_hit_4096 {a : ℕ → Bool} {bad : ℕ}
    (hf : ∀ v, bad.testBit v = true → ¬ Hits a v) :
    ∀ l f, f ≠ 0 → Valid a l → scanClause bad l f = 4096
  | [], _, _, ⟨_, hm, _⟩ => absurd hm List.not_mem_nil
  | x :: xs, f, hf0, ⟨y, hy, hyh⟩ => by
    unfold scanClause
    cases hbx : bad.testBit x
    · have : (f == 0) = false := by simp [hf0]
      rw [this]
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hyh (hf y hbx)
      · exact scanClause_hit_4096 hf xs f hf0 ⟨y, hy, hyh⟩

theorem scanClause_zero_false {a : ℕ → Bool} {bad : ℕ}
    (hf : ∀ v, bad.testBit v = true → ¬ Hits a v) :
    ∀ c, Valid a c → scanClause bad c 0 ≠ 0
  | [], ⟨_, hm, _⟩ => absurd hm List.not_mem_nil
  | v :: vs, ⟨w, hw, hhit⟩ => by
    unfold scanClause
    cases hbv : bad.testBit v
    · exact scanClause_ne_zero bad vs (v + 1) (by omega)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd hhit (hf w hbv)
      · exact scanClause_zero_false hf vs ⟨w, hw, hhit⟩

theorem scanClause_unit {a : ℕ → Bool} {bad : ℕ}
    (hf : ∀ v, bad.testBit v = true → ¬ Hits a v) :
    ∀ c u, Valid a c → scanClause bad c 0 = u + 1 → u + 1 < 4096 → Hits a u
  | [], _, ⟨_, hm, _⟩, _, _ => absurd hm List.not_mem_nil
  | v :: vs, u, ⟨w, hw, hhit⟩, he, hlt => by
    unfold scanClause at he
    cases hbv : bad.testBit v
    · rw [hbv] at he; simp only [beq_self_eq_true] at he
      rcases scanClause_mono bad vs (v + 1) (by omega) with hm | hm
      · have hvu : v = u := by omega
        subst hvu
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hhit
        · have := scanClause_hit_4096 hf vs (v + 1) (by omega) ⟨w, hw, hhit⟩; omega
      · omega
    · rw [hbv] at he; dsimp only at he
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd hhit (hf w hbv)
      · exact scanClause_unit hf vs u ⟨w, hw, hhit⟩ he hlt

def getClause (st rt : Store) (ridx idx : ℕ) : List ℕ :=
  match Nat.blt idx 3350 with
  | true => st.get 6 idx
  | false =>
    let k := idx - 3350
    match Nat.blt k ridx with
    | true => rt.get 5 k
    | false => taut

theorem getClause_valid {a : ℕ → Bool} {st rt : Store} {ridx : ℕ}
    (hst : st.AllValid a) (hrt : ∀ k < ridx, Valid a (rt.get 5 k)) (idx : ℕ) :
    Valid a (getClause st rt ridx idx) := by
  unfold getClause
  cases Nat.blt idx 3350
  · dsimp only
    cases hk : Nat.blt (idx - 3350) ridx
    · exact taut_ok a
    · exact hrt _ (Nat.blt_eq.mp hk)
  · exact st.get_valid 6 idx hst

def propWord (st rt : Store) (ridx : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, bad => some bad
  | f + 1, w, bad =>
    match w == 0 with
    | true => some bad
    | false =>
      let r := scanClause bad (getClause st rt ridx ((w &&& 4095) - 1)) 0
      match r == 0 with
      | true => none
      | false =>
        match Nat.blt r 4096 with
        | true => propWord st rt ridx f (w >>> 12) (bad ||| (1 <<< ((r - 1) ^^^ 1)))
        | false => some 0

theorem bad_or_bit {a : ℕ → Bool} {bad u : ℕ}
    (hf : ∀ v, bad.testBit v = true → ¬ Hits a v) (hu : ¬ Hits a u) :
    ∀ v, (bad ||| (1 <<< u)).testBit v = true → ¬ Hits a v := by
  intro v hv
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with hb | rfl
  · exact hf v hb
  · exact hu

theorem propWord_sound {a : ℕ → Bool} {st rt : Store} {ridx : ℕ}
    (hst : st.AllValid a) (hrt : ∀ k < ridx, Valid a (rt.get 5 k)) :
    ∀ f w bad, (∀ v, bad.testBit v = true → ¬ Hits a v) →
      match propWord st rt ridx f w bad with
      | none => False
      | some bad' => bad' = 0 ∨ ∀ v, bad'.testBit v = true → ¬ Hits a v
  | 0, _, _, hf => Or.inr hf
  | f + 1, w, bad, hf => by
    unfold propWord; dsimp only
    cases w == 0
    · dsimp only
      set r := scanClause bad (getClause st rt ridx ((w &&& 4095) - 1)) 0
      cases hr0 : (r == 0)
      · dsimp only
        cases hrlt : Nat.blt r 4096
        · exact Or.inl rfl
        · have hrpos : r ≠ 0 := by simp_all
          have hlt : r < 4096 := Nat.blt_eq.mp hrlt
          have hhit : Hits a (r - 1) :=
            scanClause_unit hf _ (r - 1) (getClause_valid hst hrt ((w &&& 4095) - 1)) (by omega) (by omega)
          have hnf : ¬ Hits a ((r - 1) ^^^ 1) := fun hc => (flip_hits.mp hc) hhit
          exact propWord_sound hst hrt f (w >>> 12) _ (bad_or_bit hf hnf)
      · have h0 : r = 0 := beq_iff_eq.mp hr0
        exact scanClause_zero_false hf _ (getClause_valid hst hrt ((w &&& 4095) - 1)) h0
    · exact Or.inr hf

def markClause (bad : ℕ) : List ℕ → ℕ
  | [] => bad
  | u :: us => markClause (bad ||| (1 <<< u)) us

theorem markClause_sound {a : ℕ → Bool} :
    ∀ c bad, (∀ v, bad.testBit v = true → ¬ Hits a v) → ¬ Valid a c →
      ∀ v, (markClause bad c).testBit v = true → ¬ Hits a v
  | [], _bad, hf, _ => hf
  | u :: us, _bad, hf, hnv =>
    markClause_sound us _ (bad_or_bit hf (fun hu => hnv ⟨u, List.mem_cons_self, hu⟩))
      (fun ⟨w, hw, hwh⟩ => hnv ⟨w, List.mem_cons_of_mem _ hw, hwh⟩)

def consumeHints (st rt : Store) (ridx bad : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | h :: rest =>
    match propWord st rt ridx 16 (h >>> 1) bad with
    | none => match h.testBit 0 with | false => some rest | true => none
    | some bad' => match h.testBit 0 with | true => consumeHints st rt ridx bad' rest | false => none

theorem consumeHints_sound {a : ℕ → Bool} {st rt : Store} {ridx : ℕ}
    (hst : st.AllValid a) (hrt : ∀ k < ridx, Valid a (rt.get 5 k)) :
    ∀ hs bad rest, (∀ v, bad.testBit v = true → ¬ Hits a v) →
      consumeHints st rt ridx bad hs = some rest → False
  | [], _bad, _, _, h => by simp [consumeHints] at h
  | h :: hs, bad, rest, hf, he => by
    unfold consumeHints at he
    have hp := propWord_sound hst hrt 16 (h >>> 1) bad hf
    cases hpw : propWord st rt ridx 16 (h >>> 1) bad with
    | none => rw [hpw] at hp; exact hp
    | some bad' =>
      rw [hpw] at hp he; dsimp only at he
      cases hb : h.testBit 0
      · rw [hb] at he; cases he
      · rw [hb] at he; dsimp only at he
        rcases hp with rfl | hf'
        · exact consumeHints_sound hst hrt hs 0 rest (fun _ hv => by simp at hv) he
        · exact consumeHints_sound hst hrt hs bad' rest hf' he

inductive Res where
  | err
  | done
  | cont (ridx units : ℕ)
  deriving DecidableEq

def runBlock (st rt : Store) (ridx units : ℕ) : ℕ → List ℕ → Res
  | _, [] => .cont ridx units
  | 0, _ :: _ => .err
  | f + 1, tag :: rest =>
    match tag with
    | 0 =>
      match consumeHints st rt ridx units rest with
      | none => .err
      | some _ => .done
    | 1 =>
      let cl := rt.get 5 ridx
      let bad := markClause units cl
      match consumeHints st rt ridx bad rest with
      | none => .err
      | some rest' => runBlock st rt (ridx + 1) units f rest'
    | u + 2 =>
      let bad := units ||| (1 <<< u)
      match consumeHints st rt ridx bad rest with
      | none => .err
      | some rest' => runBlock st rt ridx (units ||| (1 <<< (u ^^^ 1))) f rest'

def Res.Ok (a : ℕ → Bool) (rt : Store) : Res → Prop
  | .err => True
  | .done => False
  | .cont ridx units => (∀ k < ridx, Valid a (rt.get 5 k)) ∧ ∀ v, units.testBit v = true → ¬ Hits a v

theorem runBlock_sound {a : ℕ → Bool} {st rt : Store} (hst : st.AllValid a) :
    ∀ f data ridx units, (∀ k < ridx, Valid a (rt.get 5 k)) →
      (∀ v, units.testBit v = true → ¬ Hits a v) →
      (runBlock st rt ridx units f data).Ok a rt
  | _, [], _, _, hrt, hu => by simp only [runBlock, Res.Ok]; exact ⟨hrt, hu⟩
  | 0, _ :: _, _, _, _, _ => by simp only [runBlock, Res.Ok]
  | f + 1, tag :: rest, ridx, units, hrt, hu => by
    unfold runBlock
    cases tag with
    | zero =>
      dsimp only
      cases hch : consumeHints st rt ridx units rest with
      | none => trivial
      | some rest' => exact consumeHints_sound hst hrt rest units rest' hu hch
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only
        cases hch : consumeHints st rt ridx (markClause units (rt.get 5 ridx)) rest with
        | none => trivial
        | some rest' =>
          have hcl : Valid a (rt.get 5 ridx) := by
            by_contra hnv
            exact consumeHints_sound hst hrt rest _ rest' (markClause_sound _ units hu hnv) hch
          have hrt' : ∀ k < ridx + 1, Valid a (rt.get 5 k) := by
            intro k hk
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
            · exact hrt k hlt
            · exact hcl
          exact runBlock_sound hst f rest' (ridx + 1) units hrt' hu
      | succ u =>
        dsimp only
        cases hch : consumeHints st rt ridx (units ||| (1 <<< u)) rest with
        | none => trivial
        | some rest' =>
          have hhu : Hits a u := by
            by_contra hnu
            exact consumeHints_sound hst hrt rest _ rest' (bad_or_bit hu hnu) hch
          have hnf : ¬ Hits a (u ^^^ 1) := fun hc => (flip_hits.mp hc) hhu
          exact runBlock_sound hst f rest' ridx _ hrt (bad_or_bit hu hnf)

def runChunk (st rt : Store) (ridx units : ℕ) : List (List ℕ) → Res
  | [] => .cont ridx units
  | b :: bs =>
    match runBlock st rt ridx units 50 b with
    | .err => .err
    | .done => .done
    | .cont ridx' units' => runChunk st rt ridx' units' bs

theorem runChunk_sound {a : ℕ → Bool} {st : Store × ℕ} {rt : Store} (hst : StValid a st) :
    ∀ bs ridx units, (∀ k < ridx, Valid a (rt.get 5 k)) →
      (∀ v, units.testBit v = true → ¬ Hits a v) →
      (runChunk st.1 rt ridx units bs).Ok a rt
  | [], _, _, hrt, hu => ⟨hrt, hu⟩
  | b :: bs, ridx, units, hrt, hu => by
    unfold runChunk
    have hok := runBlock_sound hst.ok 50 b ridx units hrt hu
    cases hr : runBlock st.1 rt ridx units 50 b with
    | err => trivial
    | done => rw [hr] at hok; exact hok
    | cont ridx' units' =>
      rw [hr] at hok
      exact runChunk_sound hst bs ridx' units' hok.1 hok.2

theorem chain3 {a : ℕ → Bool} {st : Store × ℕ} {rt : Store} (hst : StValid a st)
    (b0 b1 b2 : List (List ℕ)) (r1 r2 u0 u1 u2 : ℕ)
    (hu0 : ∀ v, u0.testBit v = true → ¬ Hits a v)
    (h0 : runChunk st.1 rt 0 u0 b0 = .cont r1 u1)
    (h1 : runChunk st.1 rt r1 u1 b1 = .cont r2 u2)
    (h2 : runChunk st.1 rt r2 u2 b2 = .done) : False := by
  have hok0 := runChunk_sound hst (rt := rt) b0 0 u0 (fun _ hk => False.elim (Nat.not_lt_zero _ hk)) hu0
  rw [h0] at hok0
  have hok1 := runChunk_sound hst (rt := rt) b1 r1 u1 hok0.1 hok0.2
  rw [h1] at hok1
  have hok2 := runChunk_sound hst (rt := rt) b2 r2 u2 hok1.1 hok1.2
  rw [h2] at hok2
  exact hok2

noncomputable def s0_0 : List ℕ := [
  0x414cc4b211e623848dca3618d03330ac827724d853306c817203cc0f,0x50d4c1d105c40f382ca079c0d523444cd0b528d093322c887850d463,0x4254c8d991614573154654154c4d989612540d4c2d98561157255855,0x7325469112e129726441b4854e0d181e70576155254454d0d86154a5,
  0x30e44337a25219283460b9c25d896525529446668986258c952a6149,0x34a61617a44e1928555319a458d13264895124dcd151c613172c5871,0x8e05ac14a44e8956863415984a4555850d133263217a867216585131,0x729986630b80279859c9661594363078017003df816d057214c44f09,
  0x34381079a198c6529909632380879919cc651990563138047989a126,0x84a9caa61a882e9869c9a616881e006de86691921638382079c19946,0x283820b9c2994a54aa68a632888e992a14a732946a416884e012e62a,0x3268093994a1527349472316a13272c987230ea30a7a29a4a58a921a,
  0x34a812386898e232aa16241c8c6a8c49e926948e1a54ca69263494b2,0x392824355891529b0a1c253890d28c89ea26988e2a289a7227689962,0x617001d6d097224c48f0a2c19ac25a892923a299c25688d8a7b09252,0x54b050e9a318cc427048e0235ccc51b105c113804d98b212c9871c9c,
  0x6950e1c08566946352154735213461d00358c3162c487060e083670c,0x3a302858d10e4c091515453923249c9196434b012573910740195e94,0x54e269863614b89961cd851e085c84e1cb861e1f846d117246b11294,0x8ca062a9ca1da865a113804a58e873a107811aa3187a61a58186a718,
  0x1c2a3885aa12981a299c87b21258192a748772115805266c843600c9,0x25505520544cd823504d20344d3814c813132e08b402c5f885ca1318,0x23904e20384f180c44e982a506920a44d9826501913960a540944d58,0x3ca0b241c883213aa0aa41a88da816881a139a0d6825905620584ce8,
  0x3e20b841e083813d207423b206c20b04dc827101c1
]
noncomputable def s1_0 : List ℕ := [
  0x425448731366256194c1d103de83484cc8b990d053312d853203cc0f,0x4166129986481d8c15e8538346079c15d856515525445450763154a5,0x215445384c5cb17a25a494864a0d54a5119243668986258c92236649,0x24945239a858e142c5ce19c45d9165455319a46191634615151c4c59,
  0x36249857b06741454454343448c5130e32148c6721768596144c4d29,0x4858e0e081e686991a1465199056011cc2e615800f6d056a14a459c1,0x58a921a082d52a223808b732804b84a802b986985a207a3067a19626,0x48e6a286890b222980a3998a162018d4b2994a13272ca30a7a29a4a,
  0xa0e782670a34259892529d081439b094e24349232088dda244c8926,0x7a31a4c487152c993044e61b103c727185c50f13120c0e3826b09292,0x9d111549b123247a906269c9196444d266485927149a518d47350c5c,0x7a61a58287061a6562198636009999621587361478217045a10e9314,
  0x9b221c853a10d88ca123808a672876a196844e092c14a812999a1ce8,0x8e21ac85aa12982a319c856a23487b2166849602499d21dc855a1158,0x8c4d3824d053204c4cb812c8c7821d047201c5f886d217284c6070a,0xc44e982a506920a44e5829506520944954154815133608d413480d1,
  0x2c907220c846a236a09a416881a139a026135a0964158816133a0b14,0x3e20b841e08f482d107420d04ac41b082c13720f28
]
noncomputable def s2_0 : List ℕ := [
  0x30521284614449114431825092244906605414850941580c43,0x28862848520ca0a2284a0a81a819062184609816c058190541,0x312244906485114250548310c1302c07302a09829094288922,0x2c070c228862248520c88a1282a0688611826058c128491144,
  0x380d02c070320a81a09816038310a4250540d08c130
]
noncomputable def s3_0 : List ℕ := [
  0xc400fa400f6400f9400f5400f3400f8c00f4c00f2c00f1c00f,0x26107920874a087860874a04726047a202726027320174a017,0x8504b4504b2504b0d04b6102b3101b322074a2072620716207,0x130930b093230533120b2920b1920b4520b1520b4908b4904b,
  0x728313183831430b143070c313123830a3830634306383113,0x9088d4888d1488d4884d2484d0c84da082d5082da081d8881d,0x30a0d48a0d18a0d44a0d24a0d14a0d8890d2890d8490d1490d,0x4286528a1522a150aa15829154889518895828958285550a0d,
  0x1183922b0512a8582985829450a945828c542a258292582865,0x21919119190991948899818991189909899218594183921839,0x5929818a9418a941869218690586941a1921a1911a1909a19,0x5949818c9098c9058c941a2911a2905a29819292192911929,
  0x11b0911a8909a8905a890998941a4921a4909a4905a4909949,0x818d1418d190931829312293181931c0871a087128b0918b09,0x12a910aa9111a918299148a5121a5188951488d1828d10a8d1,0x149a1829a141a612496182961069612196111b1148a9142a91,
  0x48ac105ac124b2122b2112b2121b2111b2105b2114aa111aa1,0xc44ec042e1442e9041e5041e4841e1841e24b4109b4105b41,0xc60e8850e1850e0c50e9048e5048e0c48e4844e2844e2444e,0x22616825162251622456224366060e3060e4860e2460e1460e,
  0xa58622646064c6506262462642626144a6424a6064a622466,0x1151a8149a1149a0949a2143a1870624706227061268606686,0x1152a414aa114aa054aa4861a4161a2161a1161a0961a2151a,0x554a844ca814ca054ca3062a4462a4162a2162a1162a0562a,
  0x568a1158a0958a0558a2864a4464a2164a0964a0564a8154a,0x1470a0c70a2170a1170a0970a0570a1868a4168a1168a0968a,0x484d23053282532a04728247242472214722870a1870a2470a,0x54e230712486921269241692116920969209592a055228552,
  0x145a2825a24266241662845622456282562444e2064e2814e2,0x5742486c2066c2845c20c5c2065c230722247221472205722,0x10d1c08d1c10c9c08c9c20c5c80c3c20c3c0a7422174209742,0x80d2c20d2c10d2c04d2c10cac04cac20c6c10e1c08e1c80d1c
]
noncomputable def s3_1 : List ℕ := [
  0x10e8c04e8c08d4c04d4c844cc0c4cc80ccc08ccc40e2c04e2c,0x80cd408cd430534124b460474424742470c0c70c20f0c10f0c,0x1269410e9448654285540a55408d54484d4824d4424d40a4d4,0x4f24426a4145a4825a42466440e642456480d64444e448694,
  0xa047841478214780a78410f8424744486c40c5c42472414724,0x4865821658a055821558484d8094d830638a0538114b8c0478,0x10f1850698486984169840e9810e9808e98905981159860658,0x845682456881568c04e8844e8054e804ce8307182871811718,
  0x4f28446a8416a8905a8145a8815a8055a880da804da8a0568,0x885c8845c8055c804dc8307282472814728217281172820f28,0xc7480574808f48486c8446c80c6c8416c8056c840ec808ec8,0x18788147880c7880978810f8808f8804f882874824748
]
noncomputable def s4_0 : List ℕ := [
  0xc400fa400f6400f9400f5400f3400f8c00f4c00f2c00f1c00f,0x4a0478602746027260279201752017320178a0174a0171a017,0x161074a0871a0878608746087160870e087c2047a20478a047,0x62207322074a2072a20726207162070e207321078a10786107,
  0x1508b0d08bc104b8904b4904b0d04b4502b9101b3101b8901b,0x3120b2920b1920b4520b1520b0d20b1910b0d10bc108b9108b,0x910a3150a34506349213192131311383093a1053130335120b,0xd143850c30d0c315223a112315123831232312313123c10a3,
  0x8881d4881d1881d253030d303432831518349243252430d243,0x8884d8484d2484d0c84dc082d5082d4482d1482da081d3081d,0xc90dc088d9088d5088d1888d8488d1488d0c88dc084da084d,0x60a0d50a0d48a0d18a0d24a0d0ca0d3090d8890d2890d1490d,
  0x12a150aa15829151291582895428950a895c08558285512835,0x44a2542a2512a2506a25309258492582925148a58286518a15,0x48a4524a450ca4506a458894582945c08c5488c5828c5068c5,0x48a1909a1921919488991189948859218590cb0512b0514a85,
  0x2192911929c08a9508a9058a9a086944869218690586930a19,0x5a49a094921949488c9818c9058c960a2924a291492981929,0x5b0948a8914a8909a8988989119890598948a4924a4921a49,0x98d1038d103a31a093103931038b10387118b0924b0911b09,
  0xa9910399148a5122a510995103951c08d1888d1488d1818d1,0x3961038e122b1112b110ab1103b1148a9112a9103a9182991,0x69a1119a1039a144a6103a61a096124961069618196105961,0x30b2114b2122b2106b2121b2111b2103b2142aa103aa1149a1,
  0x3041e4841e1841e14b8105b8103b8103b4142ac105ac1829c1,0x8844e4844e8444e2444e0c44ea042e8442e1442e6041e9041e,0x1850e2450e1450e0c50ec048e4848e4448e1448e0c48ea044e,0x12496824566060e5060e3060e4860e1860e2460e1460e9050e,
  0x426263052614526c04a6504a6a046630616486162261682496,0xa686185864864624646226460a6460c546824c63062624626,0x8149a2845a8145a2145a24706227060a706486861468642686,0x2446a4146a2146a0546a4861a2161a1161a0961a0951a5049a
]
noncomputable def s4_1 : List ℕ := [
  0x1162a2452a2152a1152a0552ac04aa504aa144aa054aaa046a,0x4464a2164a0964a0564ac04ca884ca484ca814ca054ca2162a,0x1170a0970a0570a4868a1868a4168a1168a0968a0568a2864a,0x504b2034b2c047221472034723070a2870a1870a0c70a2170a,
  0x8155203552484d2824d2814d2414d2094d2034d20363281532,0xa692416921169209692036921859203592486524165228552,0x55a2036622456282562065628156203562034e24869242692,0x572203722506a2426a2066a2116a2036a2145a2065a2115a2,
  0x3742486c2426c2036c2307222472214722127222172211722,0x9049c4845c2845c20c5c08c5c20c3c1178203782247420a742,0x80d2c04d2c2446c20c6c04c6c6061c4861c20e1c10e1c20d1c,0x2464c2454c0c54c08d4cc04cc884cc484cc08ccc04ccc2452c,
  0x80cd402cd402e34c04748247402c741870c4868c1468c4864c,0x1269402e94486542265402e548855428554824d4424d40a4d4,0x2f24825a480da402e642456480d6404d6402d6402ce448694,0x247440674402f4404ec402ec43072424724147241272410f24,
  0x1e383053880d3820d3810d3801d38604782147801c7812784,0x965801e582855821558484d8814d8094d880cd801cd811638,0x1f18506984869818698416981169810e9801e984865841658,0x8156880d6801d68c04e801ce83071821718117180971820f18,
  0x1f2801ea8145a8815a8055a880da801da801e688456824568,0x815c801dc830728247281472821728117280572810f2804f28,0x20f4801f48486c80c6c8416c8056c840ec804ec801ec8885c8,0x18788117880578810f8804f8801f88287480c748
]
noncomputable def s5_0 : List ℕ := [
  0x51400f71400f81400f91400f60c00f70c00f80c00f90c00f,0x54400f64400f74400f94400f52400f62400f82400f92400f,0x82800f92800f41800f71800f58400f68400f78400f88400f,0x83000f93000f68800f88800f44800f64800f74800f94800f,
  0x79000f89000f45000f55000f75000f95000f43000f53000f,0x4a000f5a000f8a000f46000f56000f66000f49000f59000f,0x8300276220279300177480179180174c000f5c000f7c000f,0x64808b56004b82402b448207812207530107748047542047,
  0x23011325009324809364809324209358205388205352410b,0x4a01233901232241232141239141234221239111232500a3,0x6a001d70881d2283032502832482433281432480c330c0c3,0x82420d81420d52410d91410d55008d4a004d82402d81402d,
  0x90a09596005594805558205588205593003546020d52420d,0x8302153482159301159281151c00955c00956c0095948095,0x1141259141253209259109254c00a56c00a5550215330215,0x1482453482454482454c00c55c00c54820c5814225810a25,
  0x428305314305510b05150285448285814285914185460245,0x9111298018a92302197482191182192182191c0059128305,0x5019892482491281492480c910c0c9224129924129481129,0x2029313019311900b16820b188207111830920c309448289,
  0x8820d190a0d15808d18808d1390131682131782131912131,0x310a9119019158219122825170a2515821512480d15820d1,0x8820e1521311609311148291248291512291812291210a91,0x421161705161905161480961780961904961202961301961,
  0x6809a12029a18052613a0161224161782161706161381161,0x710b21301b213901a12841a16821a14121a19121a14809a1,0x114321214321422321412321421321711321605321620b21,0x81041e202b411482c15061c1130321230321124321224321,
  0x44808e94808e41808e54408e81408e82402e5c001e74801e,0x52420e82420e71420e81420e52410e51410e71410e70c10e,0x500a64500a68140a664821605009634809644820e74820e,0x5821463440c630c0c69420c6830226824226814226390126
]
noncomputable def s5_1 : List ℕ := [
  0x602706514286814286390186514186742246520646820646,0x80161a24809a24805a91043a530306524306514306402706,0x22406a82046a04821a24821a51121a81121a50161a70161a,0x8412a28412a22412a21412a71412a71112a8810aa9104aa,
  0xc0ca5050ca8050ca9044ca64422a74422a09012a23012a,0x40170a04828a24828a41828a81828a64428a58118a82824a,0x1430a20c30a60c30a70c30a52130a51130a70930a60870a,0x2301323301327811323211329211323111322500b201830a,
  0x2281522480d23480d25820d25810d28810d22a0132030132,0x21831231831224829234829221829251129281129270a252,0x2241623241627061629061624811627811624211623014e2,0x2107220502a22502a28052a23811a24111a23015a2805262,
  0x30322230322224322324322012322412322605322003322,0x482c22482c200c2c230c2c23046c28046c29045c23015c2,0x40878260878240a34270a342506342706342505342704742,0x14821c510a1c800e1c900d1c14809c14805c74805c505382,
  0x18412c12412c11412c900d2c12406c82406c15021c04821c,0x13022c43022c11422c800e2c09012c19012c79012c13012c,0x70854c90854c0480cc4480cc1440cc5048cc8048cc9044cc,0x82207478047443030c11430c04828c18818c80864c52414c,
  0x808d45808d48808d41024d47105348804b4160074360074,0x5221540480d41480d43480d45820d48820d480a0d490a0d4,0x14829434829411829451229458059434825402825470a254,0x1442a46821a44809a40029a44105a4124164782164780964,
  0x130324124324324324012324412324712324002b24110724,0x301389211387809388104b82208781482c43482c4030324,0x480d81480d82480d80808d85808d85804d88804d81014d8,0x8106985105982482581016581281589211580c00d82c00d8,
  0x200f18148298248298218298540a98001a98240698510698,0x7811684809689045681c00e8118318218318510b18001b18,0x1141a82141a84809a81015a8184168024168224168481168,0x124328224328411328711328001b28101728200f280141a8
]
noncomputable def s5_2 : List ℕ := [
  0x540ac8001ac82406c80881c81881c800c1c810c1c89089c8,0x4093481482c82482c800c2c810c2c820c2c85052c8440ac8,0x20c388111388409388504b88104788204788604788200f88,0x8106b09105b08206709205709404f001838811838810c388,
  0x7047608046e09045e06087907087508086d09085d0710730,0x5047c06047a0
]
noncomputable def s6_0 : List ℕ := [
  0x62400f82400f51400f71400f81400f91400f80c00f90c00f,0x58400f78400f88400f54400f64400f74400f94400f52400f,0x88800f44800f64800f74800f94800f41800f71800f81800f,0x55000f95000f43000f53000f83000f93000f48800f78800f,
  0x8a000f46000f56000f96000f49000f59000f79000f89000f,0x82201791201770a0174c000f5c000f6c000f7c000f5a000f,0x7060473c00278a0027824027782027812027706027582017,0x78210751210770a10770610794808768408764408770a047,
  0x42820780c20752220770a20770620743010752410790c107,0x91808b90908b49002b68402b74801b91101b430207648207,0x80920b80520b91410b90910b90510b44808b64808b81808b,0x2c005374805378105339003364420b74420b60920b70920b,
  0x2181133181132c0093250093648093818093682093681093,0x2221236811233810a37c0063206063709213330113328113,0x230123930123284123224123324123314123914123682123,0x28414390c1432061432480c33480c34810c3230223290123,
  0x34828380c28320628334128320618324824380c243206243,0x7c002d8a002d82402d81402d7c001d74801d514303705303,0x51410d62090d90490d44808d68408d48088d94088d82084d,0x44820d74820d740a0d420a0d804a0d5a010d59010d52410d,
  0x8028957c0055780855702855160035890035150035812035,0x9181155029156c009534809591809568209510a095680895,0x608a15808a15590115530115688115788115128115118115,0x7c0065884065350215530215148215748215818215112215,
  0x4121256809257049257029256840a51060a58108a58028a5,0x824225814225124125324125314125914125122125622125,0x58414552414570c1455c00c51480c55840c54808c5130225,0x50498550298514824532424552424510a2455a0145488145,
  0x31428551428580c285802a8568418551418590c185510985,0x2c00396a003952430531430551430570c305148285448285,0x6480998180992c0059288059748059948059781059780859,0x1281191181199111196089192c0099190099290099248099
]
noncomputable def s6_1 : List ℕ := [
  0x184069160219648219811219220a196a0119130119230119,0x2841296241291141292141299141297019292840a98110a9,0x9480c92840c94810c94808c98142292a0129190129230129,0x28418990c18951118990918990898980c24952414990c149,
  0x60c30970c309609309709309214289514289814289808a89,0x70287180287180187122830921830921430951430920c309,0x6028b18028b18018b1381071781071821071703071780871,0x6809319209316029317029316019317019316820b18030b1,
  0x5018d18018d1660231802a31682131181131921131311131,0x7019519019519480d15030d18030d13808d15028d18028d1,0x381151781151780951220951208951502951702951501951,0x590191918191682191503191502991602991501991748251,
  0x602b11702b11648291311291210a91502a91802a91801a91,0x4810e14808e14028e18028e18018e1718311311311502b11,0x403161703161903161704961402961702961902961401961,0x924161482161206161706161181161421161105161305161,
  0x6809a14029a16029a14019a16019a1460261824261802a61,0x6841a19141a12821a16821a13111a11051a14031a16031a1,0x220b21310b21402b21702b21401b21601b21701b21802aa1,0x5029c14019c15019c1122321222321622321711321403321,
  0x206341705341402b41401b414482c14811c19051c14809c1,0x78042e78801e74801e92801e105381402b8152434170c341,0x94808e58048e94048e8a002e68402e88402e62402e82402e,0x58410e52410e91050e4c008e59008e89008e48808e44808e,
  0x52420e82420e81420e74060e81060e50460e80460e5a010e,0x301165301160881160c005674805678045683003664820e,0x8044a63a0066384066882066006066880466048216748216,0xa01263a01260301260841260241269241266805268140a6,
  0x61465805463480c64480c64804c6350226824226820626,0x3406865141860061863482463242460062463a0146384146,0x524306314306514306520706348286448286314286006286,0x4805a74805a2c003a89003a25003a75003a030306318306
]
noncomputable def s6_2 : List ℕ := [
  0x55009a04809a24809a64809a94809a68049a2c005a28805a,0x82406a78046a88046a50161a70161a80161a59011a0c009a,0x90452a8140aa9404aa8044aa8014aa2a006a28406a22406a,0x62412a92412a01412a21412a71412a91412a68052a78052a,
  0x74062a80462a70162a0a012a2a012a29012a23012a22412a,0x58054a2c00ca0480ca2480ca4480ca9480ca5804ca24422a,0x928a51418a90c18a58058a54424a2a014a22414a52414a,0x930a60930a70930a40170a50170a60170a21428a01128a,
  0x90247221430a51430a00c30a20c30a70c30a42130a52130a,0x6c00b28820b26014b28014b28a0072282072703072880472,0x282132782132681132903132680532602532702532901532,0x9024d29014d2830232821232811232602632801632082132,
  0x5821527031525805527015529015529480d25030d28030d2,0x5017126482928032922106926026925026528016525a0152,0x8014e2530312321312521312311312511312320712708712,0x7821624031627031629015624c00e28840e20820e28804e2,
  0x6805a29025a26015a2824262402662801662924162282162,0x4027227027224017228142a28032a26811a29031a23805a2,0x4482c23406c25841c20821c25805c2403322703322304722,0x16003c514382005382403382524342305342501742701742,
  0x8811c0c009c14809c64809c68049c0c005c08805c74805c,0x12406c82406c08086c13021c14821c020a1c11061c03011c,0x11412c71412c91412c91092c41052c0840ac1a006c18406c,0x19012c03012c13012c08412c12412c62412c92412c01412c,
  0x9048cc15022c12422c01422c81422c010a2c11062c0a012c,0x92054c90454c0c00cc1c00cc1480cc4480cc0840cc8048cc,0x82064c10464c1a014c12414c52414c90894c90494c18054c,0x90c18c90898c14824c14424c12424c10c24c808a4c804a4c,
  0x51430c00c30c010b0c11070c14828c808a8c11068c08418c,0x70287480287488047490247402830c11830c12430c01430c,0x6026346029347029346025347025346028b48028b48024b4,0x8028d45024d48024d49024d4500cd4800cd4830234802a34
]
noncomputable def s6_3 : List ℕ := [
  0x702954708554900d549480d40808d43808d43088d45028d4,0x828254702a54502654700e54928154020954008954502954,0x648294310a94602694500e94800e94502994602994502594,0x4025647025644028e48028e4530314502b14308714600f14,
  0x4025a49025a4802a64402664924164380964402964480564,0x402b24702b24304724402724600f248142a4802aa46029a4,0x308b44402b44400f44500f4490c1c44029c45029c4430324,0x901878901478514384106384402b8452434470c344006344,
  0x700d388018b86804b88014b89014b8081078280878801878,0x801638800e386a0138280938601938701938901938901538,0x9084d88014d89014d8830238601a38701a38801a38601638,0x901958901558700d589480d85018d88018d81404d81084d8,
  0x748258701a585016588016585a0158081158501958701958,0x140698240698500e98908998501998680598501598901598,0x111318701b18120718501718500f18808a98501a98801a98,0x701568901568700d68900d688840e88018e8530318121318,
  0x924168181168121168280968401968701968180568401568,0x2805a86015a8900da8824268821268401a68401668784168,0x809a80049a82049a89049a84019a86019a89019a81805a8,0x600f28700f288142a88052a8401aa84016a88016a89141a8,
  0x601b28701b28120728220728104728204728401728701728,0x9089c84019c85019c89019c8430328624328105328401b28,0x401ac8501ac8801ac84016c8400ec8500ec85841c81811c8,0x401748501748500f484482c880c2c80052c8808ac8504ac8,
  0x504788401788500f88600f88524348521348704b48401b48,0x514388011388511388109388505388204b88401b88501b88,0x800e70902570901570900d709024f09014f0900cf0418388,0x8026b08016b0800eb09025b09015b0900db0802670801670,
  0x8016d0800ed09025d09015d0900dd0702730701730700f30,0x900de0602790601790600f90702750701750700f508026d0,0x702760701760700f608026e08016e0800ee09025e09015e0,0x5027c05017c0500fc06027a06017a0600fa0
]
noncomputable def rc0 : List ℕ := [
  0x17415c1d4151158954554,0x1d415115c1582852891742a1,0x4de23d23,0xe23192d24c34c64ca4382,0xc92cc1cc0dc0d08cc0ec,0xe011c21890d08901510560dcc8c341072d018acc27,0xc52c81c80d80d08c80e8,0xe2319210e0d0890151d2420e474874c64c82,
  0x4de2320e0c6ca4,0x4de2320e0c6,0xc605a1c21190c90d114504d18509a10e116ca45a40952c113c43b,0xd00780c605aa21e011c20c914520d18515159410e1165a42c127417483b,0x780c60c904d14a13808e333,0xc620d08e245533,0xc611920d1b413808eca4c9415133417413b,0xd00c6e2304d1742c1,
  0xd00c6e2304d174,0xd02c80c6e2304d,0xe231190d111619114920dc54d02c282b4c82,0xc6e2305514918ac64d24c28c81c2cca4,0xe80c6e2304e20d2c1,0xe80c6e2304e20d,0xe230c90d119105508d18a152c34ca4d01c2c0b2d24,0xc6e232c2,
  0xc909a13811614508d07c18517423c1b4c63,0xc6e23,0x2c82c12d42cc,0x51031091013012019010d,0x120261292130310510910c63,0xc6d02c2bca41c2,0xc6d02c2bca4,0x2c1e020d2c2b,
  0x1d41c11cc1c8,0x1c11d4c33,0xe24c340e1d24c2cc28420820b01220ca3,0xe020d21c82c1,0xe02c341cb1e3238220ca4c64c2cc82,0xe02c341cb1e3d01ca4c64c2c,0xe020d21c8ca4c64,0xe020d21c8ca4,
  0xe020d21c8,0xd01d24d14d08,0x34834134c354,0xa2ca21b24a34e24a28aa4,0xd8060158055858458258,0xd0256485728954c077702,0x56485728954c077701541,0x29028938c2ac68ca8c29c,
  0xd0252285754c077,0x8572ab,0x52285729c290,0x52285728fa8b,0x5222cb541096701,0x52285729c096,0x52285729c,0x54856454154c,
  0x522857d02,0x505528548708518d08588,0x522857,0x23c32c2ac26ca2c22962c,0xec4ac0bc0a98ac2ac1ac,0xa64a4ca41a48,0x52c5a4534521724528d24,0xa82a47533,
  0xa88a94aa4a81,0x8d4891a94898c948b4994,0xc94ca4c88c81,0x11915c51c12013c31c91c,0x708610e08605648688628,0x610708605648688e08,0x99498c981988,0xe0119c99498c98183b190588198581,
  0x38838c381394,0x89c83c85ca1cc1c81991c,0xa2cc2c8298ac86c83c92c,0x8aba2b981e01,0x8aba2b981,0x8aba2b,0x8ab54864882f6415424c1,0x8ab54864882f641542,
  0x8ab54835471464882f641,0xc48c64c41c4c,0xa982f6421154c2,0x8ab54864882f642541,0x83c829c2c86c92c8ab,0x83ca2b186c47,0xc41186c48192,0xa2182538238c1861901acc63,
  0xa09a2180d825c411861a8190c481ac,0x83c829a2b82fc41,0x82f5881c81851901a8192,0x5484d44c855480dc4218f,0xa2b82f5484c8c483814584c2,0x4d44c84c14cc,0xc2c82983c86c92c8ac,0x829c2c83c86c92c,
  0x92ba2b4c2,0x92ba2b096,0x82992ba2b,0x2c8688298394a229881a88984980d88b4a0a89c2a81b41901d459419c2905881c88d4c94542,0x92b2c84c84d468882f4c1,0x92b82f541832286,0x458445648c484c8450468,0x4c8648b01311458445381,
  0x92b2d42c84c864882fb01311541,0x92b2d42c84c84d468864882f,0x92b8ab2914c2,0x92b4c84d48ab4c1,0x82983cc2c86c,0x86b92b2984986184c2,0x82986b92b,0x83cc2c86b58868892c4c1498581,
  0x86b3943884c1582682,0x588688498c884854904a8,0x83cc2c86b92c6818ac312151,0xa413121524a7,0x83cc2c86b58868892c498a41681c888ac485,0x83cc2c86b58839438868892c4c1498,0x82986b497,0x86b3946947143887086884c212a14a30a,
  0x6946886816a4,0xa18918815838858820898,0x86ba189186a38158388ab056,0xa189186a381586b8388ab,0x83cc2c86b69468892c4c2a1814a309681,0x86b309115a64216609289,0xc2c86b394714388708309115342a64216d242c1ca4815289,0x4c2682ca4917,
  0x94194c948954,0x86b39438894c68228a,0x83cc2c86b39469471438870868892c4c212a14a,0xc2c86b7147084e4b01149682c81a64216198518289309,0x39471438870834230a,0x498518438618415c18458,0x829c2c86b4c2149682,0x83c829c2c12a,
  0x829c2c86b4c22d42c8654648298618149,0x83cc2c86b69468892c4c212914a681,0x83c829c2c,0xc2b3943883543481d41c814a,0xc2b149c81215,0x83c829682c81,0x815c18838820898858918,0xc2b394388438898a42215249838261420c18820498618115,
  0xc2b394388542438096898a42215249309363838c18820498618,0x83c829682,0xc2b149942ca4c8c498161c182584cc4e43184384204904b44a849c4580554ac215,0x83c829341581,0x83c829341216,0x83c829341,0x83c829,0x868838830c28a288258a8,
  0x9481451581503481c8168,0xb08b01b24b0c,0xa63b23b0b0d1486,0x4c8a2ca8ca630a049ce0c942342b23b0b4580d1,0xb01a2ca8ca63b23b0b,0xa63b23b0c0d2,0xa63b230d1a090c5,0xa63b23b0ca2ca09,
  0xa63b230d1a0a0c6,0xa63b230d1a0a05a,0xa63b230d1a0a,0xa63b23b0c,0xa63b23,0xa21b0be02a2b,0xa63b0ba33,0xa63b0b,
  0xa63b01a27
]
noncomputable def rc1 : List ℕ := [
  0xa63b01a33,0xa63b01,0xa63a2b,0xa63a2883b485,0xa63a2883b,0xa6382a486c82,0xa6382a486ca4,0xa6382a486,
  0xb0282a3224e4306,0xa6382ac81ca3,0xa6348549868849032205a,0xa6382ac8181f,0x4200a0820120220060,0x1302308300704300b0,0x1382388380780b8438,0x7c23c13c83c43c0bc,
  0x1c81e41d41cb,0x1cc1e41c81d3,0x4e44c84cc4d3,0x34c354364347,0x34835436434b,0x36434834c353,0x35434834c363,0x56455454854b,
  0x96494c954947,0x94895494b964,0x94896494c953,0xa54a64a41a48a4c,0xa64a4ca54a47,0xa64a48a54a4b,0xa48a63a54a4c,0x5815a458c594588,
  0x5a458c594587,0x5945885a458b,0x5a458c588593,0x59458858c5a3,0x99498898c9a3,0x6816886a469468c,0x6a468c694687,0x6886946a468b,
  0x6a468868c693,0x68869468c6a3,0xa88a94aa4a8b,0xca4c8cc94c87,0xca4c88c8cc93,0xca3c8cc88c94,0xb0bb24b08b14,0xd14d08d0cd23,
  0xe14e24e08e01e0c,0xe24e08e14e0b,0xe0ce08e24e13,0xe021c2,0xe011c1,0xd022c2,0xd012c1,0xb024c2,
  0xb014c1,0x7028c2,0x7018c1,0xc82342,0xc81341,0xa82542,0x682942,0x681941,
  0x982642,0x981641,0x582a42,0x581a41,0x382c42,0x381c41,0x4c21c22c2,0x8c22c21c2,
  0x4c21c28c2,0x4c28c22c2,0x3425421c2,0x3429421c2,0x3419411c1,0x9421c2542,0x9415411c1,0x341541941,
  0x3426422c2,0x342a422c2,0xa413412c1,0xa426422c2,0xa416412c1,0x342a42642,0xa41341641,0x4c2642542,
  0x4c1541641,0x4c2542c42,0x4c2c42642,0xc42642542,0x541c41641,0xa419418c1,0x942c428c2,0xa428c2c42,
  0x942a42c42,0x3819811c1,0x5821c2982,0x1c1581981,0x582982382,0x5824c2682,0x6814c1581,0x5824c2c82,
  0xc814c1581,0x4c2682c82,0x4c1c81681,0x582682c82,0xc81681581,0x8c2a82982,0x9818c1a81,0xc818c1981,
  0xc82a828c2,0xc81a81981,0x341381701,0xb02342382,0xb01341381,0xb02342702,0xb01341701,0xb02382702,
  0xb01701381,0x582702542,0x702542d02,0x701d01541,0x582d02702,0xb02942982,0x942982d02,0x941981d01,
  0xb02942d02,0xb02982d02,0xb01981d01,0x681641701,0x682e02642,0x642e02702,0x701e01641,0x681e01701,
  0xa42a82b02,0xa41b01a81,0xe02a42b02,0xa41b01e01,0xb02e02a82,0xd01c41e01,0xc82e02d02,0xe011c7,
  0x8191c7219,0xd012c7,0x1198192c7,0x8311312c7,0xb014c7,0x8191194c7,0x8192194c7,0x7018c7,
  0xc81347,0x819099347,0x819419347,0x8310b1347,0x831431347,0xa81547,0x819547099,0x819547219,
  0x981647,0x119819647,0x831131647,0x581a47,0x119a47099,0x1290a9a47,0x129429a47,0x381c47,
  0x819059387
]
noncomputable def rc2 : List ℕ := [
  0xa41587,0x587819219,0x587229069,0x231587071,0x587831071,0x587831231,0x641987,0x941687,
  0x819059687,0x819119687,0x831071687,0x831131687,0x341c87,0x59119c87,0x59219c87,0x219119c87,
  0x229129c87,0x231131c87,0x819059707,0x819099707,0x2c1d07,0x1c1e07,0xe011cb,0x8314311cb,
  0x4cb825225,0x34b0a5425,0x83134b0b1,0x83134b431,0x8310b154b,0x94b225425,0x581a4b,0xa4b4250a5,
  0x83107158b,0x23183158b,0x64198b,0x12568b065,0x341c8b,0xc8b125065,0xc8b125225,0xc8b231131,
  0x4c1b0b,0x2c1d0b,0x55095d0b,0x1c1e0b,0x131e0b0b1,0xe011d3,0x8294291d3,0x8251252d3,
  0x8251254d3,0x8252254d3,0x7018d3,0xc81353,0x80d08d353,0x80d40d353,0xa5425353,0x8250a5353,
  0x825425353,0x8293530a9,0x829429353,0x8290a9553,0x681953,0x8d40d953,0x4290a9953,0x825125653,
  0x581a53,0x10da5308d,0x10da5340d,0x4250a5a53,0xc41393,0xa41593,0x825065593,0x825225593,
  0x641993,0x693125065,0x693825125,0x341c93,0xc93125225,0xc93069129,0xc93229129,0x4c1b13,
  0x2c1d13,0xe011e3,0x4191e3219,0x8191e3219,0x8151152e3,0x1198192e3,0xb014e3,0x1198194e3,
  0x8194e3219,0x7018e3,0x10d20d8e3,0x4191198e3,0x4192198e3,0xc81363,0x363095415,0x95815363,
  0x819363099,0x819363419,0x219099563,0x819099563,0x819219563,0x681963,0x963419099,0x815115663,
  0x119819663,0x581a63,0x381c63,0x10d20dc63,0x119c63099,0xc413a3,0x8190593a3,0xa415a3,
  0x80d04d5a3,0x558155a3,0x2158155a3,0x8190595a3,0x2198195a3,0x6419a3,0x4192199a3,0x9416a3,
  0x8190596a3,0x1198196a3,0x541aa3,0x119419aa3,0x341ca3,0xca310d04d,0xca3115055,0xca3115215,
  0x119059ca3,0xca3059219,0x119ca3219,0x8c1723,0x59099723,0x819059723,0x819099723,0x4c1b23,
  0xb23419099,0x2c1d23,0x4d20dd23,0x55215d23,0x99219d23,0x1c1e23,0x119e23099,0xb08348328059305318310819,
  0x58848534249868849032281a,0xa6382ac81322305,0xa6382ac81322,0xa6382ac81,0xa41485c886814904988a8c410e8873,0xa6382a321701868,0xa6382a321701,0xa6382a702867,
  0xa6382a702219099,0xa6382a702219,0xa6382a321,0xa6382a702,0xa6382a21a,0x588485c88341490498219819,0xa6382a,0xc88342322306,
  0x5884c8c88485490498688,0x829687,0x6882195884c81e4564c88485342364490,0x829219c88485,0x83b219486941,0x4863413484a2,0x4e45a44a8ca44a14ac4b4,0x83b2191464b3,
  0x829219486
]
noncomputable def rc3 : List ℕ := [
  0x8292194ab,0x8292194a8ca41c2,0x1c81e41c11d4,0x8292198204a8ca4,0x83b21934216205a11a23c820ca3,0x11a4a7,0x829219ca4,0x829219,
  0x8194a8ca36482c82502586a481fc87,0x83b4a8ca36a480d119,0x8294a8ca381f,0x829ca382011a,0x8294a8ca3,0x83bca4119342246,0x83b348249948b08c93,0x8294a8119342262c87,
  0x829ca4119342c88,0x8294a8119342,0x83b4a8ca44e46a43414a1245,0x83b4a8ca44e46a4341245,0x341348364354,0x8294a8119364,0x829820119c8258113c51cc1c19c89c91c,0x819c8248616896424658136391b226,
  0x8294a8820119,0x82982012019c341246225c1b,0x82934124689b,0x83b4a8ca434124685b,0x8294a8820341246,0x8294a8820341,0x83b4a8ca43425a44e3,0x8194a8ca43425a44e44a14ac,
  0x82915cc814852454ab,0x8294a8820245,0x5815885a458c,0x829354258a5427490658b593251066,0x8294a8820,0x58159458c5a4,0x83b81f246,0x8294a8342,
  0x8294a8,0x2464a7,0x2463424854c86886642e4581,0x4984a84856885884c8490,0x2463424a1485119819,0xa483424a148511991c582,0x2463424a1485119,0x24634248513c581,
  0x2463424a1485,0x2463424a1ca4,0x348c814a1486b24305145150158491c8b,0x5944984a191010e918b24964491928c93126988d08b14954489,0x2463424a1491,0x2463424a1,0x246342c94,0x246342,
  0x246a4258b587816a1cc218a16102904924300b006a,0x246a422614a2,0x2465814a15a4,0x2464a1489831485,0xc34874a348388318b4,0x246a42261,0xc8234b48505a58731c861845838889c091384380b8072,0x246a42,
  0x246838485,0x246486,0x831485a4158212a4905882494a89a4d24353,0x83734ca53354c82,0x837485a53,0xa54a41a48,0x837485a47c8113212a,0x837485354582c81,
  0x49c4ac58c4cc48968cc8c,0x837485354582,0x485a4224a4984a86884c8132,0x837485581489,0x8374853544c2,0x837485354,0x8374855814c1,0x837485581,
  0x837485,0x837582341,0x486a41489a54,0x837582,0xc88c81c8cca4,0xc8858134212a48924a,0xa42342130249ca3,0xc8858134212a249,
  0x48658134212a,0xa4234207823813824a,0x486581342,0x486341489364,0x81982089cc1c91ca1c,0x486581489,0x831c348b4934874,0x486581,
  0x486341,0x4864c1642a47,0x4864c1642,0x4864c1a48,0x4864c1,0x486a47641,0x3283643a432133472432c,0x486a47,
  0x342b23702641c05aa4a41,0x34232133432832c724,0x3427233a39a4e021ac1b40bca8156417416805a,0x3420603287233a3858641,0x7233a3642d241b4934610059,0x3423213343287233a3,0xc81b231c1885642,0x34232133432832c,
  0x34232b,0xc81327c88,0x25c31c22014616223ca1b,0xc81321327,0x342333,0x342c88ca3c8b,0x342c88ca3,0x342c88,
  0x342322c8b,0x342ca4322,0x342321,0x342229,0x4c84a8490588688,0x36434c354,0x354311149364,0x152588311149,
  0x152588311,0x15258834c,0x6885884c8149363,0x152588,0x152149364,0x152149,0xc10c1cd0cc09e0c,0x363d0c347,
  0x14a363587c09,0x14a363587,0x14a363c0a,0x14a363353,0x14a363,0x14ad0b81a,0x14ad0b,0x14a81988a,
  0x14a819,0x6a44a14ac4a84b44e4,0x6a45a34ab,0x5a34e3,0x4a16a45a3,0x6a44b3,0x4a16a44ac,0x4a16a4,
  0x2582c8648250a48268,0x942b02912687,0x942b02912,0x942b02,0x942911d01250268258,0x581d01e24c34257,0x681911267,0x942911d01,
  0xe08e01e24e0c,0xd02aa4a2824f,0xa48268d02648832250c22,0xd24c34c21e24,0x942911,0x681832146,0x942d02
]
noncomputable def rup0 : List ℕ := [
  31,0x2,47,0x4,55,0x3a,59,0xec,3844,0x1231a2da2ba28,
  3716,0x122fa27a25a22,3460,0x122da21a1fa1c,2948,0x122ba1ba19a16,1924,0x1229a15a13a10,3652,0x1227a0fa0da0a,
  3396,0x1225a09a07a04,2884,0x1223a03a019fe,1860,0x12219fd9fb9f8,3268,0x121f9f79f59f2,2756,0x121d9f19ef9ec,
  1732,0x121b9eb9e99e6,2500,0x12199e59e39e0,1476,0x12179df9dd9da,964,0x12159d99d79d4,1,0x45c5ba,
  1,0x1a2f851848,1,0xcfa3180109779ba01e9799bc0f4ddd210042dd9212dd4dd3,0x76886ba30d3e07631d2df2d88769e328a96c97296b9ac311,0x54a,1,0x4e304ef12dd2,1,0x402598,
  1,0x1a3642308f62cc9abc4f10b020e2094c48984c4e,1,0x37456a,1,0x61c3002fc2fab04b70a303180f2ddd210040dd92128aadd3,0xc3a1d615c4e3a38b067e06f6e3e5b1266994445a3487687b,0x1a3a3a4f69410b52a9703ec44c42,1,0xafe97c61728ba3d1ad0d90d7a3297601a0139bb9bcdd4319,
  0xc4281c4e2ddc8aa5b0446a30b71210872879204dd9212dd3,0x60af810a188c,1,0x1212dd287928ba3d1ada3297601a012dd43190d70d99bb9bd,0xb7aa439cd20478320c97ccd4ddcdd8ce0446872b71210a31,0x3c244f5b95ad7e37d495294ba3e,1,0xbf0a5c9eacdad4afaf5acb9eb9cb987880f40fe01caff463,0x5863cefe2fd65d65de49056636649eaf29249409107de87e,1,
  0xc54c9352f5b8798baaba4ba078e2061600f00f2c48bc0a17,0x41c85e4005b0ccb669a36521770ff6622884620,1,0x32c68e698a4099468661d7c37c089c898ce0,1,0x17d110a,1,0x17e111044fa4877c60a5375641ec,1,0x97f9c59c720add4ddb8899719baa4320cdd2cd4319a4097d,
  0x1a42984dd720e0f09819c20fcd2029f20992ba4ba4603f9c1,0x1a443c2782878,1,0x1a3321320add4ddb20cdd201b9bb971a4003f9c097f9c497d,0x986cbf28b28904a8a8de0dde617a4c318dd720e0f00f39c3,0x1a385b04e27e088287c87a61c2fc2da988,1,0x1a339badd4ddb20ca1c2a6dd720edd29819c210097f9c497d,0x176d589342cc22521ee1e1a4e17989a01720b2099c19c7a41,0x7b3582c068f0d438aa8ee24b61d6bc5507ec61d755749745,
  0x5f08b48fa6164125ae6104277130bf0b30b0,1,0x4e2cd78017b979ce3e61c3000fc97f9c59cea3a318d7edcd,0x5ff5048405b3042c4644a,1,0x60a53975355e8ae8ac4e297f9c497c,1,0x19d29819cea3b2079c297c318d7e974dcd8631fedd720edd3,0x98ba526ce889467462afe984a42ddb20c9da97f9c4009201,0x35235832c6e736935d43b42cdb094a947a546ff04ca51286,
  1,0xd7e0fd9c52011fedd720edd39d2974980a3b2079c297c319,0x88c30088a988986cbf28b28904a8a8de0dde617a5789cdcd,0x61176676c5b2718b0044c4e2894,1,0x6118a176676c71a718b004e22db288318,1,0x19c297c3180288ab0e70f71d1a580a1a500a409edd720edd3,0xd449da0092031fe0fd9c59d29819cf9ca974bfb200a3b207,0x18c58d51fc97096fa5a5b244a88688ac0528904a6162ad20d,
  0x31c3e647d2db2e167f660,1,0x3c244f5b95ad7e57d6ce29249202da0fc,1,0x1200974dd6ddaa439c59c3a5120f20c97cdd231809e0a00a5,0x985a5d1d10f70e68aacc0a3b9ce0fc9800f1a591ff207203,0x8418646276b0c46820c384e3a5e5b244c782872888afedcb,0x5fef48
]
noncomputable def rup1 : List ℕ := [
  1,0x5f04ee,1,0x322552,1,0x1a6530891e26a262,1,0x1a603108189ae2a017018224e25a4eda626160a581615c16b,0x4dacf9a6733532f48081ea1c9db6b56b3046816614,1,
  0x1a69a60310c3c9ae2a017024e25a4eda626160a581615c16b,0xd8026a262e7e64903cfd877a4db6bac3f2352329837ff483,0x11b05863cba6560132d6075d9309332,1,0x16b82a01d6994d88e40d58e4298461820ef0502d233234615,0x55632eebceb89985e2daa27d1f51e137f38d7cc811a6a,1,0x4ea5ee,1,0x1a6f6c549420c202,
  1,0x9a431a2632a29984de28027c,1,0x1a6d232dca984319a7019426f3f53fc24c4e616fa6e210615,0x55a33cec4eb2d468225ec4dda729b8a54618e412bf2b3482,1,0x33aed6eb0d468225ec4e148661c3181773f53fc24c16e615,0x55a,1,0x8225ec4e1488627285a763181953f53fc614a4e16e9b024d,
  0x55a338ed4ec2d46,1,0x1049a78312319a7019426f40624c4e616fa6e210614617a75,0x5803c0f4af84c4c8f8dce4daa2eb03044c3ec40,1,0x31431820fa7016e1761942549b0617a7424c4e7a6e614211,0x12952a160d2ab3396132b933d3b6d84d7c2da2a226a263a7b,0x13c74869a099e0ee0073513b098e98c61c31a8f2e0ae0d285,0x5aa43443cd7ec8ec9683483680280904103c4dc5599b53cf,0x11745ac,
  1,0x27da7c9b0617a7426e24c4e619417616fa6e31861420e211,0x62631a8f2df0def28528d2a32ad2bb384daeda43002a4281,0x190b4734699a59917f77ef3a53909a20fa00f34937e992991,0xe4a5ea4d45e84cc806800557916,1,0x610546,1,0x5005f6,1,
  0x4d25ea,1,0x32e556,1,0x5f98454d86786ace26,1,0x5f98474da67a6af26e,1,0x4125a0,1,
  0x1a8ce6efcda8a1ae13ea34a83a8828a6b172173c074048,1,0x100f65b658c080480740b821c,1,0x135335ec4e182170c942f41d0417a8c6b172173c074049a91,0x32ce9467d3ac993a8ea66e26e24c62,1,0xc99641626c9ce6f09b098c9428e0480740b9a9189c02c017,0x7e48090c50c376576368564f69b66359f5905440e80d7a81,0x594f9a5903e63ef580,
  1,0x406c6cc56e6afc4e16e1926e98898c7c4c4e836,1,0x536ca0676cc204c51050c4e40fa95a9172173c074049a93,0xe8a32d39f3a0a56ec06ac61ba9604a28a6b183c02c016e6f,0x5054d9a88,1,0x16fba98e6ec4e40fa9583c02c017a9228b72173c074049a91,0x5f8502,1,
  0x5065f8,1,0x7aab5098cbbd5e0fccfca7a628a0740b821d4ce100119a9b,0x574390f74f4cd0cc66a0b06c216acea8ac645041ba17ba9c,1,0x3ae57a,1,0x1a80c4fa9f57b4ce118101a9ba9173d72021c07404828828f,0xbbd8a2aa4c9d098c941ae86e86c41176576330c54824823d,0x1aa0f96f60,
  1,0x3ee594,1,0x3e6590,1,0x5fc514,1,0x4ba5e4,1,0x17d310d7cecea8a00b40bc0dc2d0,
  1,0x532608,1,0x46e5c6,1,0x53660a,1,0x5863cc,1,0x3b657e,
  1,0x18af8d206c0656c173970787b84d82180b6e63b8092089ab7,0x1270deae2c61a6045fba6e5f45265084e44f99458fc,1,0x604528
]
noncomputable def rup2 : List ℕ := [
  1,0x60252446440a2e02df00d0e4ba3256992cfac48990,1,0x51c600,1,0x3d458c,1,0x3f4596,1,0x167c7e080d27e982621272618c307e2990,
  1,0x7e6c33236615ac4df6c307e2990,1,0x19b1a807e4808e3124498680ac14623ac789f57c156142,1,0x5703874313030226262d92e924865b39861e27e1aa,1,0x5fe51b92371cb3065cdf9aca65a7e4142,1,0x5c8475104fda65d68324b245acc2280589f4c14,
  1,0x51a5fe,1,0x1ad0b3171992065cdfa658,1,0x38742f2ff0246262d92e724665939662227e1abad27e2143,0x570,1,0x13966587e2623ace3f9ac94e78558978418314d427e1aa143,0x462518213ad12e171191b5cd78065a7e4dfc61fad4,
  1,0x78a3c276e992b9498303703414613ab355035000e4156,1,0x1ad107b1b4994,1,0x59e40d6c77335db1b22a226a,1,0x5da49d8b593b78d07c1d8191ad1adc994d88c7e,1,0x13dade6229f4b27adbad8a08acac346569941cc298038097,
  0x56f2f741f3814f549f4c300ac02bfc26c19214a,1,0x57238eb44658224,1,0xdf85f3a9c4f25058c18ec022014,1,0x57038b30543503265c6189f2,1,0x5f24f6,1,
  0x6262d9ae009603980f48f8758434ad81f5194d63fc157ac3,0xd4e7a56d44f30536d7ae82340569f8c31ae7ae480e9f2a81,0x5c2467ae288607e,1,0x1aebad6,1,0x61a6265f5ad16e58d171191a7fa80a6198234bb502156151,0x126c,1,0x12448087f9aee,
  1,0x63ae8c27aef86738f84229815629149f4ab81d85753e151,0x394b369946ec66adfcc2ec25af0d52d5082c4f282b6e36e1,0x5be7fe8807a0574,1,0x1aae39447038e46633067e62e61e29c,1,0x16e018905f057054234063ae89f8c269861501c0290038097,0x26105820b060c533733c0a98d4cac8b476db6d705a4f36df,0x1af5893825497526a0cbbb87380c0221f0084bc917d17b8cb,
  0x7fe5743932e6b50,1,0x2365029fba9d02f19483098c9f6,1,0x388570,1,0x1afb435304b2e,1,0x16cfaf9a62c2ae0c657afc7fc9f698c09739c2901c0,1,
  0x1ad171d922b32df865bafe65c7fa619af6150,1,0x1ad0df971d922c167fb4fe1421507e8c28,1,0xcbc7e2e3c25124498c4f21727e5ae8c269875878a8142151,0x612dda,1,0x1b027fbb054fe1423fbb01af34e953f81d4ab49f814151aed,0x1ad171591c7ea7ff698df8df67fcc16,1,
  0xe10e0e624bf737739c7fa61818a2641c029188f55a150139,0x332348e8e68d2992b0dae2a4281ab298abf498f3af3e1281,0xffe55c558,1,0x7d07f6e392589927d2c26987b093ef3bb3b3553884150139,0x1965aae,1,0x6549f83f67e4c3098c7d062061c2fae3925925abf6992987,0x57639d31744c7d6,1,
  0x12510090067d0e146202f22f018a264986cae2e62ea6247d3,0x13295fd68b64797574d8c36d364ac5698b5eb31d7ab450c11,0xeae640628ee4ed8ebaea869dabe05004c5de5a206e068627,0x10afa8655e426,1,0x57639c,1,0x3f69f16a3003004bf4,1,0xefcad2
]
noncomputable def rup3 : List ℕ := [
  1,0xe70a11b11b15b12bf8,1,0x9f87d7b167e29902fae2abf525c98fb0e7d2625b0c138987,0x1abb73753387c8061563f6,1,0xec73bd3baa9013818a264,1,0x13b860c7d462653dabe51cee8ece69e1b61b418a26414c6c3,0x6203385e38dd64999b2a73597c524f3f945eebe7ce61b3d7,
  0x6071c7091a8655eea2e48642eb805c054,1,0x60652c,1,0x55e350,1,0xa927e1b2012796093a04813818a,1,0x194fb22,1,
  0x1b243f736a9f01c819d1ce93c531b1e80aaa6bf498e138,1,0x1196d68d6a493787438d82d56,1,0x5ec84372180948babf9bee1a7ce60c53c1cbb28d82,1,0x5de4a74557b1676edc2380d22b26182f2620,1,0x50e5fa,1,
  0x11405dd8b99674457967d4627abe51c19a19818a2f26207d1,0x1b2ef36,1,0x7ccbf6d6e98b2772727d0e0ee12621b27b1c17c2b26186c3,0x1433783abf902e1a7ce60c53c1cbb2bb28d83b3094c616311,0x5d6844490,1,0xa3618a2f298aa9a138a507cd272310617276d827d0a60621,0x1782a3b9039bf7f3470ea0e1ae367ce61a60c53c1ca1c7b29,0x334edeeaae4e5ec5d632c4904de5e980948b432,
  1,0x60ce1a53dabe1b61b4,1,0x33e55c,1,0x98b277272e0ee1262186b89550b571b1a2b26193f013818b,0xeecc693647d41c3abfb3019bb35b36aa2a88616622bf6d6f,0x1b38eb6,1,0x1b3214818b883895570619b19b1bb0b53d50b86b516139b07,
  0x125e7c87c63e564562a9400f093600995f95cd9fb1ebf5b3a,1,0x10901a4aaf95f95cd9e53027a059b1ebf5b3a18b88353c139,0xd17000ffc7d255a33863868acc8abac8cd9c9400f693600d,0x1a8261c38045f6ef25eb28,1,0x1b241423f62049f0c931cf1ca93c53080bb1eaa6bf498e139,0x13fa,1,0x13b34e985749f815b3db19b1bb0b53d50b88386b516139b07,
  0x94cbf7ab2e0ee13b41b3f3ef55b88e,1,0xde881261c816e96e9aeea614501a824eba6e1781761741d7,0x63dabe04804605c05a5d262698f6a78fb6ab8ef41d777287,0x1b2107fb38ecaee2ed0ee0,1,0x59b2f15ca6157056f8be6c4ac3e2a0c5681298a,1,0x123a982817b4681298bb454918114c583350d86c15db42621,0xc303fede48149ef6babf2988c247e5a7ee36e32,
  1,0x34e55e,1,0x1b4b07fb393e9abe344df2810048046c3d6a8,1,0x13abb4ae2717e985b3834081405c05bb4c25c2849bc25661e,1,0x1a8323923ce1461db48621b454918114c583350d86c15db43,0x1b4ea8d3f69c940825c256a684fc1b2184816992a96c3b360,1,
  0x3466886373fe05a5a241e5de4a8deb6a972b92ec3ea8a2a1,0x55a,1,0xc3a1b22854082564fda83b454918114c583350d86c15db43,0x6182b22b0dfee05258a7c9921d62a098fb5098ada4c9ea8d,0x1b52c22c0cc2c7ce81139b5ed4537af3209c2a649893da995,0x118d2e43fed5e81a7e5a7f17f6bf236983b38344816064,1,0x81749015c7f9242c3ac30e1098abf481523e625b55b43b51,0x3fe9ee7e5a7ee35236982,
  1,0xa8cc9e98aa8bb454918114c583350d86c15c2a1b4298fb51,0x131b2b55e936323f242e106242e7b5540825c2564fc185a83,0x3473fe5a241e046deb6d36a8c3fb56c0ea7a814622a9d3df,0x55a336688,1,0x61db5898fb51b454918114c54a183350d86c2a01d615db43,0x2e46182afa6eb6a983401478b5098d25f25d38cde8812ded,0xde461681881c26e24cb66b636af6bb6b76ac4e619416fa7f,0x56e38a3bc3b0b2f2fd4294353053915833dd33ef08e82e0c,
  1,0x36e568,1,0x37e56c,1,0x54260e,1,0x3b1aa157557f1a0868968b393e42d6ae61d2dc0a2029a,1,0x3c667610c0f2cb2d78dc9b629160307a87ac08cdc0cb0d6f,
  0x1afb5074ee83a91843d75f61091c966584,1,0x1b8b0929d5f029ad1e3152822d698ee0e98ae10d6e986287,0x5ca4769138998a4cecbcd9990b90b71f695fb653e539a1d2
]
noncomputable def rup4 : List ℕ := [
  1,0x190da71a7f1f51f695e210dbc3146152822f461f28030c2d7,0x5b733a4536156a48a095c91291487e0a8b977f0a5d997999,0x5ac71c43a,1,0x32d36d354a326811a51ef1ed9a8dc7282dc136734e2d630c,1,0x96876f9a199ed7696477bb6a3146152822f528030c2d7b69,0x5ac43aa2a1fe3c359d6115ba91c9660fc,1,
  0xdc547f46ea5d91599f1f29640a2dbd2806152822d69ea30d,0x4e7a6e8b05663688f46d8702,1,0x11a51ed1eedc7b6edc0e8ce9328128230c2d698ae10dbcd6f,0x9686e47029ea9166ea6fadc269098ee0e69232d36ca3d355,0x3563646c69d947b46b42ad791f11ea,1,0x11ed9a8dc769d6b6b97b6edbd2806152822d69ea30c916dc1,0x11a11fb9a399d9a6dc9b703f27ca7f2bfed72dc296216d1ef,0x3e631d68165d2cf2e20080fc64d1e8,
  1,0x16a103bb6db72916dc1b68d6edbc,1,0x1b742f5280b093113c4dbc30c29428625e26829ad6eb382d7,0x57754d569038168157457b661d2,1,0x16c88288256c4cb1a6fa7e20748fb5b80e168156614,1,0x194cd7196f67a8a68a4240d6ed8ccaf4577b21d22d6d4a30b,0x10bc5de,
  1,0x1b782f8319281282d4b7b3456cae30a1d229ad6ed8c2d7b77,0x10ba5df954d7997f6787147100dba85b7a,1,0x1172d78b64714710d6e98653fb61b7db76,1,0xf98d70d3a8a68a4d6e98653fb61b7db76,1,0x1b81b7f70224453e0de61e2f8319b6128128229a2d7b77b7d,0x1a9d8f94d61cc168157a84,
  1,0x206129ae9b5b3c34ad81e16815625e26829ab382d6619b83,0x57639a91b56954b3138c705c4f2ba8,1,0x1fc4d3a609455b55b6e147915c2d79b76619b83b84792d6f,0x535ab397788cca88a4,1,0x17a8da498a91a7940c1b860ceba8792128d6ed8c2d6619b83,0x1a8306b1385df9598c7672,1,
  0xaac25f19d19ed731a81201239140fd91291a024d711aad6f,0x123f242fad0d4fc2e1461cd8cc802d66181606a4771b828c3,0x516958906b2aa8446077cb84b8a1ec1466162aa2cc3c2a6d,0x42c4c07f5b4b2c28648320838a740d3d17d907970d70a187,0x545a80,1,0x125c618d7cd547da994e1c804988e1e98bb8bb82d731a8d6f,0x119ed701206cb9140fc6d7912d58ab891b2d568d4191ab0dd,0x3c2a343f01da1b0bee9d2538246233ab3b841601620c6771,0x488beacc48f690649877eb8a354,
  1,0x6e1983b8cd54d7d0dce1ee1d25c98bb8a91ad6e619b82163,0x49890a,1,0x1ae84f105c8b6618,1,0x1626206df25c618d79b8ed7c9bee1cd549a6e1e98bb82269,0xd6d1d4498db578bb902512c49c431a99a9ba28027c9ac29a,1,0x1b107586eeb382d7b82,
  1,0xd6e309b8eb0ee1ce1e6b698a2ef31c62125c619b822682d7,0x57956d509b95b9132b3d8250ae0e572c49c4126,1,0x31a,1,0x31c,1,0x32c,1,
  0x3c2,1,0x4e6,1,0x4e8,1,0x4f4,1,0x4fa,1,
  0x4fc,1,0x4fe,1,0x500,1,0x504,1,0x508,1,
  0x50a,1,0x50c,1,0x5fc,1,0x510,1,0x512,1,
  0x516,1,0x602,1,0x51e
]
noncomputable def rup5 : List ℕ := [
  1,0x520,1,0x522,1,0x524,1,0x528,1,0x606,
  1,0x52a,1,0x52c,1,0x52e,1,0x530,1,0x532,
  1,0x534,1,0x538,1,0x53a,1,0x540,1,0x54a,
  1,0x612,1,0x54c,1,0x54e,1,0x614,1,0x982,
  1,0x616,1,0x984,1,0x618,1,0x986,1,0x61a,
  1,0x988,1,0x61c,1,0x98a,1,0x61e,1,0x620,
  1,0x98e,1,0x622,1,0x990,1,0x624,1,0x992,
  1,0x626,1,0x994,1,0xdde,1,0xde0,1,0xde2,
  1,0xde4,1,0xde6,1,0xde8,1,0x1238,1,0xdea
]
noncomputable def rup6 : List ℕ := [
  1,0x123a,1,0x123c,1,0xdee,1,0xdf0,1,0x123e,
  1,0xdf2,1,0x1240,1,0xdf4,1,0x1242,1,0xdf6,
  1,0x1244,1,0xdf8,1,0xdfa,1,0xdfc,1,0x124a,
  1,0x124c,1,0xe00,1,0xe02,1,0xe04,1,0x1252,
  1,0xe06,1,0x1254,1,0xe08,1,0xe0e,1,0x1258,
  1,0xe10,1,0x125a,1,0xe12,1,0x125c,1,0xe14,
  1,0x125e,1,0xe16,1,0x1260,1,0x1262,1,0xe18,
  1,0x1264,1,0x1266,1,0xe1c,1,0x1268,1,0xe1e,
  1,0x126a,1,0xe20,1,0x126c,1,0xe22,1,0xe26
]
noncomputable def rup7 : List ℕ := [
  1,0x1270,1,0xe28,1,0xe2a,1,0xe2c,1,0x1274,
  1,0xe2e,1,0xe30,1,0x1278,1,0x127a,1,0xe32,
  1,0xe34,1,0x127c,1,0x127e,1,0xe38,1,0x1280,
  1,0xe3a,1,0x1282,1,0xe3c,1,0x1288,1,0xe42,
  1,0xb04,1,0x148c,1,0xb06,1,0x149c,1,0x14a2,
  1,0xb08,1,0x14a6,1,0x14a8,1,0xb0c,1,0xb0e,
  1,0x14be,1,0x14c0,1,0x14c8,1,0x14ca,1,0xb1a,
  1,0x14d0,1,0x14d2,1,0xb22,1,0x14e4,1,0x14ea,
  1,0xb28,1,0x14f2,1,0x14f4,1,0x14f6,1,0xb2e
]
noncomputable def rup8 : List ℕ := [
  1,0x1508,1,0xb38,1,0x1512,1,0x1514,1,0x151c,
  1,0x151e,1,0x1520,1,0xb44,1,0xb48,1,0x1538,
  1,0x153a,1,0x1542,1,0x1544,1,0xb54,1,0x1554,
  1,0x1556,1,0x1558,1,0x155c,1,0x1562,1,0x156c,
  1,0x156e,1,0xb68,1,0xb6a,1,0xc48,1,0x16c4,
  1,0x16d6,1,0x16f0,1,0x16f2,1,0x16f4,1,0x16fe,
  1,0x1706,1,0xc70,1,0x1708,1,0x172c,1,0x172e,
  1,0xc8a,1,0x173e,1,0xc9e,1,0x174e,1,0x1750,
  1,0x1756,1,0xcae,1,0xcb4,1,0x1762,1,0xcba
]
noncomputable def rup9 : List ℕ := [
  1,0x176a,1,0xcfa,1,0x1810,1,0x1812,1,0x1818,
  1,0x181a,1,0xd00,1,0xd02,1,0x1826,1,0x1828,
  1,0x182a,1,0x182c,1,0x182e,1,0x1830,1,0x1832,
  1,0x1840,1,0xd10,1,0x184a,1,0x184e,1,0x1852,
  1,0xd16,1,0x1858,1,0x185a,1,0x185c,1,0xd1c,
  1,0xd1e,1,0x186e,1,0x1870,1,0xd26,1,0x187e,
  1,0x1880,1,0xd2c,1,0x188a,1,0x188e,1,0x1890,
  1,0xd38,1,0xd3c,1,0xd44,1,0x18b0,1,0x18b2,
  1,0x18ba,1,0x18be,1,0xd4a,1,0x18c6,1,0x18c8
]
noncomputable def rup10 : List ℕ := [
  1,0xd54,1,0x18ce,1,0x18d6,1,0x18d8,1,0xd58,
  1,0x18dc,1,0x18de,1,0x18e6,1,0x18e8,1,0x18f0,
  1,0x18f2,1,0x18f4,1,0xd66,1,0x18fe,1,0x1904,
  1,0x1908,1,0xd6e,1,0xd7c,1,0x1918,1,0x191e,
  1,0xd88,1,0x1926,1,0xd8c,1,0x192c,1,0x1930,
  1,0x1932,1,0x1936,1,0x1938,1,0xd96,1,0x1946,
  1,0xd98,1,0x1956,1,0x1958,1,0xda2,1,0x1968,
  1,0xda4,1,0x196e,1,0x1972,1,0x1974,1,0x197e,
  1,0x1980,1,0x1982,1,0xdb6,1,0x198a,1,0x198c
]
noncomputable def rup11 : List ℕ := [
  1,0x198e,1,0xdbc,1,0x19a0,1,0xdca,1,0x19ac,
  1,0x19ae,1,0x19b2,1,0xdd2,1,0x19c4,1,0x579cf7cd0,
  1,0x3a3b107206f4,1,0x1b96283b95df331dbfc2682efc55befb826b7bf9b8fcd22d7,0x25849978a3089ac29a163cb06ded79da69bfc67d849a7c6b,0x1df132aed262899b293b989b2292,1,0x1bd7ab30ab16ddf5bf9b92,1,0x1c67c55bf825e269cd22d69adbefb8229a1626a5da4d79b8f,
  0x9b2113b9899ddf7b9731c9a7d849bfda66dfbfc2ee6b7c6b,0xa9e1f4f1d4b67267230de208f8b56b5683a2499b10d6cad5,0x33623f3b53f2,1,0x357b10a3eacf4412cbce70dacd0ccc21e2081e5cd2,1,0x1c3dbf5bfe6f9c2cd793cd31bbf625fc57da42fbdf9b8e2d7,0x9cfbefb83d85c65c77beb3253d3c0fc24312319dfa6c7c8f,0x1b989b49222624989ac29a15e16216a30129b2b5d9dc00717,0x4dce88eee744ee6e87aa33373ecdd0ae929128ee44e460ef,
  0x111bb5c371a705545803283c034c,1,0x1c8fc65bf5db015e165bffc57da5c01c2dbebc25bf7df82d7,0xac691d59965579343eef4ef26e26e0abe0bbdfc2e3c0fc3d,0x1149075aa7b9a3e87dc5db628e5a6472d29ecd75dbfd76d77,0x1bbc73d2c6644,1,0x9a29bbefb8215e6f9c2c717c25bf7df82d6d79b8fc73da5,0x20570036da9caebd96af6b1c6e06dc,1,
  0x6f9c2dbf7df82d6d79b8fda7c6fdc7c73da5e00aebbefb83,0x4c70e1a9ddebd96d7ab1c29bb76162164166301d9d7edc57,0x4af7ba49817a,1,0x717c25da7c6fb826d9c5dbf3c01c2dbf7df82d6d79b8fe01,0xd7670e91d1a3e02ae5cd21622fb31b3cc25fbffd9dc57da5,0x1b100d8368cd202e0664991a790f911d8a,1,0x1befb82160bd4d79b8e2fb31b3cdbf625e2d7bffc57df9da5,0x3a0f1bb11ac03da6f211de05625c6fdfebb69cfcd2,
  1,0x131b3cc25fbffc57da42cbc01c2c6bfc25bf62d662be07df9,0x1c5de05c6fbf2302269cd29adbefb8229ad79b8e2fb29b2b5,0x1393300769ce23a0e549c72c0127b11b986d86f2113ccf331,0x3b0702386,1,0x1bf5e09bfe6f9c2cd793cd31bbf625fc57da42fbdf9b8e2d7,0x1129adbefb8229a16329b2b5d9c62be07d85dfa6c7c8fc3d,0x1b90d862511ae9c4499b986e0,1,
  0x1b103a0ad7cac,1,0x12b529bc57bf62fbdf8d79b8e25fda5cd22d69adbefb8229b,0x1c61c3dc77c65bf5e0862be07bebc002cbbff3cdc25c2d31b,0x1aaf15c944755afb2a438db98720127e0cabde0a2bce6c6aa,2660,0x1ae9d03d3409c08b4b9b88207b5be0fbefb8229a,1,0x1bdbab30ab16dbf6,1,
  0x1b1039a,1,0xf7754b541ce0128207b5a,1,0xecc5d2480ad562e39822be12d6cab5bf6,1,0x19e032019e16ab5bf6d6cd60ba7e15cd5cadd79d9a129b5b,0x1bb1b2e18ca8e396e72a12ad4a16e76e745d247f773d4c,1,0xb25deba366b7a0fc0791dc1bffd83dba1280c1bf9dca795,
  0x1a8306b138,1,0x1a8306b139bf8,1,0x5de4a8,1,0x1a6efb9ba3a9dd01d0a2001e6207cbfca1d79d9a128,1,0x1e1fe21e1c0aaba0a75bfc2c7e1bdca7940c1d83dba129b5b,0x1a2e45a0f5dc3d2fd49d450144a0158140,
  1,0x1a2fd2fd4f37bd48158140f8cba7b5a252b580f5cefe19e22,1,0x1cbfd83d9bdba1280cacf6f8ac36f8cb59e18ba7b5be23e25,0x8c5d49a85e1fd0bbae4d79d179f477a9ddc6fb7c17c14207,0x1b2f13f06ef3583e,1,0x1a6fba0,1,0x1ca1d83d79dba129cf0f8af8cb58ba7b5a759cefe19e23e25,
  0xa05120cfdd2f11fba2227e28a2da7f474badcfdbe9e26207,0x1536200a86aa8ab2a22a1a0966b94bca70adc827d0019416f,0x3be76473a3a7e1e32a34e,1,0xfc8fe43d7bfe026fd0ff079197adb09529500f60f810e111,0x3d2,1,0x1bb7bb9d11d586f008e07a,1,0xbadbe92bde27e2bca1d78129b5a759cee75be2fcf1e19e23,
  0x1121e28,1,0x1e2fe241f6b5ef8cf8bcf1ceeb59e18ba7e23dbbd82129b5b,0xd9a4aa037e21e2cdb1e30,1,0x3845d448b8bd6377799060e60cbdcab1227dd8c300036071,0x4ab0190ead91d81c0656ef8e75a63e
]
noncomputable def rup12 : List ℕ := [
  1,0x4ab0eb018d8fc071dc792db3d80129dca,1,0x14ed4a52f42073862a4281d8c300795dcada094fe32129b5b,0x10270ffddddaedb4adedc99779795b55b71d4951e37e34037,0x1e105e2,1,0x19795b55b71d495010612811227c94fe33d8c300795dcbb5b,0x1b98e4ce53b605e30b502603d0ffddddaeb64adedc9976,1,
  0x1dd2ab8db3d7dda3e3be38795d8ddca300280129b5a113e33,0x1b9862c63a5d5bec9abc0363d77c0eefbafbc792,1,0x1bd7ab316b0a85d563d77c793da3d7c1282ba794ab9bf6,1,0x1b5e3aa37932745d5114994152ed4df576d30246232128207,0x115e578,1,0x1e1f6717a6f90f8fcede33d802b4d92129c04ba3e3fe3db5b,0x37749341350f4dd57345b37d3d4ca61da1b1bd7e40764735,
  0x57909c3a9b5e,1,0x1da1b12f3bd8246233ab2207ca5cc21282b4ab9bf7e3fb5b,0x56e385382,1,0x1e42b57e45e3c,1,0x5df6737a9c04d92ba2128,1,0x1bb7bb907914dc05e48ba2ba6,
  1,0x1ba9a82,1,0x159d09d47babe4c207e1c0b3e4bdc5d80129e3cba7e47b5b,0x1e1e4a6200,1,0x3c9ab479cbb43d7b5a11a11de32,1,0x4850d2ff8d64d49c4cfdefe07b4,1,
  0x1e1c77c7920b3e4a90a6ccba7bf9e47dc5d80129b5be33e3d,0x1e1e4a77ad674797beebd1e53e501040fe124123d93d95e4e,1,0xbe2be01d4124128206113e33bf80c5e1c0b2ba7c06793b5b,0x8db069d09127131838d0b137d45d47babe4c997be7d947bf,0x129fc7dc41b99abdb2f4e2667d0c9c01acd126b2,1,0x1cf9ddfcbcbc47ae1a8104128207bf80c4ba60b3c06793b5b,0x8a21dc8ec6bc15bd07835839137d45d47babe4c091d93d99,0x4bdaabbde3b2670,
  1,0x4a5e1f66b7a0791bfddc3db95d40f8128793e1c0b2ba6,1,0xfec7bde56be03d7e5be59b5be1411de33e3c10610c111e55,0x1bcbbd2791d19d655bcfee,1,0xffb0d4fbfc055bf5c0d92ba3e5c6d0ba7bf8129b5be3de55,0x1aa88fd4fd069e1f137babe1de4c0ce48cba96737a82ac2cf,0x2438cdbba1ce,1,
  0x4a42f30ef01f5c2d53d7e2b2128794,1,0xd9b1ccda1dc08924a3e1e,1,0x1a2f013773d2fd4f37bd48c0ec121a0158141c04ba3b5a,1,0x1c05bc0c88d92ba2d24128207e15e3c10be55bf6795e5fb5b,0x3a3e1330e2422234b13bfbba1ce18faa873be63e65e60,1,0x1bbfbc4,
  1,0x11225bd144d23731089086117e33d12207b5a,1,0x1d53c06fbafbc7920b00afe66795bf62b9e5fe55b5be33e3d,0x6da6de2f270bb2c2b30eb019cfbbecba5cdfc0377dc59c51,0x12c9e6a22f34708bbc21a3e6857c3b4e847345de4a66c80bf,0x561418,1,0x1bc1e68,1,
  0x11b9db5db3e6f08d1529c9c06792036070,1,0x1e65e6210be60641e46795bf7e3cd93e71e6c129b5a,1,0x1e4a27a2769cde73e71e6de3db5a,2090,0xab9d7dda3446ad3bf6d61e2ead60c007be7411de32129b5b,0x3d67b07c05d5e70baabceba563d77cba20f9c23c2bc04,2096,0x15e,
  2108,0x160,2156,0x162,2220,0x164,2348,0x166,2604,0x168,
  3116,0x16a,1,0x6f5bf7c2bc05bada82ad3d05d3fe2e2740c008e07a0b00b3,0x1ac0fd2ff25d5d7dda2bcf5d363d77d616,1,0xb885d5b9efb4fa3c2b63d77d58d5a3c060b1e762bbbf66b7,0x57639e0cae78,1,0x3a2576,
  1,0x1e7a19f861bbbaa9c042e5e79d7dda3ce5caa0b5e766b6,1,0x3ce123072c7570ec7dbba187ab5aa89a8b87c055c95fbbf7,0x495b5dde3d9fdefdaab00f0eef669c0ffd89dc8adb071861,0x1a84fdc4d05d8
]
noncomputable def rup13 : List ℕ := [
  1,0x4abe1e2f22b30eb019c59c51c07e7e93012de7c0b5e77bf6,1,0x1b9efb4fa358d5a3c07bf6,1,0x1bd7ab223085d70ec7daa9c05e82950109e800b5bf6,1,0xca21a6a26aed1688e6d2f16bbd8231ab20b02bbbf60c7e85,0x5d517719a1f813657dd214e3578aabd6d5855350a685c,1,
  0x1cbbc9837dc9fb61b5e8694194e3578cac1a6,1,0x46d0f2fcfb61155125b2fbb3bdc57d4e3578,1,0xaaa968953dd290be8494fdd6950020da91dc054dad1dbe87,0x1534d32d36d3116bbdbe88aec0b20b48d7bf66b60c40c6a25,0x1c05bb7e6fbbbbc68ce1a3e8a8ca8eb584,1,0x1aa883cca7bda231e8c1140f1dd7dd31dc951e860c7e840b5,0x1b9e780fb4fa2,
  1,0x1c05e83aa8108c7cb5685d0a9bd60c7ab20b5bf627de8e,1,0x1bc3c04f51bb7bbbd6fd6c8cc8e6d2f16be90279e8e0b48d7,0x1e6e,1,0x1300ac2d3c0508ab4066fd13bf9e92c6e0bec500d084c651,0x10310949e6e5c326bbcbd772575a9b6c85523b9af60748f53,0x438416436867010,1,
  0xc8708bd15d1284dbc21a3e6fe1c2780b28d677dbf9e93c05,0x214451a830e310e68212e1fa1e0c60b40f54b3caee84ec83,0x151b52dcd6b3fe9401002f8eaa0aa29133d3bd3c8bb135bab,0x4b24c99959299b79486fc266155080f5ef5c,1,0x1a8383ac600c484dbc21a3e6e0b28d7e92,1,0x1a82c6183a0b3e92,1,0x4565b8,
  1,0x1d1284c1bc1a2197bc6a68b3d1c0931e99e960b28d7e93c05,0x1e9d7b77fc1b2179a828c3e9a1fc1e5d14
]
noncomputable def rup14 : List ℕ := [
  1,0x1c442535775d726c1db9cf5a66e1de,1,0x1db89302788c3baa219e6fe4d08c25de9fc040b28d7bf9e93,0x68512b128a689327466cc11a0f4c6183ac5cd8fbc71c1dbb,0x73665e8b08c6f6752552bcd8b43ea0d06a40a62d09065063,0x48090845c37949b8b74e18f793c220134,1,0x1bf1c4fc07bf93cb34d36218622331821bbbbaa80b5e93ea3,0xa581def25546b4cf6a7503a1b10d1be77cebcd2a47c5618f,
  0x1b9c,1,0x4610d4fc28c20afbf9c07bbbaa80b42cdc2c2abc25ea3e92,583,0x13cbbba18e187c57c25c2daa9cd3c07ea3cebbf9e93e760b5,0x634f1e69a6a0f70f735503a1ea5b10d1ac7dea731822221b,0x1db9985e9c72972ae9a0,1,0x5e64c2f73ce9de1d9db11c4fc573cbcebd382b8cf2,1,
  0x98c8967021b30f7462236dc242204073d5d7a6697d522d5,0x5c5d33d6672e8cf3cba82a6c41bbf62fe2fc,1,0x17d944e69752930f93f692d1bd522d424222221a072c60205,0x1aabd57d551468ccd18aef86069dbf9eabea94659b994b987,0xaf71e3193d96d622c31e6abfd859931dedb84bfdd8306897,0x36a4ad47ddc6,1,0x1bbbaa8,1,
  0x1bb9ead7597236c36fc0735d75fe0dc0980bdd8d77a69dbf9,0x5d5da1d7b63b420c76c72838f434fcf4073e14e14ac88205,0xf3e59e5a640842a85086c,1,0x1bb97597236c36fd5d75fe09964d6900bc0720ddeafc05ead,0x1eb05b57c777b77269ca45bf8c882046a4b877d978ecf2697,0x4088708525bdd51d30bb0c794fac7a83c73c740b2bccbccd,0xf3c5a659e42a,1,0x4185a2,
  1,0xc7deb35e56656d9741bb80dc0bdeafc04072098c88205ead,0x1eb47422fc,1,0x39fe7a76266c,1,0x142338a2ae2eef026b7bf736f370b14a6dc07cc6a00204a69,0x56fcc5ca7eb8,1,0x1a1dcabb80cef31bf8285ba61e7cb7a8269debbeb6c60205,
  0x13a9789d4b5c55ce998b7269fc53bee2b2073eadc06bb2099,0x19349351c5e1e5c0583825869452bae,1,0xf31ba60aba83cebbf869c19febabb3eb6072098c60205ead,0x144a695bfc2ef2a8bcb5a14057f9c4dd71ebc04fd90256bdd,0xf5dcdc5ce589b118ad8875e360e,1,0x1ceaa142b820407bd40bd2a2513ad0a099d38219ebfc06a69,0x5a842e72776973a39ef65cddb113c8695bfc2efc4dd22,1,
  0x20566e219dca2b807b13ad0bd398368bdd408bfd42099ebf,0x2dd7af789c6dc68b7269f108f066bbc53bee2b3ec0072c61,0x4b25b0448cc67ec96003f1bbdb4d93e1e8743063028802e3,0x3adbaa76666e,1,0x1c4fc56697c042e5ec207aa15d41d382b8219ebe072098205,0x593ea83eac1abe99b994b693650b86,1,0x14f9eafb9e6a069b14af9efad5af593c25c2ca6dbf9ec5c05,0x146,
  1,0x83eb2dbb9eae,1,0x1ab2d359868d021bec869dbf7ec6697c040c7ec4,2104,0xd92278185e68bb2beca69c07eca8c20c5ec4c88204098073,0x1a82077ba7d5fd608d422e03c90212aa25bc6d8fdb7db51c3,0xa6fcfbbeca6bcdfc02aad4e3578aef2efc58e9ce9e69dbf7,0x59a4043c43e27741ba79a7c219479e7cc57c694,1,
  0x1bd9ab2,1,0x1ea053b9ce98e90181c03c2bbedc23c0614814d34735bbf7,0x11603f058e3e12c92d67c27cc7d8800231dd1dcfbdbecccab,0x1aa4,1,0x1b9a9d49e4e5ee591d91d6dad986db3bf6,1,0xcab162d30231ecdab3ed1bf7c03c2bbedc23c0614414814d,0x1aa51603f058e3e07d88007c27ccca0ca52c92d763f0a2,
  1,0x1cc62b5c51c59bf7c03dbdd636097e9c2bbedde5d73c23c07,0xf3af186a86d45e65ccedaf0b1431991f9171ece17fed20c7,0x56e,1,0x1b9ce98e90,1,0x27dab2ab0a94d35ed5befc59c51c23c2bbf62ba2b60c7c07,0x34bed13ebed61f2a4935b3474033a6caa1b01a610fbdadb3,0x846926861578a1eae3d1ddcc7ee9e09de65064e07c01fb4b,
  0x1b604b8428954,1,0x82eb15ba7e4c8c2,1,0x1ac03d8,1,0x1d93d94d92d5a9c8d5e90318a25deda0c48c2781c07bf9ed9,0x187908308484b734c887040fe6e81236215f5bc3e69183181,0x7ba3ddedc3d06334cc56235ba82682ae2ab75c75f864a82f,0x1c4cfc6,
  1,0x1e9c458,1,0xd92279e4de686850d11071881a3edfbf9ed8781c060c48c3,0x18797b9800ceecd9d07d08c5c184178f26f28731ba60abbc7,0x1c4c454885ee1a64324a1e9fe64a6304506706671bd1bf941,0x8a6,1,0x2aa2ccf9f0d4facfc3c4f5af593c25c2dbf88c3c046a5ee3,0xddeaeb8a461b9e,
  1,0x6b5c37c0ab9bc7fbfdc43c01c67bf1d2dcffc89c55bf7ee5,0x17956575df5960dc0bc2e62e9c04b827710ddee3bf5c6bc21,0x848669abbee04677e68d31160d57be782b90b8f5a6785b9f,0x40c,1,0x1aa9ee7c9fc882ca0c3c046a5ee22b5c55bf7cafc6bbf1ee5,0x56e372a729fd4212f940f14a8d024283f0770781cfeae,1,0x1bf7ccfc67c5bc03bf5c6bbf1ee42a9c29c05ee22bdc31ee9,
  0xa034212f943714a8d024283f0770781cfeafaa80c26a42b5,0x56e38aa7e,1,0x1bf5c0b0ddbfc771c6bc67c55bf02e62e9c05ee2b83bf7ee5,0x16055b00dc0bdeea2c02be6bfc5bc83c45c31595c29c03ee9,0x1a81ee04798068e97eb0f80d6fa8b8cfa6b8f5a9b9f7dd697,0x42dbde862672,1,0xc60d6b77b9f59b5b20ddc05beefaab83bf7ee5c4beedee3,0x1c022e9bfe2f9bfa319be7c960bdaadc935ee0f0f9de10b75,
  0x1622afd5d158b0fc3042da6befe7c5bc7dc49c87c39c29dbd,0x4e04b1a808fe6fa47858a8c96032b7806,1,0x4b85e2,1,0xbc0c62e82bab83bf7ee4fabc962f7bfbc93befeedc05ee3,0x1c5fc8bc346b5c01eefe10ade772b741320f1b9f59b5b20dd,0x1ab04724668b2fa15f77bea93d375dd793d5bdacb7958fc85,0x1ef11e568f7ca,1159,
  0x16516309dc8d021b077eafaa9ef3c4beecb83bf7ee5c05ee3,0x5923ed692
]
noncomputable def rup15 : List ℕ := [
  1,0x4d75aa319c78711c3b595c97c06b83bf7de0dc8b7230dbf3,0xfb2cf5115b9e,1,0x1ca8dc9de030c294be44b5dac2e2272271ef02bbbf66b6bb7,0x1ce17e9609de5c59c41c23c05ef5dbc9cbdc692dc35c33c71,0x1e7af4e6f5edc3dabded6c2584c8707322,1,0x12049b633b9e6e495a0f02bab83bf7db1c3eb93c3ddaddd9,0x959d9e4835b0,
  1,0x1bf628c273befc702e2307dc06a5c07c3e6a3bffc3ddaddd9,0x13742ac3182c3c45c5bc83595791653c29c8dc31dbdc022bb,0x11b6accdbbddad8bef941b774a5b77f428956928801a87395,0x48e4ce3609e9643112712,1,0x1c70307db1c3fce02cbd75c89bffc3ddaddd86c1c43c002e3,0x4c690c49bab8c003ba7091b6af1ddad8aac4b6c27030c,1,0x1db1c07c3dc3f3a3dac2e22702bab8299dbf628c296307dd9,
  0x1379d756957dbde5392b9bc63c89c21c01efa6a26a4b93bff,0x4bf635b9e70292c0f1efc6745b445141d776a4ccd8929a87,0x92bd9e486b7c0fc,1,0x4d7b9e711dc75a4b9bc47c2fc00b83de0dc8b7230dbe9ded,0xcf5114776,1,0xdc9de030c2944b7efebc7dd830629628def62bbbf66b6bb7,0x7062efc7d7e9609c87dbdc03f01de5bec9d095bc13c11ca9,0x1e7af4e6f5ac03debded6c2593224c8,
  1,0x1bee2b27f022d02b029cf2d3568b688c1cc1815414cb83bf7,0x1016d94786b92b8e115b9fe2e78c778db2b72c1ec21ab27ef,0x4ab952,1,0x1bdbab3d6bd1e086080,1,0x3d27a87b7c1cbdabd8feafe8,1,0x197d97adb227dbd7f075f361bd1fd6abb0ade0cc086080bb7,
  0xf0cefa701ac1f08153568b58db005e02802675af7b5fabd3,0x35e6d2711c50,1,0x1bee2b289e1a1103101cf4cab7c97c6ce4ce01fa1f2b83bf7,0x10e8d94786b92b8e115b9fe2e78c778db2b72ce6ce9ecc89b,0x4ab950,1,0x6b7e2e94997a94d97cdb11d4db5e11f03f07bf7f05f0cdb3,0x397e12f594b598554e85acad0ac8590a4caa,1,
  0xdb094c9491d5e2f97d97adb4db26b7e11f03f07bf7f05f0d,0x397e12f534af54ed308e4d3716516f166d35bdbf0e,1,0xca6caad30d37164d35ecdab3f11e11f03f07bf66b7f05f0d,0x397e12f0074af1ef6a,1,0x10ab0a2858caa1a6286f94cd010a75bcec7581e0b60f93f13,0x4d0afa496055566b20c6b8db925d1f9c996af82ac0ca309f,0x1a2f11d13dbb5a84,1,
  0xf7cac316116c8e2d34231bd7f14b5acd1cecf94f92759f13,0x1bfdb2fbb3b1e496b1ed158db92595af6b156,1,0x1f03f0bbf7f05f0c,1,0x10a75bcec75800ada6134b5aff4fd5988f95f16f93f13f19,0x94af8675ef7ccfed0eb5d567561cf22b60ca0e7f14daab61,0x1ba073290471e8f25a45ae4404217176e976973adaf0cf097,0x59a405bae,835,
  0x94e75b988b5ab60dabdd5cedf17f14f94f92759f19f122bb,0x10c108f1d374b76f986dacf88760f7ff1afd4ff41361e275d,0x5d448a90e8fa5a45ae4404216eb71a,3202,0x1bf8,3236,0x1dca,3220,0x1d68,3212,
  0x1d1a,3208,0x1cea,1,0x1e12398,1,0x1ba7e4c,1,0xc58b10cd0ac38db92579d066c60c5e1b272e0ce0abf1fe4d,0x5c446915115a04e1025d8496,
  1,0x14b2efead9e2fe13b1131f3c6d60284257f20214750,1,0x15e74ccf2872a72e0ced6028425da83f1e17c179f22214751,0x46914fbd004e1e659c9381a4d5cb1970ea06d5b6ed71ebb7,0x5c4,1,0x1e1204e19ed5d4ccf2872a72ed61a83f1e214750725f24,1,0xa18e7d311321e133c628425c256,
  1,0x1b1006a274c5b6f6f2c72fe4df28c60179f26725f24214751,0x396,1,0xf62c5f6f779c724c601b272e0ce0abf21f1fe4c214751f2b,0x5c446bbd1ba4bc2a9082a85427a276,1,0x1e5cb7cb9a82b4274c184f57530d6025df2ccf621474bf2b,0x1e9c1e8202,339,
  0x17857fb7f55300ce0aa25da83f1e179f2e74a0d00bff2a215,0x1e9c74d7b4,1,0x4425ae,1,0x1f3176ef280aad6134425762025c,1,0x687344257620683530a38f56d602e5a83f3376874a25c179,0xeb8e5be206697a8f1b9df30d5cd06a40,1,
  0x1bc0d8f87712bf35a83f33769734f56f5474a17825cd60,1,0xd09a838e1d8f8e318519118f186f28900178d61314257f37,0x415bd5b117296d08e008e8b894206a0c8d28d9aa0ec0abbf,0x1bcc,1,0x1f308f007b768d0621931534425762025df3604e97ad5df39,0x1b9eb7efb0fa5c1ab70b800e1ce10cb76f0cdd28315be3b10,1,0x1768433d25760a2770ff3272a72fa83f3abd4d6025c17817d,
  0x1eafbb9c2621bd16,1,0x630a770c8aa10c6cb6cb81dc03fd2686d768219f1ff3c179,0x1b9c432a633e6a25760f2672a12c17c68672fbaaa406bfd25,0x6b4335d16
]
noncomputable def rup16 : List ℕ := [
  1,0x14c7cb5cb2b13f3ecb7769d2430e1dc21872fbabf1ff3c179,0x4cbbc9a808d8d419019aacf1d3c1ac74e70c76b12f13a8ba,1,0x1d0fc57bcbbce752b148dcd0b13ab12da00abbabf1ff3c179,0x1f3043f12c1aff40125cb4035d3c8bbd23619341c5272e,1,0x7528dcb14d0a72811f13ada1cb4b120aa72fbabf1ff3c179,0x6c5aa46c1bfb63968765f69eb93c19c1fc57c53bfdbcbbcf,0x943aae757b383428e13e3398b16a62d09f42,
  1,0x4a65de,331,0xa25760d04f2872a12df45f4072f66fbaa219f1ff3c17c179,0x1f471791c85a81e607a430b18d06,2612,0xcf6,1192,0x1448,3112,
  0x1484,2216,0x1458,1,0xf6db1f943bfc8df01d01b66d667db0d92,1,0xf55b113173c8a3aa5fbfc2efc95c91c4dd7e2b22ebdb0d93,0x1b9ca38a4aa52f56,1,0x17430edbfcf6f15892f0f17a2cdf7a4cddf47f4bf48d93db1,
  0x1bca,1,0x1c6dc69799bfc2c979bc051588910f50f17a288f7a8cdecdd,0xf75e9c5d9b1eef90fb119da9d86cce,1,0x1f464a5f4df4e,1,0x1d7f0204a0c1366df51f4ff4c,1186,0x183bbaa2186d06fde4ddc5dc2d92d6093e0aad9b963dc1f53,
  0x1bbfbc04a865222f7a4ad0af46888c01a36f618566f12b129,0x1b5c6e1d82362,1700,0x27a,1,0x56e380,1,0x1f5473b424b4af78f74b4fca3c81cc1c7a6a4e69c4dbefbfc,1,0xec8a913cb15ad2bbd1f1db11b1ff56e7a2e5c05c4dbefbfd,
  0xc8f092b0a,1,0x385f549d69e7427f58e686a5cc1ca360bc4dc7bc81befbfd,0x6ca1246d610544346d43d461416af9cb472bcc873af44f47,0x1ac07b87a256035256435c,1,0x12dc672665e9d7bdc27c07789c4fbfd803c0dbedbf1c69f5b,0xf2e72f4f0f38738b24383f54e80e51c09cc69d7ca32cd2eb,0x32031fb9b30a1be9a13072d072cf2a,1,
  0x5ec4dc6a7de9388eaca78060044,1,0x1bcbbd1548c906d0078,1,0x2a00df5df5f802319c0dc9bbedc4fbf1c09c69f5bf61bfd,0x5ec4ddde6e652fa,1,0x1be5be0,1,0x1f644d9d2ab6edbee6666266000dc9c,
  1,0x1f54f16eb4,1,0x5ec4dc,1,0x17bbdc7805c7dc75bea311f63f61c6dcc7789c4fbf1f5bbfd,0x1bcdb1e8568df9d1f6bf69f67e9dcc1476,1,0x1bcdb1e8568de,1,
  0x1dc7c9f805c75c9dbea3102c5c6d789c4fbf1f5bbfc23bf6d,0x1b5e37af2eea6e62f33f6ba844d79d1f6fee14777ba,2371,0x1c27c9bc85bedf7023df6d789c07c09c4fc69bf1f5bbfc2c5,0x5e047a4d64af61f96df6fe9d40b8034757bc3183162edc0d,0x1b5eef0f14e60f2cea45d1a84,1666,0x1bfe,1672,0x1ce0,
  1176,0x13c8,1168,0x1316,1080,0x1360,184,0x134a,1219,0x1c52,
  1417,0x1b10,2852,0x1de0,595,0x74a,1225,0x39e,199,0xa6
]
noncomputable def rup17 : List ℕ := [
  1095,0xb6,2356,0x17de,2099,0x5e64c47079b994ab3af2074cf22,562,0x1cdc,114,0x1cda,
  586,0xb40,568,0x1f4,120,0x1de,312,0x682,0,0x1b9c
]

noncomputable def allSeeds : List (ℕ × ℕ × List ℕ) :=
  [(0, 14, s0_0), (1, 14, s1_0), (2, 10, s2_0), (3, 20, s3_0), (3, 20, s3_1), (4, 20, s4_0), (4, 20, s4_1), (5, 24, s5_0), (5, 24, s5_1), (5, 24, s5_2), (6, 24, s6_0), (6, 24, s6_1), (6, 24, s6_2), (6, 24, s6_3)]

noncomputable def allRups : List (List ℕ) :=
  [rc0, rc1, rc2, rc3]

noncomputable def seedSt : Store × ℕ := loadAll allSeeds (.emp, 0)
noncomputable def rupSt : Store := (loadRups allRups (.emp, 0)).1

private abbrev u0 : ℕ := 1 <<< litC true 15 false
private abbrev u1 : ℕ := 0x8000000000000000000000000000000080000000000000008000000000000000000000000000000000000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000008000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004110100010000000
private abbrev u2 : ℕ := 0x8000000000000000000000000000000080000000000000008000000000000000000000000000000000000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000000080000000000000008000000000000000000000000000000080000000000000000000000080000000000000800000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000800000000000000080000000000080082000000000000000000000000000000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004110100010000000

set_option maxRecDepth 2048 in
private def chk0 : PLift (runChunk seedSt.1 rupSt 0 u0 [rup0, rup1, rup2, rup3] = .cont 157 u1) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 2048 in
private def chk1 : PLift (runChunk seedSt.1 rupSt 157 u1 [rup4, rup5, rup6, rup7, rup8, rup9, rup10, rup11, rup12, rup13] = .cont 569 u2) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 2048 in
private def chk2 : PLift (runChunk seedSt.1 rupSt 569 u2 [rup14, rup15, rup16, rup17] = .done) :=
  ⟨by decide +kernel⟩

end BorsukCert

namespace OAI.BorsukNine.FiniteObstruction
open BorsukCert
theorem no_fixed_ten_system {T Q : Family} (h : TenSystem T Q) (h0 : Q fixed) : False := by
  have hst : StValid (coloring T Q) seedSt := loadAll_valid h allSeeds (.emp, 0) ⟨trivial⟩
  have h15 : face 15 = fixed := by decide
  have hu0 : ∀ v, u0.testBit v = true → ¬ Hits (coloring T Q) v := by
    intro v hv
    rw [u0, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hv
    subst hv; rw [hit_litC, h15]; simpa [family] using h0
  exact chain3 hst _ _ _ _ _ _ _ _ hu0 chk0.down chk1.down chk2.down

theorem no_ten_system {T Q : Family} (h : TenSystem T Q) (hQ : ∃ S, Q S) : False := by
  obtain ⟨S,hS⟩ := hQ
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq fixed S (by rw [h.tetra_card S hS]; decide)
  exact no_fixed_ten_system (h.relabel e) (by simpa only [he] using hS)
end OAI.BorsukNine.FiniteObstruction

theorem Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_case3Proof : OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1.H3 := by
  rintro T Q ⟨hc,hd,hp,hb,hm,hn⟩
  exact OAI.BorsukNine.FiniteObstruction.no_ten_system ⟨hc,hd,hp,hb,hm,hn⟩

end OMACombCase3


theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1.H1 :=
  OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1.main OMACombCase1.Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_case1Proof OMACombCase2.Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_case2Proof OMACombCase3.Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_case3Proof
