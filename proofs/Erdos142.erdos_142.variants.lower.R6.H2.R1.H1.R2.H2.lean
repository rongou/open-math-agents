import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2
import Mathlib
noncomputable section
open scoped BigOperators NNReal Real Pointwise ComplexConjugate ENNReal Topology FourierTransform fwdDiff
open Real
open Module (finrank)
open ZLattice (covolume)
open Fintype (card)
open Submodule (span)
open Fin (addCases)
open Matrix (gram)
open Set (range)
abbrev À:=Fin
abbrev Ã:=Unit
abbrev É:=Submodule
abbrev Ë:=@mul_le_mul_of_nonneg_left
abbrev Ï:=@Nat.cast_nonneg
abbrev Ò:=MvPolynomial
abbrev Ó:=@mul_nonneg
abbrev Ú:=@mul_le_mul_of_nonneg_right
abbrev Ü:=@Real.exp_pos
abbrev Þ:=DiscreteTopology
abbrev á:=@congrArg
abbrev â:=@Sum.inl
abbrev å:=IsZLattice
abbrev ç:=@mul_one
abbrev ê:=@pow_pos
abbrev ë:=@Finset.Icc
abbrev ì:=@Sum.inr
abbrev î:=@abs_le
abbrev ó:=@Finset.Ico
abbrev ô:=@pow_succ
abbrev õ:=@mul_pos
abbrev ø:=@le_div_iff₀
abbrev ù:=Fintype
abbrev ú:=@le_rfl
abbrev ü:=@pow_le_pow_left₀
abbrev ý:=@Subtype.ext
abbrev Ā:=@Real.norm_eq_abs
abbrev ā:=@Int.castRingHom
abbrev Ă:=@div_eq_mul_inv
abbrev ă:=@one_le_pow₀
abbrev Ą:=@Real.pi_pos
abbrev ą:=@sq_nonneg
abbrev Ć:=@mul_pow
abbrev ĉ:=Matrix
abbrev Ċ:=@Finset.sum_le_sum
abbrev ċ:=@Finset.sum_congr
abbrev Č:=@Real.log_nonneg
abbrev č:=@Finset.mem_Icc
abbrev ď:=@Sum.elim
abbrev Đ:=@norm_neg
abbrev đ:=@zero_add
abbrev Ē:=@one_mul
abbrev ĕ:=EuclideanSpace
abbrev Ė:=@Nat.cast_pos
abbrev ė:=@Nat.cast_mul
abbrev Ę:=@Real.exp_add
abbrev ę:=@div_le_iff₀
abbrev Ě:=@zero_le_one
abbrev ě:=Polynomial
abbrev Ğ:=@Summable
abbrev ğ:=@zero_sub
abbrev Ģ:=FiniteDimensional
abbrev ģ:=@Finset.mem_filter
abbrev ĥ:=@Real.exp_le_exp
abbrev Ħ:=@Nat.cast_add
abbrev ħ:=@nsmul_eq_mul
abbrev Ĩ:=@norm_nonneg
abbrev ī:=@abs_mul
abbrev ĭ:=@Int.cast_smul_eq_zsmul
abbrev Į:=NormedAddCommGroup
abbrev į:=@Finset.mem_image
abbrev İ:=@abs_of_nonneg
abbrev ı:=@Nat.mul_pos
abbrev Ĳ:=@mul_le_mul
abbrev ĳ:=@abs_of_pos
abbrev ĵ:=@norm_smul
abbrev Ķ:=@mul_comm
abbrev ĸ:=@Set.Icc
abbrev Ĺ:=@pow_mul
abbrev ĺ:=@map_add
abbrev ľ:=@Fin.append_left
abbrev Ŀ:=UnitAddCircle
abbrev ŀ:=@norm_mul
abbrev Ł:=@inv_pos
abbrev Ń:=Finset
abbrev Ņ:=@MvPolynomial.comp_aeval_apply
abbrev Ň:=@le_mul_of_one_le_right
abbrev ŋ:=@Real.add_one_le_exp
abbrev Ő:=InnerProductSpace
abbrev Œ:=@Fintype.card_fin
abbrev œ:=@Finset.sum_const
abbrev Ŕ:=MeasurableSpace
abbrev ŕ:=@Real.log_mul
abbrev ŗ:=@smul_eq_mul
abbrev Ř:=BorelSpace
abbrev ř:=@pow_nonneg
abbrev Ś:=@Fin.lt_def
abbrev ś:=@mul_assoc
abbrev ŝ:=@Set.univ
abbrev Ş:=@sub_zero
abbrev ş:=@abs_lt
abbrev Š:=@Set.pi
abbrev š:=@if_pos
abbrev Ũ:=@ZSpan.fundamentalDomain
abbrev ŭ:=@Int.cast_injective
abbrev Ů:=@Real.exp_nat_mul
abbrev ů:=@Finset.mul_sum
abbrev Ű:=@MvPolynomial.uniqueAlgEquiv
abbrev ű:=@Nat.cast_one
abbrev Ų:=@Int.cast_mul
abbrev ų:=CommRing
abbrev Ŵ:=@congrFun
abbrev ŵ:=@smul_sub
abbrev Ŷ:=@pow_add
abbrev ŷ:=@if_neg
abbrev Ź:=@EuclideanSpace.basisFun
abbrev ź:=@ZLattice.covolume_pos
abbrev Ż:=@Nat.pow_le_pow_right
abbrev ż:=@Fin.append_right
abbrev Ž:=@inner_smul_right
abbrev ž:=@Finset.sum_comm
abbrev Α:=@Int.cast_zero
abbrev Β:=@Real.sqrt_pos
abbrev Ζ:=@le_of_not_gt
abbrev Κ:=@abs_nonneg
abbrev Ο:=@zero_mul
abbrev Ρ:=@ite_true
abbrev Τ:=@Set.Ico
abbrev Υ:=@Fin.ext
abbrev Χ:=@Polynomial.eval_C
abbrev υ:=@one_le_mul_of_one_le_of_one_le
abbrev ϊ:=@Polynomial.coeff_eq_zero_of_natDegree_lt
abbrev ό:=@Module.Free.chooseBasis
abbrev ώ:=@Finset.sum_add_distrib
abbrev ϑ:=@pow_le_pow_right₀
abbrev ϒ:=@Complex.norm_real
abbrev ϓ:=@Matrix.one_mulVec
abbrev ϔ:=@Finset.mem_range
abbrev ϕ:=@Real.sqrt_nonneg
abbrev ϖ:=@Real.log_le_log
abbrev Ϙ:=@Finset.mem_Ico
abbrev ϙ:=@Nat.cast_ofNat
abbrev Ϛ:=@sub_add_cancel
abbrev ϛ:=@Fin.val_natAdd
abbrev Ϝ:=@tsum_mul_left
abbrev ϝ:=@Finset.range
abbrev Ϟ:=@norm_pos_iff
abbrev ϟ:=@Int.cast_add
abbrev Ϡ:=@Int.card_Ico
abbrev ϡ:=@Real.log_pow
abbrev Ϣ:=@Real.dist_eq
abbrev ϣ:=@zsmul_eq_mul
abbrev ϥ:=@inv_nonneg
abbrev Ϧ:=@sub_nonneg
abbrev ϧ:=@Prod.ext
abbrev Ϩ:=@Polynomial.eval_add
abbrev ϩ:=@mul_zero
abbrev Ϫ:=@inv_pow
abbrev ϫ:=@Or.inl
abbrev ϭ:=@Fintype.expect_eq_sum_div_card
abbrev ϰ:=Module.Free.ChooseBasisIndex
abbrev ϱ:=@Function.iterate_succ_apply'
abbrev Ϸ:=@real_inner_self_eq_norm_sq
abbrev Ϲ:=@div_le_div_of_nonneg_left
abbrev ἀ:=@mul_lt_mul_of_pos_right
abbrev ἅ:=@Nat.div_le_div_right
abbrev ἆ:=@real_inner_smul_left
abbrev Ἀ:=@Matrix.one_apply_ne
abbrev Ἁ:=@Equiv.ofBijective
abbrev Ἂ:=@Int.toNat_natCast
abbrev Ἃ:=@Complex.ofReal_re
abbrev Ἄ:=@Matrix.mulVec_sub
abbrev Ἅ:=@Subsingleton.elim
abbrev Ἆ:=@norm_ne_zero_iff
abbrev Ἇ:=@Polynomial.natDegree_linear
abbrev ἐ:=@mul_div_cancel₀
abbrev ἑ:=@Fin.val_castAdd
abbrev ἒ:=@dist_le_pi_dist
abbrev ἓ:=@Nat.mod_add_div
abbrev ἔ:=@dist_pi_le_iff
abbrev ἕ:=@Polynomial.natDegree_comp
abbrev Ἐ:=@mul_div_assoc
abbrev Ἑ:=@sq_pos_of_pos
abbrev Ἒ:=@div_le_iff₀'
abbrev Ἓ:=@Int.cast_neg
abbrev Ἔ:=@Pi.add_apply
abbrev Ἕ:=@Pi.sub_apply
abbrev ἠ:=@Real.sq_sqrt
abbrev ἡ:=@Real.log_div
abbrev ἢ:=@Nat.add_comm
abbrev ἣ:=@le_max_left
abbrev ἤ:=@dist_nonneg
abbrev ἥ:=@smul_smul
abbrev ἦ:=@map_zsmul
abbrev ἧ:=@ite_false
abbrev Ἡ:=@add_comm
abbrev Ἢ:=@sub_self
abbrev Ἣ:=@add_zero
abbrev Ἥ:=@div_div
abbrev Ἦ:=@eq_comm
abbrev ἴ:=@ZLattice.isAddFundamentalDomain
abbrev ἶ:=@LinearEquiv.apply_symm_apply
abbrev ἷ:=@MvPolynomial.monomial_mem_restrictSupport
abbrev Ἰ:=@Module.finrank_eq_card_basis
abbrev ὀ:=@mul_le_mul_iff_right₀
abbrev ὁ:=@Submodule.subset_span
abbrev ὂ:=@Finsupp.weight_single
abbrev ὃ:=@Nat.mul_le_mul_right
abbrev ὄ:=@Complex.norm_natCast
abbrev ὅ:=@Matrix.mulVec_mulVec
abbrev Ὀ:=@Finset.card_le_card
abbrev Ὁ:=@Nat.mul_le_mul_left
abbrev Ὂ:=@Int.toNat_of_nonneg
abbrev Ὃ:=@IsZLattice.span_top
abbrev Ὄ:=@Finset.mem_product
abbrev Ὅ:=@div_div_eq_mul_div
abbrev ὐ:=@Nat.pos_of_ne_zero
abbrev ὑ:=@Complex.ofReal_one
abbrev ὓ:=@Finset.sum_filter
abbrev ὔ:=@Finset.sum_subset
abbrev ὕ:=@Submodule.coe_add
abbrev ὖ:=@Finset.sum_image
abbrev ὗ:=@Nat.succ_ne_zero
abbrev Ὑ:=@Int.cast_natCast
abbrev Ὓ:=@Real.log_le_self
abbrev Ὕ:=@Real.pi_gt_three
abbrev Ὗ:=@RingHom.id_apply
abbrev ὡ:=@div_mul_cancel₀
abbrev ὢ:=@inv_mul_cancel₀
abbrev ὣ:=@inner_sub_right
abbrev ὥ:=@div_inv_eq_mul
abbrev ὦ:=@lt_of_le_of_ne
abbrev ὧ:=@sub_sub_cancel
abbrev Ὠ:=@sub_eq_add_neg
abbrev Ὡ:=@Finset.sum_mul
abbrev Ὢ:=@Matrix.det_mul
abbrev Ὤ:=@Real.exp_zero
abbrev Ὧ:=@Nat.floor_le
abbrev ὰ:=@Int.cast_sub
abbrev ά:=@Int.cast_one
abbrev ὲ:=@Sum.elim_inr
abbrev έ:=@Real.exp_log
abbrev ή:=DecidableEq
abbrev ὶ:=@norm_sum_le
abbrev ί:=@Nat.cast_le
abbrev ὸ:=@Complex.exp
abbrev ό:=@div_le_one
abbrev ὺ:=@add_le_add
abbrev ύ:=@Nat.mod_lt
abbrev ὼ:=@lt_min_iff
abbrev ᾀ:=@dist_self
abbrev ᾁ:=@lt_trans
abbrev ᾂ:=@map_smul
abbrev ᾅ:=@LinearMap.BilinForm.dualSubmodule_span_of_basis
abbrev ᾆ:=@ZLattice.covolume_eq_measure_fundamentalDomain
abbrev ᾒ:=@ZSpan.fundamentalDomain_ae_parallelepiped
abbrev ᾗ:=@Finset.sum_le_sum_of_subset_of_nonneg
abbrev ᾧ:=@Matrix.gram_eq_conjTranspose_mul
abbrev ᾱ:=@Matrix.det_of_isLowerTriangular
abbrev ᾳ:=@mul_nonpos_of_nonpos_of_nonneg
abbrev ᾴ:=@Polynomial.eq_X_add_C_of_natDegree_le_one
abbrev Ὰ:=@LinearMap.BilinForm.dualBasis
abbrev ῃ:=@Matrix.det_fromBlocks_zero₂₁
abbrev ῄ:=@LinearEquiv.symm_apply_apply
abbrev ῆ:=@LipschitzWith.of_dist_le_mul
abbrev Ή:=@div_le_div_of_nonneg_right
abbrev ῗ:=@Fin.sum_univ_eq_sum_range
abbrev Ῐ:=@AddCircle.coe_eq_zero_iff
abbrev ῠ:=@Matrix.det_conjTranspose
abbrev ῢ:=@Algebra.algebraMap_self
abbrev ΰ:=@Nat.add_lt_add_iff_left
abbrev ῦ:=@Complex.ofReal_natCast
abbrev ῧ:=@Real.log_le_iff_le_exp
abbrev Ῠ:=@finrank_euclideanSpace
abbrev Ῡ:=@Nat.div_div_eq_div_mul
abbrev Ὺ:=@Matrix.mul_nonsing_inv
abbrev Ῥ:=@le_mul_of_one_le_left
abbrev ῲ:=@inv_le_one_of_one_le₀
abbrev ῳ:=@Int.emod_add_ediv_mul
abbrev ῴ:=@Fintype.equivOfCardEq
abbrev ῷ:=@Finset.univ_nonempty
abbrev Ὸ:=@Finset.filter_subset
abbrev Ό:=@Nat.add_le_add_right
abbrev Ὼ:=@Nat.lt_floor_add_one
abbrev Ώ:=@Nat.add_mul_div_left
abbrev 𝒜:=@Finsupp.single_apply
abbrev 𝒞:=@Finset.card_product
abbrev 𝒟:=@Nat.ceil_lt_add_one
abbrev 𝒢:=@Real.exp_lt_one_iff
abbrev 𝒥:=@stdOrthonormalBasis
abbrev 𝒦:=@Nat.div_mul_le_self
abbrev 𝒩:=@Finset.induction_on
abbrev 𝒪:=@Complex.ofReal_tsum
abbrev 𝒬:=@Function.Injective
abbrev 𝒮:=@Finset.prod_nonneg
abbrev 𝒯:=@Finset.sum_product
abbrev 𝒰:=@Complex.ofReal_div
abbrev 𝒱:=@Complex.ofReal_sum
abbrev 𝒲:=@Submodule.coe_zero
abbrev 𝒳:=@Submodule.coe_smul
abbrev 𝒴:=@Int.emod_lt_of_pos
abbrev 𝒵:=@Finset.sum_eq_zero
abbrev 𝒶:=@Finset.prod_eq_one
abbrev 𝒻:=@Matrix.fromBlocks
abbrev 𝒽:=@Finset.prod_congr
abbrev 𝒾:=@Finset.sum_nonneg
abbrev 𝒿:=@Complex.ofReal_im
abbrev 𝓀:=@Matrix.sub_mulVec
abbrev 𝓁:=@AddCircle.coe_add
abbrev 𝓂:=@Finset.range_mono
abbrev 𝓃:=@Summable.tsum_add
abbrev 𝓆:=@Finset.card_univ
abbrev 𝓇:=@Finset.expect_le
abbrev 𝓈:=@Fintype.card_coe
abbrev 𝓉:=@mul_left_cancel₀
abbrev 𝓊:=@Matrix.one_apply
abbrev 𝓎:=@Finset.mem_univ
abbrev 𝓏:=@mul_inv_cancel₀
abbrev 𝓐:=@Nat.div_le_self
abbrev 𝓑:=@Pi.single_apply
abbrev 𝓒:=@real_inner_comm
abbrev 𝓓:=@Int.emod_nonneg
lemma Ύ (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2; rw [Complex.mul_conj, Ἃ, Complex.normSq_eq_norm_sq]
structure Û (d : ℕ) where
  Ý : (À d → ℝ) → À d → ℝ
  Ġ : ∀ i x y, (∀ j, j < i → x j = y j) → Ý x i = Ý y i
structure ĩ (d : ℕ) where
  Ç : (À d → ℝ) → ℝ
  ἰ : ∀ x, 0 ≤ Ç x
  Ἧ : ∀ x, Ç x ≤ 1
  support : ∀ x, Ç x ≠ 0 → ∀ i, |x i| ≤ 1 / 4
  æ : ℝ≥0
  Ἠ : LipschitzWith æ Ç
def þ {D E : ℕ} {R : Type*} (x : À (D + E) → R) : À D → R := λ i ↦ x (i.castAdd E)
def Ĵ {D E : ℕ} {R : Type*} (x : À (D + E) → R) : À E → R := λ i ↦ x (i.natAdd D)
lemma ϋ {D E : ℕ} {R : Type*} (x : À (D + E) → R) :
    Fin.append (þ x) (Ĵ x) = x := by
  ext i; refine addCases (λ j ↦ ?_) (λ j ↦ ?_) i <;> simp [þ, Ĵ]
namespace ĩ
def Ĭ {D E : ℕ} (Φ : ĩ (D + E)) (z : À D → ℝ) : ĩ E where
  Ç y := Φ.Ç (Fin.append z y)
  ἰ _ := Φ.ἰ _
  Ἧ _ := Φ.Ἧ _
  support _ hy i := by simpa using Φ.support _ hy (i.natAdd D)
  æ := Φ.æ
  Ἠ := ῆ λ x y ↦ (Φ.Ἠ.dist_le_mul _ _).trans
    (Ë ((ἔ ἤ).2 λ i ↦
      addCases (λ _ ↦ by simp) (λ j ↦ by simpa [ż] using ἒ x y j) i) Φ.æ.coe_nonneg)
end ĩ
namespace Û
variable {d D E : ℕ}
lemma ext {A B : Û d} (h : ∀ x i, A.Ý x i = B.Ý x i) : A = B := by
  have a := funext (λ x ↦ funext (h x)); cases A; cases B; cases a; rfl
def Ñ (A : Û d) (b : À d → ℤ) : À d → ℝ := λ i ↦ (b i : ℝ) - A.Ý (λ j ↦ (b j : ℝ)) i
lemma Ὣ (A : Û d) {b c : À d → ℤ} {r t : ℝ} (f : r + t < 1)
    (m : ∀ i, |A.Ñ b i| ≤ r) (k : ∀ i, |A.Ñ c i| ≤ t) : b = c := by
  have g : ∀ n : ℕ, ∀ i : À d, i.1 = n → b i = c i := λ n ↦ Nat.strong_induction_on n λ n o i h ↦ by
    have a : A.Ý (λ j ↦ (b j : ℝ)) i = A.Ý (λ j ↦ (c j : ℝ)) i :=
      A.Ġ i _ _ λ j l ↦ by rw [o j.1 (by simpa only [Ś, ← h] using l) j rfl]
    have e : |((b i - c i : ℤ) : ℝ)| < 1 := by
      rw [show ((b i - c i : ℤ) : ℝ) = A.Ñ b i - A.Ñ c i by simp only [Ñ, ὰ, a]; ring]
      exact (abs_sub _ _).trans_lt ((ὺ (m i) (k i)).trans_lt f)
    have q : (-1 : ℤ) < b i - c i := by exact_mod_cast (ş.1 e).1
    have p : b i - c i < (1 : ℤ) := by exact_mod_cast (ş.1 e).2
    omega
  exact funext λ i ↦ g i.1 i rfl
def ĝ (A : Û d) (Φ : ĩ d) : ℝ := ∑' b : À d → ℤ, Φ.Ç (A.Ñ b)
lemma ŏ (A : Û d) (Φ : ĩ d) (h : ∀ b : À d → ℤ, Φ.Ç (A.Ñ b) = 0) :
    A.ĝ Φ = 0 := by simp [ĝ, h, tsum_zero]
lemma Ŧ (A : Û d) (Φ : ĩ d) {b : À d → ℤ} (e : ∀ i, |A.Ñ b i| ≤ 1 / 4) :
    A.ĝ Φ = Φ.Ç (A.Ñ b) :=
  tsum_eq_single b λ _ a ↦ by_contra λ c ↦ a (A.Ὣ (by norm_num) (Φ.support _ c) e)
lemma 𝒹 (A : Û d) (Φ : ĩ d) : A.ĝ Φ ∈ ĸ (0 : ℝ) 1 := by
  by_cases h : ∃ b : À d → ℤ, Φ.Ç (A.Ñ b) ≠ 0
  · obtain ⟨b, a⟩ := h
    rw [A.Ŧ Φ (Φ.support _ a)]; exact ⟨Φ.ἰ _, Φ.Ἧ _⟩
  · rw [A.ŏ Φ (by simpa using h)]; exact ⟨ú, Ě⟩
def append (A : Û D) (B : (À D → ℝ) → Û E) : Û (D + E) where
  Ý x := Fin.append (A.Ý (þ x)) ((B (þ x)).Ý (Ĵ x))
  Ġ i := addCases
    (λ j x y a ↦ by simp only [ľ]; exact A.Ġ j _ _ λ k b ↦ a (k.castAdd E) (by simpa only [Ś, ἑ] using b))
    (λ j x y a ↦ by
      simp only [ż]
      have c : þ x = þ y := funext λ k ↦ a (k.castAdd E) (by simp only [Ś, ἑ, ϛ]; omega)
      rw [c]; exact (B (þ y)).Ġ j _ _ λ k b ↦ a (k.natAdd D) (by simpa only [Ś, ϛ, ΰ] using b)) i
lemma ϗ (A : Û D) (B : (À D → ℝ) → Û E) (b : À D → ℤ) (c : À E → ℤ) :
    (A.append B).Ñ (Fin.append b c) = Fin.append (A.Ñ b) ((B (λ i ↦ (b i : ℝ))).Ñ c) := by
  have a : þ (D := D) (E := E) (λ j ↦ ((Fin.append b c j : ℤ) : ℝ)) = λ i ↦ (b i : ℝ) := funext λ i ↦ by simp [þ]
  have d : Ĵ (D := D) (E := E) (λ j ↦ ((Fin.append b c j : ℤ) : ℝ)) = λ i ↦ (c i : ℝ) := funext λ i ↦ by simp [Ĵ]
  ext i; refine addCases (λ j ↦ ?_) (λ j ↦ ?_) i <;> simp [Ñ, append, a, d]
def à (A : Û (D + E)) : Û D where
  Ý x i := A.Ý (Fin.append x 0) (i.castAdd E)
  Ġ i x y hxy := A.Ġ _ _ _ λ j ↦ addCases
    (λ k a ↦ by simp only [ľ]; exact hxy k (by simpa only [Ś, ἑ] using a))
    (λ _ _ ↦ by simp only [ż]) j
def Ď (A : Û (D + E)) (b : À D → ℝ) : Û E where
  Ý x i := A.Ý (Fin.append b x) (i.natAdd D)
  Ġ i x y hxy := A.Ġ _ _ _ λ j ↦ addCases
    (λ _ _ ↦ by simp only [ľ])
    (λ k a ↦ by simp only [ż]; exact hxy k (by simpa only [Ś, ϛ, ΰ] using a)) j
lemma ὠ (A : Û (D + E)) : A.à.append A.Ď = A := ext λ x i ↦
  addCases (λ j ↦ by
    simp only [append, à, ľ]
    exact A.Ġ _ _ _ λ k ↦ addCases (λ _ _ ↦ by simp [þ])
      (λ l a ↦ by have : D + l.1 < j.1 := (by simpa only [Ś, ϛ, ἑ] using a); omega) k)
    (λ _ ↦ by simp only [append, Ď, ż, ϋ]) i
def Ϥ (M : ĉ (À D) (À D) ℝ) (b : ∀ i j, i ≤ j → M i j = 0) (P : À D → ℝ) : Û D where
  Ý x := P + M.mulVec (x - P)
  Ġ i x y hxy := by
    simp only [Ἔ, Matrix.mulVec, dotProduct]; congr 1
    refine ċ rfl λ j _ ↦ ?_
    by_cases a : j < i
    · simp only [Ἕ, hxy j a]
    · simp [b i j (Ζ a)]
end Û
section
open MvPolynomial
variable {σ τ R : Type*} [ų R]
def È (w : σ → ℕ) (d : ℕ) : É R (Ò σ R) := MvPolynomial.restrictSupport R {α | Finsupp.weight w α ≤ d}
lemma Ŏ (w : σ → ℕ) (d : ℕ) (r : R) : C r ∈ È w d := (ἷ R).2 (ϫ (by simp))
lemma Ō (w : σ → ℕ) (i : σ) : (X i : Ò σ R) ∈ È w (w i) :=
  (ἷ R).2 (ϫ (by simp [ὂ]))
lemma ἃ {w : σ → ℕ} {d e : ℕ} {p q : Ò σ R}
    (c : p ∈ È w d) (g : q ∈ È w e) : p * q ∈ È w (d + e) := by
  classical
  intro α f; obtain ⟨β, a, γ, b, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q f)
  exact (ĺ (Finsupp.weight w) β γ).trans_le (Nat.add_le_add (c a) (g b))
lemma ũ (w : σ → ℕ) (v : τ → ℕ) (f : σ → Ò τ R)
    (l : ∀ i, f i ∈ È v (w i)) {p : Ò σ R} {d : ℕ} (h : p ∈ È w d) :
    aeval (R := R) f p ∈ È v d := by
  classical
  have b (i : σ) (n : ℕ) : f i ^ n ∈ È v (n * w i) := by
    induction n with
    | zero => simpa using Ŏ v 0 (1 : R)
    | succ n e => simpa [ô, Nat.succ_mul] using ἃ e (l i)
  have a (s : Ń σ) (α : σ →₀ ℕ) : (∏ i ∈ s, f i ^ α i) ∈ È v (∑ i ∈ s, α i * w i) := by
    induction s using 𝒩 with
    | empty => simpa using Ŏ v 0 (1 : R)
    | @insert i s hi e => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact ἃ (b i (α i)) e
  rw [← p.support_sum_monomial_coeff, map_sum]
  refine (È v d).sum_mem λ α j ↦ λ β g ↦ ?_
  have k : aeval (R := R) f (monomial α (p.coeff α)) ∈ È v (Finsupp.weight w α) := by
    rw [aeval_monomial]
    have c := a α.support α
    rw [show (∑ i ∈ α.support, α i * w i) = Finsupp.weight w α by simp only [Finsupp.weight_apply, Finsupp.sum, ħ, Nat.cast_id]] at c
    simpa only [đ, MvPolynomial.algebraMap_eq, Finsupp.prod] using ἃ (Ŏ v 0 (p.coeff α)) c
  exact (show Finsupp.weight v β ≤ Finsupp.weight w α from k g).trans (h j)
def Ĥ (h : ℕ) : σ ⊕ τ → ℕ := ď (λ _ ↦ 1) (λ _ ↦ h)
def Ĝ [ù τ] (h : ℕ) (p : Ò (σ ⊕ τ) R) : Prop :=
  ∃ (C₀ : Ò σ R) (m : τ → R), C₀ ∈ È (λ _ : σ ↦ 1) h ∧
    ∀ (t : σ → R) (x : τ → R), aeval (ď t x) p = aeval t C₀ + ∑ j, m j * x j
lemma Ĝ.zero [ù τ] {h : ℕ} : Ĝ (σ := σ) (τ := τ) (R := R) h 0 :=
  ⟨0, 0, (È _ _).zero_mem, λ _ _ ↦ by simp⟩
lemma Ĝ.add [ù τ] {h : ℕ} {p q : Ò (σ ⊕ τ) R} (i : Ĝ h p) (k : Ĝ h q) :
    Ĝ h (p + q) := by
  obtain ⟨e, f, c, a⟩ := i; obtain ⟨j, g, d, b⟩ := k
  refine ⟨e + j, f + g, (È _ _).add_mem c d, λ t x ↦ ?_⟩
  simp [ĺ, a, b, add_mul, ώ]; abel
lemma ι [ù τ] {h : ℕ} (m : 0 < h) {p : Ò (σ ⊕ τ) R}
    (u : p ∈ È (Ĥ h) h) : Ĝ h p := by
  classical
  have g (α : (σ ⊕ τ) →₀ ℕ) (c : R) (hα : Finsupp.weight (Ĥ h) α ≤ h) : Ĝ h (monomial α c) := by
    by_cases b : ∀ j : τ, α (ì j) = 0
    · let k : Ò σ R := aeval (ď X (λ _ : τ ↦ 0)) (monomial α c)
      refine ⟨k, 0, ũ (Ĥ h) (λ _ : σ ↦ 1) _
        (λ v ↦ by cases v with | inl a => exact Ō _ a | inr _ => exact (È _ _).zero_mem)
        ((ἷ R).2 (ϫ hα)), λ t x ↦ ?_⟩
      simp only [Pi.zero_apply, Ο, Finset.sum_const_zero, Ἣ, k, Ņ]
      simp only [aeval_monomial]; congr 1
      apply 𝒽 rfl; intro v _
      cases v with | inl _ => simp | inr j => simp [b j]
    · push Not at b; obtain ⟨j, l⟩ := b
      have r := Finsupp.weight_sub_single_add (w := Ĥ (σ := σ) (τ := τ) h) l
      have y : Finsupp.weight (Ĥ h) (α - Finsupp.single (ì j) 1) = 0 := by change _ + h = _ at r; omega
      have n : α - Finsupp.single (ì j) 1 = 0 := by
        ext v
        have q : Ĥ (σ := σ) (τ := τ) h v ≠ 0 := by cases v <;> simp [Ĥ, m.ne']
        have f := Finsupp.le_weight (Ĥ h) q (α - Finsupp.single (ì j) 1)
        rw [y] at f; exact Nat.eq_zero_of_le_zero f
      have d : α = Finsupp.single (ì j) 1 := by have i := Finsupp.sub_add_single_one_cancel l; rw [n, đ] at i; exact i.symm
      rw [d]; exact ⟨0, Pi.single j c, (È _ _).zero_mem, λ t x ↦ by simp [aeval_monomial, 𝓑]⟩
  have e (s : Ń ((σ ⊕ τ) →₀ ℕ)) (hs : ∀ α ∈ s, Finsupp.weight (Ĥ h) α ≤ h) :
      Ĝ h (∑ α ∈ s, monomial α (p.coeff α)) := by
    induction s using 𝒩 with
    | empty => simpa using (Ĝ.zero (σ := σ) (τ := τ) (R := R) (h := h))
    | @insert α s hnot ih => rw [Finset.sum_insert hnot]; exact (g α _ (hs α (Finset.mem_insert_self _ _))).add (ih λ β o ↦ hs β (Finset.mem_insert_of_mem o))
  simpa [p.support_sum_monomial_coeff] using e p.support u
def ä {d : ℕ} (i : À d) (j : À i.1) : À d := ⟨j.1, ᾁ j.2 i.2⟩
def ō {σ : Type*} {d : ℕ} (w : À d → ℕ) (i : À d) : σ ⊕ À i.1 → ℕ :=
  ď (λ _ ↦ 1) (λ j ↦ w (ä i j))
structure ò (σ : Type*) (d : ℕ) (w : À d → ℕ) where
  Ý : (i : À d) → Ò (σ ⊕ À i.1) ℝ
  ς : ∀ i, Ý i ∈ È (ō w i) (w i)
structure ß (σ : Type*) (s d : ℕ) where
  weight : À d → ℕ
  Μ : ∀ i, 1 ≤ weight i
  Ν : ∀ i, weight i ≤ s
  Ι : Monotone weight
  Ö : ò σ d weight
  Â : ĩ d
namespace ò
variable {σ τ : Type*} {d D E : ℕ} {w : À d → ℕ}
def Õ (A : ò σ d w) (t : σ → ℝ) : Û d where
  Ý x i := aeval (ď t (λ j ↦ x (ä i j))) (A.Ý i)
  Ġ i x y hxy := á (λ f : σ ⊕ À i.1 → ℝ ↦ aeval f (A.Ý i))
    (funext λ v ↦ by cases v with | inl _ => rfl | inr j => exact hxy (ä i j) (by simpa only [Ś, ä] using j.2))
def Ŝ (I : À D → Ò σ ℝ) (i : À E) : σ ⊕ À (D + i.1) → Ò (σ ⊕ À i.1) ℝ :=
  ď (λ a ↦ X (â a)) (addCases (λ j ↦ aeval (λ a ↦ X (â a)) (I j)) (λ j ↦ X (ì j)))
def Ŗ {w : À (D + E) → ℕ} (A : ò σ (D + E) w) (I : À D → Ò σ ℝ)
    (b : ∀ j, I j ∈ È (λ _ : σ ↦ 1) (w (j.castAdd E))) : ò σ E (λ j ↦ w (j.natAdd D)) where
  Ý i := aeval (Ŝ I i) (A.Ý (i.natAdd D))
  ς i := ũ (ō w (i.natAdd D)) (ō (λ j ↦ w (j.natAdd D)) i) (Ŝ I i) (λ v ↦ by
    cases v with
    | inl a => exact Ō _ (â a)
    | inr j => refine addCases (λ k ↦ ?_) (λ k ↦ ?_) j
               · simp [Ŝ]
                 exact ũ (λ _ : σ ↦ 1) (ō (λ j ↦ w (j.natAdd D)) i)
                   (λ a ↦ (X (â a) : Ò (σ ⊕ À i.1) ℝ)) (λ a ↦ Ō _ (â a)) (b k)
               · simp [Ŝ]
                 exact Ō (R := ℝ) (ō (λ j ↦ w (j.natAdd D)) i) (ì k))
    (A.ς (i.natAdd D))
def ł (A : ò σ d w) (f : σ → Ò τ ℝ)
    (c : ∀ a, f a ∈ È (λ _ : τ ↦ 1) 1) : ò τ d w where
  Ý i := aeval (ď (λ a ↦ aeval (λ b ↦ X (â b)) (f a)) (λ j ↦ X (ì j))) (A.Ý i)
  ς i := ũ _ _ _ (λ v ↦ by
    cases v with
    | inl a => exact ũ (λ _ : τ ↦ 1) (ō w i) _ (λ b ↦ Ō _ (â b)) (c a)
    | inr j => exact Ō _ (ì j)) (A.ς i)
lemma Ὥ (A : ò σ d w) (f : σ → Ò τ ℝ)
    (b : ∀ a, f a ∈ È (λ _ : τ ↦ 1) 1) (t : τ → ℝ) :
    (A.ł f b).Õ t = A.Õ (λ a ↦ aeval t (f a)) := Û.ext λ x i ↦ by
  simp only [Õ, ł, Ņ]
  refine á (λ g : σ ⊕ À i.1 → ℝ ↦ aeval g (A.Ý i)) (funext λ v ↦ ?_)
  cases v with
  | inl a => simp only [Sum.elim_inl, Ņ, aeval_X]
  | inr j => simp
end ò
namespace ß
variable {σ τ : Type*} {s d D E : ℕ}
def Ç (A : ß σ s d) (t : σ → ℝ) : ℝ := (A.Ö.Õ t).ĝ A.Â
lemma Ε (A : ß σ s d) (t : σ → ℝ) : A.Ç t ∈ ĸ (0 : ℝ) 1 := (A.Ö.Õ t).𝒹 A.Â
lemma ὤ (A : ß σ s 0) (t : σ → ℝ) : A.Ç t = A.Â.Ç 0 := by
  have h := (A.Ö.Õ t).Ŧ A.Â (b := 0) (λ i ↦ Fin.elim0 i)
  simpa only [Ç, show (A.Ö.Õ t).Ñ 0 = 0 from Ἅ _ _] using h
def Ŗ (A : ß σ s (D + E)) (I : À D → Ò σ ℝ)
    (a : ∀ j, I j ∈ È (λ _ : σ ↦ 1) (A.weight (j.castAdd E))) (z : À D → ℝ) : ß σ s E where
  weight i := A.weight (i.natAdd D)
  Μ _ := A.Μ _
  Ν _ := A.Ν _
  Ι _ _ hij := A.Ι (by simpa only [Fin.le_def, ϛ, Nat.add_le_add_iff_left] using hij)
  Ö := A.Ö.Ŗ I a
  Â := A.Â.Ĭ z
lemma ῖ (A : ß σ s (D + E)) (M : ĉ (À D) (À D) ℝ)
    (α : ∀ i j, i ≤ j → M i j = 0) (U : Set (σ → ℝ)) (P : (σ → ℝ) → À D → ℝ)
    (I : À D → Ò σ ℝ) (v : (σ → ℝ) → À D → ℤ)
    (δ : ∀ j, I j ∈ È (λ _ : σ ↦ 1) (A.weight (j.castAdd E)))
    (m : ∀ t ∈ U, ∀ j, aeval t (I j) = (v t j : ℝ))
    (o : ∀ t ∈ U, (A.Ö.Õ t).à = Û.Ϥ M α (P t))
    (g : σ → ℝ) (y : g ∈ U) (l : À (D + E) → ℤ) (N : A.Â.Ç ((A.Ö.Õ g).Ñ l) ≠ 0)
    {ε : ℝ} (ζ : ε < 1 / 12) (O : ∀ t ∈ U, ‖(1 - M).mulVec ((P t - λ j ↦ aeval t (I j)) - (P g - λ j ↦ aeval g (I j)))‖ ≤ ε) :
    ∃ F : ß σ s E, F.Â.æ = A.Â.æ ∧ (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ t ∈ U, dist (A.Ç t) (F.Ç t) ≤ A.Â.æ * ε := by
  let B := þ l; let z := (A.Ö.Õ g).à.Ñ B
  let J : À D → Ò σ ℝ := λ i ↦ C (B i : ℝ) + I i - C (aeval g (I i))
  have Y : ∀ i, J i ∈ È (λ _ : σ ↦ 1) (A.weight (i.castAdd E)) := λ i ↦
    (È _ _).sub_mem ((È _ _).add_mem (Ŏ _ _ _) (δ i)) (Ŏ _ _ _)
  refine ⟨A.Ŗ J Y z, rfl, λ _ ↦ rfl, λ t R ↦ ?_⟩
  have T (i : À D) : |z i| ≤ 1 / 4 := by
    have β := (A.Ö.Õ g).à.ϗ (A.Ö.Õ g).Ď (þ l) (Ĵ l)
    rw [Û.ὠ, ϋ] at β
    simpa [z, B, þ, β, ľ] using A.Â.support _ N (i.castAdd E)
  let b : À D → ℤ := B + v t - v g
  have q : (λ j ↦ aeval t (J j)) = λ j ↦ (b j : ℝ) := funext λ j ↦ by
    simp only [J, b, map_sub, ĺ, aeval_C, ῢ, Ὗ, m t R, m g y, Ἔ, Ἕ, ὰ, ϟ]
  have e : dist ((A.Ö.Õ t).à.Ñ b) z ≤ ε := by
    have r (Q : À D → ℝ) (c : À D → ℤ) : (Û.Ϥ M α Q).Ñ c = (1 - M).mulVec ((λ i ↦ (c i : ℝ)) - Q) := by
      rw [𝓀, ϓ]; ext i; simp only [Û.Ñ, Û.Ϥ, Ἕ, Ἔ]; ring
    change dist ((A.Ö.Õ t).à.Ñ b) ((A.Ö.Õ g).à.Ñ B) ≤ ε
    rw [o t R, o g y, dist_eq_norm, r, r, ← Ἄ,
      show (λ i ↦ (b i : ℝ)) - P t - ((λ i ↦ (B i : ℝ)) - P g) = -((P t - λ j ↦ aeval t (I j)) - (P g - λ j ↦ aeval g (I j))) by
        ext i; simp [b, m t R, m g y]; ring,
      Matrix.mulVec_neg, Đ]
    exact O t R
  have V (i : À D) : |(A.Ö.Õ t).à.Ñ b i| ≤ 1 / 3 := by
    have Z := (ἒ _ z i).trans e; rw [Ϣ] at Z
    linarith [T i, show |(A.Ö.Õ t).à.Ñ b i| ≤ |(A.Ö.Õ t).à.Ñ b i - z i| + |z i| by
      simpa [Ϛ] using abs_add_le ((A.Ö.Õ t).à.Ñ b i - z i) (z i)]
  have n : (A.Ö.Ŗ J Y).Õ t = (A.Ö.Õ t).Ď (λ j ↦ (b j : ℝ)) := by
    rw [← q]; refine Û.ext λ x i ↦ ?_
    simp only [ò.Õ, ò.Ŗ, Û.Ď, Ņ]
    refine á (λ f : σ ⊕ À (D + i.1) → ℝ ↦ aeval f (A.Ö.Ý (i.natAdd D))) (funext λ u ↦ ?_)
    cases u with
    | inl a => simp [ò.Ŝ]
    | inr j => refine addCases (λ k ↦ ?_) (λ k ↦ ?_) j
               · simp only [ò.Ŝ, ὲ, Fin.addCases_left]
                 change aeval (ď t (λ j ↦ x (ä i j))) (aeval (λ a ↦ (X (â a) : Ò (σ ⊕ À i.1) ℝ)) (J k)) =
                   Fin.append (λ j ↦ aeval t (J j)) x (k.castAdd E)
                 rw [Ņ, ľ]; simp only [aeval_X, Sum.elim_inl]
               · simp only [ò.Ŝ, ὲ, Fin.addCases_right]
                 change aeval (ď t (λ j ↦ x (ä i j))) (X (ì k) : Ò (σ ⊕ À i.1) ℝ) =
                   Fin.append (λ j ↦ aeval t (J j)) x ((ä i k).natAdd D)
                 simp only [aeval_X, ὲ, ż]
  let d := A.Ö.Õ t; let p := d.Ď (λ j ↦ (b j : ℝ))
  have L : A.Ç t = p.ĝ (A.Â.Ĭ (d.à.Ñ b)) := by
    change d.ĝ A.Â = _; conv_lhs => rw [← d.ὠ]
    by_cases h : ∃ u : À (D + E) → ℤ, A.Â.Ç ((d.à.append d.Ď).Ñ u) ≠ 0
    · obtain ⟨u, γ⟩ := h
      have G := d.à.ϗ d.Ď (þ u) (Ĵ u)
      rw [ϋ] at G
      have W : þ u = b := d.à.Ὣ (by norm_num : (1 / 4 : ℝ) + 1 / 3 < 1)
        (λ i ↦ by simpa [G, ľ] using A.Â.support _ γ (i.castAdd E)) V
      have S : Fin.append b (Ĵ u) = u := by rw [← W, ϋ]
      have K : A.Â.Ç ((d.à.append d.Ď).Ñ u) =
          (A.Â.Ĭ (d.à.Ñ b)).Ç (p.Ñ (Ĵ u)) := by
        (conv_lhs => rw [← S, d.à.ϗ]); rfl
      rw [(d.à.append d.Ď).Ŧ A.Â (A.Â.support _ γ),
        p.Ŧ _ ((A.Â.Ĭ _).support _ (by rwa [← K])), K]
    · have H : ∀ u, A.Â.Ç ((d.à.append d.Ď).Ñ u) = 0 := by simpa using h
      rw [(d.à.append d.Ď).ŏ A.Â H,
        p.ŏ _ λ c ↦ by simpa only [d.à.ϗ, ĩ.Ĭ] using H (Fin.append b c)]
  change dist (A.Ç t) (((A.Ö.Ŗ J Y).Õ t).ĝ (A.Â.Ĭ z)) ≤ _
  rw [L, n]
  by_cases h : ∃ c : À E → ℤ, (A.Â.Ĭ (d.à.Ñ b)).Ç (p.Ñ c) ≠ 0 ∨ (A.Â.Ĭ z).Ç (p.Ñ c) ≠ 0
  · obtain ⟨c, Z⟩ := h
    have w := Z.elim ((A.Â.Ĭ _).support _) ((A.Â.Ĭ _).support _)
    rw [p.Ŧ _ w, p.Ŧ _ w]
    exact (A.Â.Ἠ.dist_le_mul _ _).trans (Ë
      (((ἔ ἤ).2 λ i ↦ addCases (λ j ↦ by simpa [ľ] using ἒ _ _ j) (λ _ ↦ by simp) i).trans e)
      A.Â.æ.coe_nonneg)
  · push Not at h
    rw [p.ŏ _ (λ c ↦ (h c).1), p.ŏ _ (λ c ↦ (h c).2), ᾀ]
    exact Ó A.Â.æ.coe_nonneg (ἤ.trans e)
def ł (A : ß σ s d) (f : σ → Ò τ ℝ)
    (b : ∀ a, f a ∈ È (λ _ : τ ↦ 1) 1) : ß τ s d where
  weight := A.weight; Μ := A.Μ; Ν := A.Ν; Ι := A.Ι
  Ö := A.Ö.ł f b; Â := A.Â
def ū (a q : σ → ℝ) : σ → Ò Ã ℝ := λ i ↦ C (a i) + q i • X ()
lemma ϴ (a q : σ → ℝ) (i : σ) : ū a q i ∈ È (λ _ : Ã ↦ 1) 1 :=
  (È _ _).add_mem (Ŏ _ _ _) ((È _ _).smul_mem _ (Ō _ ()))
def ὴ (A : ß σ s d) (a q : σ → ℝ) : ß Ã s d :=
  A.ł (ū a q) (ϴ a q)
lemma 𝒷 (A : ß σ s d) (a q : σ → ℝ) (n : ℝ) :
    (A.ὴ a q).Ç (λ _ ↦ n) = A.Ç (λ i ↦ a i + q i * n) := by
  change ((A.Ö.ł (ū a q) (ϴ a q)).Õ (λ _ ↦ n)).ĝ A.Â = _
  rw [ò.Ὥ]; congr 2; funext i; simp [ū]
end ß
end
lemma ῶ {d h : ℕ} (w : À d → ℕ) (a : Monotone w) (c : ∀ i, h ≤ w i) :
    ∃ D ≤ d, (∀ i : À d, i.1 < D → w i = h) ∧ ∀ i : À d, D ≤ i.1 → h + 1 ≤ w i := by
  classical
  have b : ∃ n : ℕ, d ≤ n ∨ ∃ f : n < d, h < w ⟨n, f⟩ := ⟨d, ϫ ú⟩
  let D := Nat.find b
  refine ⟨D, Nat.find_le (ϫ ú), λ i e ↦ le_antisymm (by_contra λ f ↦ Nat.find_min b e (Or.inr ⟨i.2, lt_of_not_ge f⟩)) (c i), λ i e ↦ ?_⟩
  rcases Nat.find_spec b with hs | ⟨hDd, hs⟩
  · omega
  · have g : w ⟨D, hDd⟩ ≤ w i := a e; change h < w ⟨D, hDd⟩ at hs; omega
lemma Ϗ (N : ℕ) : (ë (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
lemma Ᾱ (f : ℤ → ℝ) (i : ∀ n, 0 ≤ f n) (a : ℤ) (e : a ≠ 0) (H N : ℕ) (c : |(a : ℝ)| * H ≤ N) :
    (∑ n ∈ ë (-(H : ℤ)) (H : ℤ), f (a * n)) ≤ ∑ n ∈ ë (-(N : ℤ)) (N : ℤ), f n := by
  classical
  have b : |a| * (H : ℤ) ≤ (N : ℤ) := by exact_mod_cast c
  have d : (ë (-(H : ℤ)) (H : ℤ)).image (λ n ↦ a * n) ⊆ ë (-(N : ℤ)) (N : ℤ) := by
    intro n j; obtain ⟨m, g, rfl⟩ := į.1 j
    exact č.2 (î.1 (by rw [ī]; exact (Ë (î.2 (č.1 g)) (Κ a)).trans b))
  rw [← ὖ (λ _ _ _ _ h ↦ 𝓉 e h)]
  exact ᾗ d λ n _ _ ↦ i n
lemma Ῑ {α β E : Type*} [ù α] [ù β] [ή α] [ή β]
    [Į E] [Ő ℝ E] [Ģ ℝ E] (b : Module.Basis (α ⊕ β) ℝ E) :
    let U := span ℝ (range (λ i : α ↦ b (â i)))
    (gram ℝ b).det = (gram ℝ (λ i : α ↦ b (â i))).det *
      (gram ℝ (λ j : β ↦ b (ì j) - U.starProjection (b (ì j)))).det := by
  classical
  let U := span ℝ (range (λ i : α ↦ b (â i)))
  let w : β → E := λ j ↦ b (ì j) - U.starProjection (b (ì j))
  let g : (α ⊕ β) → E := ď (λ i ↦ b (â i)) w
  let C : ĉ α β ℝ := λ i j ↦ -b.repr (U.starProjection (b (ì j))) (â i)
  have l (i j : β) : b.repr (U.starProjection (b (ì j))) (ì i) = 0 :=
    (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; simp) : U ≤ LinearMap.ker (b.coord (ì i))) (U.starProjection_apply_mem _)
  have h : b.toMatrix g = 𝒻 1 C 0 1 := by
    ext i j; cases i with
    | inl i => cases j with
      | inl j => change b.repr (b (â j)) (â i) = (1 : ĉ α α ℝ) i j; simp [𝒜, 𝓊, Ἦ]
      | inr j => change b.repr (w j) (â i) = C i j; simp [w, C]
    | inr i => cases j with
      | inl j => change b.repr (b (â j)) (ì i) = 0; simp
      | inr j => change b.repr (w j) (ì i) = (1 : ĉ β β ℝ) i j; simp [w, l, 𝒜, 𝓊, Ἦ]
  have e : b.det g = 1 := by rw [b.det_apply, h, ῃ]; simp
  let o := (𝒥 ℝ E).reindex (ῴ (show card (À (finrank ℝ E)) = card (α ⊕ β) by rw [Œ, Ἰ b]))
  have f (v : (α ⊕ β) → E) : (gram ℝ v).det = (o.toBasis.toMatrix v).det ^ 2 := by
    rw [ᾧ o v, Ὢ, ῠ,
      show o.toBasis.toMatrix v = Matrix.of (λ i j ↦ o.repr (v j) i) by ext i j; rfl]; simp [pow_two]
  have d : (gram ℝ g).det = (gram ℝ b).det := by
    rw [f g, f b, ← o.toBasis.toMatrix_mul_toMatrix b g, Ὢ, ← b.det_apply, e]; ring
  have a (i : α) (j : β) : inner ℝ (b (â i)) (w j) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (ὁ (show b (â i) ∈ range (λ k : α ↦ b (â k)) from ⟨i, rfl⟩))
      (Submodule.sub_starProjection_mem_orthogonal (K := U) (b (ì j)))
  have c : gram ℝ g = 𝒻 (gram ℝ (λ i : α ↦ b (â i))) 0 0 (gram ℝ w) := by
    ext i j; cases i with
    | inl i => cases j with | inl _ => rfl | inr j => exact a i j
    | inr i => cases j with | inl j => change inner ℝ (w i) (b (â j)) = 0; rw [𝓒]; exact a j i | inr _ => rfl
  rw [← d, c, ῃ]
section
open Finset Function MeasureTheory Set
abbrev Ê := Ŀ
def Ĉ (x : Ê) : ℝ := ‖x‖
lemma ἂ (x : Ê) : 0 ≤ Ĉ x := Ĩ x
@[simp] lemma ϐ (x : ℝ) : Ĉ (x : Ê) = |x - round x| := by
  simp [Ĉ, UnitAddCircle.norm_eq]
def Ì (x : Ê) : ℂ := AddCircle.toCircle x
@[simp] lemma 𝓔 : Ì 0 = 1 := by simp [Ì]
@[simp] lemma Ὦ (x y : Ê) : Ì (x + y) = Ì x * Ì y := by
  unfold Ì; rw [AddCircle.toCircle_add]; rfl
@[simp] lemma 𝓖 (x : Ê) : Ì (-x) = star (Ì x) := by
  unfold Ì; rw [AddCircle.toCircle_neg, _root_.Circle.coe_inv, Complex.inv_def, _root_.Circle.normSq_coe]; simp
@[simp] lemma ſ (x : Ê) : ‖Ì x‖ = 1 := Circle.norm_coe _
def Ū (N : ℕ) (x : Ê) : ℂ := ∑ n ∈ range N, Ì (n • x)
lemma ᾄ (N : ℕ) (x : Ê) :
    2 * Ĉ x * ‖Ū N x‖ ≤ 1 := by
  have a (n : ℕ) : Ì (n • x) = Ì x ^ n := by unfold Ì; rw [AddCircle.toCircle_nsmul]; rfl
  have e : ‖Ū N x‖ * ‖Ì x - 1‖ ≤ 2 := by
    rw [← ŀ, show Ū N x * (Ì x - 1) = Ì (N • x) - 1 by
      simp only [Ū, a]; exact geom_sum_mul (Ì x) N]
    exact (norm_sub_le _ _).trans (by norm_num)
  have b : 4 * Ĉ x ≤ ‖Ì x - 1‖ := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    let y : ℝ := r - round r
    have c : |π * y| ≤ π / 2 := by rw [ī, ĳ Ą]; nlinarith [abs_sub_round r, Ą]
    have f : 2 * |y| ≤ |Real.sin (π * y)| := by
      have h := Real.mul_abs_le_abs_sin c
      rw [ī, ĳ Ą] at h
      calc 2 * |y| = 2 / π * (π * |y|) := by field_simp [Real.pi_ne_zero]
        _ ≤ _ := h
    have d : Ì (y : Ê) = ὸ (Complex.I * (2 * π * y : ℝ)) := by
      unfold Ì; rw [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]; congr 1; push_cast; ring
    rw [ϐ]; change 4 * |y| ≤ _
    rw [show (r : Ê) = (y : Ê) by simp [y, Ὠ], d, Complex.norm_exp_I_mul_ofReal_sub_one]
    change 4 * |y| ≤ |2 * Real.sin ((2 * π * y) / 2)|
    rw [ī, İ (by norm_num : (0 : ℝ) ≤ 2), show (2 * π * y) / 2 = π * y by ring]
    linarith
  nlinarith [Ë b (Ĩ (Ū N x))]
end
section
open Filter
variable {E : Type*} [Į E]
lemma Ἵ (t R : ℝ) (c : 0 ≤ t) (d : 0 ≤ R) (x m : E) (e : ‖x‖ ≤ R) :
    exp (-π * t * ‖x - m‖ ^ 2) ≤ exp (π * t * R ^ 2) * exp (-π * (t / 2) * ‖m‖ ^ 2) := by
  have b : ‖m‖ ≤ ‖x - m‖ + ‖x‖ := by
    calc ‖m‖ = ‖(m - x) + x‖ := by rw [Ϛ]
      _ ≤ ‖m - x‖ + ‖x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have a : ‖m‖ ^ 2 ≤ 2 * ‖x - m‖ ^ 2 + 2 * R ^ 2 := by
    nlinarith [ą (‖x - m‖ - ‖x‖), Ĩ x, Ĩ m, Ĩ (x - m)]
  rw [← Ę]; exact ĥ.2 (by nlinarith [Ó (Ó Ą.le c) (Ϧ.2 a)])
def Ä (Λ : É ℤ E) (t : ℝ) (x : E) : ℝ := ∑' m : Λ, exp (-π * t * ‖x - (m : E)‖ ^ 2)
lemma ἵ (Λ : É ℤ E) (t : ℝ) (x : E) (v : Λ) :
    Ä Λ t (x + (v : E)) = Ä Λ t x := by
  have h := (Equiv.addRight v).tsum_eq (λ m : Λ ↦ exp (-π * t * ‖x + (v : E) - (m : E)‖ ^ 2))
  simpa [Ä, Equiv.coe_addRight, ὕ, add_sub_add_right_eq_sub] using h.symm
variable [NormedSpace ℝ E] [Ģ ℝ E]
lemma ö (Λ : É ℤ E) [Þ Λ] {t : ℝ} (e : 0 < t) (x : E) :
    Ğ (λ m : Λ ↦ exp (-π * t * ‖x - (m : E)‖ ^ 2)) := by
  let r := -(finrank ℤ Λ : ℝ) - 1
  have b := ZLattice.summable_norm_sub_rpow Λ r (by dsimp [r]; linarith) x
  have a := @AddSubgroup.isClosed_of_discrete E _ _ _ _ Λ.toAddSubgroup (inferInstanceAs (Þ Λ))
  have d : Tendsto (λ m : Λ ↦ ‖(m : E) - x‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding ((Homeomorph.subRight x).isClosedEmbedding.comp (Λ.isClosedEmbedding_subtype a))
  have c := (rexp_neg_quadratic_isLittleO_rpow_atTop (show -π * t < 0 by nlinarith [Ą]) 0 r).isBigO.comp_tendsto d
  simpa [Function.comp_def, zero_mul, add_zero, norm_sub_rev] using summable_of_isBigO b c
lemma ᾶ (Λ : É ℤ E) [Þ Λ] {t : ℝ} (a : 0 < t) :
    Continuous (Ä Λ t) := by
  rw [continuous_iff_continuousAt]; intro x
  have d := (ö Λ (half_pos a) 0).mul_left (exp (π * t * (‖x‖ + 1) ^ 2))
  have b : ContinuousOn (Ä Λ t) (Metric.closedBall 0 (‖x‖ + 1)) := by
    refine continuousOn_tsum (λ _ ↦ (by fun_prop : Continuous _).continuousOn) d (λ m y c ↦ ?_)
    simp only [Ā, ĳ (Ü _), ğ, Đ]
    exact Ἵ t (‖x‖ + 1) a.le (by positivity) y m (by simpa using c)
  exact b.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))
lemma Ἲ (Λ : É ℤ E) [Þ Λ] {s t : ℝ} (b : 0 < s) (a : s ≤ t) (x : E) :
    Ä Λ t x ≤ Ä Λ s x :=
  (ö Λ (b.trans_le a) x).tsum_le_tsum
    (λ _ ↦ ĥ.2 (Ú (mul_le_mul_of_nonpos_left a (neg_nonpos.2 Ą.le)) (ą _)))
    (ö Λ b x)
lemma ᾖ (Λ : É ℤ E) [Þ Λ]
    (ξ : E) (i : ξ ∈ Λ) (p : ξ ≠ 0) {t : ℝ} (j : 0 < t) :
    exp (-π) ≤ (√t * ‖ξ‖) * Ä Λ t 0 := by
  classical
  have d : 0 < √t * ‖ξ‖ := õ (Β.2 j) (Ϟ.2 p)
  let M := ⌊(√t * ‖ξ‖)⁻¹⌋₊
  have r : (M : ℝ) * (√t * ‖ξ‖) ≤ 1 :=
    (Ú (Ὧ (ϥ.2 d.le)) d.le).trans_eq (ὢ d.ne')
  let v : ℕ → Λ := λ n ↦ n • (⟨ξ, i⟩ : Λ)
  have l (n : ℕ) : (v n : E) = (n : ℝ) • ξ := by rw [Nat.cast_smul_eq_nsmul]; exact map_nsmul Λ.subtype n ⟨ξ, i⟩
  have f : 𝒬 v := λ n m h ↦ Nat.cast_injective (smul_left_injective ℝ p (by
    have s := á (λ x : Λ ↦ (x : E)) h; rwa [l, l] at s))
  have b (n : ℕ) (k : n ∈ ϝ (M + 1)) : exp (-π) ≤ exp (-π * t * ‖(0 : E) - (v n : E)‖ ^ 2) := by
    have e : √t * ‖(0 : E) - (v n : E)‖ ≤ 1 := by
      rw [ğ, Đ, l, ĵ, Real.norm_natCast]
      calc √t * ((n : ℝ) * ‖ξ‖) = (n : ℝ) * (√t * ‖ξ‖) := by ring
        _ ≤ (M : ℝ) * (√t * ‖ξ‖) := Ú (by exact_mod_cast Nat.le_of_lt_succ (ϔ.1 k)) d.le
        _ ≤ 1 := r
    have g := pow_le_one₀ (by positivity : 0 ≤ √t * ‖(0 : E) - (v n : E)‖) e (n := 2)
    rw [Ć, ἠ j.le] at g
    exact ĥ.2 (by nlinarith [Ó Ą.le (Ϧ.2 g)])
  have c : ((M : ℝ) + 1) * exp (-π) ≤ Ä Λ t 0 := by
    have q := (ö Λ j 0).sum_le_tsum ((ϝ (M + 1)).image v) (λ _ _ ↦ (Ü _).le)
    rw [ὖ (λ _ _ _ _ h ↦ f h)] at q
    have o := Ċ b
    simp only [œ, Finset.card_range, ħ, Ħ, ű] at o
    exact o.trans q
  have a : 1 ≤ (√t * ‖ξ‖) * ((M : ℝ) + 1) := by
    have h := Ë (Ὼ (√t * ‖ξ‖)⁻¹).le d.le
    rwa [𝓏 d.ne'] at h
  exact (Ῥ (Ü _).le a).trans (by nlinarith [Ë c d.le])
end
section
open Filter MeasureTheory Module RealInnerProductSpace
variable {E : Type*} [Į E] [Ő ℝ E]
def ñ (Λ : É ℤ E) (f : E →ₗ[ℝ] ℝ) : É ℤ f.ker := ZLattice.comap ℝ Λ f.ker.subtype
instance 𝓢 (Λ : É ℤ E) [Þ Λ] (f : E →ₗ[ℝ] ℝ) :
    Þ (ñ Λ f) := ZLattice.comap_discreteTopology ℝ Λ (by fun_prop) Subtype.val_injective
lemma Ἳ (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
    (f : E →ₗ[ℝ] ℝ) (d : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (w : E) (g : w ∈ Λ) (j : f w = 1) :
    å ℝ (ñ Λ f) := by
  refine ⟨top_le_iff.1 λ x _ ↦ ?_⟩
  let r : E →ₗ[ℝ] f.ker :=
    { toFun := λ z ↦ ⟨z - f z • w, by simp [j]⟩
      map_add' := λ a b ↦ ý (by change (a + b) - f (a + b) • w = (a - f a • w) + (b - f b • w); rw [ĺ, add_smul]; abel)
      map_smul' := λ a b ↦ ý (by change a • b - f (a • b) • w = a • (b - f b • w); rw [ᾂ, ŗ, ŵ, ἥ]) }
  have c (z : E) : r z ∈ span ℝ (ñ Λ f : Set f.ker) := by
    have e : z ∈ span ℝ (Λ : Set E) := by rw [Ὃ (K := ℝ)]; trivial
    induction e using Submodule.span_induction with
    | mem z e =>
      refine ὁ ?_
      change z - f z • w ∈ Λ; obtain ⟨n, k⟩ := d z e
      rw [k]; simpa [ĭ] using Λ.sub_mem e (Λ.smul_mem n g)
    | zero => simpa only [map_zero] using Submodule.zero_mem _
    | add _ _ _ _ h i => simpa only [ĺ] using Submodule.add_mem _ h i
    | smul a _ _ h => simpa only [ᾂ] using Submodule.smul_mem _ a h
  simpa [show r (x : E) = x from ý (by change (x : E) - f x • w = x; simp [LinearMap.mem_ker.1 x.2])] using c (x : E)
lemma ὒ [Ģ ℝ E] (f : E →ₗ[ℝ] ℝ) (w : E) (c : f w = 1) :
    finrank ℝ f.ker + 1 = finrank ℝ E := by
  have b : Function.Surjective f := λ a ↦ ⟨a • w, by simp [c]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 b, finrank_top, Module.finrank_self] at h; omega
def ã (ξ : E) : E →ₗ[ℝ] ℝ := (innerSL ℝ ξ).toLinearMap
def Æ (Λ : É ℤ E) : É ℤ E := LinearMap.BilinForm.dualSubmodule (innerₗ E) Λ
lemma ŧ (Λ : É ℤ E) (ξ : E) :
    ξ ∈ Æ Λ ↔ ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ) := by
  simp [Æ, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one, innerₗ_apply_apply]
  exact forall_congr' λ _ ↦ forall_congr' λ _ ↦ exists_congr λ _ ↦ Ἦ
lemma ύ : (innerₗ E).Nondegenerate :=
  ⟨λ x a ↦ inner_self_eq_zero.1 (a x), λ x a ↦ inner_self_eq_zero.1 (a x)⟩
lemma ᾲ (Λ : É ℤ E) (i : span ℝ (Λ : Set E) = ⊤)
    (ξ : E) (r : ξ ≠ 0) (g : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ)) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧ ‖ζ‖ ≤ ‖ξ‖ ∧
      (∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ζ x = (n : ℝ)) ∧ w ∈ Λ ∧ inner ℝ ζ w = 1 := by
  let c (x : Λ) : ℤ := (g x x.2).choose
  have k (x : Λ) : (c x : ℝ) = inner ℝ ξ (x : E) := (g x x.2).choose_spec.symm
  let coord : Λ →ₗ[ℤ] ℤ :=
    { toFun := c
      map_add' := λ x y ↦ ŭ (α := ℝ) (by simp only [ϟ, k, ὕ, inner_add_right])
      map_smul' := λ a x ↦ ŭ (α := ℝ) (by
        simp only [Ὗ, ŗ, Ų, k, 𝒳, ← ĭ ℝ, Ž]) }
  have l : coord ≠ 0 := by
    intro v
    have s : ã ξ = 0 := LinearMap.ext_on i λ x e ↦ by
      have h := k ⟨x, e⟩; rw [show c ⟨x, e⟩ = 0 from á (λ f : Λ →ₗ[ℤ] ℤ ↦ f ⟨x, e⟩) v, Α] at h; exact h.symm
    have q := á (λ f : E →ₗ[ℝ] ℝ ↦ f ξ) s
    change inner ℝ ξ ξ = 0 at q; rw [Ϸ] at q
    nlinarith [Ϟ.2 r]
  let m := Submodule.IsPrincipal.generator coord.range
  have b : span ℤ {m} = coord.range := Submodule.IsPrincipal.span_singleton_generator _
  obtain ⟨w, u⟩ := Submodule.IsPrincipal.generator_mem coord.range
  have o : m ≠ 0 := λ p ↦ l (LinearMap.range_eq_bot.1 (by rw [← b, p]; simp))
  have j : (m : ℝ) ≠ 0 := by exact_mod_cast o
  let ζ := (m : ℝ)⁻¹ • ξ
  have d : ξ = (m : ℝ) • ζ := by simp [ζ, ἥ, 𝓏 j]
  have t : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |m| by have := abs_pos.2 o; omega)
  refine ⟨m, ζ, w, o, d, smul_ne_zero (inv_ne_zero j) r, ?_, ?_, w.2, ?_⟩
  · rw [show ‖ζ‖ = ‖ξ‖ / |(m : ℝ)| by simp [ζ, ĵ, Ă, Ķ]]
    exact (ę (by linarith)).2 (Ň (Ĩ _) t)
  · intro x e
    obtain ⟨n, z⟩ := Submodule.mem_span_singleton.1 (show coord ⟨x, e⟩ ∈ span ℤ {m} by rw [b]; exact ⟨_, rfl⟩)
    refine ⟨n, ?_⟩
    rw [ἆ, ← k ⟨x, e⟩, show c ⟨x, e⟩ = coord ⟨x, e⟩ from rfl, ← z, ŗ, Ų]; field_simp
  · rw [ἆ, ← k w, show c w = coord w from rfl, u, ὢ j]
variable [Ģ ℝ E]
lemma ἳ (Λ : É ℤ E) [Þ Λ] [å ℝ Λ] :
    Æ Λ = span ℤ (range
      (Ὰ (innerₗ E) ύ ((ό ℤ Λ).ofZLatticeBasis ℝ Λ))) := by
  simpa [Æ, Module.Basis.ofZLatticeBasis_span] using
    ᾅ (R := ℤ) (innerₗ E) ύ ((ό ℤ Λ).ofZLatticeBasis ℝ Λ)
instance 𝓞 (Λ : É ℤ E) [Þ Λ] [å ℝ Λ] :
    Þ (Æ Λ) := by rw [ἳ Λ]; infer_instance
instance 𝓜 (Λ : É ℤ E) [Þ Λ] [å ℝ Λ] :
    å ℝ (Æ Λ) := ⟨by rw [ἳ Λ]; exact Ὃ (K := ℝ)⟩
variable [Ŕ E] [Ř E]
lemma ϳ {ι : Type*} [ù ι] [ή ι]
    (Λ : É ℤ E) [Þ Λ] [å ℝ Λ] (b : Basis ι ℤ Λ) :
    covolume Λ ^ 2 = (gram ℝ (b.ofZLatticeBasis ℝ Λ)).det := by
  let d := b.ofZLatticeBasis ℝ Λ
  have c : card (À (finrank ℝ E)) = card ι := by
    rw [Œ, Ἰ d]
  let o := (𝒥 ℝ E).reindex (ῴ c)
  have a : volume.real (Ũ o.toBasis) = 1 := by
    rw [measureReal_def, show volume (Ũ o.toBasis) = 1 by
      rw [measure_congr (ᾒ o.toBasis volume)]; exact o.volume_parallelepiped]; simp
  have e : covolume Λ = |o.toBasis.det d| := by
    rw [ᾆ Λ volume (ἴ b volume),
      ZSpan.measureReal_fundamentalDomain d volume o.toBasis, a, ç]
  rw [e, sq_abs, o.toBasis.det_apply, ᾧ o d, Ὢ, ῠ]
  have f : o.toBasis.toMatrix d = Matrix.of λ i j ↦ o.repr (d j) i := by ext i j; rfl
  rw [f]; simp [pow_two]
lemma ῒ (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
    (ξ : E) (F : ξ ≠ 0) (e : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (p : w ∈ Λ) (B : inner ℝ ξ w = 1) :
    covolume (ñ Λ (ã ξ)) = ‖ξ‖ * covolume Λ := by
  classical
  let f := ã ξ; let K := ñ Λ f
  let : å ℝ K := Ἳ Λ f e w p B
  let D := ό ℤ K
  have l : f w = 1 := B
  let c (x : Λ) : ℤ := (e x x.2).choose
  have v (x : Λ) : (c x : ℝ) = f (x : E) := (e x x.2).choose_spec.symm
  let d : Λ ≃ₗ[ℤ] (K × ℤ) :=
    { toFun := λ x ↦ (⟨⟨(x : E) - f (x : E) • w, by simp [l]⟩, by
          change (x : E) - f (x : E) • w ∈ Λ; obtain ⟨n, r⟩ := e x x.2
          rw [show f (x : E) = n from r]; simpa [ĭ] using Λ.sub_mem x.2 (Λ.smul_mem n p)⟩, c x)
      map_add' := λ x y ↦ ϧ (ý (ý (by
          change ((x : E) + y) - f ((x : E) + y) • w = ((x : E) - f (x : E) • w) + ((y : E) - f (y : E) • w)
          rw [ĺ, add_smul]; abel)))
        (ŭ (α := ℝ) (by
          change (c (x + y) : ℝ) = ((c x + c y : ℤ) : ℝ); simp only [ϟ, v, ὕ, ĺ]))
      map_smul' := λ a x ↦ ϧ (ý (ý (by
          change a • (x : E) - f (a • (x : E)) • w = a • ((x : E) - f (x : E) • w)
          rw [ἦ, ϣ, ŵ, ← ĭ ℝ (n := a) (b := (x : E)),
            ← ĭ ℝ (n := a) (b := f (x : E) • w), ἥ])))
        (ŭ (α := ℝ) (by
          change (c (a • x) : ℝ) = ((a • c x : ℤ) : ℝ)
          simp only [ŗ, Ų, v, 𝒳, ἦ, ϣ]))
      invFun := λ y ↦ ⟨((y.1 : f.ker) : E) + y.2 • w, Λ.add_mem y.1.2 (Λ.smul_mem y.2 p)⟩
      left_inv := λ x ↦ ý (by
        change (x : E) - f (x : E) • w + c x • w = (x : E)
        rw [← ĭ ℝ, v]; exact Ϛ _ _)
      right_inv := λ y ↦ ϧ (ý (ý (by
        change ((y.1 : f.ker) : E) + y.2 • w - f (((y.1 : f.ker) : E) + y.2 • w) • w = ((y.1 : f.ker) : E)
        have u : f ((y.1 : f.ker) : E) = 0 := (y.1 : f.ker).2
        rw [ĺ, ἦ, u, l, đ, ϣ, ç, ĭ]
        exact add_sub_cancel_right _ _)))
        (ŭ (α := ℝ) (by
          have u : f ((y.1 : f.ker) : E) = 0 := (y.1 : f.ker).2
          rw [v]; change f (((y.1 : f.ker) : E) + y.2 • w) = (y.2 : ℝ)
          simp only [ĺ, ἦ, u, l, đ, ϣ, ç])) }
  let b := (D.prod (Basis.singleton Ã ℤ)).map d.symm
  let h := b.ofZLatticeBasis ℝ Λ; let g := D.ofZLatticeBasis ℝ K
  have k (i) : h (â i) = (g i : E) := by simp [h, g, b, d]
  have t (j : Ã) : h (ì j) = w := by simp [h, b, d]
  have o : span ℝ (range (λ i ↦ h (â i))) = f.ker := by
    rw [show (λ i ↦ h (â i)) = (λ i ↦ (g i : E)) from funext k]
    change span ℝ (range (f.ker.subtype ∘ g)) = _
    rw [Set.range_comp, ← Submodule.map_span, g.span_eq, Submodule.map_top, Submodule.range_subtype]
  have s : (gram ℝ (λ i ↦ h (â i))).det = covolume K ^ 2 := by
    rw [show gram ℝ (λ i ↦ h (â i)) = gram ℝ g by ext i j; simp [k]]
    exact (ϳ K D).symm
  have q : f.ker.starProjection w = w - (inner ℝ ξ w / ‖ξ‖ ^ 2) • ξ := by
    have r : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (Ἆ.2 F)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ (λ y u ↦ by rw [ὧ, ἆ, show inner ℝ ξ y = 0 from u, ϩ])
    change inner ℝ ξ (w - (inner ℝ ξ w / ‖ξ‖ ^ 2) • ξ) = 0
    rw [ὣ, Ž, Ϸ, ὡ _ r, Ἢ]
  have z : ‖w - f.ker.starProjection w‖ = ‖ξ‖⁻¹ := by
    have r := Ἆ.2 F
    rw [q, ὧ, B, ĵ, Ā, İ (by positivity)]; field_simp
  have m := Ῑ h; dsimp only at m
  rw [o, s, Matrix.det_unique (n := Ã), Matrix.gram_apply, t, Ϸ, z, ← ϳ Λ b] at m
  have r := Ϟ.2 F; have A := ź Λ volume; have H := ź K volume
  have G : (‖ξ‖ * covolume Λ) ^ 2 = covolume K ^ 2 := by rw [Ć, m]; field_simp
  nlinarith [õ r A]
lemma ῐ {ι : Type*} [ù ι] (Λ : É ℤ E) [Þ Λ]
    [å ℝ Λ] (b : Basis ι ℤ Λ) (f : E → ℂ) :
    (covolume Λ : ℂ) * (∫ x : ι → ℝ in Š ŝ (λ _ ↦ Τ (0 : ℝ) 1), f ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x)) =
      ∫ x in Ũ (b.ofZLatticeBasis ℝ Λ), f x := by
  classical
  let a := b.ofZLatticeBasis ℝ Λ
  have k : MeasurePreserving a.equivFunL a.addHaar volume := by
    refine ⟨a.equivFunL.continuous.measurable, ?_⟩
    rw [Basis.map_addHaar]
    have m : a.map a.equivFun = Pi.basisFun ℝ ι := by ext i j; simp [Basis.equivFun_self, Pi.basisFun_apply, 𝓑, Ἦ]
    change (a.map a.equivFun).addHaar = volume
    rw [m, Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
  have g : a.equivFunL ⁻¹' Š ŝ (λ _ ↦ Τ (0 : ℝ) 1) = Ũ a := by ext x; simp [Ũ]
  have l := k.setIntegral_preimage_emb a.equivFunL.toHomeomorph.measurableEmbedding (f ∘ a.equivFun.symm) (Š ŝ (λ _ ↦ Τ (0 : ℝ) 1))
  simp only [g, Function.comp_apply] at l
  have h : (∫ x in Ũ a, f x ∂a.addHaar) =
      ∫ x : ι → ℝ in Š ŝ (λ _ ↦ Τ (0 : ℝ) 1), f (a.equivFun.symm x) := by
    convert l using 1; congr 1; funext x; exact á f (a.equivFun.symm_apply_apply x).symm
  have d : (volume : Measure E) = ENNReal.ofReal (covolume Λ) • a.addHaar := by
    have e : covolume Λ = volume.real (parallelepiped a) := by
      rw [ᾆ Λ volume (ἴ b volume)]
      exact measureReal_congr (ᾒ a volume)
    have c : volume (parallelepiped a) ≠ ⊤ := by simpa [Basis.coe_parallelepiped] using a.parallelepiped.isCompact.measure_ne_top (μ := volume)
    rw [Basis.addHaar_def, e, measureReal_def, ENNReal.ofReal_toReal c]
    exact Measure.addHaarMeasure_unique (volume : Measure E) a.parallelepiped
  conv_rhs => rw [d, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (ź Λ volume).le]
  change _ = (covolume Λ : ℂ) * _; rw [h]
def í (Λ : É ℤ E) (t : ℝ) : ℝ := (√t) ^ finrank ℝ E * covolume Λ
def Á (Λ : É ℤ E) (t : ℝ) (x : E) : ℝ := í Λ t * Ä Λ t x
lemma Ť (Λ : É ℤ E) [Þ Λ] [å ℝ Λ] {t : ℝ} (a : 0 < t) :
    0 < í Λ t := õ (ê (Β.2 a) _) (ź Λ volume)
lemma ń (Λ : É ℤ E) (t : ℝ) (x : E) : 0 ≤ Á Λ t x :=
  Ó (Ó (ř (ϕ _) _) ENNReal.toReal_nonneg) (tsum_nonneg λ _ ↦ (Ü _).le)
lemma 𝓡 (Λ : É ℤ E) [Þ Λ] [å ℝ Λ] {t : ℝ} (a : 0 < t) (x : E) :
    0 < Á Λ t x :=
  õ (Ť Λ a) ((Ü _).trans_le ((ö Λ a x).le_tsum (0 : Λ) (λ _ _ ↦ (Ü _).le)))
def Ð (Λ : É ℤ E) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) : ℝ :=
  (∑ n ∈ ë (-(N : ℤ)) (N : ℤ), Á Λ t ((n : ℝ) ^ k • α)) / ((ë (-(N : ℤ)) (N : ℤ)).card : ℝ)
lemma ϸ (Λ : É ℤ E) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) : 0 ≤ Ð Λ t k α N :=
  div_nonneg (𝒾 λ _ _ ↦ ń Λ t _) (Ï _)
lemma ᾤ (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
    (d : finrank ℝ E = 0) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) : Ð Λ t k α N = 1 := by
  classical
  have a : covolume Λ = 1 := by
    let b := ό ℤ Λ
    have c : card (ϰ ℤ Λ) = 0 := by rw [← Ἰ b, ZLattice.rank ℝ Λ, d]
    let : IsEmpty (ϰ ℤ Λ) := Fintype.card_eq_zero_iff.1 c
    have h := ϳ Λ b; rw [Matrix.det_isEmpty] at h; nlinarith [ź Λ volume]
  have e (x : E) : Á Λ t x = 1 := by
    let : Subsingleton E := Module.finrank_zero_iff.1 d
    have f : x = 0 := Ἅ _ _
    let : Unique Λ := ⟨⟨0⟩, λ _ ↦ Ἅ _ _⟩
    simp [Á, í, d, a, Ä, f]; exact Or.inr (Ἅ _ _)
  have c : ((ë (-(N : ℤ)) (N : ℤ)).card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.2 ⟨0, by simp⟩
  simp only [Ð, e, œ, ħ, ç, div_self c]
lemma ᾠ (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
    (ξ : E) (Q : ξ ≠ 0) (l : ξ ∈ Æ Λ) (w : E) (F : w ∈ Λ) (M : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (e : 0 < t) (U : 0 ≤ ε) (O : ε ≤ 1)
    (g : (finrank ℝ (ã ξ).ker : ℝ) * ε ≤ 1)
    (o : √t * ((N : ℝ) ^ k * (Ĉ ((inner ℝ ξ α : ℝ) : Ê) / ‖ξ‖)) ≤ ε) :
    ∃ β : (ã ξ).ker,
      exp (-4 * π) * √t *
          Ð (ñ Λ (ã ξ)) (t * (1 + ε) ^ 2) k β N ≤
        exp 1 * ‖ξ‖ * Ð Λ t k α N ∧
      √t * Á (ñ Λ (ã ξ)) (t * (1 + ε) ^ 2) 0 ≤
        exp 1 * ‖ξ‖ * Á Λ t 0 := by
  have G := (ŧ Λ ξ).1 l
  let f := ã ξ; let K := ñ Λ f
  let γ : E := α - ((inner ℝ ξ α - (round (inner ℝ ξ α) : ℝ)) / ‖ξ‖ ^ 2) • ξ
  have r : inner ℝ ξ γ = (round (inner ℝ ξ α) : ℝ) := by
    have : ‖ξ‖ ≠ 0 := Ἆ.2 Q
    simp only [γ, ὣ, Ž, Ϸ]; field_simp; ring
  have j : ‖α - γ‖ = Ĉ ((inner ℝ ξ α : ℝ) : Ê) / ‖ξ‖ := by
    have := Ἆ.2 Q; rw [ϐ]
    rw [show α - γ = ((inner ℝ ξ α - (round (inner ℝ ξ α) : ℝ)) / ‖ξ‖ ^ 2) • ξ by dsimp [γ]; abel,
      ĵ, Ā, abs_div, İ (ą ‖ξ‖)]; field_simp
  have H : f w = 1 := M; let β : f.ker := ⟨γ - f γ • w, by simp [H]⟩
  have P : γ - (β : E) ∈ Λ := by
    change γ - (γ - inner ℝ ξ γ • w) ∈ Λ; rw [ὧ, r]
    simpa [ĭ] using Λ.smul_mem (round (inner ℝ ξ α)) F
  have d : √t * í K (t * (1 + ε) ^ 2) =
      ‖ξ‖ * (1 + ε) ^ finrank ℝ f.ker * í Λ t := by
    unfold í
    rw [Real.sqrt_mul e.le, Real.sqrt_sq (by linarith), ῒ Λ ξ Q G w F M,
      ← ὒ f w M, ô, Ć]; ring
  have T : ‖ξ‖ * (1 + ε) ^ finrank ℝ f.ker ≤ exp 1 * ‖ξ‖ := by
    have Y : (1 + ε) ^ finrank ℝ f.ker ≤ exp 1 :=
      (ü (by linarith) (by simpa only [Ἡ] using ŋ ε) _).trans
        (by rw [← Ů]; exact ĥ.2 g)
    simpa [Ķ] using Ë Y (Ĩ ξ)
  have a (c : ℝ) (x : E) (y : f.ker) (η : c * Ä K (t * (1 + ε) ^ 2) y ≤ Ä Λ t x) :
      c * √t * Á K (t * (1 + ε) ^ 2) y ≤ exp 1 * ‖ξ‖ * Á Λ t x := by
    have := (Ť Λ e).le; have := ń Λ t x
    calc _ = (√t * í K (t * (1 + ε) ^ 2)) * (c * Ä K (t * (1 + ε) ^ 2) y) := by
          unfold Á; ring
      _ = (‖ξ‖ * (1 + ε) ^ finrank ℝ f.ker * í Λ t) * (c * Ä K (t * (1 + ε) ^ 2) y) := by rw [d]
      _ ≤ (‖ξ‖ * (1 + ε) ^ finrank ℝ f.ker * í Λ t) * Ä Λ t x := by gcongr
      _ = ‖ξ‖ * (1 + ε) ^ finrank ℝ f.ker * Á Λ t x := by unfold Á; ring
      _ ≤ _ := by gcongr
  have b {s : ℝ} (hs : 0 < s) (x : f.ker) : Ä K s x ≤ Ä Λ s (x : E) :=
    tsum_comp_le_tsum_of_inj (ö Λ hs (x : E)) (λ _ ↦ (Ü _).le)
      (i := λ z : K ↦ (⟨((z : f.ker) : E), z.2⟩ : Λ)) (λ _ _ h ↦ ý (ý (á (λ z : Λ ↦ (z : E)) h)))
  refine ⟨β, ?_, ?_⟩
  · unfold Ð; rw [← Ἐ, ← Ἐ]
    apply Ή _ (Ï _)
    simp only [ů]; refine Ċ λ n δ ↦ a _ _ _ ?_
    have W : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast î.2 (č.1 δ)
    have p : √t * ‖(n : ℝ) ^ k • α - (n : ℝ) ^ k • γ‖ ≤ ε := by
      rw [← ŵ, ĵ, Ā, abs_pow, j]
      have := ἂ ((inner ℝ ξ α : ℝ) : Ê)
      exact (by gcongr : √t * (|(n : ℝ)| ^ k * (Ĉ ((inner ℝ ξ α : ℝ) : Ê) / ‖ξ‖)) ≤
        √t * ((N : ℝ) ^ k * (Ĉ ((inner ℝ ξ α : ℝ) : Ê) / ‖ξ‖))).trans o
    have A : (n : ℝ) ^ k • γ - ((n : ℝ) ^ k • β : E) ∈ Λ := by
      rw [← ŵ, ← Int.cast_pow, ĭ]; exact Λ.smul_mem (n ^ k) P
    have R : Ä K (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • β) ≤ Ä Λ (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • γ) := by
      have S := ἵ Λ (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • β : E) ⟨_, A⟩
      rw [add_sub_cancel] at S; rw [S]; exact b (õ e (Ἑ (by linarith))) _
    refine (Ë R (Ü _).le).trans ?_
    unfold Ä; rw [← Ϝ]
    refine Summable.tsum_le_tsum (λ m ↦ ?_) ((ö Λ (õ e (Ἑ (by linarith))) _).mul_left _) (ö Λ e _)
    rw [← Ę]; apply ĥ.2
    let u := √t • ((n : ℝ) ^ k • α - (m : E)); let v := √t • ((n : ℝ) ^ k • γ - (m : E))
    have Z : ‖u - v‖ ≤ ε := by
      rw [show u - v = √t • ((n : ℝ) ^ k • α - (n : ℝ) ^ k • γ) by dsimp [u, v]; rw [← ŵ, sub_sub_sub_cancel_right],
        ĵ, Ā, İ (ϕ t)]; exact p
    have D : ‖u‖ ^ 2 ≤ 4 + ((1 + ε) * ‖v‖) ^ 2 := by
      have B : ‖u‖ ≤ ε + ‖v‖ := by linarith [show ‖u‖ ≤ ‖u - v‖ + ‖v‖ by simpa [Ϛ] using norm_add_le (u - v) v]
      by_cases ζ : ‖u‖ ≤ 2
      · nlinarith [Ĩ u, ą ((1 + ε) * ‖v‖)]
      · have V : ‖u‖ ≤ (1 + ε) * ‖v‖ := by nlinarith [Ó U (show 0 ≤ ‖u‖ - 1 - ε by linarith), Ë B (show 0 ≤ 1 + ε by linarith)]
        nlinarith [ą ((1 + ε) * ‖v‖ - ‖u‖), Ĩ u]
    have J : ‖u‖ ^ 2 = t * ‖(n : ℝ) ^ k • α - (m : E)‖ ^ 2 := by
      dsimp [u]; rw [ĵ, Ā, İ (ϕ t), Ć, ἠ e.le]
    have L : ((1 + ε) * ‖v‖) ^ 2 = t * (1 + ε) ^ 2 * ‖(n : ℝ) ^ k • γ - (m : E)‖ ^ 2 := by
      dsimp [v]; rw [ĵ, Ā, İ (ϕ t), Ć, Ć, ἠ e.le]; ring
    rw [J, L] at D; nlinarith [Ó Ą.le (Ϧ.2 D)]
  · have q := (Ἲ K e (show t ≤ t * (1 + ε) ^ 2 by nlinarith [Ó e.le U, Ó e.le (ą ε)]) 0).trans (b e 0)
    simpa [one_mul] using a 1 0 0 (by simpa [one_mul, 𝒲] using q)
lemma ᾦ (Λ : É ℤ E) (t : ℝ) (k : ℕ) (α : E)
    (a : ℤ) (f : a ≠ 0) (H N : ℕ) {K : ℝ} (b : |(a : ℝ)| * H ≤ N) (g : 1 ≤ K) (c : (N : ℝ) ≤ 2 * K * H) :
    Ð Λ t k ((a : ℝ) ^ k • α) H ≤ 2 * K * Ð Λ t k α N := by
  have h := Ᾱ (λ n ↦ Á Λ t ((n : ℝ) ^ k • α))
    (λ _ ↦ ń Λ t _) a f H N b
  have d (n : ℤ) : ((a * n : ℤ) : ℝ) ^ k • α = (n : ℝ) ^ k • ((a : ℝ) ^ k • α) := by rw [Ų, Ć, ἥ, Ķ]
  simp only [d] at h
  have e : (2 * (H : ℝ) + 1) * Ð Λ t k ((a : ℝ) ^ k • α) H ≤ (2 * (N : ℝ) + 1) * Ð Λ t k α N := by
    unfold Ð; simp only [Ϗ, Ħ, ė, ϙ, ű]
    rwa [ἐ _ (by positivity), ἐ _ (by positivity)]
  nlinarith [Ú (show 2 * (N : ℝ) + 1 ≤ 2 * K * (2 * H + 1) by nlinarith) (ϸ Λ t k α N),
    show (0 : ℝ) < 2 * H + 1 by positivity]
lemma ῂ (Λ : É ℤ E) (t : ℝ) (j N : ℕ) (α : E) :
    Á Λ t 0 ≤ (2 * (N : ℝ) + 1) * Ð Λ t (j + 1) α N := by
  have h := Finset.single_le_sum (f := λ n : ℤ ↦ Á Λ t ((n : ℝ) ^ (j + 1) • α))
    (λ _ _ ↦ ń Λ t _) (by simp : (0 : ℤ) ∈ ë (-(N : ℤ)) (N : ℤ))
  simp only [Α, zero_pow (ὗ j), zero_smul] at h
  unfold Ð; simp only [Ϗ, Ħ, ė, ϙ, ű]
  rwa [ἐ _ (by positivity)]
lemma ᾡ (Λ : É ℤ E) (t : ℝ) (α : E) (j N : ℕ) {D B : ℝ}
    (k : 0 < D) (o : 0 ≤ B) (b : 1 ≤ D * Ð Λ t (j + 1) α N)
    (g : 2 * D * Á Λ t 0 < 2 * (N : ℝ) + 1) (a : 2 * D * B < 1) :
    ∃ n : ℤ, n ≠ 0 ∧ |n| ≤ (N : ℤ) ∧ B < Á Λ t ((n : ℝ) ^ (j + 1) • α) := by
  classical
  by_contra! c
  let s := ë (-(N : ℤ)) (N : ℤ); let f := λ n : ℤ ↦ Á Λ t ((n : ℝ) ^ (j + 1) • α)
  have e : (∑ n ∈ s, f n) ≤ Á Λ t 0 + (2 * (N : ℝ) + 1) * B := by
    have h (n : ℤ) (m : n ∈ s) : f n ≤ (if n = 0 then Á Λ t 0 else 0) + B := by
      by_cases d : n = 0
      · subst d; simp only [f, Α, zero_pow (ὗ j), zero_smul, Ρ]; linarith
      · simp only [d, ἧ, đ]; exact c n d (î.2 (č.1 m))
    have i := Ċ h
    have d : (0 : ℤ) ∈ s := by simp [s]
    simp only [ώ, Finset.sum_ite_eq', d, Ρ, œ, ħ,
      s, Ϗ, Ħ, ė, ϙ, ű] at i
    exact i
  have l : (2 * (N : ℝ) + 1) * Ð Λ t (j + 1) α N = ∑ n ∈ s, f n := by
    unfold Ð; change (2 * (N : ℝ) + 1) * ((∑ n ∈ s, f n) / (s.card : ℝ)) = _
    simp only [s, Ϗ, Ħ, ė, ϙ, ű]
    rw [ἐ _ (by positivity)]
  nlinarith [Ë b (show 0 ≤ 2 * (N : ℝ) + 1 by positivity),
    Ë e k.le, ἀ a (show 0 < 2 * (N : ℝ) + 1 by positivity)]
end
section
variable (ι : Type*) [ù ι]
def Ĕ : É ℤ (ĕ ℝ ι) :=
  span ℤ (range (Ź ι ℝ).toBasis)
instance 𝓛 : Þ (Ĕ ι) :=
  inferInstanceAs (Þ (span ℤ (range (Ź ι ℝ).toBasis)))
instance 𝓠 : å ℝ (Ĕ ι) :=
  inferInstanceAs (å ℝ (span ℤ (range (Ź ι ℝ).toBasis)))
lemma Ÿ (x : ĕ ℝ ι) : x ∈ Ĕ ι ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
  change x ∈ span ℤ (range (Ź ι ℝ).toBasis) ↔ _
  rw [(Ź ι ℝ).toBasis.mem_span_iff_repr_mem ℤ x]; simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]; rfl
def ἁ (z : ι → ℤ) : Ĕ ι :=
  ⟨WithLp.toLp 2 (λ i ↦ (z i : ℝ)), (Ÿ ι _).2 (λ i ↦ ⟨z i, rfl⟩)⟩
@[simp] lemma ῇ (z : ι → ℤ) (i : ι) : (ἁ ι z : ĕ ℝ ι) i = (z i : ℝ) := rfl
def Ἷ : (ι → ℤ) ≃ Ĕ ι :=
  Ἁ (ἁ ι)
    ⟨λ _ _ h ↦ funext λ i ↦ ŭ (α := ℝ) (á (λ x : Ĕ ι ↦ (x : ĕ ℝ ι) i) h),
      λ x ↦ by choose z a using (Ÿ ι (x : ĕ ℝ ι)).1 x.2; exact ⟨z, ý (by ext i; exact a i)⟩⟩
lemma ᾥ : Æ (Ĕ ι) = Ĕ ι := by
  ext x; rw [ŧ, Ÿ]; constructor
  · intro c i
    have d : Ź ι ℝ i ∈ Ĕ ι := ὁ ⟨i, rfl⟩
    obtain ⟨n, g⟩ := c _ d
    exact ⟨n, by simpa only [EuclideanSpace.inner_basisFun_real] using g.symm⟩
  · intro c y h; choose a e using c; choose b f using (Ÿ ι y).1 h
    refine ⟨∑ i, a i * b i, ?_⟩; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Int.cast_sum, Ų, e, f]
    exact ċ rfl λ _ _ ↦ by ring
end
lemma ᾐ (D : Ń ℤ)
    (q : ℤ → ℕ) (p : ℤ → ℤ) {H K Q : ℕ} {α ε ρ : ℝ}
    (𝓸 : 0 < H) (𝓱 : 0 < K) (𝓩 : 0 < Q) (𝓴 : 0 < ρ) (𝓨 : 0 ≤ ε)
    (𝓥 : 4 ≤ ρ * Q) (𝓲 : 4 ≤ ρ * H) (σ : 16 * ((Q : ℝ) * ε) ≤ ρ) (δ : (Q : ℝ) * ε ≤ 1)
    (P : (K : ℝ) * (ρ * H) ≤ D.card) (𝓪 : ∀ h ∈ D, |h| ≤ (H : ℤ))
    (𝓶 : ∀ h ∈ D, 0 < q h ∧ q h ≤ K) (o : ∀ h ∈ D, |(q h : ℝ) * ((h : ℝ) * α) - p h| ≤ ε) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Q * K ∧ ∃ m : ℤ, |(r : ℝ) * α - m| ≤ 24 * Q * ε / (ρ * H) := by
  obtain ⟨S, W, 𝓵⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (λ h w ↦ č.2 (𝓶 h w)) ⟨1, č.2 ⟨ú, 𝓱⟩⟩ (by simpa [ħ] using P)
  let E := D.filter (λ h ↦ q h = S)
  have J : E ⊆ D := Ὸ _ _
  have Y : 0 < S ∧ S ≤ K := č.1 W
  have l (h : ℤ) (w : h ∈ E) : |(h : ℝ) * ((S : ℝ) * α) - p h| ≤ ε := by
    have 𝓭 := o h (J w); rw [(ģ.1 w).2, mul_left_comm] at 𝓭; exact 𝓭
  have s : (0 : ℤ) < Q := by exact_mod_cast 𝓩
  have ι : (0 : ℝ) < Q := Ė.2 𝓩
  let B := ë (0 : ℤ) ((2 * H / Q : ℕ) : ℤ)
  have N : ∀ h ∈ E, (h + (H : ℤ)) / (Q : ℤ) ∈ B := λ h w ↦ by
    have := î.1 (𝓪 h (J w))
    exact č.2 ⟨Int.ediv_nonneg (by omega) s.le, by exact_mod_cast Int.ediv_le_ediv s (show h + (H : ℤ) ≤ ((2 * H : ℕ) : ℤ) by omega)⟩
  have t : B.card < E.card := by
    have e : ((2 * H / Q : ℕ) : ℝ) ≤ (2 * H : ℝ) / Q := (ø ι).2 (by exact_mod_cast 𝒦 (2 * H) Q)
    have i : (2 * H : ℝ) / Q ≤ ρ * H / 2 := (ę ι).2 (by nlinarith [Ú 𝓥 (Ï (α := ℝ) H)])
    have 𝓷 : ((2 * H / Q + 1 : ℕ) : ℝ) < E.card := by push_cast; linarith
    rw [show B.card = 2 * H / Q + 1 by simp only [B, Int.card_Icc, Ş, ← Nat.cast_succ, Ἂ]]
    exact_mod_cast 𝓷
  obtain ⟨x, 𝓬, y, 𝓮, 𝓦, 𝓤⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to t N
  have V : |x - y| < (Q : ℤ) := by
    have := 𝓓 (x + (H : ℤ)) (by omega : (Q : ℤ) ≠ 0); have := 𝓓 (y + (H : ℤ)) (by omega : (Q : ℤ) ≠ 0)
    have := 𝒴 (x + (H : ℤ)) s; have := 𝒴 (y + (H : ℤ)) s
    have e := ῳ (x + (H : ℤ)) (Q : ℤ); have := ῳ (y + (H : ℤ)) (Q : ℤ)
    rw [𝓤] at e; rw [ş]; constructor <;> omega
  obtain ⟨κ, ψ, μ, 𝓧, 𝓳, χ⟩ : ∃ a ∈ E, ∃ b ∈ E, a < b ∧ b - a < (Q : ℤ) := by
    have := ş.1 V
    rcases lt_or_gt_of_ne 𝓦 with h | h
    · exact ⟨x, 𝓬, y, 𝓮, h, by omega⟩
    · exact ⟨y, 𝓮, x, 𝓬, h, by omega⟩
  let c := (μ - κ).toNat; let m := p μ - p κ
  have j : (c : ℤ) = μ - κ := Ὂ (by omega)
  have f : 0 < c := by omega
  have F : c ≤ Q := by omega
  have ζ : (c : ℝ) * ε ≤ Q * ε := Ú (ί.2 F) 𝓨
  let θ : ℝ := (c : ℝ) * ((S : ℝ) * α) - m
  have φ : |θ| ≤ 2 * ε := by
    have e := î.1 (l κ ψ); have i := î.1 (l μ 𝓧)
    dsimp [θ, m]; rw [show (c : ℝ) = (μ : ℝ) - κ by exact_mod_cast j, ὰ, î]; constructor <;> nlinarith only [e.1, e.2, i.1, i.2]
  have n : |θ| ≤ 24 * ((c : ℝ) * ε) / (ρ * H) := by
    by_cases R : θ = 0
    · rw [R, abs_zero]; positivity
    have k : 0 < |θ| := abs_pos.2 R
    have d (A : Ń ℤ) {L : ℝ} (hL : 0 ≤ L) (hd : ∀ a ∈ A, ∀ b ∈ A, |(a : ℝ) - b| ≤ L) : (A.card : ℝ) ≤ L + 1 := by
      rcases A.eq_empty_or_nonempty with rfl | hA
      · simp; linarith
      have 𝓰 := Int.card_Icc_of_le (A.min' hA) (A.max' hA) (le_trans (A.min'_le_max' hA) (by omega))
      have G : (A.card : ℤ) ≤ A.max' hA + 1 - A.min' hA := by
        exact_mod_cast 𝓰 ▸ (show (A.card : ℤ) ≤ (ë (A.min' hA) (A.max' hA)).card by
          exact_mod_cast Ὀ (λ a ξ ↦ č.2 ⟨A.min'_le a ξ, A.le_max' a ξ⟩))
      linarith [(î.1 (hd _ (A.max'_mem hA) _ (A.min'_mem hA))).2, show (A.card : ℝ) ≤ (A.max' hA : ℝ) + 1 - A.min' hA by exact_mod_cast G]
    let M : ℤ := if 0 < θ then 1 else -1
    let g (h : ℤ) : ℤ := M * ((c : ℤ) * p h - h * m)
    have T (h : ℤ) (w : h ∈ E) : |(h : ℝ) * |θ| - g h| ≤ (c : ℝ) * ε := by
      have e : |(h : ℝ) * θ - ((c : ℤ) * p h - h * m : ℤ)| ≤ (c : ℝ) * ε := by
        rw [show (h : ℝ) * θ - ((c : ℤ) * p h - h * m : ℤ) = (c : ℝ) * ((h : ℝ) * ((S : ℝ) * α) - p h) by dsimp [θ]; push_cast; ring,
          ī, İ (Ï c)]
        exact Ë (l h w) (Ï c)
      by_cases O : 0 < θ
      · simp only [g, M, š O, Ē, ĳ O]; exact e
      · simp only [g, M, ŷ O, neg_one_mul, Ἓ, abs_of_neg (ὦ (Ζ O) R), mul_neg, neg_sub_neg]
        rwa [abs_sub_comm]
    have 𝓫 : ((E.image g).card : ℝ) ≤ 2 * H * |θ| + 2 * ((c : ℝ) * ε) + 1 := by
      refine d _ (by positivity) λ a ξ b 𝓯 ↦ ?_
      obtain ⟨u, Z, rfl⟩ := į.1 ξ; obtain ⟨v, U, rfl⟩ := į.1 𝓯
      have β (z : ℤ) (ν : z ∈ E) : |(g z : ℝ)| ≤ H * |θ| + (c : ℝ) * ε := by
        have e := î.1 (show |(z : ℝ)| ≤ H by exact_mod_cast 𝓪 z (J ν)); have i := î.1 (T z ν)
        rw [î]; constructor <;> nlinarith only [Ú e.1 k.le, Ú e.2 k.le, i.1, i.2]
      have e := î.1 (β u Z); have i := î.1 (β v U); rw [î]; constructor <;> linarith
    have η (a : ℤ) : ((E.filter (λ h ↦ g h = a)).card : ℝ) ≤ 2 * ((c : ℝ) * ε) / |θ| + 1 := by
      refine d _ (by positivity) λ u Z v U ↦ ?_
      obtain ⟨Z, ω⟩ := ģ.1 Z; obtain ⟨U, 𝓣⟩ := ģ.1 U
      have e := î.1 (T u Z); have i := î.1 (T v U); rw [ω] at e; rw [𝓣] at i
      rw [ø k, ← ĳ k, ← ī, î]; constructor <;> nlinarith only [e.1, e.2, i.1, i.2]
    have τ : (E.card : ℝ) ≤ (2 * H * |θ| + 2 * ((c : ℝ) * ε) + 1) * (2 * ((c : ℝ) * ε) / |θ| + 1) := by
      calc (E.card : ℝ) = ∑ a ∈ E.image g, ((E.filter (λ h ↦ g h = a)).card : ℝ) := by
            exact_mod_cast Finset.card_eq_sum_card_fiberwise (λ z ν ↦ į.2 ⟨z, ν, rfl⟩)
        _ ≤ ∑ _a ∈ E.image g, (2 * ((c : ℝ) * ε) / |θ| + 1) := Ċ λ a _ ↦ η a
        _ = ((E.image g).card : ℝ) * (2 * ((c : ℝ) * ε) / |θ| + 1) := by simp only [œ, ħ]
        _ ≤ _ := by gcongr
    have G : ρ * H ≤ (2 * H * |θ| + 3) * (2 * ((c : ℝ) * ε) / |θ| + 1) :=
      𝓵.trans (τ.trans (Ú (by linarith only [ζ, δ]) (by positivity)))
    have O := Ú G k.le
    rw [show ((2 * H * |θ| + 3) * (2 * ((c : ℝ) * ε) / |θ| + 1)) * |θ| =
      4 * H * |θ| * ((c : ℝ) * ε) + 2 * H * |θ| ^ 2 + 6 * ((c : ℝ) * ε) + 3 * |θ| by field_simp; ring] at O
    have γ : |θ| ≤ 2 * ((c : ℝ) * ε) := φ.trans (by nlinarith [Ú (show (1 : ℝ) ≤ c by exact_mod_cast f) 𝓨])
    apply (ø (õ 𝓴 (Ė.2 𝓸))).2
    nlinarith only [O, γ, Ë γ (show 0 ≤ 2 * H * |θ| by positivity),
      Ú (show 16 * ((c : ℝ) * ε) ≤ ρ by linarith) (show 0 ≤ H * |θ| by positivity)]
  refine ⟨c * S, ı f Y.1, Nat.mul_le_mul F Y.2, m, ?_⟩
  simpa [θ, ė, ś] using n.trans (by gcongr)
section
open MeasureTheory Module Filter
variable {E : Type*} [Į E] [Ő ℝ E]
def Ù (ξ x : E) : ℂ := Ì ((inner ℝ ξ x : ℝ) : Ê)
lemma Ϻ (ξ x : E) : Ù ξ x = ὸ (2 * π * Complex.I * (inner ℝ ξ x : ℝ)) := by
  simpa [Ù, Ì, fourier_apply, one_zsmul, ά, ὑ, mul_one, div_one] using
    (fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := inner ℝ ξ x))
def ŉ (k : ℕ) (α : E) (N : ℕ) (ξ : E) : ℂ :=
  (∑ n ∈ ë (-(N : ℤ)) (N : ℤ), Ù ξ ((n : ℝ) ^ k • α)) / ((ë (-(N : ℤ)) (N : ℤ)).card : ℂ)
variable [Ģ ℝ E] [Ŕ E] [Ř E] (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
lemma Ά (S : Set E) (x : MeasurableSet S) (l : Bornology.IsBounded S)
    (i : IsAddFundamentalDomain Λ S volume) {t : ℝ} (h : 0 < t) (ξ : E) (z : ξ ∈ Æ Λ) :
    (∫ y in S, Ù (-ξ) y * (Ä Λ t y : ℂ)) =
      ((((√t) ^ finrank ℝ E)⁻¹ * exp (-π / t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨R, w, f⟩ := l.exists_pos_norm_le
  let g (y : E) : ℂ := Ù (-ξ) y * (exp (-π * t * ‖y‖ ^ 2) : ℂ)
  let C (m : Λ) : ℝ := exp (π * t * R ^ 2) * exp (-π * (t / 2) * ‖(0 : E) - m‖ ^ 2)
  have o : Ğ C := (ö Λ (half_pos h) 0).mul_left _
  have c (y : E) : (∑' m : Λ, g (y - m)) = Ù (-ξ) y * (Ä Λ t y : ℂ) := by
    have b (m : Λ) : Ù (-ξ) (y - m) = Ù (-ξ) y := by
      obtain ⟨k, u⟩ := (ŧ Λ (-ξ)).1 ((Æ Λ).neg_mem z) m m.2
      have r : (((k : ℝ) : Ê)) = 0 := (Ῐ (p := (1 : ℝ))).2 ⟨k, by simp⟩
      simp only [Ù, ὣ, u, AddCircle.coe_sub, r, Ş]
    simp only [g, b]; rw [Ϝ, ← 𝒪]; rfl
  have s : (∫ y in S, Ù (-ξ) y * (Ä Λ t y : ℂ)) = ∫ y, g y := by
    let : VAddInvariantMeasure Λ E volume := inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup E volume)
    let : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using l.measure_lt_top⟩
    simp_rw [← c]
    have e : ∀ m : Λ, ∀ᵐ y ∂volume.restrict S, ‖g (y - m)‖ ≤ C m := λ m ↦ by
      filter_upwards [ae_restrict_mem x] with y hy
      simp only [g, C, ŀ, Ù, ſ, Ē, ϒ, Ā, ĳ (Ü _), ğ, Đ]
      exact Ἵ t R h.le w.le y m (f y hy)
    have d : Continuous g := (by unfold Ù Ì; fun_prop : Continuous (Ù (-ξ))).mul (by fun_prop)
    have a : (∫ y in S, ∑' m : Λ, g (y - m)) = ∑' m : Λ, ∫ y in S, g (y - m) :=
      (hasSum_integral_of_dominated_convergence (λ m _ ↦ C m)
        (λ m ↦ (d.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
        e (Eventually.of_forall λ _ ↦ o) (integrable_const _)
        (by filter_upwards [ae_all_iff.2 e] with y hy; exact (o.of_norm_bounded hy).hasSum)).tsum_eq.symm
    rw [a]
    have n : Integrable g := by
      convert GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (show 0 < ((π * t : ℝ) : ℂ).re by simpa using õ Ą h) (2 * π * Complex.I) (-ξ) using 1
      ext y; dsimp only [g]; rw [Ϻ, Complex.exp_add]; push_cast; rw [Ķ]; simp [neg_mul]
    simpa [Submodule.vadd_def, vadd_eq_add, Submodule.coe_neg, Ὠ, Ἡ] using (i.integral_eq_tsum' g n).symm
  rw [s]
  have q := fourier_gaussian_innerProductSpace (show 0 < ((π * t : ℝ) : ℂ).re by simpa using õ Ą h) ξ
  have j : ((π : ℂ) / ((π * t : ℝ) : ℂ)) ^ ((finrank ℝ E : ℂ) / 2) = (((√t) ^ finrank ℝ E)⁻¹ : ℝ) := by
    rw [show (π : ℂ) / ((π * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) by push_cast; field_simp,
      ← ῦ, ← Complex.ofReal_ofNat, ← 𝒰, ← Complex.ofReal_cpow (ϥ.2 h.le), Real.inv_rpow h.le]
    congr 2; rw [show (finrank ℝ E : ℝ) / 2 = (1 / 2 : ℝ) * finrank ℝ E by ring, Real.rpow_mul_natCast h.le, Real.sqrt_eq_rpow]
  rw [j] at q
  calc (∫ y, g y) = 𝓕 (λ v : E ↦ ὸ (-((π * t : ℝ) : ℂ) * ‖v‖ ^ 2)) ξ := by
        simp only [Real.fourier_eq', ŗ, g, Ϻ, inner_neg_left]; congr 1; ext y
        rw [𝓒 y ξ]; push_cast; congr 2 <;> ring
    _ = _ := q
    _ = _ := by push_cast; congr 2; field_simp
lemma Ϭ {t : ℝ} (B : 0 < t) (x : E) :
    (Á Λ t x : ℂ) =
      ∑' ξ : Æ Λ, (exp (-π / t * ‖(ξ : E)‖ ^ 2) : ℂ) * Ù (ξ : E) x := by
  classical
  let b := ό ℤ Λ
  let c := b.ofZLatticeBasis ℝ Λ
  let q := Ὰ (innerₗ E) ύ c
  have s : Æ Λ = span ℤ (range q) := by
    simpa [Æ, q, c, Basis.ofZLatticeBasis_span] using
      ᾅ (R := ℤ) (innerₗ E) ύ c
  let d (n : _ → ℤ) : E := q.equivFun.symm (λ i ↦ (n i : ℝ))
  have e (n) : d n ∈ Æ Λ := by
    rw [s, q.mem_span_iff_repr_mem ℤ]; intro i
    exact ⟨n i, (Ŵ (q.equivFun.apply_symm_apply (λ j ↦ (n j : ℝ))) i).symm⟩
  let dp_equiv : (_ → ℤ) ≃ Æ Λ := Ἁ (λ n ↦ ⟨d n, e n⟩)
    ⟨λ n m h ↦ by
      have N := á q.equivFun (á Subtype.val h); simp only [d, ἶ] at N
      ext i; exact ŭ (Ŵ N i),
     λ ξ ↦ by
      choose n M using (q.mem_span_iff_repr_mem ℤ (ξ : E)).1 (s.le ξ.2)
      refine ⟨n, ý (q.equivFun.injective ?_)⟩; ext i
      change q.equivFun (q.equivFun.symm (λ j ↦ (n j : ℝ))) i = _; rw [ἶ]; exact M i⟩
  have f (n) : ((dp_equiv n : Æ Λ) : E) = d n := rfl
  have l (n) (y : _ → ℝ) : Ù (d n) (c.equivFun.symm y) = UnitAddTorus.mFourier n (λ i ↦ (y i : Ŀ)) := by
    have L : inner ℝ (d n) (c.equivFun.symm y) = ∑ i, (n i : ℝ) * y i := by
      rw [Basis.equivFun_symm_apply, inner_sum]; refine ċ rfl λ i _ ↦ ?_
      have P := Ŵ (q.equivFun.apply_symm_apply (λ j ↦ (n j : ℝ))) i
      have O : inner ℝ (d n) (c i) = (n i : ℝ) := by simpa only [Basis.equivFun_apply, q, d, LinearMap.BilinForm.dualBasis_repr_apply, innerₗ_apply_apply] using P
      rw [Ž, O, Ķ]
    rw [Ϻ, L]
    simp only [𝒱, ů, Complex.exp_sum, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    exact 𝒽 rfl λ i _ ↦ by push_cast; congr 1; ring
  have D (y : _ → ℝ) (n : _ → ℤ) : Ä Λ t (c.equivFun.symm (λ i ↦ y i + (n i : ℝ))) = Ä Λ t (c.equivFun.symm y) := by
    change Ä Λ t (c.equivFun.symm (y + λ i ↦ (n i : ℝ))) = _
    have J : c.equivFun.symm (λ i ↦ (n i : ℝ)) = (b.equivFun.symm n : E) := c.equivFun.injective (by
      ext i; rw [ἶ]; change (n i : ℝ) = c.repr (b.equivFun.symm n : E) i
      rw [Basis.ofZLatticeBasis_repr_apply]; exact (á (λ z : ℤ ↦ (z : ℝ)) (Ŵ (b.equivFun.apply_symm_apply n) i)).symm)
    rw [ĺ, J]; exact ἵ Λ t _ _
  let k (u : UnitAddTorus _) : ℂ := (Ä Λ t (c.equivFun.symm (λ i ↦ (AddCircle.equivIoc 1 0 (u i)).val)) : ℂ)
  have a (y : _ → ℝ) : k (λ i ↦ (y i : Ŀ)) = (Ä Λ t (c.equivFun.symm y) : ℂ) := by
    let z := λ i ↦ (AddCircle.equivIoc 1 0 (y i : Ŀ)).val
    choose n M using λ i ↦ (Ῐ (p := (1 : ℝ))).1 (show ((z i - y i : ℝ) : Ŀ) = 0 by simp [z])
    have S : z = λ i ↦ y i + (n i : ℝ) := funext λ i ↦ by
      have U : (n i : ℝ) = z i - y i := by simpa [ϣ, mul_one] using M i
      linarith
    change (Ä Λ t (c.equivFun.symm z) : ℂ) = _; rw [S, D]
  let F : C(UnitAddTorus _, ℂ) := ⟨k, (IsOpenQuotientMap.piMap (λ _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap.continuous_iff.2
    (by convert (Complex.continuous_ofReal.comp ((ᾶ Λ B).comp c.equivFunL.symm.continuous)) using 1; funext y; exact a y)⟩
  have o (n) : UnitAddTorus.mFourierCoeff F n = ((í Λ t)⁻¹ * exp (-π / t * ‖d n‖ ^ 2) : ℝ) := by
    have v : (covolume Λ : ℂ) ≠ 0 := by exact_mod_cast (ź Λ volume).ne'
    have H : (((√t) ^ finrank ℝ E : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero (finrank ℝ E) (Β.2 B).ne'
    apply 𝓉 v
    have w : Š ŝ (λ _ : ϰ ℤ Λ ↦ Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
        Š ŝ (λ _ ↦ Τ (0 : ℝ) 1) :=
      (Measure.ae_eq_set_pi (μ := λ _ : ϰ ℤ Λ ↦ (volume : Measure ℝ)) (λ _ _ ↦ Ico_ae_eq_Ioc)).symm
    have K : UnitAddTorus.mFourierCoeff F n = ∫ y in Š ŝ (λ _ ↦ Τ (0 : ℝ) 1),
        Ù (-d n) (c.equivFun.symm y) * (Ä Λ t (c.equivFun.symm y) : ℂ) := by
      rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (λ _ ↦ 0)]; simp only [đ, ŗ]
      rw [show {y | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1} = Š ŝ (λ _ ↦ Set.Ioc (0 : ℝ) 1) by ext; simp, setIntegral_congr_set w]
      refine integral_congr_ae (Eventually.of_forall λ y ↦ ?_)
      have G : d (-n) = -d n := by simp only [d, Pi.neg_apply, Ἓ]; change q.equivFun.symm (-(λ i ↦ (n i : ℝ))) = _; exact map_neg _ _
      change UnitAddTorus.mFourier (-n) (λ i ↦ (y i : Ŀ)) * k (λ i ↦ (y i : Ŀ)) = _
      rw [a, ← l (-n) y, G]
    rw [K, ῐ Λ b (λ y ↦ Ù (-d n) y * (Ä Λ t y : ℂ)),
      Ά Λ (Ũ c) (ZSpan.fundamentalDomain_measurableSet c)
        (ZSpan.fundamentalDomain_isBounded c) (ἴ b volume) B (d n) (e n),
      í]
    push_cast; field_simp
  have g : Ğ (UnitAddTorus.mFourierCoeff F) := by
    have Q : Ğ (λ n ↦ exp (-π / t * ‖d n‖ ^ 2)) := by
      simpa [Function.comp_def, zero_sub, Đ, f, Ă] using
        (ö (Æ Λ) (Ł.2 B) 0).comp_injective dp_equiv.injective
    change Ğ (λ n ↦ UnitAddTorus.mFourierCoeff F n); simp_rw [o]
    exact Complex.summable_ofReal.2 (Q.mul_left _)
  have r := UnitAddTorus.hasSum_mFourier_series_apply_of_summable g (λ i ↦ (c.equivFun x i : Ŀ))
  have A : (í Λ t : ℂ) ≠ 0 := by exact_mod_cast (Ť Λ B).ne'
  have T : HasSum (λ n ↦ (exp (-π / t * ‖d n‖ ^ 2) : ℂ) * Ù (d n) x) (Á Λ t x : ℂ) := by
    convert! r.mul_left (í Λ t : ℂ) using 1
    · funext n; simp only [ŗ]; rw [o, ← l n (c.equivFun x), ῄ]; push_cast; field_simp
    · change _ = (í Λ t : ℂ) * k (λ i ↦ (c.equivFun x i : Ŀ))
      rw [a, ῄ]; simp [Á]
  rw [← T.tsum_eq]
  simpa only [f] using dp_equiv.tsum_eq (λ ξ : Æ Λ ↦ (exp (-π / t * ‖(ξ : E)‖ ^ 2) : ℂ) * Ù (ξ : E) x)
lemma Ļ {t : ℝ} (a : 0 < t) :
    Á Λ t 0 = Ä (Æ Λ) t⁻¹ 0 := by
  apply Complex.ofReal_injective; rw [Ϭ Λ a]
  simp [Ù, Ä, 𝒪, zero_sub, Ă]
lemma ἲ {t : ℝ} (c : 0 < t) :
    Ä Λ (t / 4) 0 ≤ (2 : ℝ) ^ finrank ℝ E * Ä Λ t 0 := by
  have a : Á Λ (t / 4) 0 ≤ Á Λ t 0 := by
    rw [Ļ Λ (by positivity), Ļ Λ c]
    exact Ἲ (Æ Λ) (Ł.2 c) ((inv_le_inv₀ c (by positivity)).2 (by linarith)) 0
  have b : í Λ (t / 4) = í Λ t / (2 : ℝ) ^ finrank ℝ E := by
    unfold í; rw [Real.sqrt_div c.le, show √4 = 2 by norm_num, div_pow]; ring
  change í Λ (t / 4) * Ä Λ (t / 4) 0 ≤ í Λ t * Ä Λ t 0 at a
  rw [b, div_mul_eq_mul_div, ę (by positivity)] at a
  nlinarith [Ť Λ c]
lemma ᾣ {t R : ℝ} (d : 0 < t) (i : 0 ≤ R) (x : E) (e : ∀ m : Λ, R ≤ ‖x - (m : E)‖) :
    Á Λ t x ≤ exp (-π * t * R ^ 2 / 2) * (2 : ℝ) ^ finrank ℝ E * Á Λ t 0 := by
  have f : Ä Λ (t / 4) x ≤ Ä Λ (t / 4) 0 := by
    apply (ὀ (Ť Λ (by positivity : 0 < t / 4))).1
    change Á Λ (t / 4) x ≤ Á Λ (t / 4) 0
    have b : 0 < t / 4 := by positivity
    have g : Ğ (λ ξ : Æ Λ ↦ ‖(exp (-π / (t / 4) * ‖(ξ : E)‖ ^ 2) : ℂ) * Ù (ξ : E) x‖) := by
      simpa only [ŀ, Ù, ſ, ç, ϒ, Ā, ĳ (Ü _), ğ, Đ, Ă] using
        ö (Æ Λ) (Ł.2 b) 0
    calc Á Λ (t / 4) x = ‖(Á Λ (t / 4) x : ℂ)‖ := by
          simp [İ (ń Λ _ _)]
      _ = ‖∑' ξ : Æ Λ, (exp (-π / (t / 4) * ‖(ξ : E)‖ ^ 2) : ℂ) * Ù (ξ : E) x‖ := by
          rw [Ϭ Λ b]
      _ ≤ ∑' ξ : Æ Λ, ‖(exp (-π / (t / 4) * ‖(ξ : E)‖ ^ 2) : ℂ) * Ù (ξ : E) x‖ := norm_tsum_le_tsum_norm g
      _ = Á Λ (t / 4) 0 := by
          rw [Ļ Λ b]
          simp only [ŀ, Ù, ſ, ç, ϒ, Ā, ĳ (Ü _), Ä, ğ, Đ, Ă]
  have h (m : Λ) : exp (-π * t * ‖x - (m : E)‖ ^ 2) ≤ exp (-π * t * R ^ 2 / 2) * exp (-π * (t / 4) * ‖x - (m : E)‖ ^ 2) := by
    rw [← Ę]; apply ĥ.2
    nlinarith [Ó (Ó Ą.le d.le) (Ϧ.2 (ü i (e m) 2)),
      Ó (Ó Ą.le d.le) (ą ‖x - (m : E)‖)]
  have a := (ö Λ d x).tsum_le_tsum h ((ö Λ (by positivity : 0 < t / 4) x).mul_left _)
  rw [Ϝ] at a
  have c : Ä Λ t x ≤ exp (-π * t * R ^ 2 / 2) * ((2 : ℝ) ^ finrank ℝ E * Ä Λ t 0) :=
    a.trans (Ë (f.trans (ἲ Λ d)) (Ü _).le)
  have j := Ë c (Ť Λ d).le
  unfold Á; linarith
lemma Ţ {t : ℝ} (a : 0 < t) : 1 ≤ Á Λ t 0 := by
  rw [Ļ Λ a]
  simpa [Ä] using (ö (Æ Λ) (Ł.2 a) 0).le_tsum (0 : Æ Λ) (λ _ _ ↦ (Ü _).le)
end
def Î (d : ℕ) (A : ℝ) : ℝ := 4 * ((d : ℝ) + log A + 1)
lemma ņ (d : ℕ) {A : ℝ} (a : 1 ≤ A) : 0 < Î d A := by
  have := Č a; unfold Î; positivity
lemma ᾇ {E : Type*} [Į E] [Ő ℝ E]
    [Ģ ℝ E] [Ŕ E] [Ř E] (Λ : É ℤ E) [Þ Λ]
    [å ℝ Λ] {t : ℝ} (e : 0 < t) (k : ℕ) (α : E) (N : ℕ) (y : Ð Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ Æ Λ ∧ ξ ≠ 0 ∧
      ‖ξ‖ ≤ √t * Î (finrank ℝ E) (Á Λ t 0) ∧
      (8 * Á Λ t 0)⁻¹ < ‖ŉ k α N ξ‖ := by
  classical
  let A := Á Λ t 0
  have q : 1 ≤ A := Ţ Λ e
  let R := √t * Î (finrank ℝ E) A
  have T : 0 ≤ R := Ó (ϕ _) (ņ _ q).le
  let w (ξ : Æ Λ) : ℝ := exp (-π / t * ‖(ξ : E)‖ ^ 2)
  let c (ξ : Æ Λ) : ℂ := ŉ k α N (ξ : E)
  have o : Ğ w := by simpa only [w, ğ, Đ, Ă] using ö (Æ Λ) (Ł.2 e) 0
  have F : (∑' ξ, w ξ) = A := by rw [show A = Ä (Æ Λ) t⁻¹ 0 from Ļ Λ e]; simp only [w, Ä, ğ, Đ, Ă]
  have d : exp (-π / t * R ^ 2 / 2) * (2 : ℝ) ^ finrank ℝ E * A ≤ 1 / 4 := by
    rw [show -π / t * R ^ 2 / 2 = -π * (Î (finrank ℝ E) A) ^ 2 / 2 by dsimp [R]; rw [Ć, ἠ e.le]; field_simp]
    have W : (2 : ℝ) ^ finrank ℝ E ≤ exp (finrank ℝ E : ℝ) := by
      simpa only [← Ů, ç] using ü (by norm_num : (0 : ℝ) ≤ 2) (by linarith [ŋ (1 : ℝ)] : (2 : ℝ) ≤ exp 1) (finrank ℝ E)
    have u : -π * (Î (finrank ℝ E) A) ^ 2 / 2 + finrank ℝ E + log A ≤ -4 := by
      have := Ó (show 0 ≤ π - 1 by linarith [Ὕ]) (ą (Î (finrank ℝ E) A))
      have := Č q; have : (0 : ℝ) ≤ finrank ℝ E := Ï _
      unfold Î at *; nlinarith [ą ((finrank ℝ E : ℝ) + log A)]
    calc _ ≤ exp (-π * (Î (finrank ℝ E) A) ^ 2 / 2) * exp (finrank ℝ E : ℝ) * A := by gcongr
      _ = exp (-π * (Î (finrank ℝ E) A) ^ 2 / 2 + finrank ℝ E + log A) := by
          rw [Ę, Ę, έ (by linarith)]
      _ ≤ exp (-4 : ℝ) := ĥ.2 u
      _ ≤ _ := by rw [Real.exp_neg, inv_eq_one_div]; exact (ę (Ü 4)).2 (by nlinarith [ŋ (4 : ℝ)])
  let a (ξ : Æ Λ) : ℝ := if ‖(ξ : E)‖ ≤ R then 0 else w ξ
  have i : Ğ a := by
    convert! o.indicator {ξ : Æ Λ | ¬ ‖(ξ : E)‖ ≤ R} using 1
    funext ξ; simp only [a, Set.indicator_apply, Set.mem_ofPred_eq, ite_not]
  have m : (∑' ξ, a ξ) ≤ 1 / 4 := by
    have D (ξ : Æ Λ) : a ξ ≤ exp (-π / t * R ^ 2 / 2) * exp (-π * (t⁻¹ / 4) * ‖(ξ : E)‖ ^ 2) := by
      dsimp [a, w]; split_ifs with z
      · positivity
      · rw [← Ę]; apply ĥ.2
        have Q := Ó (Ó Ą.le (ϥ.2 e.le)) (Ϧ.2 (ü T (le_of_not_ge z) 2))
        have U := Ó (Ó Ą.le (ϥ.2 e.le)) (ą ‖(ξ : E)‖)
        simp only [Ă] at *; nlinarith
    have v := (ö (Æ Λ) (by positivity : 0 < t⁻¹ / 4) 0).mul_left (exp (-π / t * R ^ 2 / 2))
    simp only [ğ, Đ] at v
    have x := i.tsum_le_tsum D v; rw [Ϝ] at x
    refine (show (∑' ξ, a ξ) ≤ exp (-π / t * R ^ 2 / 2) * Ä (Æ Λ) (t⁻¹ / 4) 0 by
      simpa only [Ä, ğ, Đ] using x).trans ?_
    refine (Ë (ἲ (Æ Λ) (Ł.2 e)) (Ü _).le).trans ?_
    rw [← Ļ Λ e, ← ś]; exact d
  have r (ξ : Æ Λ) : ‖c ξ‖ ≤ 1 := by
    rw [show c ξ = ŉ k α N (ξ : E) from rfl, ŉ, norm_div, ὄ]
    exact (ό (by exact_mod_cast (show (ë (-(N : ℤ)) (N : ℤ)).Nonempty from ⟨0, by simp⟩).card_pos)).2
      ((ὶ _ _).trans (by simp [Ù]))
  have p : c 0 = 1 := by
    have G : ((ë (-(N : ℤ)) (N : ℤ)).card : ℂ) ≠ 0 := by exact_mod_cast (show (ë (-(N : ℤ)) (N : ℤ)).Nonempty from ⟨0, by simp⟩).card_ne_zero
    simp only [c, ŉ, Ù, 𝒲, inner_zero_left, AddCircle.coe_zero, 𝓔, œ, ħ, ç, div_self G]
  have g : Ğ (λ ξ ↦ (w ξ : ℂ) * c ξ) := o.of_norm_bounded λ ξ ↦ by
    rw [ŀ, ϒ, Ā, ĳ (Ü _)]; exact mul_le_of_le_one_right (Ü _).le (r ξ)
  have j : (∑' ξ, (w ξ : ℂ) * c ξ).re = Ð Λ t k α N := by
    have O : (Ð Λ t k α N : ℂ) = ∑' ξ, (w ξ : ℂ) * c ξ := by
      dsimp [w, c, ŉ]; simp only [← Ἐ, ů]; rw [tsum_div_const]
      have B (n : ℤ) : Ğ (λ ξ : Æ Λ ↦ (exp (-π / t * ‖(ξ : E)‖ ^ 2) : ℂ) * Ù (ξ : E) ((n : ℝ) ^ k • α)) :=
        o.of_norm_bounded λ ξ ↦ by rw [ŀ, ϒ, Ā, ĳ (Ü _), show ‖Ù (ξ : E) _‖ = 1 by simp [Ù], mul_one]
      rw [Summable.tsum_finsetSum (s := ë (-(N : ℤ)) (N : ℤ)) (λ n _ ↦ B n)]
      simp only [← Ϭ Λ e, Ð, 𝒰, 𝒱, ῦ]
    simpa only [Ἃ] using (á Complex.re O).symm
  by_contra! l
  let δ := (8 * A)⁻¹
  have H : Ğ (λ ξ ↦ ((w ξ : ℂ) * c ξ).re) := (Complex.hasSum_re g.hasSum).summable
  let f (ξ : Æ Λ) : ℝ := ((w ξ : ℂ) * c ξ).re + δ * w ξ + a ξ
  have V : Ğ f := (H.add (o.mul_left δ)).add i
  have S : 0 ≤ a 0 := by dsimp [a]; split_ifs <;> positivity
  have K (ξ : Æ Λ) : 0 ≤ f ξ := by
    have M : -‖c ξ‖ ≤ (c ξ).re := (î.1 (Complex.abs_re_le_norm (c ξ))).1
    have b : 0 ≤ w ξ := (Ü _).le
    by_cases L : ξ = 0
    · subst L; simp only [f, show w 0 = 1 by simp [w], p, ὑ, mul_one, Complex.one_re]; positivity
    · by_cases J : ‖(ξ : E)‖ ≤ R
      · have P := l (ξ : E) ξ.2 (λ h ↦ L (ý h)) J
        have := Ó b (show 0 ≤ (c ξ).re + δ by linarith)
        simpa only [f, a, J, Ρ, Complex.mul_re, Ἃ, 𝒿, Ο, Ş, Ἣ] using (by nlinarith : 0 ≤ w ξ * (c ξ).re + δ * w ξ)
      · have := Ó b (show 0 ≤ (c ξ).re + 1 by linarith [r ξ])
        have := Ó (show 0 ≤ δ by positivity) b
        simp only [f, a, J, ἧ, Complex.mul_re, Ἃ, 𝒿, Ο, Ş]; nlinarith
  have x : 1 ≤ ∑' ξ, f ξ :=
    (show 1 ≤ f 0 by simp only [f, show w 0 = 1 by simp [w], p, ὑ, mul_one, Complex.one_re]; linarith [show 0 ≤ δ by positivity]).trans
      (V.le_tsum 0 (λ ξ _ ↦ K ξ))
  rw [show (∑' ξ, f ξ) = (∑' ξ, ((w ξ : ℂ) * c ξ).re) + δ * (∑' ξ, w ξ) + ∑' ξ, a ξ by
    simp only [f, 𝓃 (H.add (o.mul_left δ)) i, 𝓃 H (o.mul_left δ), Ϝ],
    ← Complex.re_tsum g, j, F, show δ * A = 1 / 8 by dsimp [δ]; field_simp] at x
  linarith
def ï {Ω ι : Type*} [ù Ω] (è : Ω → ι) (i : ι) : Ń Ω := by
  classical exact Finset.univ.filter (λ x ↦ è x = i)
lemma ῥ {Ω ι : Type*} [ù Ω] [Nonempty Ω] [ù ι]
    (è : Ω → ι) (g : Ω → ℝ) {σ τ L : ℝ} (r : 0 ≤ L) (o : 0 ≤ τ)
    (p : ∀ x, g x ≤ 1) (c : σ ≤ 𝔼 x, g x)
    (a : (card ι : ℝ) * L / card Ω + τ < σ) :
    ∃ i, L ≤ ((ï è i).card : ℝ) ∧ τ < 𝔼 x ∈ ï è i, g x := by
  classical
  by_contra! e
  have b (f : Ω → ℝ) : (∑ i, ∑ x ∈ ï è i, f x) = ∑ x, f x := by
    simp [ï, ὓ]; rw [ž]; simp
  have d (i : ι) : (∑ x ∈ ï è i, g x) ≤ L + τ * (ï è i).card := by
    by_cases m : L ≤ ((ï è i).card : ℝ)
    · have h := Ë (e i m) (Ï (ï è i).card : (0 : ℝ) ≤ _)
      rw [Finset.card_mul_expect] at h; linarith
    · have q : (∑ x ∈ ï è i, g x) ≤ ((ï è i).card : ℝ) :=
        (Ċ λ x _ ↦ p x).trans_eq (by simp)
      linarith [Ó o (Ï (ï è i).card : (0 : ℝ) ≤ _)]
  have l := Ċ (λ i (_ : i ∈ (Finset.univ : Ń ι)) ↦ d i)
  rw [b g, ώ, ← ů, show (∑ i, ((ï è i).card : ℝ)) = card Ω by simpa using b (λ _ ↦ 1)] at l
  simp only [œ, 𝓆, ħ] at l
  have k : (0 : ℝ) < card Ω := by exact_mod_cast Fintype.card_pos
  have n := (ø k).1 (by simpa only [ϭ] using c)
  have j := ἀ a k
  rw [add_mul, ὡ _ k.ne'] at j; nlinarith
lemma ΐ {f b B C ε : ℝ} (d : f ∈ ĸ (0 : ℝ) 1)
    (c : b ∈ ĸ (0 : ℝ) 1) (a : dist B C ≤ ε) : (f - b) * B ≤ (f - b) * C + ε := by
  have e : |f - b| ≤ 1 := î.2 ⟨by linarith [d.1, c.2], by linarith [d.2, c.1]⟩
  nlinarith [le_abs_self ((f - b) * (B - C)), ī (f - b) (B - C),
    Ĳ e (by simpa only [Ϣ] using a) (Κ _) Ě]
def Ľ (N a q H : ℕ) : ℕ := if a < N then min H ((N - 1 - a) / q + 1) else 0
lemma ţ {N a q H j : ℕ} (c : 0 < q) :
    j < Ľ N a q H ↔ j < H ∧ a + q * j < N := by
  by_cases b : a < N
  · simp only [Ľ, š b, ὼ]
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le c, Nat.mul_comm j q]; omega
  · simp only [Ľ, ŷ b, Nat.not_lt_zero, false_iff, not_and]; omega
lemma Ϯ (N a q H : ℕ) : Ľ N a q H ≤ H := by
  unfold Ľ; split_ifs; exacts [min_le_left _ _, Nat.zero_le _]
lemma ᾔ {N q H : ℕ} (a : q * H ≤ N) :
    card (À q × À (N / q / H + 1)) * H ≤ 2 * N := by
  have b : q * (N / q / H) ≤ N / H := by
    rw [Ῡ, Nat.mul_comm q H, ← Ῡ]; exact Nat.mul_div_le _ _
  have d : (N / H + q) * H ≤ N + q * H := by rw [Nat.add_mul]; exact Ό (𝒦 _ _) _
  simp only [Fintype.card_prod, Œ, Nat.mul_add, Nat.mul_one]
  have c := ὃ H (Ό b q); omega
structure û (N : ℕ) where
  Å : Type
  Η : ù Å
  Í : Å → ℕ
  Ø : Å → ℕ
  Ô : Å → ℕ
  ķ : ∀ i, 0 < Ø i
  ð : (Σ i : Å, À (Ô i)) ≃ À N
  Ī : ∀ i (j : À (Ô i)), (ð ⟨i, j⟩).val = Í i + Ø i * j.val
instance {N : ℕ} (P : û N) : ù P.Å := P.Η
namespace û
variable {N : ℕ} (P : û N)
lemma Ἤ (i : P.Å) {j : ℕ} (a : j < P.Ô i) : P.Í i + P.Ø i * j < N := by
  simpa [P.Ī] using (P.ð ⟨i, ⟨j, a⟩⟩).isLt
def è (n : À N) : P.Å := (P.ð.symm n).1
def ώ (i : P.Å) : À (P.Ô i) ≃ ↥(ï P.è i) := by
  classical
  refine Ἁ (λ j ↦ ⟨P.ð ⟨i, j⟩, ģ.2 ⟨𝓎 _, by simp [è]⟩⟩) ⟨?_, ?_⟩
  · exact λ j k h ↦ sigma_mk_injective (β := λ l : P.Å ↦ À (P.Ô l)) (P.ð.injective (á Subtype.val h))
  · intro n; rcases hx : P.ð.symm n.1 with ⟨k, j⟩
    have h : k = i := by simpa [è, hx] using (ģ.1 n.2).2
    subst h; exact ⟨j, ý (by have a := á P.ð hx; simpa only [Equiv.apply_symm_apply] using a.symm)⟩
lemma 𝓙 (i : P.Å) : (ï P.è i).card = P.Ô i := by
  simpa [𝓈, Œ] using (Fintype.card_congr (P.ώ i)).symm
lemma 𝓗 (i : P.Å) (f : ℕ → ℝ) :
    (𝔼 n ∈ ï P.è i, f n.val) = 𝔼 j : À (P.Ô i), f (P.Í i + P.Ø i * j.val) := by
  classical
  have b := Fintype.expect_equiv (P.ώ i) (λ j ↦ f (P.Í i + P.Ø i * j.val)) (λ n ↦ f n.val.val)
    (λ j ↦ by change f (P.Í i + P.Ø i * j.1) = f (P.ð ⟨i, j⟩).1; rw [P.Ī])
  have a : (𝔼 n : ↥(ï P.è i), f n.1.1) = 𝔼 n ∈ ï P.è i, f n.1 := by
    rw [ϭ, Finset.expect_eq_sum_div_card, 𝓈,
      Finset.sum_coe_sort (ï P.è i) (λ n : À N ↦ f n.1)]
  exact a.symm.trans b.symm
def ἱ (N : ℕ) : û N where
  Å := Ã; Η := inferInstance; Í := λ _ ↦ 0; Ø := λ _ ↦ 1; Ô := λ _ ↦ N
  ķ := λ _ ↦ by decide
  ð := ⟨λ x ↦ x.2, λ n ↦ ⟨(), n⟩, λ ⟨i, j⟩ ↦ by cases i; rfl, λ _ ↦ rfl⟩
  Ī := λ _ _ ↦ by simp
def 𝓚 (N q H : ℕ) (c : 0 < q) (f : 0 < H) : û N where
  Å := À q × À (N / q / H + 1)
  Η := inferInstance
  Í i := i.1.1 + q * (H * i.2.1)
  Ø _ := q
  Ô i := Ľ N (i.1.1 + q * (H * i.2.1)) q H
  ķ _ := c
  ð :=
    { toFun := λ ⟨i, j⟩ ↦ ⟨i.1.1 + q * (H * i.2.1) + q * j.1, ((ţ c).1 j.2).2⟩
      invFun := λ n ↦ ⟨(⟨n.1 % q, ύ _ c⟩,
          ⟨n.1 / q / H, Nat.lt_succ_of_le (ἅ (ἅ n.2.le))⟩),
          ⟨n.1 / q % H, (ţ c).2 ⟨ύ _ f, by
            have h := ἓ n.1 q; have g := ἓ (n.1 / q) H; nlinarith [n.2]⟩⟩⟩
      left_inv := λ ⟨⟨r, b⟩, j⟩ ↦ by
        have e : j.1 < H := ((ţ c).1 j.2).1
        have a : (r.1 + q * (H * b.1) + q * j.1) / q = H * b.1 + j.1 := by
          rw [show r.1 + q * (H * b.1) + q * j.1 = r.1 + q * (H * b.1 + j.1) by ring,
            Ώ _ _ c, Nat.div_eq_of_lt r.2, đ]
        have d : (⟨(r.1 + q * (H * b.1) + q * j.1) % q, ύ _ c⟩,
            ⟨(r.1 + q * (H * b.1) + q * j.1) / q / H, Nat.lt_succ_of_le (ἅ (ἅ ((ţ c).1 j.2).2.le))⟩) = (r, b) := by
          apply ϧ <;> apply Υ
          · simp [Nat.add_mod, Nat.mod_eq_of_lt r.2]
          · change (r.1 + q * (H * b.1) + q * j.1) / q / H = b.1
            rw [a, ἢ, Ώ _ _ f, Nat.div_eq_of_lt e, đ]
        refine Sigma.ext d ((Fin.heq_ext_iff (á (λ x : À q × À (N / q / H + 1) ↦ Ľ N (x.1.1 + q * (H * x.2.1)) q H) d)).2 ?_)
        change (r.1 + q * (H * b.1) + q * j.1) / q % H = j.1
        rw [a, ἢ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e]
      right_inv := λ n ↦ Υ <| by
        have h := ἓ n.1 q; have g := ἓ (n.1 / q) H; nlinarith }
  Ī _ _ := rfl
def restrict (M : ℕ) (e : M ≤ N) : û M := by
  let b i := Ľ M (P.Í i) (P.Ø i) (P.Ô i)
  have a i : b i ≤ P.Ô i := Ϯ _ _ _ _
  let f (x : Σ i : P.Å, À (b i)) : À M :=
    ⟨P.Í x.1 + P.Ø x.1 * x.2.1, ((ţ (P.ķ x.1)).1 x.2.2).2⟩
  refine ⟨P.Å, P.Η, P.Í, P.Ø, b, P.ķ, Ἁ f ⟨?_, ?_⟩, λ _ _ ↦ rfl⟩
  · intro ⟨i, j⟩ ⟨g, c⟩ h
    have m : (⟨i, ⟨j.1, j.2.trans_le (a i)⟩⟩ : Σ k, À (P.Ô k)) = ⟨g, ⟨c.1, c.2.trans_le (a g)⟩⟩ :=
      P.ð.injective (Υ <| by rw [P.Ī, P.Ī]; exact á Fin.val h)
    obtain ⟨rfl, o⟩ := Sigma.mk.inj_iff.1 m
    have d : (⟨j.1, j.2.trans_le (a i)⟩ : À (P.Ô i)) = ⟨c.1, c.2.trans_le (a i)⟩ := eq_of_heq o
    exact Sigma.ext rfl (heq_of_eq (Υ (á (λ z : À (P.Ô i) ↦ z.1) d)))
  · intro n
    let y := P.ð.symm ⟨n.1, n.2.trans_le e⟩
    have l : P.Í y.1 + P.Ø y.1 * y.2.1 = n.1 := by
      rw [← P.Ī]; exact á Fin.val (P.ð.apply_symm_apply _)
    exact ⟨⟨y.1, ⟨y.2.1, (ţ (P.ķ y.1)).2 ⟨y.2.2, by rw [l]; exact n.2⟩⟩⟩, Υ l⟩
lemma 𝒸 (M : ℕ) (a : M ≤ N) (i : P.Å) :
    (P.restrict M a).Ô i ≤ P.Ô i := Ϯ _ _ _ _
def ᾃ (Q : ∀ i : P.Å, û (P.Ô i)) : û N where
  Å := Σ i : P.Å, (Q i).Å
  Η := inferInstance
  Í x := P.Í x.1 + P.Ø x.1 * (Q x.1).Í x.2
  Ø x := P.Ø x.1 * (Q x.1).Ø x.2
  Ô x := (Q x.1).Ô x.2
  ķ x := ı (P.ķ x.1) ((Q x.1).ķ x.2)
  ð := (Equiv.sigmaAssoc (λ i j ↦ À ((Q i).Ô j))).trans ((Equiv.sigmaCongrRight (λ i ↦ (Q i).ð)).trans P.ð)
  Ī x j := by change (P.ð ⟨x.1, (Q x.1).ð ⟨x.2, j⟩⟩).1 = _; rw [P.Ī, (Q x.1).Ī]; ring
lemma 𝓍 (Q : ∀ i : P.Å, û (P.Ô i))
    (H B : ℕ) (a : ∀ i, card (Q i).Å * H ≤ B) :
    card (P.ᾃ Q).Å * H ≤ card P.Å * B := by
  classical
  change card (Σ i : P.Å, (Q i).Å) * H ≤ _
  rw [Fintype.card_sigma, Ὡ]
  simpa using Ċ (λ i (_ : i ∈ (Finset.univ : Ń P.Å)) ↦ a i)
end û
section
open Polynomial
lemma ἄ (P : ě ℝ) {k : ℕ} (g : P.natDegree ≤ k)
    (a q : ℝ) (e : q ≠ 0) : (P.comp (C q * X + C a)).coeff k = P.coeff k * q ^ k := by
  have c : (P.comp (C q * X + C a)).natDegree = P.natDegree := by rw [ἕ, Ἇ e, ç]
  by_cases b : P.natDegree = k
  · have f := coeff_comp_degree_mul_degree (p := P) (q := C q * X + C a) (by rw [Ἇ e]; decide)
    rw [Ἇ e, ç, leadingCoeff_linear e, b] at f
    simpa [Polynomial.leadingCoeff, b] using f
  · have d : P.natDegree < k := ὦ g b
    rw [ϊ (c ▸ d), ϊ d, Ο]
def Ŋ (P : ě ℝ) (k : ℕ) (a q : ℝ) : ě ℝ := (P.comp (C q * X + C a)).erase k
lemma Ὴ (P : ě ℝ) {k : ℕ} (d : P.natDegree ≤ k + 1)
    (a q : ℝ) (c : q ≠ 0) : (Ŋ P (k + 1) a q).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.2; intro n e
  by_cases b : n = k + 1
  · simp [Ŋ, b]
  · rw [Ŋ, erase_ne _ b]
    exact ϊ (by rw [ἕ, Ἇ c, ç]; omega)
lemma ῑ (P : ě ℝ) {k H : ℕ} (e : P.natDegree ≤ k)
    (a q : ℝ) (h : q ≠ 0) (m : ℤ) {τ : ℝ} (f : 0 ≤ τ) (b : |P.coeff k * q ^ k - m| ≤ τ)
    {j : ℕ} (g : j < H) :
    |P.eval (a + q * j) - ((Ŋ P k a q).eval (j : ℝ) + ((m * (j : ℤ) ^ k : ℤ) : ℝ))| ≤
      τ * (H : ℝ) ^ k := by
  have c := á (λ Q : ě ℝ ↦ Q.eval (j : ℝ)) (monomial_add_erase (P.comp (C q * X + C a)) k)
  simp only [Ϩ, eval_monomial, ἄ P e a q h, eval_comp, eval_mul, Χ, eval_X, Ἡ (q * (j : ℝ)) a] at c
  have d : P.eval (a + q * j) - ((Ŋ P k a q).eval (j : ℝ) + ((m * (j : ℤ) ^ k : ℤ) : ℝ)) =
      (P.coeff k * q ^ k - m) * (j : ℝ) ^ k := by rw [← c]; unfold Ŋ; push_cast; ring
  rw [d, ī, İ (ř (Ï (α := ℝ) j) k)]
  exact Ĳ b (ü (Ï _) (by exact_mod_cast g.le) k) (ř (Ï _) _) f
lemma ϲ {M : Type*} [AddCommMonoid M] (f : ℤ → M) (u v : ℤ) :
    (∑ x ∈ ó u v, f x) = ∑ n ∈ ϝ (v - u).toNat, f (u + (n : ℤ)) :=
  (Finset.sum_bij (λ (n : ℕ) _ ↦ u + (n : ℤ)) (λ n b ↦ by simp at b; simp; omega)
    (λ _ _ _ _ h ↦ by omega) (λ x a ↦ ⟨(x - u).toNat, by simp at a; simp; omega,
      by simp at a; omega⟩) (λ _ _ ↦ rfl)).symm
lemma Έ (P : ě ℝ) {k N H : ℕ} (𝓨 : P.natDegree ≤ k + 1)
    (𝓥 : 0 < N) (𝓭 : H ≤ N) {δ : ℝ} (𝓮 : 0 < δ) (i : 8 ≤ δ ^ 2 * H)
    (v : δ * N ≤ ‖∑ x ∈ ó (0 : ℤ) (N : ℤ), Ì ((P.eval (x : ℝ) : ℝ) : Ê)‖) :
    ∃ D : Ń ℤ, δ ^ 2 * H / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ |h| < (H : ℤ) ∧
        let R := P - P.comp (X + C (h : ℝ))
        R.natDegree ≤ k ∧ R.coeff k = -(k + 1 : ℝ) * (h : ℝ) * P.coeff (k + 1) ∧
          N - H ≤ (ó (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card ∧
          δ ^ 2 * N / 8 ≤ ‖∑ x ∈ ó (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)),
            Ì ((R.eval (x : ℝ) : ℝ) : Ê)‖ := by
  let Q := ó (0 : ℤ) (N : ℤ); let S := ó (0 : ℤ) (H : ℤ); let T := ó (0 : ℤ) ((N + H : ℕ) : ℤ)
  have w : Q.card = N := by simp [Q]
  have d : S.card = H := by simp [S]
  have z : T.card = N + H := by simp only [T, Ϡ, Ş, Ἂ]
  have c : ∀ (g : ℤ → ℂ) (s : ℤ), (∀ x, x ∉ Q → g x = 0) → s ∈ S → (∑ x ∈ T, g (x - s)) = ∑ x ∈ Q, g x := by
    intro g s 𝓩 U
    have m : Q.image (λ x ↦ x + s) ⊆ T := by
      intro x l; obtain ⟨y, 𝓬, rfl⟩ := į.1 l
      simp only [Q, S, T, Ϙ, Ħ] at 𝓬 U ⊢; omega
    rw [← ὔ m (λ x _ l ↦ 𝓩 _ (λ μ ↦ l (į.2 ⟨x - s, μ, Ϛ x s⟩))),
      ὖ (λ _ _ _ _ h ↦ add_right_cancel h)]; simp
  let f (x : ℤ) : ℂ := if x ∈ Q then Ì ((P.eval (x : ℝ) : ℝ) : Ê) else 0
  have ι (x : ℤ) (l : x ∉ Q) : f x = 0 := ŷ l
  have γ (x : ℤ) : ‖f x‖ ≤ 1 := by dsimp [f]; split_ifs <;> simp [ſ]
  let a (h : ℤ) : ℂ := ∑ x ∈ Q, f x * star (f (x + h))
  have j (h : ℤ) : ‖a h‖ ≤ N := by
    calc ‖a h‖ ≤ ∑ x ∈ Q, ‖f x * star (f (x + h))‖ := ὶ _ _
      _ ≤ ∑ _x ∈ Q, (1 : ℝ) := Ċ λ x _ ↦ by
        rw [ŀ, norm_star]; exact (Ĳ (γ _) (γ _) (Ĩ _) Ě).trans_eq (Ē _)
      _ = N := by simp [w]
  have Y : (∑ x ∈ T, ∑ s ∈ S, f (x - s)) = (H : ℂ) * ∑ x ∈ Q, f x := by
    rw [ž, ċ rfl (λ s U ↦ c f s ι U)]; simp [d]
  have o : (∑ x ∈ T, ‖∑ s ∈ S, f (x - s)‖ ^ 2) = ∑ s ∈ S, ∑ t ∈ S, (a (s - t)).re := by
    have M : (∑ x ∈ T, (∑ s ∈ S, f (x - s)) * star (∑ t ∈ S, f (x - t))) = ∑ s ∈ S, ∑ t ∈ S, a (s - t) := by
      conv_rhs => rw [ž]
      simp only [star_sum, Ὡ, ů]; rw [ž]
      refine ċ rfl λ s U ↦ ?_; rw [ž]
      refine ċ rfl λ t 𝓤 ↦ ?_
      simpa [a, show ∀ x : ℤ, x - t + (t - s) = x - s by intro; abel] using
        c (λ x ↦ f x * star (f (x + (t - s)))) t (λ x l ↦ by rw [ι x l, Ο]) 𝓤
    simpa only [Complex.re_sum, Ύ] using á Complex.re M
  have r : (H : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤ (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, ‖a (s - t)‖ := by
    have α := Finset.sum_mul_sq_le_sq_mul_sq T (λ x ↦ ‖∑ s ∈ S, f (x - s)‖) (λ _ ↦ (1 : ℝ))
    simp only [ç, one_pow, œ, ħ] at α
    have E := (ü (Ĩ _) (ὶ T (λ x ↦ ∑ s ∈ S, f (x - s))) 2).trans (by simpa [Ķ] using α)
    rw [Y, ŀ, ὄ, Ć, o] at E
    exact E.trans (Ë (Ċ λ s _ ↦ Ċ λ t _ ↦ Complex.re_le_norm _) (Ï _))
  let b := (S ×ˢ S).filter (λ p ↦ p.1 ≠ p.2 ∧ δ ^ 2 * N / 8 ≤ ‖a (p.1 - p.2)‖)
  have J : (∑ s ∈ S, ∑ t ∈ S, ‖a (s - t)‖) ≤ (H : ℝ) ^ 2 * (δ ^ 2 * N / 8) + b.card * N + H * N := by
    rw [← 𝒯 S S (λ p : ℤ × ℤ ↦ ‖a (p.1 - p.2)‖)]
    have G (p : ℤ × ℤ) : ‖a (p.1 - p.2)‖ ≤ δ ^ 2 * N / 8 +
        (if p.1 ≠ p.2 ∧ δ ^ 2 * N / 8 ≤ ‖a (p.1 - p.2)‖ then (N : ℝ) else 0) + (if p.1 = p.2 then (N : ℝ) else 0) := by
      have 𝓣 := j (p.1 - p.2); have 𝓪 : 0 ≤ δ ^ 2 * N / 8 := by positivity
      by_cases E : p.1 = p.2
      · simp only [E, ne_eq, not_true_eq_false, false_and, ἧ, Ρ]; rw [E] at 𝓣; linarith
      · by_cases κ : δ ^ 2 * N / 8 ≤ ‖a (p.1 - p.2)‖ <;> simp only [E, ne_eq, not_false_eq_true, κ, and_self, and_false, Ρ, ἧ] <;> linarith
    refine (Ċ (λ p _ ↦ G p)).trans_eq ?_
    rw [ώ, ώ, ← ὓ]
    have F : (∑ p ∈ S ×ˢ S, if p.1 = p.2 then (N : ℝ) else 0) = H * N := by
      rw [𝒯]; simp only [Finset.sum_ite_eq]
      rw [ċ rfl (λ s U ↦ if_pos U)]; simp [d]
    rw [F]; simp only [œ, 𝒞, d, ė, ħ, b]; ring
  have ε : (0 : ℝ) < N := Ė.2 𝓥
  have O : (0 : ℝ) < H := by by_contra h; have : (H : ℝ) = 0 := le_antisymm (Ζ h) (Ï _); rw [this, ϩ] at i; linarith
  have ρ : (∑ x ∈ Q, f x) = ∑ x ∈ Q, Ì ((P.eval (x : ℝ) : ℝ) : Ê) := ċ rfl λ x l ↦ š l
  have e : δ ^ 2 * (H : ℝ) ^ 2 / 8 ≤ b.card := by
    have ψ := Ë (ü (by positivity) (ρ ▸ v) 2) (ą (H : ℝ))
    have ν : (T.card : ℝ) ≤ 2 * N := by rw [z]; exact_mod_cast (show N + H ≤ 2 * N by omega)
    have ω := (r.trans (Ë J (Ï _))).trans
      (Ú ν (by positivity))
    have 𝓫 := Ú i (Ó O.le (ą (N : ℝ)))
    by_contra u
    nlinarith [ἀ (lt_of_not_ge u) (Ἑ ε), õ O (Ἑ ε)]
  let D := b.image (λ p ↦ p.1 - p.2)
  have A : δ ^ 2 * H / 8 ≤ D.card := by
    have W : 𝒬 (λ p : ℤ × ℤ ↦ (p.1 - p.2, p.2)) := by
      intro p q h; have E := á Prod.fst h; have κ := á Prod.snd h; dsimp at E κ
      exact ϧ (by omega) κ
    have m : b.image (λ p ↦ (p.1 - p.2, p.2)) ⊆ D ×ˢ S := by
      intro p τ; obtain ⟨q, μ, rfl⟩ := į.1 τ
      exact Ὄ.2 ⟨į.2 ⟨q, μ, rfl⟩, (Ὄ.1 (Ὸ _ _ μ)).2⟩
    have ζ : b.card ≤ D.card * H := by
      rw [← d, ← 𝒞, ← Finset.card_image_of_injective b W]; exact Ὀ m
    exact (mul_le_mul_iff_left₀ O).1 (by
      have K : (b.card : ℝ) ≤ (D.card : ℝ) * H := by exact_mod_cast ζ
      calc (δ ^ 2 * H / 8) * H = δ ^ 2 * (H : ℝ) ^ 2 / 8 := by ring
        _ ≤ (b.card : ℝ) := e
        _ ≤ (D.card : ℝ) * H := K)
  refine ⟨D, A, λ h 𝓧 ↦ ?_⟩
  obtain ⟨p, τ, rfl⟩ := į.1 𝓧
  obtain ⟨φ, Z, χ⟩ := ģ.1 τ
  obtain ⟨ξ, σ⟩ := Ὄ.1 φ
  simp only [S, Ϙ] at ξ σ
  have B : |p.1 - p.2| < (H : ℤ) := ş.2 (by omega)
  let R := P - P.comp (X + C ((p.1 - p.2 : ℤ) : ℝ))
  refine ⟨sub_ne_zero.2 Z, B, ?_, ?_, ?_, ?_⟩
  · have θ : (P.comp (X + C ((p.1 - p.2 : ℤ) : ℝ))).coeff (k + 1) = P.coeff (k + 1) := by
      simpa only [C_1, Ē, one_pow, ç] using ἄ P 𝓨 ((p.1 - p.2 : ℤ) : ℝ) 1 one_ne_zero
    have β : (P.comp (X + C ((p.1 - p.2 : ℤ) : ℝ))).natDegree = P.natDegree := by rw [ἕ, natDegree_X_add_C, ç]
    apply natDegree_le_iff_coeff_eq_zero.2; intro n 𝓯; rw [coeff_sub]
    by_cases M : n = k + 1
    · rw [M, θ, Ἢ]
    · have u : P.natDegree < n := by omega
      rw [ϊ u, ϊ (β.trans_lt u), Ἢ]
  · have 𝓦 : (hasseDeriv k P).natDegree ≤ 1 := (natDegree_hasseDeriv_le P k).trans (by omega)
    rw [coeff_sub, ← taylor_apply, taylor_coeff]
    conv_lhs => rhs; rw [ᾴ 𝓦]
    simp only [Ϩ, eval_mul, Χ, eval_X, hasseDeriv_coeff, đ, Nat.choose_self, ű, Ē]
    rw [ἢ 1 k, Nat.choose_succ_self_right]; push_cast; ring
  · simp only [Ϡ]; have := ş.1 B; omega
  · have L : Q.filter (λ x ↦ x + (p.1 - p.2) ∈ Q) = ó (max 0 (-(p.1 - p.2))) (min (N : ℤ) ((N : ℤ) - (p.1 - p.2))) := by
      ext x; simp only [Q, ģ, Ϙ, max_le_iff, ὼ]; omega
    have V : a (p.1 - p.2) = ∑ x ∈ ó (max 0 (-(p.1 - p.2))) (min (N : ℤ) ((N : ℤ) - (p.1 - p.2))),
        Ì ((R.eval (x : ℝ) : ℝ) : Ê) := by
      rw [← L, ὓ]; refine ċ rfl λ x l ↦ ?_
      by_cases η : x + (p.1 - p.2) ∈ Q
      · simp only [f, š l, š η, R, eval_sub, eval_comp, Ϩ, eval_X, Χ, ϟ]
        rw [← 𝓖, ← Ὦ, ← AddCircle.coe_neg, ← 𝓁, ← Ὠ]
      · simp only [f, š l, ŷ η, star_zero, ϩ]
    rwa [← V]
def ť (k C d : ℕ) : Prop :=
      ∀ (P : ě ℝ) (u v : ℤ) (δ : ℝ),
        P.natDegree ≤ k → 0 < (v - u).toNat → 0 < δ → δ ≤ 1 →
        (C : ℝ) ≤ δ ^ d * (v - u).toNat →
        δ * (v - u).toNat ≤
          ‖∑ n ∈ ó u v, Ì ((P.eval (n : ℝ) : ℝ) : Ê)‖ →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
          |(q : ℝ) * P.coeff k - p| ≤ C / (δ ^ d * ((v - u).toNat : ℝ) ^ k)
lemma ᾕ (j : ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ť (j + 1) C d := by
  classical
  induction j with
  | zero =>
    refine ⟨1, 1, by decide, by decide, λ P u v δ 𝓼 𝔑 Z S _ a ↦ ?_⟩
    have 𝓰 : (0 : ℝ) < (v - u).toNat := Ė.2 𝔑
    have 𝓴 : ‖∑ x ∈ ó u v, Ì ((P.eval (x : ℝ) : ℝ) : Ê)‖ =
        ‖Ū (v - u).toNat (P.coeff 1 : Ê)‖ := by
      rw [ϲ]
      have z (n : ℕ) : Ì ((P.eval ((u + (n : ℤ) : ℤ) : ℝ) : ℝ) : Ê) =
          Ì (((u : ℝ) * P.coeff 1 + P.coeff 0 : ℝ) : Ê) * Ì (n • (P.coeff 1 : Ê)) := by
        rw [show P.eval ((u + (n : ℤ) : ℤ) : ℝ) = (u : ℝ) * P.coeff 1 + P.coeff 0 + n • P.coeff 1 by
          conv_lhs => rw [ᾴ 𝓼]
          simp [eval_add, eval_mul, eval_C, eval_X]; ring,
          𝓁, AddCircle.coe_nsmul, Ὦ]
      simp_rw [z]; rw [← ů, ŀ, ſ, Ē]; rfl
    rw [𝓴] at a
    have E : Ĉ (P.coeff 1 : Ê) ≤ 1 / (2 * (δ * (v - u).toNat)) :=
      (ø (by positivity)).2 (by
        have := ᾄ (v - u).toNat (P.coeff 1 : Ê)
        have := Ë a (Ó zero_le_two (ἂ (P.coeff 1 : Ê)))
        nlinarith)
    rw [ϐ] at E
    refine ⟨1, by decide, by simpa using (one_le_div Z).2 S, round (P.coeff 1), ?_⟩
    simpa using E.trans (Ϲ Ě (õ Z 𝓰) (by linarith [õ Z 𝓰]))
  | succ j 𝔖 =>
    obtain ⟨𝓷, d, 𝔈, 𝔍, 𝔐⟩ := 𝔖
    let U := 𝓷 * 8 ^ d
    obtain ⟨𝓹, o⟩ : ∃ 𝓹 : ℕ, 𝓹 = 122880 * (j + 2) * 2 ^ (j + 1) * U ^ 3 := ⟨_, rfl⟩
    refine ⟨𝓹, 6 * d + 4, by rw [o]; positivity, by omega, λ P u v δ 𝓼 𝓸 Z S ψ a ↦ ?_⟩
    let N := (v - u).toNat
    have 𝓥 : (0 : ℝ) < N := Ė.2 𝓸
    let χ := P.comp (X + C (u : ℝ))
    have V : χ.natDegree ≤ j + 2 := by rw [ἕ, natDegree_X_add_C, ç]; exact 𝓼
    have γ : χ.coeff (j + 2) = P.coeff (j + 2) := by
      simpa only [C_1, Ē, one_pow, ç] using ἄ P 𝓼 (u : ℝ) 1 one_ne_zero
    have A : δ * N ≤ ‖∑ x ∈ ó (0 : ℤ) (N : ℤ), Ì ((χ.eval (x : ℝ) : ℝ) : Ê)‖ := by
      convert a using 2
      rw [ϲ, ϲ]
      simp only [Ş, Ἂ, đ]
      exact (ċ rfl λ n _ ↦ by
        simp only [χ, eval_comp, Ϩ, eval_X, Χ, ϟ, Ὑ, Ἡ (n : ℝ) (u : ℝ)]).symm
    let B : ℝ := δ⁻¹
    have ι : 1 ≤ B := (one_le_inv₀ Z).2 S
    have 𝓿 : (1 : ℝ) ≤ U := by exact_mod_cast ı 𝔈 (by positivity : 0 < 8 ^ d)
    obtain ⟨L, f⟩ : ∃ L : ℝ, L = U * B ^ (2 * d) := ⟨_, rfl⟩
    have O : 1 ≤ L := f ▸ υ 𝓿 (ă ι)
    have G : (𝓹 : ℝ) / δ ^ (6 * d + 4) = 122880 * (j + 2) * 2 ^ (j + 1) * L ^ 3 * B ^ 4 := by
      rw [o, f, Ă, ← Ϫ]; dsimp [B]; push_cast; ring
    have l : (122880 : ℝ) * (j + 2) * 2 ^ (j + 1) * L ^ 3 * B ^ 4 ≤ N := by
      rw [← G]; exact (Ἒ (ê Z _)).2 ψ
    have 𝓽 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := ă (by norm_num)
    have η : (1 : ℝ) ≤ (j + 2 : ℝ) := by linarith [Ï (α := ℝ) j]
    have 𝓤 : 1 ≤ B ^ 2 := ă ι
    have 𝓦 : B ^ 2 ≤ B ^ 4 := ϑ ι (by decide)
    have 𝓳 : L ≤ L ^ 3 := le_self_pow₀ O (by decide)
    have 𝓶 : L ^ 2 ≤ L ^ 3 := ϑ O (by decide)
    have i (c b x y : ℝ) (𝔗 : c ≤ 122880) (𝔙 : b ≤ j + 2) (𝔎 : x ≤ L ^ 3) (𝔘 : y ≤ B ^ 4)
        (𝔚 : 0 ≤ c) (z : 0 ≤ b) (Y : 0 ≤ x) (𝔊 : 0 ≤ y) :
        c * b * x * y ≤ 122880 * (j + 2) * 2 ^ (j + 1) * L ^ 3 * B ^ 4 := by
      calc c * b * x * y = c * b * 1 * x * y := by ring
        _ ≤ _ := by gcongr
    have μ : 32 * B ^ 2 ≤ N := by
      simpa using (i 32 1 1 (B ^ 2) (by norm_num) η (ă O) 𝓦 (by norm_num) Ě Ě (by positivity)).trans l
    have 𝔒 : 2 ≤ N := by exact_mod_cast (by nlinarith only [μ, 𝓤] : (2 : ℝ) ≤ N)
    have θ : 8 ≤ δ ^ 2 * (N / 2 : ℕ) := by
      have z : (N : ℝ) ≤ 2 * (N / 2 : ℕ) + 1 := by exact_mod_cast (show N ≤ 2 * (N / 2) + 1 by omega)
      have 𝔊 := Ë (by nlinarith only [μ, z, 𝓤] : 8 * B ^ 2 ≤ (N / 2 : ℕ)) (ą δ)
      rwa [show δ ^ 2 * (8 * B ^ 2) = 8 by dsimp [B]; field_simp] at 𝔊
    obtain ⟨D, W, k⟩ := Έ χ V 𝓸 (𝓐 N 2) Z θ A
    let T : ℝ := δ ^ 2 / 8
    have τ : 0 < T := by positivity
    have 𝓯 : T ≤ 1 := by dsimp [T]; nlinarith only [Z, S]
    have ξ : (𝓷 : ℝ) / T ^ d = L := by
      rw [f]; dsimp [T, U, B]; rw [div_pow, Ὅ, Ă, Ϫ, ← Ĺ]; push_cast; ring
    let K := ⌊L⌋₊
    have g : 0 < K := Nat.floor_pos.2 O
    have 𝔁 : (K : ℝ) ≤ L := Ὧ (by positivity)
    let α : ℝ := -(j + 2 : ℝ) * P.coeff (j + 2)
    let ε : ℝ := (2 : ℝ) ^ (j + 1) * L / (N : ℝ) ^ (j + 1)
    have F : ∀ h : ℤ, ∃ (q : ℕ) (p : ℤ), (0 < q ∧ q ≤ K) ∧
        (h ∈ D → |(q : ℝ) * ((h : ℝ) * α) - p| ≤ ε) := λ h ↦ by
      by_cases 𝓺 : h ∈ D
      · obtain ⟨_, _, σ, ω, 𝓨, β⟩ := k h 𝓺
        let R := χ - χ.comp (X + C (h : ℝ))
        let 𝓮 := max 0 (-h); let 𝓪 := min (N : ℤ) ((N : ℤ) - h); let M := (𝓪 - 𝓮).toNat
        have 𝓾 : M ≤ N := by
          simpa only [Ϡ, Ş, Ἂ] using
            Ὀ (s := ó 𝓮 𝓪) (t := ó (0 : ℤ) (N : ℤ)) (λ x 𝔎 ↦ by simp only [𝓮, 𝓪, Ϙ, max_le_iff, ὼ] at 𝔎 ⊢; omega)
        have 𝓵 : N ≤ 2 * M := by have : N - N / 2 ≤ M := (by simpa only [Ϡ] using 𝓨); omega
        have J : 0 < M := by omega
        have ζ : (𝓷 : ℝ) ≤ T ^ d * M := by
          rw [← Ἒ (ê τ d), ξ]
          have 𝔂 : 2 * L ≤ N := by
            simpa using (i 2 1 L 1 (by norm_num) η 𝓳 (ă ι) (by norm_num) Ě (by positivity) Ě).trans l
          have 𝓩 : (N : ℝ) ≤ 2 * M := by exact_mod_cast 𝓵
          linarith only [𝔂, 𝓩]
        have H : T * M ≤ ‖∑ x ∈ ó 𝓮 𝓪, Ì ((R.eval (x : ℝ) : ℝ) : Ê)‖ :=
          (Ë (ί.2 𝓾) τ.le).trans (by simpa only [T, mul_div_right_comm] using β)
        obtain ⟨q, 𝔀, 𝓲, p, 𝓻⟩ := 𝔐 R 𝓮 𝓪 T σ J τ 𝓯 ζ H
        rw [ξ] at 𝓲
        refine ⟨q, p, ⟨𝔀, Nat.le_floor 𝓲⟩, λ _ ↦ ?_⟩
        rw [show R.coeff (j + 1) = (h : ℝ) * α by rw [ω, γ]; dsimp [α]; push_cast; ring,
          show (𝓷 : ℝ) / (T ^ d * (M : ℝ) ^ (j + 1)) = L / (M : ℝ) ^ (j + 1) by rw [← Ἥ, ξ]] at 𝓻
        refine 𝓻.trans ((div_le_div_iff₀ (ê (Ė.2 J) _) (ê 𝓥 _)).2 ?_)
        have κ := ü 𝓥.le (by exact_mod_cast 𝓵 : (N : ℝ) ≤ 2 * M) (j + 1)
        rw [Ć] at κ
        linarith only [Ë κ (by linarith only [O] : 0 ≤ L)]
      · exact ⟨1, 0, ⟨by decide, g⟩, λ 𝔍 ↦ (𝓺 𝔍).elim⟩
    choose q p 𝔀 𝓻 using F
    let ρ : ℝ := δ ^ 2 / (32 * K)
    have 𝓧 : 0 < ρ := by positivity
    have 𝓱 : ρ ≤ 1 := (ό (by positivity)).2 (by nlinarith only [Z, S, (by exact_mod_cast g : (1 : ℝ) ≤ K)])
    have e : ρ⁻¹ ≤ 32 * L * B ^ 2 := by
      rw [show ρ⁻¹ = 32 * K * B ^ 2 by dsimp [ρ, B]; field_simp]; nlinarith only [𝔁, 𝓤]
    let Q := ⌈4 / ρ⌉₊
    have 𝔃 : 4 ≤ ρ * Q := (Ἒ 𝓧).1 (Nat.le_ceil _)
    have φ : 0 < Q := Nat.ceil_pos.2 (by positivity)
    have 𝔉 : (Q : ℝ) ≤ 160 * L * B ^ 2 := by
      have z : (Q : ℝ) < 4 / ρ + 1 := 𝒟 (by positivity)
      have Y : 1 ≤ 1 / ρ := (one_le_div 𝓧).2 𝓱
      rw [Ă] at z Y; linarith only [z, Y, e]
    have 𝓬 : (Q : ℝ) * ε * ρ⁻¹ ≤ 5120 * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1) :=
      calc (Q : ℝ) * ε * ρ⁻¹ ≤ (160 * L * B ^ 2) * ε * (32 * L * B ^ 2) := by gcongr
        _ = _ := by dsimp [ε]; ring
    have ν : (N : ℝ) ≤ (N : ℝ) ^ (j + 1) := le_self_pow₀ (by exact_mod_cast 𝓸) (ὗ j)
    have 𝓣 : 16 * ((Q : ℝ) * ε) * ρ⁻¹ ≤ 1 := by
      have z : 16 * ((Q : ℝ) * ε) * ρ⁻¹ ≤ 81920 * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1) :=
        calc _ = 16 * ((Q : ℝ) * ε * ρ⁻¹) := by ring
          _ ≤ 16 * (5120 * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1)) := by gcongr
          _ = _ := by ring
      have Y : 81920 * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 ≤ (N : ℝ) ^ (j + 1) :=
        ((by gcongr; linarith : 81920 * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 ≤ 122880 * (j + 2) * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4).trans l).trans ν
      exact z.trans ((ό (by positivity)).2 Y)
    have w : 16 * ((Q : ℝ) * ε) ≤ ρ := by
      have := Ú 𝓣 𝓧.le; rwa [ś, ὢ 𝓧.ne', ç, Ē] at this
    have 𝔄 : 4 ≤ ρ * N := by
      rw [← Ἒ 𝓧, Ă]
      have Y : 128 * L * B ^ 2 ≤ N := by
        simpa [ś] using (i 128 1 L (B ^ 2) (by norm_num) η 𝓳 𝓦 (by norm_num) Ě (by positivity) (by positivity)).trans l
      linarith only [e, Y]
    have 𝓭 : (K : ℝ) * (ρ * N) ≤ D.card := by
      have z : (K : ℝ) * (ρ * N) = δ ^ 2 * N / 32 := by dsimp [ρ]; have : (K : ℝ) ≠ 0 := (by positivity); field_simp
      rw [z]; exact (by nlinarith only [(by exact_mod_cast (show N ≤ 4 * (N / 2) by omega) : (N : ℝ) ≤ 4 * (N / 2 : ℕ)), ą δ] :
        δ ^ 2 * N / 32 ≤ δ ^ 2 * (N / 2 : ℕ) / 8).trans W
    obtain ⟨r, 𝔏, 𝓫, m, 𝔔⟩ := ᾐ D q p 𝓸 g φ 𝓧
      (by positivity) 𝔃 𝔄 w (by linarith only [w, 𝓱, show 0 ≤ (Q : ℝ) * ε by positivity]) 𝓭
      (λ h 𝓺 ↦ (k h 𝓺).2.1.le.trans (by exact_mod_cast 𝓐 N 2)) (λ h _ ↦ 𝔀 h) 𝓻
    refine ⟨(j + 2) * r, ı (by omega) 𝔏, ?_, -m, ?_⟩
    · rw [G]
      have 𝔓 : (r : ℝ) ≤ 160 * L ^ 2 * B ^ 2 := by
        calc (r : ℝ) ≤ (Q : ℝ) * K := by exact_mod_cast 𝓫
          _ ≤ (160 * L * B ^ 2) * L := by gcongr
          _ = _ := by ring
      calc (((j + 2) * r : ℕ) : ℝ) = (j + 2) * (r : ℝ) := by push_cast; ring
        _ ≤ (j + 2) * (160 * L ^ 2 * B ^ 2) := by gcongr
        _ = 160 * (j + 2) * L ^ 2 * B ^ 2 := by ring
        _ ≤ _ := i 160 (j + 2) (L ^ 2) (B ^ 2) (by norm_num) ú 𝓶 𝓦 (by norm_num) (by positivity) (by positivity) (by positivity)
    · rw [show (((j + 2) * r : ℕ) : ℝ) * P.coeff (j + 2) - ((-m : ℤ) : ℝ) = -((r : ℝ) * α - m) by dsimp [α]; push_cast; ring, abs_neg]
      refine 𝔔.trans ?_
      rw [show 24 * (Q : ℝ) * ε / (ρ * N) = (24 * ((Q : ℝ) * ε * ρ⁻¹)) / N by field_simp, ← Ἥ, G]
      have Y : 24 * ((Q : ℝ) * ε * ρ⁻¹) ≤ 122880 * (j + 2) * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1) := by
        have 𝔅 := Ë 𝓬 (by norm_num : (0 : ℝ) ≤ 24)
        have 𝔇 : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1) := by positivity
        nlinarith only [𝔅, η, 𝔇, show 24 * (5120 * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1)) =
          122880 * ((2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1)) by ring,
          show 122880 * (j + 2) * (2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1) =
          122880 * (j + 2) * ((2 : ℝ) ^ (j + 1) * L ^ 3 * B ^ 4 / (N : ℝ) ^ (j + 1)) by ring]
      exact (Ή Y 𝓥.le).trans_eq (by rw [Ἥ, ← ô])
end
section
variable {E : Type*} [Į E] [Ő ℝ E]
lemma ť.𝓅 [Ģ ℝ E] [Ŕ E] [Ř E]
    {k C d : ℕ} (r : ť k C d) (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
    {t : ℝ} (o : 0 < t) (α : E) (N : ℕ)
    (h : (C : ℝ) * (8 * Á Λ t 0) ^ d ≤ 2 * N + 1)
    (e : Ð Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ Æ Λ ∧ ξ ≠ 0 ∧
      ‖ξ‖ ≤ √t * Î (finrank ℝ E) (Á Λ t 0) ∧
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C * (8 * Á Λ t 0) ^ d ∧
        ∃ p : ℤ, |(q : ℝ) * inner ℝ ξ α - p| ≤
          C * (8 * Á Λ t 0) ^ d / (2 * (N : ℝ) + 1) ^ k := by
  obtain ⟨ξ, l, u, i, b⟩ := ᾇ Λ o k α N e
  let B := 8 * Á Λ t 0
  have s : 1 ≤ B := by dsimp [B]; linarith [Ţ Λ o]
  let P : ě ℝ := Polynomial.C (inner ℝ ξ α) * Polynomial.X ^ k
  have a : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  have f : ó (-(N : ℤ)) ((N : ℤ) + 1) = ë (-(N : ℤ)) (N : ℤ) := by
    ext n; simp only [Ϙ, č]; omega
  have j : (∑ n ∈ ó (-(N : ℤ)) ((N : ℤ) + 1), Ì ((P.eval (n : ℝ) : ℝ) : Ê)) =
      ∑ n ∈ ë (-(N : ℤ)) (N : ℤ), Ù ξ ((n : ℝ) ^ k • α) := by
    rw [f]; refine ċ rfl λ n _ ↦ ?_
    simp [P, Ù, Ž, Ķ (inner ℝ ξ α)]
  have g : (ë (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [← f, Ϡ, a]
  have c : B⁻¹ * ((N : ℤ) + 1 - -(N : ℤ)).toNat ≤
      ‖∑ n ∈ ó (-(N : ℤ)) ((N : ℤ) + 1), Ì ((P.eval (n : ℝ) : ℝ) : Ê)‖ := by
    rw [ŉ, norm_div, ὄ, g] at b
    rw [j, a]; exact (ø (by positivity : (0 : ℝ) < (2 * N + 1 : ℕ))).1 b.le
  obtain ⟨q, w, m, p, v⟩ := r P (-(N : ℤ)) ((N : ℤ) + 1) B⁻¹ (Polynomial.natDegree_C_mul_X_pow_le _ _)
    (by omega) (Ł.2 (by linarith)) (ῲ s)
    (by rw [Ϫ, inv_mul_eq_div, a]; exact (ø (by positivity)).2 (by simpa using h)) c
  refine ⟨ξ, l, u, i, q, w, ?_, p, ?_⟩
  · simpa only [B, Ϫ, ὥ] using m
  · simpa only [P, Polynomial.coeff_C_mul_X_pow, Ρ, a, B, div_mul_eq_div_div, Ϫ, ὥ,
      Ħ, ė, ϙ, ű] using v
lemma ᾷ (α ξ ζ : E) (m p : ℤ) (q j : ℕ)
    (c : ξ = (m : ℝ) • ζ) {η : ℝ} (a : |(q : ℝ) * inner ℝ ξ α - p| ≤ η) :
    Ĉ ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : Ê) ≤
      |(((q : ℤ) * m : ℤ) : ℝ)| ^ j * η := by
  rw [ϐ]
  refine (round_le _ (((q : ℤ) * m) ^ j * p)).trans ?_
  have b : inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) - ((((q : ℤ) * m) ^ j * p : ℤ) : ℝ) =
      ((((q : ℤ) * m : ℤ) : ℝ) ^ j) * ((q : ℝ) * inner ℝ ξ α - p) := by
    rw [c, Ž, ἆ, ô]; push_cast; ring
  rw [b, ī, abs_pow]
  exact Ë a (ř (Κ _) _)
lemma ᾑ [Ģ ℝ E] [Ŕ E] [Ř E]
    (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
    (ξ : E) (s : ξ ≠ 0) (e : ξ ∈ Æ Λ)
    {t L : ℝ} (h : 0 < t) (q : 0 ≤ L) (d : ‖ξ‖ ≤ √t * L) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧
      ‖ζ‖ ≤ √t * L ∧ ζ ∈ Æ Λ ∧
      w ∈ Λ ∧ inner ℝ ζ w = 1 ∧
      √t ≤ ‖ζ‖ * (exp π * Á Λ t 0) ∧
      |(m : ℝ)| ≤ L * (exp π * Á Λ t 0) := by
  obtain ⟨m, ζ, w, u, b, i, f, g, j, o⟩ :=
    ᾲ Λ (Ὃ (K := ℝ)) ξ s ((ŧ Λ ξ).1 e)
  have a := (ŧ Λ ζ).2 g
  have c := ᾖ (Æ Λ) ζ a i (Ł.2 h)
  rw [← Ļ Λ h, Real.sqrt_inv] at c
  have k : √t ≤ ‖ζ‖ * (exp π * Á Λ t 0) := by
    have n := Ë c (õ (Ü π) (Β.2 h)).le
    have l : exp π * √t * exp (-π) = √t := by
      rw [mul_right_comm, ← Ę, add_neg_cancel, Ὤ, Ē]
    have r : exp π * √t * ((√t)⁻¹ * ‖ζ‖ * Á Λ t 0) =
        ‖ζ‖ * (exp π * Á Λ t 0) := by
      have : √t ≠ 0 := (Β.2 h).ne'; field_simp
    rwa [l, r] at n
  refine ⟨m, ζ, w, u, b, i, f.trans d, a, j, o, k, ?_⟩
  have p : |(m : ℝ)| * ‖ζ‖ ≤ L * (exp π * Á Λ t 0) * ‖ζ‖ := by
    calc |(m : ℝ)| * ‖ζ‖ = ‖ξ‖ := by rw [b, ĵ, Ā]
      _ ≤ √t * L := d
      _ ≤ _ := by linarith [Ú k q]
  nlinarith [Ϟ.2 i]
end
lemma ᾢ (ι : Type*) [ù ι] {t : ℝ} (d : 0 < t) :
    Á (Ĕ ι) t 0 ≤ (1 + 2 * t) ^ card ι := by
  classical
  rw [Ļ _ d, ᾥ]
  unfold Ä
  rw [← (Ἷ ι).tsum_eq]
  have j (z : ι → ℤ) : exp (-π * t⁻¹ * ‖(0 : ĕ ℝ ι) - (Ἷ ι z : ĕ ℝ ι)‖ ^ 2) =
      ∏ i, exp (-π / t * (z i : ℝ) ^ 2) := by
    change exp (-π * t⁻¹ * ‖(0 : ĕ ℝ ι) - (ἁ ι z : ĕ ℝ ι)‖ ^ 2) = _
    rw [ğ, Đ, EuclideanSpace.real_norm_sq_eq, ů, Real.exp_sum]
    simp [ῇ, Ă]
  simp_rw [j]
  let r := exp (-1 / t)
  have l : 0 < r := Ü _
  have e : r < 1 := 𝒢.2 (div_neg_of_neg_of_pos (by norm_num) d)
  have a : HasSum (λ n : ℤ ↦ r ^ n.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
    have h := hasSum_geometric_of_lt_one l.le e
    refine HasSum.of_nat_of_neg_add_one (by simpa using h) ?_
    convert! h.mul_left r using 1; funext n
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by rw [Int.natAbs_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]; rfl
    rw [this, ô, Ķ]
  have b : (∑' n : ℤ, r ^ n.natAbs) ≤ 1 + 2 * t := by
    rw [a.tsum_eq, show (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) by ring]
    apply (ę (by linarith)).2
    have q := Ë (ŋ (1 / t)) (õ d l).le
    have o : r * exp (1 / t) = 1 := by dsimp [r]; rw [← Ę, show -1 / t + 1 / t = 0 by ring, Ὤ]
    have p : t * r * (1 / t + 1) = t * r + r := by field_simp; ring
    have u : t * r * exp (1 / t) = t := by rw [ś, o, ç]
    rw [p, u] at q; nlinarith
  have g (s : Ń ℤ) : (∑ n ∈ s, exp (-π / t * (n : ℝ) ^ 2)) ≤ 1 + 2 * t := by
    refine (Ċ λ n _ ↦ ?_).trans ((a.summable.sum_le_tsum s (λ _ _ ↦ by positivity)).trans b)
    rw [← Ů]; apply ĥ.2
    have x : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by exact_mod_cast (show n.natAbs ≤ n.natAbs ^ 2 by simpa [pow_two] using Nat.le_mul_self n.natAbs)
    have m : (n.natAbs : ℝ) = |(n : ℝ)| := by simp
    rw [m, sq_abs] at x
    have k : |(n : ℝ)| ≤ π * (n : ℝ) ^ 2 := by nlinarith [Ó (show 0 ≤ π - 1 by linarith [Ὕ]) (ą (n : ℝ))]
    have w := Ú k (ϥ.2 d.le)
    rw [m]; simp [Ă] at w ⊢; nlinarith
  refine Real.tsum_le_of_sum_le (λ _ ↦ 𝒮 λ _ _ ↦ (Ü _).le) λ s ↦ ?_
  let T := s.biUnion (λ z ↦ Finset.univ.image z)
  have c : s ⊆ Fintype.piFinset (λ _ : ι ↦ T) := λ z v ↦ Fintype.mem_piFinset.2 λ i ↦
    Finset.mem_biUnion.2 ⟨z, v, į.2 ⟨i, 𝓎 i, rfl⟩⟩
  refine (ᾗ c (λ _ _ _ ↦ 𝒮 λ _ _ ↦ (Ü _).le)).trans ?_
  let f (n : ℤ) := exp (-π / t * (n : ℝ) ^ 2)
  change (∑ z ∈ Fintype.piFinset (λ _ : ι ↦ T), ∏ i, f (z i)) ≤ _
  rw [Finset.sum_prod_piFinset]
  simp only [Finset.prod_const, 𝓆]
  exact ü (𝒾 λ _ _ ↦ (Ü _).le) (g T) _
lemma Ᾰ {E : Type*} [Į E] [NormedSpace ℝ E]
    (Λ : É ℤ E) (α : E) (k N : ℕ) (n : ℤ) (e : n ≠ 0) (b : |n| ≤ (N : ℤ))
    (m : E) (d : m ∈ Λ) {R : ℝ} (a : ‖(n : ℝ) ^ k • α - m‖ < R) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ k • α - v‖ < R := by
  by_cases c : 0 ≤ n
  · refine ⟨n.toNat, by omega, by rw [İ c] at b; omega, m, d, ?_⟩
    simpa [show (n.toNat : ℝ) = n by exact_mod_cast Ὂ c] using a
  · refine ⟨(-n).toNat, by omega, by rw [abs_of_neg (by omega)] at b; omega, (-1 : ℝ) ^ k • m, ?_, ?_⟩
    · simpa only [← ĭ ℝ, Int.cast_pow, Ἓ, ά] using Λ.smul_mem ((-1 : ℤ) ^ k) d
    · rw [show ((-n).toNat : ℝ) = -n by exact_mod_cast Ὂ (by omega),
        neg_eq_neg_one_mul, Ć, mul_smul, ← ŵ, ĵ]
      simpa using a
section
def é (C e d : ℕ) (A : ℝ) : ℝ :=
  1 + (C : ℝ) * (8 * A) ^ e * (exp π * A) * (Î d A + (d : ℝ) + 1)
lemma ϻ (C e d : ℕ) {A : ℝ} (h : 1 ≤ A) :
    1 ≤ é C e d A ∧
    (C : ℝ) * (8 * A) ^ e ≤ é C e d A ∧
    (C : ℝ) * (8 * A) ^ e * (Î d A * (exp π * A)) ≤ é C e d A ∧
    (C : ℝ) * (8 * A) ^ e * (exp π * A) ≤ ((d : ℝ) + 1)⁻¹ * é C e d A := by
  have f : 0 ≤ (C : ℝ) * (8 * A) ^ e := by positivity
  have g : 1 ≤ Î d A := by unfold Î; nlinarith [Č h, Ï (α := ℝ) d]
  have c : 1 ≤ exp π * A := by nlinarith [ŋ π, Ą]
  have a : 0 ≤ (C : ℝ) * (8 * A) ^ e * (exp π * A) := by positivity
  have b : (C : ℝ) * (8 * A) ^ e * (Î d A * (exp π * A)) ≤ é C e d A := by
    unfold é; nlinarith [Ó a (show 0 ≤ (d : ℝ) + 1 by positivity)]
  refine ⟨by unfold é; nlinarith [Ó a (show 0 ≤ Î d A + (d : ℝ) + 1 by linarith)],
    (Ň f c).trans ((Ň a g).trans (by nlinarith [b])), b, ?_⟩
  rw [inv_mul_eq_div, ø (by positivity)]
  unfold é; nlinarith [Ó a (by linarith : 0 ≤ Î d A)]
lemma 𝓋 {E : Type*} [Į E] [Ő ℝ E]
    [Ģ ℝ E] [Ŕ E] [Ř E]
    {j C e : ℕ} (φ : ť (j + 1) C e)
    (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
    {t : ℝ} (D : 0 < t) (α : E) (N : ℕ)
    (𝓤 : 2 * é C e (finrank ℝ E) (Á Λ t 0) ≤ N)
    (r : Ð Λ t (j + 1) α N < 1 / 2) :
    let A := Á Λ t 0
    let d := finrank ℝ E
    let L := Î d A
    let K := é C e d A
    let ε := ((d : ℝ) + 1)⁻¹
    ∃ (ζ : E) (H : ℕ) (β : (ã ζ).ker),
      å ℝ (ñ Λ (ã ζ)) ∧
      finrank ℝ (ã ζ).ker + 1 = d ∧
      Ð (ñ Λ (ã ζ)) (t * (1 + ε) ^ 2) (j + 1) β H ≤
        (2 * exp (4 * π + 1) * L * K) * Ð Λ t (j + 1) α N ∧
      Á (ñ Λ (ã ζ)) (t * (1 + ε) ^ 2) 0 ≤ exp 1 * L * A := by
  let A := Á Λ t 0; let d := finrank ℝ E
  let L := Î d A; let K := é C e d A
  let ε := ((d : ℝ) + 1)⁻¹; let B := (C : ℝ) * (8 * A) ^ e; let S := exp π * A
  have γ := Ţ Λ D
  have σ : 0 < L := ņ d γ
  obtain ⟨μ, ν, Q, W⟩ := ϻ C e d γ
  have v : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  have u : (0 : ℝ) < N := Ė.2 v
  obtain ⟨ξ, i, ω, k, q, τ, R, p, ρ⟩ := φ.𝓅 Λ D α N (by linarith) r
  obtain ⟨m, ζ, w, 𝓣, l, θ, n, a, M, U, ψ, G⟩ :=
    ᾑ Λ ξ ω i D σ.le k
  have η : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ B * (L * S) := by
    rw [Ų, Ὑ, ī, Nat.abs_cast]; exact Ĳ R G (Κ _) (by positivity)
  let H := ⌊(N : ℝ) / K⌋₊
  have P : 1 ≤ H := (Nat.le_floor_iff (by positivity)).2 (by rw [ø (by linarith)]; norm_num; linarith)
  have V : K * (H : ℝ) ≤ N := by simpa only [Ķ] using (ø (by linarith)).1 (Ὧ (by positivity : 0 ≤ (N : ℝ) / K))
  have O : (N : ℝ) ≤ 2 * K * H := by
    have := (div_lt_iff₀ (by linarith)).1 (Ὼ ((N : ℝ) / K))
    have : (1 : ℝ) ≤ H := by exact_mod_cast P
    nlinarith
  have κ : (H : ℝ) * (B * (L * S)) ≤ N := by nlinarith [Ë Q (Ï (α := ℝ) H)]
  have J : 0 < ε := Ł.2 (by positivity)
  have T : ε ≤ 1 := ῲ (by linarith [Ï (α := ℝ) d])
  have ι : (H : ℝ) * B * S ≤ ε * N := by
    nlinarith [Ë W (Ï (α := ℝ) H), Ë V J.le]
  have F := ὒ (ã ζ) w U
  have h : (finrank ℝ (ã ζ).ker : ℝ) * ε ≤ 1 := by
    rw [← Ă, ę (by positivity)]
    have : (finrank ℝ (ã ζ).ker : ℝ) ≤ d := by exact_mod_cast show finrank ℝ (ã ζ).ker ≤ d by omega
    linarith
  have y : √t * ((H : ℝ) ^ (j + 1) * (Ĉ ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : Ê) / ‖ζ‖)) ≤ ε := by
    have x : 0 < ‖ζ‖ := Ϟ.2 θ
    have Y : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (N : ℝ) ^ (j + 1) :=
      ρ.trans (Ϲ (by positivity) (ê u _) (ü u.le (by linarith) _))
    have Z := (ᾷ α ξ ζ m p q j l Y).trans
      (Ú (ü (Κ _) η j) (by positivity))
    have χ : √t / ‖ζ‖ ≤ S := (ę x).2 (by nlinarith [ψ])
    calc _ = ((H : ℝ) ^ (j + 1) * Ĉ ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : Ê)) * (√t / ‖ζ‖) := by ring
      _ ≤ ((H : ℝ) ^ (j + 1) * ((B * (L * S)) ^ j * (B / (N : ℝ) ^ (j + 1)))) * S := by
          have := ἂ ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : Ê); gcongr
      _ = (((H : ℝ) * (B * (L * S))) ^ j * ((H : ℝ) * B * S)) / (N : ℝ) ^ (j + 1) := by rw [Ć, ô (H : ℝ)]; ring
      _ ≤ ε := (ę (ê u _)).2 (calc _ ≤ (N : ℝ) ^ j * (ε * N) := by gcongr
            _ = _ := by rw [ô]; ring)
  obtain ⟨β, z, s⟩ := ᾠ Λ ζ θ a w M U
    ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) D J.le T h y
  have f := ᾦ Λ t (j + 1) α ((q : ℤ) * m) (mul_ne_zero (by exact_mod_cast τ.ne') 𝓣) H N
    ((Ú η (Ï _)).trans (by linarith)) μ O
  have g : 0 < √t := Β.2 D
  have b := Ë n (Ü 1).le
  refine ⟨ζ, H, β, Ἳ Λ (ã ζ) ((ŧ Λ ζ).1 a) w M U, F, ?_, ?_⟩
  · have o := z.trans (Ĳ b f (ϸ Λ t (j + 1) _ H) (by positivity))
    have δ := Ë o (Ü (4 * π)).le
    rw [show exp (4 * π) * (exp (-4 * π) * √t *
          Ð (ñ Λ (ã ζ)) (t * (1 + ε) ^ 2) (j + 1) β H) =
          √t * Ð (ñ Λ (ã ζ)) (t * (1 + ε) ^ 2) (j + 1) β H by
        rw [← ś, ← ś, ← Ę, show 4 * π + -4 * π = 0 by ring, Ὤ, Ē],
      show exp (4 * π) * (exp 1 * (√t * L) * (2 * K * Ð Λ t (j + 1) α N)) =
          √t * ((2 * exp (4 * π + 1) * L * K) * Ð Λ t (j + 1) α N) by
        rw [Ę]; ring] at δ
    exact (ὀ g).1 δ
  · have c := s.trans (Ú b (ń Λ t 0))
    rw [show exp 1 * (√t * L) * A = √t * (exp 1 * L * A) by ring] at c
    exact (ὀ g).1 c
def ġ (d : ℕ) (A : ℝ) : ℝ := exp 10 * ((d : ℝ) + log A + 1) ^ 2
def ć (C e : ℕ) : ℝ := (10 + 8 * exp (4 * π + 1)) * (1 + 2 * exp π * (C : ℝ) * (8 : ℝ) ^ e)
lemma Ὶ {E : Type} [Į E] [Ő ℝ E]
    [Ģ ℝ E] [Ŕ E] [Ř E]
    {j C e : ℕ} (φ : ť (j + 1) C e)
    (Λ : É ℤ E) [Þ Λ] [å ℝ Λ]
    {t : ℝ} (γ : 0 < t) (α : E) (N : ℕ) :
    let A := Á Λ t 0
    let d := finrank ℝ E
    let M := ġ d A
    1 ≤ (ć C e * A ^ (e + 1) * M ^ (d * (e + 1) + 2)) ^ (d + 1) *
      Ð Λ t (j + 1) α N := by
  let A := Á Λ t 0
  let D := finrank ℝ E
  let M := ġ D A
  let U := A * M ^ D
  have L := Ţ Λ γ
  have Y : 1 ≤ (D : ℝ) + log A + 1 := by linarith [Č L, Ï (α := ℝ) D]
  have F : 1 ≤ M := by
    dsimp [M, ġ]
    exact υ (by linarith [ŋ (10 : ℝ)]) (ă Y)
  have v : 1 ≤ U := L.trans (Ň (by linarith) (ă F))
  have O : exp 1 * Î D U ≤ M := by
    let Z := (D : ℝ) + log A + 1
    have S : (D : ℝ) ≤ Z := by dsimp [Z]; linarith [Č L]
    have K : (D : ℝ) * log Z ≤ Z ^ 2 := by
      have := Ĳ S (Ὓ (by linarith)) (Č Y) (by linarith)
      nlinarith
    have s : log U = log A + (D : ℝ) * (10 + 2 * log Z) := by
      dsimp only [U, M, ġ, Z]
      rw [ŕ (by linarith) (by positivity), ϡ,
        ŕ (Ü _).ne' (ê (by linarith) 2).ne', Real.log_exp, ϡ]; norm_num
    have ρ : Î D U ≤ 52 * Z ^ 2 := by
      unfold Î; rw [s]; have : (D : ℝ) + log A + 1 = Z := rfl; nlinarith
    have 𝓦 : 52 * exp (1 : ℝ) ≤ exp (10 : ℝ) := by
      have ε := ü (by norm_num : (0 : ℝ) ≤ 2) (by linarith [ŋ (1 : ℝ)] : (2 : ℝ) ≤ exp 1) 9
      rw [← Ů] at ε; norm_num at ε
      calc _ ≤ exp 9 * exp 1 := by gcongr; linarith
        _ = _ := by rw [← Ę]; norm_num
    calc _ ≤ exp 1 * (52 * Z ^ 2) := by gcongr
      _ = 52 * exp 1 * Z ^ 2 := by ring
      _ ≤ exp 10 * Z ^ 2 := by gcongr
  let V := ć C e * U ^ (e + 1) * M ^ 2
  have 𝓥 : Î D U ≤ M := by nlinarith [ŋ (1 : ℝ), (ņ D v).le]
  let b := 2 * exp π * (C : ℝ) * (8 : ℝ) ^ e
  let X := (1 + b) * U ^ (e + 1) * M
  have η : 1 ≤ U ^ (e + 1) * M := by nlinarith [ă v (n := e + 1)]
  have ω : 1 ≤ X := by have : 0 ≤ b := (by positivity); dsimp [X]; nlinarith
  have 𝓣 : é C e D U ≤ X := by
    have δ : Î D U + (D : ℝ) + 1 ≤ 2 * M := by
      have : (D : ℝ) + 1 ≤ Î D U := by unfold Î; linarith [Č v, Ï (α := ℝ) D]
      linarith
    have W : (C : ℝ) * (8 * U) ^ e * (exp π * U) * (Î D U + D + 1) ≤ b * (U ^ (e + 1) * M) := by
      calc _ ≤ (C : ℝ) * (8 * U) ^ e * (exp π * U) * (2 * M) := by gcongr
        _ = _ := by dsimp [b]; rw [Ć, ô]; ring
    dsimp [é, X]; nlinarith
  have m : V = (10 + 8 * exp (4 * π + 1)) * (X * M) := by dsimp [V, ć, X, b]; ring
  have θ : X ≤ X * M := Ň (by linarith) F
  have κ : 0 ≤ exp (4 * π + 1) * (X * M) := by positivity
  have 𝓤 : 2 ≤ V := by rw [m]; nlinarith
  have τ : 4 * é C e D U + 1 ≤ V := by rw [m]; nlinarith
  have G : 2 * exp (4 * π + 1) * Î D U * é C e D U ≤ V := by
    have σ : 2 * exp (4 * π + 1) * Î D U * é C e D U ≤
        2 * exp (4 * π + 1) * (X * M) := by
      calc _ ≤ 2 * exp (4 * π + 1) * M * X := by
            have := (ņ D v).le; have := (ϻ C e D v).1; gcongr
        _ = _ := by ring
    rw [m]; nlinarith
  have r : ∀ (d : ℕ) (f : Type) [Į f] [Ő ℝ f]
      [Ģ ℝ f] [Ŕ f] [Ř f]
      (a : É ℤ f) [Þ a] [å ℝ a]
      {c : ℝ}, 0 < c → ∀ (k : f) (i : ℕ),
      finrank ℝ f = d → d ≤ D → Á a c 0 * M ^ d ≤ U →
      1 ≤ V ^ (d + 1) * Ð a c (j + 1) k i := by
    intro d; induction d with
    | zero => intro f _ _ _ _ _ a _ _ c _ k i q _ _; rw [ᾤ a q]; simpa using (by linarith : 1 ≤ V)
    | succ d ψ =>
      intro f _ _ _ _ _ a _ _ c x k i q 𝓧 l
      have o := Ţ a x
      have w : Á a c 0 ≤ U := (Ň (by linarith) (ă F)).trans l
      have R : (finrank ℝ f : ℝ) ≤ D := by exact_mod_cast show finrank ℝ f ≤ D by omega
      have χ : Î (finrank ℝ f) (Á a c 0) ≤ Î D U := by
        unfold Î; linarith [ϖ (by linarith) w]
      have μ : é C e (finrank ℝ f) (Á a c 0) ≤ é C e D U := by
        unfold é; have := (ņ (finrank ℝ f) o).le; gcongr
      have y := ϸ a c (j + 1) k i
      have g (h : 1 ≤ V * Ð a c (j + 1) k i) : 1 ≤ V ^ (d + 1 + 1) * Ð a c (j + 1) k i := by
        calc _ ≤ V ^ (d + 1) * (V * Ð a c (j + 1) k i) :=
              h.trans (Ῥ (Ó (by linarith) y) (ă (by linarith)))
          _ = _ := by rw [ô]; ring
      by_cases P : Ð a c (j + 1) k i < 1 / 2
      · by_cases Q : 2 * é C e (finrank ℝ f) (Á a c 0) ≤ (i : ℝ)
        · obtain ⟨ζ, H, β, ι, T, u, p⟩ := 𝓋 φ a x k i Q P
          let : å ℝ (ñ a (ã ζ)) := ι
          have B : Á (ñ a (ã ζ))
              (c * (1 + ((finrank ℝ f : ℝ) + 1)⁻¹) ^ 2) 0 * M ^ d ≤ U := by
            have ξ : Á (ñ a (ã ζ))
                (c * (1 + ((finrank ℝ f : ℝ) + 1)⁻¹) ^ 2) 0 ≤ M * Á a c 0 :=
              p.trans (by gcongr; exact (by gcongr : exp 1 * Î _ _ ≤ exp 1 * Î D U).trans O)
            calc _ ≤ (M * Á a c 0) * M ^ d := by gcongr
              _ = Á a c 0 * M ^ (d + 1) := by rw [ô]; ring
              _ ≤ U := l
          have J := ψ (ã ζ).ker (ñ a (ã ζ)) (by positivity) β H (by omega) (by omega) B
          have ν : 2 * exp (4 * π + 1) * Î (finrank ℝ f) (Á a c 0) *
              é C e (finrank ℝ f) (Á a c 0) ≤ V := by
            have := (ņ (finrank ℝ f) o).le
            have := (ņ D v).le
            have := (ϻ C e (finrank ℝ f) o).1
            exact (by gcongr : _ ≤ 2 * exp (4 * π + 1) * Î D U * é C e D U).trans G
          calc _ ≤ V ^ (d + 1) * (V * Ð a c (j + 1) k i) :=
                J.trans (Ë (u.trans (by gcongr)) (by positivity))
            _ = _ := by rw [ô]; ring
        · exact g ((o.trans (ῂ a c j i k)).trans (Ú (by linarith) y))
      · exact g (by nlinarith)
  have z := r D E Λ γ α N rfl ú ú
  rwa [show V = ć C e * A ^ (e + 1) * M ^ (D * (e + 1) + 2) by
    dsimp [V, U]; rw [Ć, ← Ĺ, Ŷ]; ring] at z
def ē (e : ℕ) : ℕ := 15 * (e + 1) + 23
def ÿ (C e : ℕ) : ℝ := 2 + 121 * exp 10 + ć C e + ē e
lemma ᾰ {j C e : ℕ} (κ : ť (j + 1) C e)
    {ι : Type} [ù ι] (α : ι → ℝ) (N : ℕ) {R : ℝ} (B : 0 < R) (H : R ≤ 1)
    (ε : (ÿ C e * ((card ι : ℝ) + 1) / R) ^
      (ē e * (card ι + 1) ^ 2) ≤ N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  let d := card ι
  let X := ÿ C e * ((d : ℝ) + 1) / R
  have β : 0 ≤ ć C e := by unfold ć; positivity
  have b : 2 ≤ ÿ C e ∧ 121 * exp 10 ≤ ÿ C e ∧
      ć C e ≤ ÿ C e ∧ (ē e : ℝ) ≤ ÿ C e := by
    unfold ÿ
    have := (Ü (10 : ℝ)).le; have : (0 : ℝ) ≤ ē e := Ï _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have y : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Ï (α := ℝ) d]
  have f : ÿ C e ≤ X := (ø B).2 (by nlinarith only [b.1, y, B, H])
  have h : 2 ≤ X := b.1.trans f
  have F : (d : ℝ) + 1 ≤ X := (ø B).2 (by nlinarith only [b.1, y, B, H])
  have Y : 1 ≤ X * R := by dsimp [X]; rw [ὡ _ B.ne']; nlinarith only [b.1, y]
  have c : 0 < X := by linarith only [h]
  have L : 0 < X ^ 8 := ê c _
  let a : ĕ ℝ ι := WithLp.toLp 2 α
  let Λ := Ĕ ι
  let A := Á Λ (X ^ 8) 0
  have T := Ţ Λ L
  have O : A ≤ X ^ (10 * d) := by
    have s : 1 + 2 * X ^ 8 ≤ X ^ 10 := by
      have P := Ú (show (3 : ℝ) ≤ X ^ 2 by nlinarith only [h]) (ř c.le 8)
      nlinarith only [P, ă (by linarith only [h] : 1 ≤ X) (n := 8), show X ^ 2 * X ^ 8 = X ^ 10 by ring]
    exact (ᾢ ι L).trans ((ü (by positivity) s d).trans_eq (Ĺ X 10 d).symm)
  have μ : ġ d A ≤ X ^ 5 := by
    have p : log A ≤ 10 * (d : ℝ) * log X := by
      simpa [ϡ, ė] using ϖ (by linarith only [T]) O
    have z : (d : ℝ) * log X ≤ X ^ 2 := by
      have := Ĳ (by linarith only [F] : (d : ℝ) ≤ X) (Ὓ c.le) (Č (by linarith only [h])) c.le
      nlinarith only [this, h]
    have ρ : (d : ℝ) + log A + 1 ≤ 11 * X ^ 2 := by nlinarith only [F, p, z, h]
    calc ġ d A ≤ exp 10 * (11 * X ^ 2) ^ 2 := by
          unfold ġ; have := Č T; gcongr
      _ = 121 * exp 10 * X ^ 4 := by ring
      _ ≤ X * X ^ 4 := by gcongr; exact b.2.1.trans f
      _ = X ^ 5 := by ring
  let D := (ć C e * A ^ (e + 1) * (ġ d A) ^ (d * (e + 1) + 2)) ^ (d + 1)
  have M : 0 < ġ d A :=
    õ (Ü _) (ê (by linarith only [Č T, Ï (α := ℝ) d]) 2)
  have t : 0 < D := by
    have : 0 < ć C e := by unfold ć; positivity
    positivity
  have g : 2 * D * (2 : ℝ) ^ d * A ≤ X ^ (ē e * (d + 1) ^ 2) := by
    have l : ć C e * A ^ (e + 1) * ġ d A ^ (d * (e + 1) + 2) ≤ X ^ (15 * d * (e + 1) + 11) :=
      calc _ ≤ X * (X ^ (10 * d)) ^ (e + 1) * (X ^ 5) ^ (d * (e + 1) + 2) := by
            have := b.2.2.1.trans f; gcongr
        _ = _ := by rw [← Ĺ, ← Ĺ, ← pow_succ', ← Ŷ]; congr 1; ring
    have Z : D ≤ X ^ ((15 * d * (e + 1) + 11) * (d + 1)) := by simpa [D, ← Ĺ] using ü (by positivity) l (d + 1)
    calc _ ≤ X * X ^ ((15 * d * (e + 1) + 11) * (d + 1)) * X ^ d * X ^ (10 * d) := by gcongr
      _ = X ^ (((15 * d * (e + 1) + 11) * (d + 1) + 1) + d + 10 * d) := by rw [← pow_succ', ← Ŷ, ← Ŷ]
      _ ≤ _ := ϑ (by linarith only [h]) (by unfold ē; nlinarith only [])
  have E : 2 * D * A < 2 * (N : ℝ) + 1 := by
    have := Ë (ă (by norm_num : (1 : ℝ) ≤ 2) (n := d)) (show 0 ≤ 2 * D * A by positivity)
    nlinarith only [this, g, ε, Ï (α := ℝ) N]
  have w : 2 * D * (exp (-π * X ^ 8 * R ^ 2 / 2) * (2 : ℝ) ^ d * A) < 1 := by
    have P : ((ē e * (d + 1) ^ 2 : ℕ) : ℝ) * log X ≤ X ^ 4 := by
      push_cast
      calc (ē e : ℝ) * ((d : ℝ) + 1) ^ 2 * log X ≤ X * X ^ 2 * X := by
            have := b.2.2.2.trans f; have := Ὓ c.le; have := Č (by linarith only [h]); gcongr
        _ = X ^ 4 := by ring
    have J : X ^ (ē e * (d + 1) ^ 2) ≤ exp (X ^ 4) := by
      conv_lhs => rw [← έ c, ← Ů]
      exact ĥ.2 P
    have K : X ^ 4 + (-π * X ^ 8 * R ^ 2 / 2) < 0 := by
      have η : X ^ 6 ≤ X ^ 8 * R ^ 2 := by
        have := Ë (ă Y (n := 2)) (ř c.le 6)
        linarith only [this, show X ^ 6 * (X * R) ^ 2 = X ^ 8 * R ^ 2 by ring]
      have ζ : 4 * X ^ 4 ≤ X ^ 6 := by
        have := Ú (show (4 : ℝ) ≤ X ^ 2 by nlinarith only [h]) (ř c.le 4)
        linarith only [this, show X ^ 2 * X ^ 4 = X ^ 6 by ring]
      have S := Ó (show 0 ≤ π - 3 by linarith only [Ὕ]) (show 0 ≤ X ^ 8 * R ^ 2 by positivity)
      linarith only [η, ζ, S, ê c 4]
    have W : X ^ (ē e * (d + 1) ^ 2) * exp (-π * X ^ 8 * R ^ 2 / 2) < 1 :=
      (Ú J (Ü _).le).trans_lt (by rw [← Ę]; exact 𝒢.2 K)
    have U := Ú g (Ü (-π * X ^ 8 * R ^ 2 / 2)).le
    linarith only [U, W, show 2 * D * (exp (-π * X ^ 8 * R ^ 2 / 2) * (2 : ℝ) ^ d * A) =
      2 * D * (2 : ℝ) ^ d * A * exp (-π * X ^ 8 * R ^ 2 / 2) by ring]
  have x : 1 ≤ D * Ð Λ (X ^ 8) (j + 1) a N := by
    simpa only [D, A, d, Ῠ] using Ὶ κ Λ L a N
  obtain ⟨n, ξ, V, o⟩ := ᾡ Λ (X ^ 8) a j N t
    (Ó (by positivity) (ń Λ (X ^ 8) 0)) x E w
  have r : ∃ v : Λ, ‖(n : ℝ) ^ (j + 1) • a - (v : ĕ ℝ ι)‖ < R := by
    by_contra! G
    exact (ᾣ Λ L B.le _ G).not_gt (by simpa only [Ῠ] using o)
  obtain ⟨v, γ⟩ := r
  obtain ⟨q, θ, Q, u, δ, k⟩ := Ᾰ Λ a (j + 1) N n ξ V (v : ĕ ℝ ι) v.2 γ
  choose m ν using (Ÿ ι u).1 δ
  refine ⟨q, θ, Q, m, λ i ↦ ?_⟩
  exact (show |(q : ℝ) ^ (j + 1) * α i - m i| = ‖((q : ℝ) ^ (j + 1) • a - u) i‖ by
    change _ = |(q : ℝ) ^ (j + 1) * α i - u i|; rw [ν i]).trans_lt ((PiLp.norm_apply_le _ i).trans_lt k)
open Polynomial in
def ļ (k : ℕ) (K : ℝ) (p : ℕ) : Prop :=
  ∀ (ι : Type) [ù ι] (P : ι → ě ℝ), (∀ i, (P i).natDegree ≤ k) → ∀ (N H : ℕ), 0 < H →
    K * ((card ι : ℝ) + 1) ≤ H → H ^ (p * (card ι + 1) ^ (2 * k)) ≤ N →
    ∃ (Q : û N) (z : Q.Å → ι → ℝ) (m : Q.Å → ℕ → ι → ℤ),
      card Q.Å * H ≤ 2 ^ k * N ∧
      ∀ i n, n < Q.Ô i → ∀ j, |(P j).eval ((Q.Í i + Q.Ø i * n : ℕ) : ℝ) - m i n j - z i j| ≤ (k : ℝ) / H
open Polynomial in
lemma ᾓ (s : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧ ∀ h ≤ s, ļ h K p := by
  have A : ļ 0 1 1 := λ ι _ P V N H _ _ f ↦
    ⟨û.ἱ N, λ _ j ↦ (P j).coeff 0, λ _ _ _ ↦ 0,
      by have : card (û.ἱ N).Å = 1 := by
          let : Unique (û.ἱ N).Å := inferInstanceAs (Unique Ã)
          exact Fintype.card_unique
         rw [this]; simpa using f,
      λ _ _ _ j ↦ by rw [show (P j).eval _ = (P j).coeff 0 by simpa [eval_C] using á (eval _) (eq_C_of_natDegree_le_zero (V j))]; simp⟩
  have u : ∀ k, ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧ ļ k K p := λ k ↦ by
    induction k with
    | zero => exact ⟨1, 1, ú, by decide, A⟩
    | succ k χ =>
      obtain ⟨K, p, Z, α, U⟩ := χ
      obtain ⟨C, e, 𝓪, 𝓫, 𝓧⟩ := ᾕ k
      let w := ē e
      refine ⟨max K (ÿ C e), p * ((k + 3) * w + 1), Z.trans (ἣ _ _), ı α (by omega), ?_⟩
      intro ι _ P V N H M g f
      let d := card ι; let r := p * (d + 1) ^ (2 * k); let T := H ^ r
      have 𝓩 : 0 < r := ı α (ê (by omega) _)
      have σ : 0 < T := ê M _
      have Y : H ≤ T := by simpa [pow_one] using ϑ (by omega : 1 ≤ H) (by omega : 1 ≤ r)
      have v : K * ((d : ℝ) + 1) ≤ H := (Ú (ἣ K _) (by positivity)).trans g
      have t : ÿ C e * ((d : ℝ) + 1) ≤ T :=
        ((Ú (le_max_right K _) (by positivity)).trans g).trans (by exact_mod_cast Y)
      have J : T ^ ((k + 3) * w * (d + 1) ^ 2 + 1) ≤ N := by
        refine (Ż M ?_).trans f |> fun h => by simpa [T, ← Ĺ] using h
        have ε := Ὁ r (show (k + 3) * w * (d + 1) ^ 2 + 1 ≤ ((k + 3) * w + 1) * (d + 1) ^ 2 by
          nlinarith [ă (by omega : 1 ≤ d + 1) (n := 2)])
        rwa [show r * (((k + 3) * w + 1) * (d + 1) ^ 2) = p * ((k + 3) * w + 1) * (d + 1) ^ (2 * (k + 1)) by
          dsimp [r]; rw [show 2 * (k + 1) = 2 * k + 2 by omega, Ŷ]; ring] at ε
      let τ : ℝ := 1 / (T : ℝ) ^ (k + 2); let ξ := T ^ ((k + 3) * w * (d + 1) ^ 2)
      have ζ : (0 : ℝ) < T := Ė.2 σ
      have ψ : 0 < τ := by positivity
      have ρ : τ ≤ 1 := by dsimp [τ]; simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (ă (by exact_mod_cast σ : (1 : ℝ) ≤ T) (n := k + 2))
      have μ : (ÿ C e * ((d : ℝ) + 1) / τ) ^ (w * (d + 1) ^ 2) ≤ (ξ : ℝ) := by
        have 𝓤 : ÿ C e * ((d : ℝ) + 1) / τ ≤ (T : ℝ) ^ (k + 3) := by
          dsimp [τ]; rw [one_div, ὥ]
          exact (Ú t (ř ζ.le _)).trans_eq (pow_succ' (T : ℝ) (k + 2)).symm
        have : 0 ≤ ÿ C e := by unfold ÿ ć; positivity
        simpa [ξ, Nat.cast_pow, ← Ĺ, Nat.mul_assoc] using ü (by positivity) 𝓤 (w * (d + 1) ^ 2)
      obtain ⟨q, ω, η, L, β⟩ := ᾰ 𝓧 (λ i ↦ (P i).coeff (k + 1)) ξ ψ ρ μ
      have W : (q : ℝ) ≠ 0 := by exact_mod_cast ω.ne'
      let B := û.𝓚 N q T ω σ
      have c (i : B.Å) : B.Ô i ≤ T := Ϯ _ _ _ _
      have F : card B.Å * T ≤ 2 * N := ᾔ (((ὃ T η).trans_eq (ô _ _).symm).trans J)
      let R (i : B.Å) (a : ι) := Ŋ (P a) (k + 1) (B.Í i : ℝ) q
      choose Q z m G S using λ i : B.Å ↦ U ι (R i) (λ a ↦ Ὴ (P a) (V a) _ q W) T H M v ú
      let b (i : B.Å) := (Q i).restrict (B.Ô i) (c i)
      let l := B.ᾃ b
      let O (i : l.Å) (n : ℕ) := (b i.1).Í i.2 + (b i.1).Ø i.2 * n
      let y (i : l.Å) (n : ℕ) (j : ι) : ℤ := L j * (O i n : ℤ) ^ (k + 1) + m i.1 i.2 n j
      refine ⟨l, λ i ↦ z i.1 i.2, y, ?_, ?_⟩
      · calc card l.Å * H ≤ card B.Å * (2 ^ k * T) := B.𝓍 b H _ G
          _ = 2 ^ k * (card B.Å * T) := by ring
          _ ≤ 2 ^ k * (2 * N) := Ὁ _ F
          _ = 2 ^ (k + 1) * N := by rw [ô]; ring
      · rintro ⟨i, j⟩ n 𝓣 a
        let o := O ⟨i, j⟩ n
        have φ : o < T := ((b i).Ἤ j 𝓣).trans_le (c i)
        have D : |(P a).eval ((B.Í i + q * o : ℕ) : ℝ) - ((R i a).eval (o : ℝ) + ((L a * (o : ℤ) ^ (k + 1) : ℤ) : ℝ))| ≤ 1 / (T : ℝ) := by
          have θ : τ * (T : ℝ) ^ (k + 1) = 1 / (T : ℝ) := by dsimp [τ]; rw [show k + 2 = (k + 1) + 1 by omega, ô]; field_simp
          simpa [θ, Ħ, ė] using
            ῑ (P a) (V a) (B.Í i : ℝ) q W (L a) ψ.le (by simpa [Ķ] using (β a).le) φ
        have E := S i j n (𝓣.trans_le ((Q i).𝒸 _ (c i) j)) a
        rw [show l.Í ⟨i, j⟩ + l.Ø ⟨i, j⟩ * n = B.Í i + q * o by
              change (B.Í i + q * (b i).Í j) + (q * (b i).Ø j) * n = _; dsimp [o, O]; ring,
          show (P a).eval ((B.Í i + q * o : ℕ) : ℝ) - y ⟨i, j⟩ n a - z i j a =
            ((P a).eval ((B.Í i + q * o : ℕ) : ℝ) - ((R i a).eval (o : ℝ) + ((L a * (o : ℤ) ^ (k + 1) : ℤ) : ℝ))) +
            ((R i a).eval (o : ℝ) - m i j n a - z i j a) by dsimp [y, o]; push_cast; ring]
        calc _ ≤ 1 / (T : ℝ) + (k : ℝ) / H := (abs_add_le _ _).trans (ὺ D E)
          _ ≤ 1 / (H : ℝ) + (k : ℝ) / H := ὺ (Ϲ Ě (Ė.2 M) (ί.2 Y)) ú
          _ = ((k + 1 : ℕ) : ℝ) / H := by push_cast; ring
  have x {h p γ : ℕ} {K δ : ℝ} (α : ļ h K p) (Z : K ≤ δ) (hpp : p ≤ γ) :
      ļ h δ γ := λ ι _ P V N H M ν κ ↦
    α ι P V N H M ((Ú Z (by positivity)).trans ν)
      ((Ż M (ὃ _ hpp)).trans κ)
  induction s with
  | zero => exact ⟨1, 1, ú, by decide, λ h 𝓦 ↦ by obtain rfl : h = 0 := (by omega); exact A⟩
  | succ s χ =>
    obtain ⟨K, p, Z, α, 𝓥⟩ := χ; obtain ⟨δ, γ, _, _, ε⟩ := u (s + 1)
    refine ⟨max K δ, p + γ, Z.trans (ἣ _ _), by omega, λ h 𝓦 ↦ ?_⟩
    by_cases 𝓨 : h ≤ s
    · exact x (𝓥 h 𝓨) (ἣ _ _) (by omega)
    · obtain rfl : h = s + 1 := (by omega); exact x ε (le_max_right _ _) (by omega)
end
section
open MvPolynomial
def ő {D : ℕ} {R : Type*} [ų R] (m : (i : À D) → À i.1 → R) :
    ĉ (À D) (À D) R := λ i j ↦ ∑ k : À i.1, if ä i k = j then m i k else 0
lemma Ἶ {D : ℕ} {R : Type*} [ų R] (m : (i : À D) → À i.1 → R)
    (i j : À D) (a : i ≤ j) : ő m i j = 0 := by
  classical
  have b (k : À i.1) : ä i k ≠ j := λ h ↦ by
    have c := á Fin.val h; change k.1 = j.1 at c; have := k.2; change i.1 ≤ j.1 at a; omega
  simp [ő, b]
lemma Ἴ {D : ℕ} {R : Type*} [ų R] (m : (i : À D) → À i.1 → R)
    (x : À D → R) (i : À D) :
    (ő m).mulVec x i = ∑ k : À i.1, m i k * x (ä i k) := by
  classical
  simp only [ő, Matrix.mulVec, dotProduct, Ὡ]
  rw [ž]
  exact ċ rfl λ k _ ↦ by simp [ite_mul]
def ň {D : ℕ} {σ R : Type*} [ų R] (M : ĉ (À D) (À D) R)
    (a : À D → Ò σ R) : À D → Ò σ R := λ i ↦ ∑ j, M i j • a j
lemma ϯ {D h : ℕ} {σ R : Type*} [ų R] (M : ĉ (À D) (À D) R)
    (a : À D → Ò σ R) (b : ∀ i, a i ∈ È (λ _ : σ ↦ 1) h) :
    ∀ i, ň M a i ∈ È (λ _ : σ ↦ 1) h :=
  λ _ ↦ (È _ _).sum_mem λ j _ ↦ (È _ _).smul_mem _ (b j)
lemma ϵ {D : ℕ} {σ R : Type*} [ų R] (M : ĉ (À D) (À D) R)
    (a : À D → Ò σ R) (t : σ → R) :
    (λ i ↦ aeval t (ň M a i)) = M.mulVec (λ i ↦ aeval t (a i)) := by
  ext i; simp [ň, Matrix.mulVec, dotProduct]
lemma Ὲ {σ : Type*} {D E h : ℕ} {w : À (D + E) → ℕ}
    (A : ò σ (D + E) w) (q : 0 < h) (p : ∀ i : À D, w (i.castAdd E) = h) :
    ∃ (M : ĉ (À D) (À D) ℝ) (k : ∀ i j, i ≤ j → M i j = 0)
      (P : À D → Ò σ ℝ), (∀ i, P i ∈ È (λ _ : σ ↦ 1) h) ∧
      ∀ t : σ → ℝ, (A.Õ t).à = Û.Ϥ M k (λ i ↦ aeval t (P i)) := by
  classical
  have d (i : À D) : Ĝ h (A.Ý (i.castAdd E)) := by
    apply ι q
    have b : ō w (i.castAdd E) = Ĥ (σ := σ) (τ := À i.1) h := by
      funext v; cases v with | inl _ => rfl | inr j => exact p ⟨j.1, ᾁ j.2 i.2⟩
    rw [← b, ← p i]; exact A.ς (i.castAdd E)
  choose g m u n using d
  let M := ő m
  have k : ∀ i j, i ≤ j → M i j = 0 := Ἶ m
  have l : (1 - M).det = 1 := by
    have o : (1 - M).IsLowerTriangular := λ i j e ↦ by
      change i < j at e; simp [k i j e.le, Ἀ e.ne]
    rw [ᾱ _ o]
    exact 𝒶 λ i _ ↦ by simp [k i i ú]
  let P := ň (1 - M)⁻¹ g
  refine ⟨M, k, P, ϯ _ g u, λ t ↦ ?_⟩
  have a : (1 - M).mulVec (λ i ↦ aeval t (P i)) = (λ i ↦ aeval t (g i)) := by
    rw [ϵ, ὅ,
      Ὺ _ (by rw [l]; exact isUnit_one), ϓ]
  apply Û.ext; intro x i
  have c : (λ j : À i.1 ↦ Fin.append x 0 (ä (i.castAdd E) j)) = (λ j ↦ x (ä i j)) := by
    funext j; change Fin.append x 0 ((ä i j).castAdd E) = _; exact ľ _ _ _
  have r : (A.Õ t).à.Ý x i = aeval t (g i) + M.mulVec x i := by
    change aeval (ď t (λ j ↦ Fin.append x 0 (ä (i.castAdd E) j))) (A.Ý (i.castAdd E)) = _
    calc _ = aeval (ď t (λ j ↦ x (ä i j))) (A.Ý (i.castAdd E)) :=
          á (λ f : À i.1 → ℝ ↦ aeval (ď t f) (A.Ý (i.castAdd E))) c
      _ = _ := by rw [n i t _]; exact á (aeval t (g i) + ·) (Ἴ m x i).symm
  rw [r]
  change aeval t (g i) + M.mulVec x i = aeval t (P i) + M.mulVec (x - λ j ↦ aeval t (P j)) i
  rw [Ἄ]
  rw [𝓀, ϓ] at a
  have s := Ŵ a i
  simp only [Ἕ] at s ⊢; linarith
def Ŭ {d : ℕ} (T : ĉ (À d) (À d) ℝ) (j i : À d) : ℤ :=
  if i < j then 0 else if i = j then 1 else
    -round (∑ k : À i.1, T i (ä i k) * (Ŭ T j (ä i k) : ℝ))
termination_by i.1
decreasing_by exact k.isLt
lemma ῡ {d : ℕ} (T : ĉ (À d) (À d) ℝ)
    (p : T.IsLowerTriangular) (m : ∀ i, T i i = 1) :
    let U : ĉ (À d) (À d) ℤ := λ i j ↦ Ŭ T j i
    U.det = 1 ∧ ∀ i j, |(T * U.map (ā ℝ)) i j| ≤ 1 := by
  classical
  intro U
  have c (i j : À d) (q : i < j) : U i j = 0 := by dsimp [U]; rw [Ŭ]; simp [if_pos q]
  have e (i : À d) : U i i = 1 := by dsimp [U]; rw [Ŭ]; simp
  have n : U.det = 1 := by
    rw [ᾱ _ c]; exact 𝒶 λ i _ ↦ e i
  have r : T = 1 + ő (λ i k ↦ T i (ä i k)) := by
    ext a b; by_cases g : b < a
    · rw [Matrix.add_apply, Ἀ g.ne.symm, đ]
      unfold ő
      rw [Finset.sum_eq_single (⟨b.1, g⟩ : À a.1)]
      · simp [ä]
      · intro k _ s; exact ŷ λ (h : ä a k = b) ↦ s (Υ (á (λ t : À d ↦ t.1) h))
      · simp
    · rw [Matrix.add_apply, Ἶ _ a b (Ζ g), Ἣ]
      by_cases o : a = b
      · subst b; simp [m]
      · have l : a < b := ὦ (Ζ g) o
        rw [p l, Ἀ o]
  have f (i j : À d) : (T * U.map (ā ℝ)) i j =
      (U i j : ℝ) + ∑ k : À i.1, T i (ä i k) * (U (ä i k) j : ℝ) := by
    change T.mulVec (λ k ↦ (U k j : ℝ)) i = _
    conv_lhs => rw [r, Matrix.add_mulVec, ϓ, Ἔ, Ἴ]
  refine ⟨n, λ i j ↦ ?_⟩
  rw [f]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [c i j h, Α, đ, 𝒵 λ k _ ↦ by
      rw [c _ j (ᾁ k.2 h), Α, ϩ]]; simp
  · rw [e i, ά, 𝒵 λ k _ ↦ by
      rw [c _ i k.2, Α, ϩ]]; simp
  · have u : U i j = -round (∑ k : À i.1, T i (ä i k) * (U (ä i k) j : ℝ)) := by
      dsimp [U]; rw [Ŭ]; simp [if_neg (not_lt_of_ge h.le), if_neg h.ne.symm]
    rw [u, Ἓ, neg_add_eq_sub]; exact (abs_sub_round _).trans (by norm_num)
lemma ἇ (p : Ò Ã ℝ) (x : ℝ) :
    (Ű ℝ Ã p).eval x = aeval (λ _ : Ã ↦ x) p := eval₂_const_uniqueAlgEquiv (φ := RingHom.id ℝ)
lemma Ί (p : ě ℝ) (x : ℝ) :
    aeval (λ _ : Ã ↦ x) ((Ű ℝ Ã).symm p) = p.eval x := eval₂_const_uniqueAlgEquiv_symm (φ := RingHom.id ℝ)
lemma Ἱ {p : Ò Ã ℝ} {h : ℕ}
    (c : p ∈ È (λ _ : Ã ↦ 1) h) : (Ű ℝ Ã p).natDegree ≤ h := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 λ n d ↦ ?_
  rw [coeff_uniqueAlgEquiv]; by_contra a
  have b := c (mem_support_iff.2 a)
  change Finsupp.weight (λ _ : Ã ↦ 1) (Finsupp.single default n) ≤ h at b
  simp [ὂ] at b; omega
lemma ῤ (P : Ò Ã ℝ) (g : ℕ → ℤ) {h N : ℕ} {ε : ℝ}
    (v : P ∈ È (λ _ : Ã ↦ 1) h) (m : (2 : ℝ) ^ (h + 1) * ε < 1)
    (d : ∀ n < N, ‖(g n : ℝ) - aeval (λ _ ↦ (n : ℝ)) P‖ ≤ ε) :
    ∃ Q : Ò Ã ℝ, Q ∈ È (λ _ : Ã ↦ 1) h ∧
      ∀ n < N, aeval (λ _ ↦ (n : ℝ)) Q = (g n : ℝ) := by
  let l := Ű ℝ Ã P
  have E : l.natDegree ≤ h := Ἱ v
  have q : ∀ (f : ℕ → ℝ) (n x : ℕ), (∀ k ≤ n, ‖f (x + k)‖ ≤ ε) → ‖(fwdDiff 1)^[n] f x‖ ≤ (2 : ℝ) ^ n * ε := by
    intro f n; induction n with
    | zero => intro x r; simpa using r 0 ú
    | succ n o =>
      intro x r
      rw [ϱ]
      have F := o (x + 1) λ k i ↦ by simpa [Nat.add_assoc, ἢ, Nat.add_left_comm] using r (k + 1) (by omega)
      have D := o x λ k i ↦ r k (by omega)
      exact (norm_sub_le _ _).trans (by rw [ô]; linarith)
  have b : ∀ n x, (fwdDiff 1)^[n] (λ k ↦ (g k : ℝ)) x = ((fwdDiff 1)^[n] g x : ℤ) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n o => intro x; simp [ϱ, fwdDiff, o]
  have c : ∀ n x, (fwdDiff 1)^[n] (λ k : ℕ ↦ l.eval (k : ℝ)) x = (fwdDiff (1 : ℝ))^[n] l.eval x := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n o => intro x; simp [ϱ, fwdDiff, o]
  have s : ∀ x, x + h + 1 < N → (fwdDiff 1)^[h + 1] g x = 0 := by
    intro x r
    have B := q (λ k ↦ (g k : ℝ) - l.eval (k : ℝ)) (h + 1) x λ k i ↦ by
      simpa only [l, ἇ] using d (x + k) (by omega)
    have t : (fwdDiff 1)^[h + 1] (λ k ↦ (g k : ℝ) - l.eval (k : ℝ)) x =
        (fwdDiff 1)^[h + 1] (λ k ↦ (g k : ℝ)) x - (fwdDiff 1)^[h + 1] (λ k : ℕ ↦ l.eval (k : ℝ)) x := by
      simp [fwdDiff_iter_eq_sum_shift, ŵ]
    have z : (fwdDiff 1)^[h + 1] (λ k : ℕ ↦ l.eval (k : ℝ)) x = 0 := by
      rw [c]; exact Ŵ (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := l) (by omega)) (x : ℝ)
    rw [t, b, z, Ş] at B
    have p : |(((fwdDiff 1)^[h + 1] g x : ℤ) : ℝ)| < 1 := by simpa [Ā] using B.trans_lt m
    have F : (-1 : ℤ) < (fwdDiff 1)^[h + 1] g x := by exact_mod_cast (ş.1 p).1
    have D : (fwdDiff 1)^[h + 1] g x < (1 : ℤ) := by exact_mod_cast (ş.1 p).2
    omega
  have a : ∀ k, h + 1 ≤ k → ∀ x, x + k < N → (fwdDiff 1)^[k] g x = 0 := by
    intro k i; induction k, i using Nat.le_induction with
    | base => intro x r; exact s x (by omega)
    | succ k _ o =>
      intro x r; rw [ϱ]
      change (fwdDiff 1)^[k] g (x + 1) - (fwdDiff 1)^[k] g x = 0
      rw [o (x + 1) (by omega), o x (by omega), Ἢ]
  let u : ě ℝ := ∑ k ∈ ϝ (h + 1), Polynomial.C ((((fwdDiff 1)^[k] g 0 : ℤ) : ℝ) / (k.factorial : ℝ)) * descPochhammer ℝ k
  have j : u.natDegree ≤ h := Polynomial.natDegree_sum_le_of_forall_le _ _ λ k i ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (by rw [descPochhammer_natDegree]; exact Nat.le_of_lt_succ (ϔ.1 i))
  refine ⟨(Ű ℝ Ã).symm u, ?_, λ n J ↦ ?_⟩
  · intro α H
    have w : ((Ű ℝ Ã).symm u).coeff α ≠ 0 := mem_support_iff.1 H
    rw [coeff_uniqueAlgEquiv_symm] at w
    change Finsupp.weight (λ _ : Ã ↦ 1) α ≤ h
    rw [Finsupp.unique_single α, ὂ]; simpa using (Polynomial.le_natDegree_of_ne_zero w).trans j
  · rw [Ί]
    have A : u.eval (n : ℝ) = ((∑ k ∈ ϝ (h + 1), (n.choose k : ℤ) * (fwdDiff 1)^[k] g 0 : ℤ) : ℝ) := by
      simp only [u, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Int.cast_sum, Ų, Ὑ]
      exact ċ rfl λ k _ ↦ by rw [Nat.cast_choose_eq_descPochhammer_div (K := ℝ)]; ring
    rw [A]; congr 1
    have e := shift_eq_sum_fwdDiff_iter 1 g n 0
    simp only [ħ, Nat.cast_id, ç, đ] at e
    rw [e]
    by_cases G : n ≤ h
    · exact (ὔ (𝓂 (by omega : n + 1 ≤ h + 1)) λ k _ i ↦ by
        simp [Nat.choose_eq_zero_of_lt (show n < k by simp at i; omega)]).symm
    · exact ὔ (𝓂 (by omega : h + 1 ≤ n + 1)) λ k i y ↦ by
        simp [a k (by simp at y; omega) 0 (by have := ϔ.1 i; omega)]
lemma ļ.𝓌 {h p : ℕ} {K : ℝ}
    (u : ļ h K p)
    {s D E N H : ℕ} (A : ß Ã s (D + E))
    (𝓺 : 0 < h) (𝓷 : ∀ i : À D, A.weight (i.castAdd E) = h)
    (𝓱 : 0 < H) (ι : K * ((D : ℝ) + 1) ≤ H)
    (γ : H ^ (p * (D + 1) ^ (2 * h)) ≤ N)
    (θ : (2 : ℝ) ^ (h + 1) * ((h : ℝ) / H) < 1)
    (δ : (D : ℝ) * (2 * ((h : ℝ) / H)) < 1 / 12)
    (f : ℕ → ℝ) (𝓹 : ∀ n < N, f n ∈ ĸ (0 : ℝ) 1)
    {b σ : ℝ} (𝓯 : b ∈ ĸ (0 : ℝ) 1) (𝓾 : 0 < σ)
    (𝓦 : 8 * (A.Â.æ : ℝ) * D * h ≤ σ * H)
    (ζ : σ ≤ 𝔼 n : À N, (f n.1 - b) * A.Ç (λ _ ↦ (n.1 : ℝ))) :
    ∃ (q a 𝓥 : ℕ) (F : ß Ã s E), 0 < q ∧
      σ * H / (2 : ℝ) ^ (h + 3) ≤ 𝓥 ∧ (∀ n < 𝓥, a + q * n < N) ∧
      F.Â.æ = A.Â.æ ∧ (∀ j, F.weight j = A.weight (j.natAdd D)) ∧
      σ / 2 < 𝔼 n : À 𝓥, (f (a + q * n.1) - b) * F.Ç (λ _ ↦ (n.1 : ℝ)) := by
  obtain ⟨M, 𝓰, V, ρ, ψ⟩ := Ὲ A.Ö 𝓺 𝓷
  let U : ĉ (À D) (À D) ℤ := λ i j ↦ Ŭ (1 - M) j i
  obtain ⟨ω, 𝓫⟩ := ῡ (1 - M)
    (λ i j χ ↦ by change i < j at χ; simp [Ἀ χ.ne, 𝓰 i j χ.le])
    (λ i ↦ by simp [𝓰 i i ú])
  have ν : U.map (ā ℝ) * U⁻¹.map (ā ℝ) = 1 := by
    rw [← Matrix.map_mul, Ὺ U (by rw [ω]; exact isUnit_one)]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let d := ň (U⁻¹.map (ā ℝ)) V
  have o := ϯ (U⁻¹.map (ā ℝ)) V ρ
  let P := λ i ↦ Ű ℝ Ã (d i)
  obtain ⟨Q, z, m, η, S⟩ := u (À D) P (λ i ↦ Ἱ (o i))
    N H 𝓱 (by simpa [Œ] using ι) (by simpa [Œ] using γ)
  have w (i : Q.Å) :
      ∃ F : ß Ã s E, F.Â.æ = A.Â.æ ∧
        (∀ j, F.weight j = A.weight (j.natAdd D)) ∧
        ∀ n < Q.Ô i, dist (A.Ç (λ _ ↦ ((Q.Í i + Q.Ø i * n : ℕ) : ℝ)))
            (F.Ç (λ _ ↦ (n : ℝ))) ≤ A.Â.æ * ((D : ℝ) * (2 * ((h : ℝ) / H))) := by
    let φ := ß.ū (λ _ : Ã ↦ (Q.Í i : ℝ)) (λ _ : Ã ↦ (Q.Ø i : ℝ))
    have 𝓳 := ß.ϴ (λ _ : Ã ↦ (Q.Í i : ℝ)) (λ _ : Ã ↦ (Q.Ø i : ℝ))
    let α := A.ł φ 𝓳
    have R (n : ℕ) : α.Ç (λ _ ↦ (n : ℝ)) = A.Ç (λ _ ↦ ((Q.Í i + Q.Ø i * n : ℕ) : ℝ)) := by
      simpa [α, φ, ß.ὴ, Ħ, ė] using
        ß.𝒷 A (λ _ : Ã ↦ (Q.Í i : ℝ)) (λ _ : Ã ↦ (Q.Ø i : ℝ)) (n : ℝ)
    by_cases 𝓬 : ∃ G < Q.Ô i, ∃ W : À (D + E) → ℤ,
        α.Â.Ç ((α.Ö.Õ (λ _ ↦ (G : ℝ))).Ñ W) ≠ 0
    · obtain ⟨G, 𝓨, W, 𝓭⟩ := 𝓬
      let e (j : À D) := aeval φ (V j)
      let c (j : À D) := aeval φ (d j)
      have l (j : À D) (n : ℝ) : aeval (λ _ : Ã ↦ n) (c j) =
          aeval (λ _ : Ã ↦ (Q.Í i : ℝ) + (Q.Ø i : ℝ) * n) (d j) := by
        rw [Ņ, show (λ k ↦ aeval (λ _ : Ã ↦ n) (φ k)) =
          (λ _ : Ã ↦ (Q.Í i : ℝ) + (Q.Ø i : ℝ) * n) by funext _; simp [φ, ß.ū, MvPolynomial.aeval_eq_eval]]
      have 𝓤 (j : À D) := ῤ (c j - C (z i j)) (λ n ↦ m i n j)
        ((È _ _).sub_mem (ũ _ _ φ 𝓳 (o j)) (Ŏ _ _ _)) θ λ n T ↦ by
        simp only [map_sub, aeval_C, ῢ, Ὗ, l]
        rw [show (m i n j : ℝ) - (aeval (λ _ : Ã ↦ (Q.Í i : ℝ) + (Q.Ø i : ℝ) * n) (d j) - z i j) =
          -(aeval (λ _ : Ã ↦ (Q.Í i : ℝ) + (Q.Ø i : ℝ) * n) (d j) - m i n j - z i j) by ring, Đ]
        simpa only [P, ἇ, Ħ, ė, Ā] using S i n T j
      choose J 𝓽 κ using 𝓤
      let I := ň (U.map (ā ℝ)) J
      let Y : Set (Ã → ℝ) := {t | ∃ n < Q.Ô i, t = λ _ : Ã ↦ (n : ℝ)}
      let v (t : Ã → ℝ) := U.mulVec (m i ⌊t ()⌋₊)
      have ε : ∀ t ∈ Y, ∀ j, aeval t (I j) = (v t j : ℝ) := by
        rintro t ⟨n, T, rfl⟩ j
        have 𝓪 := Ŵ (ϵ (U.map (ā ℝ)) J (λ _ ↦ (n : ℝ))) j
        change aeval _ (I j) = _ at 𝓪
        rw [𝓪]; simp only [κ _ n T, v, Nat.floor_natCast]
        exact (RingHom.map_mulVec (ā ℝ) U (m i n) j).symm
      have μ (t : Ã → ℝ) :
          (1 - M).mulVec (λ j ↦ aeval t (e j) - aeval t (I j)) =
            ((1 - M) * U.map (ā ℝ)).mulVec (λ j ↦ aeval t (c j) - aeval t (J j)) := by
        have 𝓲 : (λ j ↦ aeval t (c j)) = (U⁻¹.map (ā ℝ)).mulVec (λ j ↦ aeval t (e j)) := by
          ext j; simp only [e, c, d, ň, map_sum, ᾂ, Ņ, Matrix.mulVec, dotProduct, ŗ]
        change (1 - M).mulVec ((λ j ↦ aeval t (e j)) - (λ j ↦ aeval t (I j))) =
          ((1 - M) * U.map (ā ℝ)).mulVec ((λ j ↦ aeval t (c j)) - (λ j ↦ aeval t (J j)))
        rw [𝓲, ϵ _ J t]
        conv_rhs => rw [← ὅ, Ἄ, ὅ, ν, ϓ]
      let g (n : ℕ) (j : À D) : ℝ := aeval (λ _ : Ã ↦ (n : ℝ)) (c j) - aeval (λ _ : Ã ↦ (n : ℝ)) (J j)
      have β (n : ℕ) (T : n < Q.Ô i) : dist (g n) (z i) ≤ (h : ℝ) / H :=
        (ἔ (by positivity)).2 λ j ↦ by
          dsimp only [g]; rw [κ j n T, l, Ϣ]
          simpa only [P, ἇ, Ħ, ė] using S i n T j
      have 𝓮 : ∀ t ∈ Y, ‖(1 - M).mulVec ((λ j ↦ aeval t (e j) - aeval t (I j)) -
          (λ j ↦ aeval (λ _ ↦ (G : ℝ)) (e j) - aeval (λ _ ↦ (G : ℝ)) (I j)))‖ ≤ (D : ℝ) * (2 * ((h : ℝ) / H)) := by
        rintro t ⟨n, T, rfl⟩
        rw [Ἄ, μ, μ, ← dist_eq_norm]
        change dist (((1 - M) * U.map (ā ℝ)).mulVec (g n)) (((1 - M) * U.map (ā ℝ)).mulVec (g G)) ≤ _
        have ξ : dist (g n) (g G) ≤ 2 * ((h : ℝ) / H) :=
          (dist_triangle _ (z i) _).trans (by linarith [β n T, dist_comm (z i) (g G) ▸ β G 𝓨])
        refine (ἔ (by positivity)).2 λ j ↦ ?_
        simp only [Ϣ, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ k, |((1 - M) * U.map (ā ℝ)) j k * (g n k - g G k)| := by simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : À D, 2 * ((h : ℝ) / H) := Ċ λ k _ ↦ by
              rw [ī]
              have 𝓼 : |g n k - g G k| ≤ 2 * ((h : ℝ) / H) := (show |g n k - g G k| ≤ dist (g n) (g G) by simpa [Ϣ] using ἒ (g n) (g G) k).trans ξ
              exact (Ĳ (𝓫 j k) 𝓼 (Κ _) Ě).trans_eq (Ē _)
          _ = (D : ℝ) * (2 * ((h : ℝ) / H)) := by simp
      obtain ⟨F, B, 𝓣, O⟩ := α.ῖ M 𝓰 Y (λ t j ↦ aeval t (e j))
        I v (λ j ↦ by rw [show α.weight (j.castAdd E) = h from 𝓷 j]; exact ϯ _ J 𝓽 j)
        ε (λ t _ ↦ by change ((A.Ö.ł φ 𝓳).Õ t).à = _; rw [ò.Ὥ, ψ]; simp only [e, Ņ])
        (λ _ ↦ (G : ℝ)) ⟨G, 𝓨, rfl⟩ W 𝓭 δ 𝓮
      exact ⟨F, B, 𝓣, λ n T ↦ by rw [← R n]; exact O (λ _ ↦ (n : ℝ)) ⟨n, T, rfl⟩⟩
    · let 𝓩 := α.Ŗ (λ _ : À D ↦ (0 : Ò Ã ℝ)) (λ _ ↦ (È _ _).zero_mem) 0
      let F : ß Ã s E := { 𝓩 with Â := ⟨λ _ ↦ 0, λ _ ↦ ú, λ _ ↦ Ě,
        λ _ h ↦ (h rfl).elim, A.Â.æ, ῆ λ x y ↦ by rw [ᾀ]; exact Ó A.Â.æ.2 ἤ⟩ }
      refine ⟨F, rfl, λ _ ↦ rfl, λ n T ↦ ?_⟩
      rw [← R n]
      change dist ((α.Ö.Õ _).ĝ α.Â) ((F.Ö.Õ _).ĝ F.Â) ≤ _
      rw [(α.Ö.Õ _).ŏ α.Â λ b ↦ not_ne_iff.1 λ 𝓯 ↦ 𝓬 ⟨n, T, b, 𝓯⟩,
        (F.Ö.Õ _).ŏ F.Â λ _ ↦ rfl, ᾀ]; positivity
  choose F B 𝓣 O using w
  have 𝓸 : 0 < N := (ê 𝓱 _).trans_le γ
  let : NeZero N := ⟨𝓸.ne'⟩
  have 𝓴 : (card Q.Å : ℝ) * (σ * H / (8 * (2 : ℝ) ^ h)) / N ≤ σ / 8 := by
    have Z : (card Q.Å : ℝ) * H ≤ (2 : ℝ) ^ h * N := by exact_mod_cast η
    rw [ę (Ė.2 𝓸),
      show (card Q.Å : ℝ) * (σ * H / (8 * (2 : ℝ) ^ h)) = ((card Q.Å : ℝ) * H * σ) / (8 * (2 : ℝ) ^ h) by ring,
      ę (by positivity)]
    nlinarith [Ú Z 𝓾.le]
  have 𝓻 (n : À N) : (f n.1 - b) * A.Ç (λ _ ↦ (n.1 : ℝ)) ≤ 1 := by
    have 𝓶 := A.Ε (λ _ ↦ (n.1 : ℝ))
    nlinarith [Ú (show f n.1 - b ≤ 1 by linarith [(𝓹 n.1 n.2).2, 𝓯.1]) 𝓶.1, 𝓶.2]
  obtain ⟨i, r, w⟩ := ῥ Q.è (λ n ↦ (f n.1 - b) * A.Ç (λ _ ↦ (n.1 : ℝ)))
    (L := σ * H / (8 * (2 : ℝ) ^ h)) (τ := 3 * σ / 4) (by positivity) (by positivity) 𝓻 ζ (by simp; linarith)
  rw [Q.𝓙] at r
  have 𝓧 : 0 < Q.Ô i := by exact_mod_cast (show (0 : ℝ) < σ * H / (8 * (2 : ℝ) ^ h) by positivity).trans_le r
  let : NeZero (Q.Ô i) := ⟨𝓧.ne'⟩
  rw [Q.𝓗 i (λ n ↦ (f n - b) * A.Ç (λ _ ↦ (n : ℝ)))] at w
  have 𝓿 : 4 * ((A.Â.æ : ℝ) * ((D : ℝ) * (2 * ((h : ℝ) / H)))) ≤ σ := by
    rw [show 4 * ((A.Â.æ : ℝ) * ((D : ℝ) * (2 * ((h : ℝ) / H)))) = (8 * (A.Â.æ : ℝ) * D * h) / H by ring,
      ę (Ė.2 𝓱)]; exact 𝓦
  have 𝓵 : (𝔼 n : À (Q.Ô i), (f (Q.Í i + Q.Ø i * n.1) - b) * A.Ç (λ _ ↦ ((Q.Í i + Q.Ø i * n.1 : ℕ) : ℝ))) ≤
      (𝔼 n : À (Q.Ô i), (f (Q.Í i + Q.Ø i * n.1) - b) * (F i).Ç (λ _ ↦ (n.1 : ℝ))) + (A.Â.æ : ℝ) * ((D : ℝ) * (2 * ((h : ℝ) / H))) :=
    (Finset.expect_le_expect λ n _ ↦ ΐ (𝓹 _ (Q.Ἤ i n.2)) 𝓯 (O i n.1 n.2)).trans_eq (by rw [Finset.expect_add_distrib]; simp)
  refine ⟨Q.Ø i, Q.Í i, Q.Ô i, F i, Q.ķ i, ?_, λ n T ↦ Q.Ἤ i T, B i, 𝓣 i, by linarith⟩
  simpa [show (2 : ℝ) ^ (h + 3) = 8 * (2 : ℝ) ^ h by rw [Ŷ]; ring] using r
end
lemma 𝓘 {s r T p : ℕ} {K L σ b : ℝ}
    (𝓯 : 0 < p) (𝓳 : 0 ≤ K) (𝓶 : 0 ≤ L) (ρ : 0 < T) (𝓧 : 0 < σ)
    (W : ∀ h ≤ s, ļ h K p)
    (O : K * ((r : ℝ) + 1) ≤ T) (V : (2 : ℝ) ^ (s + 1) * s < T)
    (v : 24 * (r : ℝ) * s < T) (Z : 8 * L * r * s * (2 : ℝ) ^ s ≤ σ * T)
    (o : (2 : ℝ) ^ (2 * s + 3) ≤ σ * T) (𝓫 : b ∈ ĸ (0 : ℝ) 1)
    (m h : ℕ) (𝓮 : 0 < h) (𝓸 : h + m = s + 1)
    {d N : ℕ} (A : ß Ã s d) (𝓵 : d ≤ r) (ι : (A.Â.æ : ℝ) ≤ L)
    (ω : ∀ i, h ≤ A.weight i)
    (𝓣 : T ^ ((2 * (p * (r + 1) ^ (2 * s))) ^ (s + 1 - h)) ≤ N)
    (f : ℕ → ℝ) (𝓦 : ∀ n < N, f n ∈ ĸ (0 : ℝ) 1)
    (c : σ / (2 : ℝ) ^ h ≤ 𝔼 n : À N, (f n.1 - b) * A.Ç (λ _ ↦ (n.1 : ℝ))) :
    ∃ q a u : ℕ, 0 < q ∧ T ≤ u ∧ (∀ n < u, a + q * n < N) ∧
      b < 𝔼 n : À u, f (a + q * n.1) := by
  let B := p * (r + 1) ^ (2 * s)
  have 𝓴 : 0 < B := ı 𝓯 (ê (by omega) _)
  have μ (k : ℕ) : T ≤ T ^ ((2 * B) ^ k) :=
    (Nat.pow_one T).symm.trans_le (Ż ρ (Nat.one_le_iff_ne_zero.2 (ê (by omega) _).ne'))
  induction m generalizing h d N f with
  | zero =>
    have 𝓹 : d = 0 := by
      by_contra z; have ψ : 0 < d := ὐ z; have := ω ⟨0, ψ⟩; have := A.Ν ⟨0, ψ⟩; omega
    subst d
    have χ : 0 < N := ὐ λ 𝓬 ↦ by subst 𝓬; simp at c; linarith [div_pos 𝓧 (ê (by norm_num : (0 : ℝ) < 2) h)]
    let : NeZero N := ⟨χ.ne'⟩
    have τ : 0 ≤ A.Â.Ç 0 := by simpa [ß.ὤ] using (A.Ε (λ _ ↦ 0)).1
    have 𝓩 : 0 < (𝔼 n : À N, f n.1) - b := by
      have 𝓪 := (div_pos 𝓧 (ê (by norm_num : (0 : ℝ) < 2) h)).trans_le c
      simp only [ß.ὤ, ← Finset.expect_mul, Finset.expect_sub_distrib, Fintype.expect_const] at 𝓪
      by_contra z; exact (ᾳ (Ζ z) τ).not_gt 𝓪
    refine ⟨1, 0, N, by omega, by simpa [show s + 1 - h = 0 by omega] using 𝓣, λ n z ↦ by simpa using z, by simpa using show b < 𝔼 n : À N, f n.1 by linarith⟩
  | succ m 𝓱 =>
    have η : h ≤ s := by omega
    obtain ⟨D, 𝓭, β, R⟩ := ῶ A.weight A.Ι ω
    obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le 𝓭
    let G := T ^ ((2 * B) ^ (s - h)); let H := G ^ 2
    have l : (T : ℝ) ≤ G := by exact_mod_cast μ (s - h)
    have g : (T : ℝ) ≤ H := l.trans (by exact_mod_cast (Nat.pow_one G).symm.trans_le (Ż (ê ρ _) (by omega)))
    have e : 0 < H := ê (ê ρ _) _
    have κ : (0 : ℝ) < H := Ė.2 e
    have w (x : ℝ) (𝓷 : (T : ℝ) ≤ x) : σ * T / (2 : ℝ) ^ s ≤ (σ / (2 : ℝ) ^ h) * x := by
      calc _ = (σ / (2 : ℝ) ^ s) * T := by ring
        _ ≤ _ := by gcongr; norm_num
    have ν : H ^ B = T ^ ((2 * B) ^ (s + 1 - h)) := by
      simp only [H, G, ← Ĺ]; rw [show s + 1 - h = (s - h) + 1 by omega, ô]; congr 1; ring
    have Y : H ^ (p * (D + 1) ^ (2 * h)) ≤ N :=
      (Ż e (Ὁ p ((Nat.pow_le_pow_left (by omega : D + 1 ≤ r + 1) _).trans
        (Ż (by omega) (by omega))))).trans (ν.trans_le 𝓣)
    have 𝓲 : (D : ℝ) ≤ r := by exact_mod_cast show D ≤ r by omega
    have 𝓥 : (h : ℝ) ≤ s := by exact_mod_cast η
    have t : K * ((D : ℝ) + 1) ≤ H := (by gcongr : K * ((D : ℝ) + 1) ≤ K * ((r : ℝ) + 1)).trans (O.trans g)
    have M : (2 : ℝ) ^ (h + 1) * ((h : ℝ) / H) < 1 := by
      rw [← Ἐ, div_lt_one κ]
      exact (by gcongr; norm_num : (2 : ℝ) ^ (h + 1) * h ≤ (2 : ℝ) ^ (s + 1) * s).trans_lt (V.trans_le g)
    have j : (D : ℝ) * (2 * ((h : ℝ) / H)) < 1 / 12 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 12), show (D : ℝ) * (2 * ((h : ℝ) / H)) * 12 = (24 * D * h) / H by ring, div_lt_one κ]
      exact (by gcongr : 24 * (D : ℝ) * h ≤ 24 * (r : ℝ) * s).trans_lt (v.trans_le g)
    have y : 8 * (A.Â.æ : ℝ) * D * h ≤ (σ / (2 : ℝ) ^ h) * H :=
      (by gcongr : 8 * (A.Â.æ : ℝ) * D * h ≤ 8 * L * r * s).trans (((ø (by positivity)).2 Z).trans (w H g))
    obtain ⟨q, a, u, F, 𝓰, γ, ζ, P, ξ, ε⟩ :=
      (W h η).𝓌 A 𝓮 (λ i ↦ β (i.castAdd E) i.2)
        e t Y M j f 𝓦 𝓫 (by positivity) y c
    have U : T ^ ((2 * B) ^ (s + 1 - (h + 1))) ≤ u := by
      have τ : (2 : ℝ) ^ (h + 3) ≤ (σ / (2 : ℝ) ^ h) * G :=
        (ϑ (by norm_num) (by omega : h + 3 ≤ s + 3)).trans
          (((ø (by positivity)).2 (by simpa [← Ŷ, show s + 3 + s = 2 * s + 3 by omega] using o)).trans (w G l))
      have S : (G : ℝ) ≤ (σ / (2 : ℝ) ^ h) * H / (2 : ℝ) ^ (h + 3) := by
        rw [ø (by positivity), show (H : ℝ) = (G : ℝ) ^ 2 by push_cast [H]; rfl]
        nlinarith [Ë τ (Ï (α := ℝ) G)]
      rw [show s + 1 - (h + 1) = s - h by omega]
      exact_mod_cast S.trans γ
    obtain ⟨𝓤, 𝓨, δ, φ, Q, θ, J⟩ := 𝓱 (h + 1) (by omega) (by omega) F
      (by omega) (by simpa [P] using ι) (λ i ↦ by rw [ξ]; exact R _ (by simp))
      U (λ n ↦ f (a + q * n)) (λ n z ↦ 𝓦 _ (ζ n z)) (by rw [ô, ← Ἥ]; exact ε.le)
    refine ⟨q * 𝓤, a + q * 𝓨, δ, ı 𝓰 φ, Q, λ n z ↦ ?_, ?_⟩
    · convert ζ (𝓨 + 𝓤 * n) (θ n z) using 1; ring
    · convert J using 1; congr 1; funext n; congr 1; ring

theorem OMA_E142_H2.sol :
  ∀ s : ℕ, ∃ L₀ : ℝ, ∀ (N : ℕ) (S : Finset ℕ) (p : ℝ) (d M a q : ℕ) (U R V G δ : ℝ)
      (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (Φ : (Fin d → ℝ) → ℝ) (L : NNReal),
    (∀ i, 1 ≤ w i ∧ w i ≤ s) → Monotone w →
    (∀ i, P i ∈ MvPolynomial.restrictSupport ℝ
      {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
        (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i}) →
    (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) → (∀ x, Φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) →
    LipschitzWith L Φ →
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    p = max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) →
    0 < q → (∀ n < M, a + q * n ∈ Finset.Icc 1 N) → 1 ≤ U →
    Real.log (N : ℝ) - U ≤ Real.log (M : ℝ) → (L : ℝ) + 1 ≤ Real.exp U →
    Real.log ((d : ℝ) + 1) ≤ R → Real.log U ≤ V →
    L₀ + ((2 * s * s + 1 : ℕ) : ℝ) * R + V ≤ Real.log (Real.log (N : ℝ)) →
    0 < G → δ ≤ Real.log G → 2 ≤ p - δ →
    Real.exp (-U) ≤ (∑ n ∈ Finset.range M,
      ((if a + q * n ∈ S then (1 : ℝ) else 0) - G * ((S.card : ℝ) / (N : ℝ))) *
        ∑' b : Fin d → ℤ, Φ (fun i ↦ (b i : ℝ) - MvPolynomial.aeval
          (Sum.elim (fun _ : Unit ↦ (n : ℝ))
            (fun j : Fin i.val ↦ (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (P i))) /
      (M : ℝ) →
    ∃ a' q' M' : ℕ, 0 < q' ∧ 2 ≤ M' ∧
      (∀ i ∈ Finset.Icc 1 M', a' + (i - 1) * q' ∈ Finset.Icc 1 N) ∧
      Real.log (Real.log (N : ℝ)) - (L₀ + ((2 * s * s : ℕ) : ℝ) * R) ≤
        Real.log (Real.log (M' : ℝ)) ∧
      G * ((S.card : ℝ) / (N : ℝ)) <
        (((Finset.Icc 1 M').filter (fun i ↦ a' + (i - 1) * q' ∈ S)).card : ℝ) / (M' : ℝ) ∧
      max 2 (Real.log (2 * (M' : ℝ) /
        (((Finset.Icc 1 M').filter (fun i ↦ a' + (i - 1) * q' ∈ S)).card : ℝ))) ≤ p - δ := by
  classical
  intro s
  obtain ⟨K, p, 𝔉, 𝔗, χ⟩ := ᾓ s
  obtain ⟨C, y, 𝓳, J, 𝓩, 𝓨, φ⟩ : ∃ C : ℝ, 1 ≤ C ∧ K ≤ C ∧
      (2 : ℝ) ^ (s + 1) * s < C ∧ 24 * (s : ℝ) < C ∧ 8 * (s : ℝ) * (2 : ℝ) ^ s ≤ C ∧ (2 : ℝ) ^ (2 * s + 3) ≤ C := by
    have : 0 ≤ (2 : ℝ) ^ (s + 1) * s := by positivity
    have : 0 ≤ 8 * (s : ℝ) * (2 : ℝ) ^ s := by positivity
    have : 0 ≤ (2 : ℝ) ^ (2 * s + 3) := by positivity
    exact ⟨2 * (K + (2 : ℝ) ^ (s + 1) * s + 24 * s + 8 * s * (2 : ℝ) ^ s + (2 : ℝ) ^ (2 * s + 3) + 1),
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let P := (2 * p) ^ s
  have 𝔘 : 0 < P := ê (by omega) _
  let 𝓽 := log (4 * (P : ℝ) * (log (2 * C) + 3))
  have D : 0 ≤ log (2 * C) := Č (by linarith)
  refine ⟨𝓽, ?_⟩
  intro N S 𝔏 d M a q U R V G δ w 𝓯 Φ L 𝔄 θ 𝓭 𝔃 μ 𝓮 𝔚 𝔜 ξ 𝓴 𝔑 F 𝓪 𝓣 ι 𝔅 𝔔 t 𝓥 𝔛 κ γ
  let A : ß Ã s d :=
    ⟨w, λ i ↦ (𝔄 i).1, λ i ↦ (𝔄 i).2, θ, ⟨𝓯, 𝓭⟩,
      ⟨Φ, λ x ↦ (𝔃 x).1, λ x ↦ (𝔃 x).2, μ, L, 𝓮⟩⟩
  let f (n : ℕ) : ℝ := if a + q * n ∈ S then 1 else 0
  let α : ℝ := (S.card : ℝ) / N
  let b : ℝ := G * α
  let σ : ℝ := exp (-U)
  have ω : 0 < α := div_pos (by exact_mod_cast ξ) (by exact_mod_cast show 0 < N by omega)
  have 𝓦 : 0 < σ := Ü _
  have u : σ ≤ 𝔼 n : À M, (f n.1 - b) * A.Ç (λ _ ↦ (n.1 : ℝ)) := by
    rw [ϭ, Œ,
      ῗ (λ n : ℕ ↦ (f n - b) * A.Ç (λ _ ↦ (n : ℝ))) M]; exact γ
  have ζ : ∀ n < M, f n ∈ ĸ (0 : ℝ) 1 := λ n _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have 𝓫 : 0 < M := ὐ λ h ↦ by subst h; simp at u; linarith
  let : NeZero M := ⟨𝓫.ne'⟩
  have 𝔇 : b ∈ ĸ (0 : ℝ) 1 := ⟨(õ 𝓥 ω).le, by
    by_contra! 𝓰
    have 𝔓 : (𝔼 n : À M, (f n.1 - b) * A.Ç (λ _ ↦ (n.1 : ℝ))) ≤ 0 :=
      𝓇 ῷ λ n _ ↦ ᾳ (by linarith [(ζ n.1 n.2).2]) (A.Ε _).1
    linarith⟩
  have 𝓬 : σ ≤ 1 := u.trans (𝓇 ῷ λ n _ ↦
    (Ú (show f n.1 - b ≤ 1 by linarith [(ζ n.1 n.2).2, 𝔇.1]) (A.Ε _).1).trans (by simpa using (A.Ε _).2))
  let Q := P * (d + 1) ^ (2 * s * s)
  have 𝔐 : 0 < Q := ı 𝔘 (ê (by omega) _)
  have g : 0 < log N := Real.log_pos (by exact_mod_cast show 1 < N by omega)
  have β : 0 ≤ log ((d : ℝ) + 1) := Č (by linarith [Ï (α := ℝ) d])
  have j : 4 * (Q : ℝ) * (log (2 * C) + log ((d : ℝ) + 1) + 2 * U) ≤ log N := by
    have ψ : (1 : ℝ) ≤ d + 1 := by linarith only [Ï (α := ℝ) d]
    have ρ : log ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) * U :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by nlinarith only [ψ, 𝓪])
    have 𝓰 : 4 * (Q : ℝ) * (log (2 * C) + log ((d : ℝ) + 1) + 2 * U) ≤
        (4 * (P : ℝ) * (log (2 * C) + 3)) * ((d : ℝ) + 1) ^ (2 * s * s + 1) * U :=
      calc _ = (4 * (P : ℝ) * ((d : ℝ) + 1) ^ (2 * s * s)) * (log (2 * C) + log ((d : ℝ) + 1) + 2 * U) := by push_cast [Q]; ring
        _ ≤ (4 * (P : ℝ) * ((d : ℝ) + 1) ^ (2 * s * s)) * ((log (2 * C) + 3) * ((d : ℝ) + 1) * U) := by
          gcongr; nlinarith only [D, ρ, ψ, 𝓪, υ ψ 𝓪]
        _ = _ := by rw [ô]; ring
    refine 𝓰.trans ((Real.log_le_log_iff (by positivity) g).1 ?_)
    rw [ŕ (by positivity) (by linarith only [𝓪]), ŕ (by positivity) (by positivity), ϡ]
    linarith only [t, 𝔔, Ë 𝔅 (Ï (α := ℝ) (2 * s * s + 1))]
  have k : log N / 2 ≤ log M := by
    nlinarith only [𝓣, j, (by exact_mod_cast 𝔐 : (1 : ℝ) ≤ Q), D, β, 𝓪]
  have O : log (2 * C * ((d : ℝ) + 1) * ((L : ℝ) + 1) / σ) ≤ log (2 * C) + log ((d : ℝ) + 1) + 2 * U := by
    rw [ἡ (by positivity) 𝓦.ne', ŕ (by positivity) (by positivity), ŕ (by positivity) (by positivity)]
    linarith only [(ῧ (by positivity)).2 ι, Real.log_exp (-U)]
  have H : 2 * (Q : ℝ) * log (2 * C * ((d : ℝ) + 1) * ((L : ℝ) + 1) / σ) ≤ log M :=
    (Ë O (by positivity)).trans (by linarith only [j, k])
  let W : ℝ := C * ((d : ℝ) + 1) * ((L : ℝ) + 1) / σ
  let m := ((d : ℝ) + 1) * ((L : ℝ) + 1)
  have Z : 1 ≤ m := υ (by linarith only [Ï (α := ℝ) d]) (by linarith only [L.coe_nonneg])
  have E : 1 ≤ W := (ø 𝓦).2 (by
    linarith only [υ y Z, 𝓬, show C * ((d : ℝ) + 1) * ((L : ℝ) + 1) = C * m by dsimp [m]; ring])
  let Y := exp (log M / (2 * Q))
  have l : 2 * W ≤ Y := (ῧ (by linarith only [E] : 0 < 2 * W)).1
    ((ø (by positivity)).2 (by rw [show 2 * W = 2 * C * ((d : ℝ) + 1) * ((L : ℝ) + 1) / σ by dsimp [W]; ring]; linarith only [H]))
  let T := ⌈Y⌉₊
  have η : Y ≤ (T : ℝ) := Nat.le_ceil Y
  have 𝔍 : 0 < T := by exact_mod_cast (by linarith only [E, l, η] : (0 : ℝ) < T)
  have 𝓲 : T ^ Q ≤ M := by
    have 𝓶 : (T : ℝ) ≤ Y ^ 2 := by have := 𝒟 (show 0 ≤ Y by linarith only [E, l]); nlinarith only [this, E, l]
    have 𝓻 : (Y ^ 2) ^ Q = (M : ℝ) := by
      dsimp only [Y]; rw [← Ů, ← Ů,
        show (Q : ℝ) * ((2 : ℕ) * (log M / (2 * Q))) = log M by push_cast; field_simp,
        έ (by exact_mod_cast 𝓫)]
    have 𝓧 := ü (Ï (α := ℝ) T) 𝓶 Q
    rw [𝓻] at 𝓧; exact_mod_cast 𝓧
  have ν : C * m ≤ σ * T := by
    have := (ę 𝓦).1 (show W ≤ T by linarith only [E, l, η])
    linarith only [this, show C * ((d : ℝ) + 1) * ((L : ℝ) + 1) = C * m by dsimp [m]; ring]
  have v : C * m ≤ T := ν.trans (by nlinarith only [𝓬, Ï (α := ℝ) T])
  have 𝓼 : T ^ ((2 * (p * (d + 1) ^ (2 * s))) ^ (s + 1 - 1)) ≤ M := by
    rw [Nat.add_sub_cancel, ← ś, Ć, ← Ĺ]; exact 𝓲
  obtain ⟨z, B, c, 𝓹, ε, 𝔁, e⟩ := 𝓘 𝔗 (by linarith only [𝔉]) L.coe_nonneg 𝔍 𝓦 χ
    ((Ĳ 𝓳 (by dsimp [m]; nlinarith only [Ï (α := ℝ) d, L.coe_nonneg] : (d : ℝ) + 1 ≤ m) (by positivity) (by linarith only [y])).trans v)
    (J.trans_le ((Ň (by linarith only [y]) Z).trans v))
    (by
      have 𝓿 : (d : ℝ) ≤ m := by dsimp [m]; nlinarith only [Ï (α := ℝ) d, L.coe_nonneg]
      exact (show 24 * (d : ℝ) * s ≤ (24 * (s : ℝ)) * m by nlinarith only [𝓿, Ï (α := ℝ) s]).trans_lt
        ((ἀ 𝓩 (by linarith only [Z])).trans_le v))
    (by
      have 𝔒 : (L : ℝ) * d ≤ m := by dsimp [m]; nlinarith only [Ï (α := ℝ) d, L.coe_nonneg]
      rw [show 8 * (L : ℝ) * d * s * (2 : ℝ) ^ s = (8 * (s : ℝ) * (2 : ℝ) ^ s) * ((L : ℝ) * d) by ring]
      exact (Ĳ 𝓨 𝔒 (by positivity) (by linarith only [y])).trans ν)
    (φ.trans ((Ň (by linarith only [y]) Z).trans ν))
    𝔇 s 1 (by omega) (by omega) A ú ú A.Μ 𝓼 f ζ
    ((div_le_self 𝓦.le (by norm_num)).trans u)
  have r : exp (log N / (4 * Q)) ≤ c :=
    (ĥ.2 (by rw [show log N / (4 * Q) = (log N / 2) / (2 * Q) by ring]; gcongr)).trans
      (η.trans (by exact_mod_cast ε))
  have τ : 1 < c := by exact_mod_cast (Real.one_lt_exp_iff.2 (by positivity)).trans_le r
  have 𝓸 : log (log N) - (𝓽 + ((2 * s * s : ℕ) : ℝ) * R) ≤ log (log c) := by
    have 𝓰 := ϖ (by positivity : 0 < log N / (4 * Q))
      ((Real.le_log_iff_exp_le (by exact_mod_cast show 0 < c by omega)).2 r)
    rw [ἡ g.ne' (by positivity)] at 𝓰
    have 𝔈 : log (4 * (Q : ℝ)) = log (4 * (P : ℝ)) + ((2 * s * s : ℕ) : ℝ) * log ((d : ℝ) + 1) := by
      push_cast [Q]
      rw [show 4 * ((P : ℝ) * ((d : ℝ) + 1) ^ (2 * s * s)) = (4 * P) * ((d : ℝ) + 1) ^ (2 * s * s) by ring,
        ŕ (by positivity) (by positivity), ϡ]; push_cast; rfl
    have 𝓱 : log (4 * (P : ℝ)) ≤ 𝓽 := ϖ (by positivity) (by nlinarith [show (0 : ℝ) < (P : ℝ) by positivity])
    linarith [Ë 𝔅 (Ï (α := ℝ) (2 * s * s))]
  let o := (ë 1 c).filter (λ i ↦ a + q * B + (i - 1) * (q * z) ∈ S)
  have 𝓤 : (𝔼 n : À c, f (B + z * n.1)) = (o.card : ℝ) / c := by
    rw [ϭ, Œ, ῗ (λ n ↦ f (B + z * n)) c]
    simp only [f, Finset.sum_boole]; congr 2
    refine Finset.card_bij (λ n _ ↦ n + 1) (λ n 𝔎 ↦ ?_) (λ _ _ _ _ h ↦ by omega) (λ i 𝓺 ↦ ?_)
    · obtain ⟨𝓵, 𝓷⟩ := ģ.1 𝔎
      refine ģ.2 ⟨č.2 ⟨by omega, by have := ϔ.1 𝓵; omega⟩, ?_⟩
      simpa [show a + q * B + n * (q * z) = a + q * (B + z * n) by ring] using 𝓷
    · obtain ⟨𝔀, 𝔂⟩ := ģ.1 𝓺; obtain ⟨_, _⟩ := č.1 𝔀
      refine ⟨i - 1, ģ.2 ⟨ϔ.2 (by omega), ?_⟩, by omega⟩
      simpa [show a + q * (B + z * (i - 1)) = a + q * B + (i - 1) * (q * z) by ring] using 𝔂
  rw [𝓤] at e
  refine ⟨a + q * B, q * z, c, ı 𝔑 𝓹, τ, λ i 𝓺 ↦ ?_, 𝓸, e, max_le κ ?_⟩
  · obtain ⟨_, _⟩ := č.1 𝓺
    simpa [show a + q * B + (i - 1) * (q * z) = a + q * (B + z * (i - 1)) by ring] using
      F (B + z * (i - 1)) (𝔁 (i - 1) (by omega))
  · have 𝔖 : 0 < (o.card : ℝ) / c := (õ 𝓥 ω).trans e
    have 𝔙 := ϖ (by positivity) (Ϲ (by norm_num : (0 : ℝ) ≤ 2) (õ 𝓥 ω) e.le)
    have 𝔊 : log (2 / (G * α)) = log (2 / α) - log G := by
      rw [ἡ (by norm_num) (mul_ne_zero 𝓥.ne' ω.ne'), ŕ 𝓥.ne' ω.ne',
        ἡ (by norm_num) ω.ne']; ring
    have 𝓾 : log (2 / α) ≤ 𝔏 := by rw [𝓴]; simp [α, Ὅ]
    rw [show 2 * (c : ℝ) / (o.card : ℝ) = 2 / ((o.card : ℝ) / c) by rw [Ὅ]]; linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2.H2 :=
  OMA_E142_H2.sol
