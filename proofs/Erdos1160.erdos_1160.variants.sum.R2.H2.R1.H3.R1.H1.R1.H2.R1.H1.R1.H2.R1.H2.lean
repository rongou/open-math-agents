import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
noncomputable section
open CategoryTheory (isIsomorphicSetoid Iso IsIso InducedCategory)
open Finset Filter MulAction Polynomial
open scoped commutatorElement Pointwise BigOperators Classical Matrix Polynomial
namespace OMA_E1160
open Fintype (piFinset)
open FreeGroup (ext_hom lift_apply_of)
open LinearMap (finrank_le_finrank_of_injective toMatrix')
open Module (finrank natCard_eq_pow_finrank Basis)
open MonoidHom (range_eq_map comap_ker)
open QuadraticMap (polar polar_self)
open Subgroup (center closure card_top map_mono mem_center_iff)
open Submodule (span finrank_mono)
abbrev Ñ:=Type
abbrev à:=@Nat.pow_le_pow_right 2 (by decide:0<2)
abbrev â {α} [Fintype α] (p:α→ Prop) [DecidablePred p]:=Finset.univ.filter p
lemma ê:0<2:=by decide
lemma î:1<2:=by decide
abbrev ñ:=Module (ZMod 2)
abbrev ò:=Submodule (ZMod 2)
abbrev 𝔶:=@LinearMap.injective_iff_surjective_of_finrank_eq_finrank
abbrev 𝕁:=@QuotientGroup.quotientKerEquivOfSurjective
abbrev 𝔯:=@Matrix.linearIndependent_cols_iff_isUnit
abbrev 𝔮:=@LinearMap.BilinMap.polar_toQuadraticMap
abbrev Ὺ:=@Submodule.finrank_quotient_add_finrank
abbrev 𝕆:=@Subgroup.relIndex_map_map_of_injective
abbrev 𝔵:=@Nat.bijective_iff_surjective_and_card
abbrev Ῑ:=@Module.finrank_fintype_fun_eq_card
abbrev 𝔸:=@Subgroup.commutator_mem_commutator
abbrev 𝔹:=@Subgroup.characteristic_iff_map_le
abbrev 𝕀:=@QuotientGroup.quotientMulEquivOfEq
abbrev 𝒣:=@LinearMap.BilinMap.toQuadraticMap
abbrev ĩ:=@Submodule.Quotient.mk_surjective
abbrev `:=@Real.rpow_le_rpow_of_exponent_le
abbrev 𝕑:=@Equiv.Perm.exists_extending_pair
abbrev Ϣ:=@Submodule.Quotient.induction_on
abbrev ⅏:=@LinearMap.finrank_range_of_inj
abbrev 𝕉:=@Subgroup.map_top_of_surjective
abbrev Ž:=@Submodule.Quotient.mk_eq_zero
abbrev 𝔰:=@Submodule.equivMapOfInjective
abbrev 𝔱:=@LinearMap.range_comp_le_range
abbrev 𝒤:=@Finset.card_insert_of_notMem
abbrev 𝒭:=@Subgroup.subgroupOfEquivOfLe
abbrev 𝕋:=@MulAction.mem_stabilizer_iff
abbrev 𝕔:=@Subgroup.mem_centralizer_iff
abbrev 𝒳:=@Fintype.card_piFinset_const
abbrev ϣ:=@Nat.le_of_mul_le_mul_right
abbrev ῤ:=@Nat.finite_of_card_ne_zero
abbrev 𝒪:=@Subgroup.comap_map_eq_self
abbrev 𝒯:=@FreeGroup.closure_range_of
abbrev 𝒻:=@LinearMap.toMatrix'_mulVec
abbrev 𝔧:=@Nat.eq_of_mul_eq_mul_right
abbrev 𝒝:=@Fin.sum_univ_eq_sum_range
abbrev 𝕄:=@Nat.le_of_mul_le_mul_left
abbrev 𝕎:=@Submodule.finrank_eq_zero
abbrev Ὢ:=@Nat.pow_le_pow_iff_right
abbrev ῜:=@Module.finrank_linearMap
abbrev Ύ:=@Finset.exists_mem_eq_sup
abbrev 𝒼:=@MulAction.orbitRel_apply
abbrev 𝕖:=@Finset.sum_le_card_nsmul
abbrev ᾖ:=@Nat.pow_right_injective
abbrev ῧ:=@Nat.le_mul_of_pos_right
abbrev Ῡ:=@Subgroup.map_eq_bot_iff
abbrev 𝒜:=@LinearEquiv.ofBijective
abbrev 𝔨:=@LinearEquiv.ofLinearMap
abbrev 𝔾:=@Nat.mul_div_cancel_left
abbrev Ἶ:=@Nat.card_eq_finsetCard
abbrev ὧ:=@MonoidHom.range_eq_top
abbrev ᾒ:=@LinearMap.range_eq_top
abbrev ᾕ:=@AddMonoidHom.add_apply
abbrev 𝔦:=@Finset.univ_sum_single
abbrev 𝔴:=@Subgroup.index_eq_card
abbrev 𝔷:=@Finset.prod_range_succ
abbrev 𝔺:=@Function.surjective_id
abbrev 𝕕:=@Nat.eq_zero_of_le_zero
abbrev ķ:=@Submodule.Quotient.mk
abbrev Ϡ:=@Submodule.Quotient.eq
abbrev Ἵ:=@Nat.le_div_iff_mul_le
abbrev ῟:=@Nat.sub_eq_zero_of_le
abbrev 𝒮:=@Subgroup.relIndex_ker
abbrev 𝒲:=@MulAut.characteristic
abbrev 𝒴:=@LinearMap.ker_eq_bot'
abbrev 𝔥:=@Fintype.sum_eq_single
abbrev 𝕃:=@Finset.card_filter_le
abbrev 𝕐:=@Real.rpow_mul_natCast
abbrev Ğ:=@Multiplicative.ofAdd
abbrev Ľ:=@Multiplicative.toAdd
abbrev š:=@Finite.of_surjective
abbrev ŭ:=@MulAction.stabilizer
abbrev Ϗ:=@LinearMap.ker_eq_bot
abbrev Ὶ:=@MulEquiv.ofBijective
abbrev Ῠ:=@Nat.add_le_add_right
abbrev 𝒹:=@Finset.univ_nonempty
abbrev 𝔩:=@Function.LeftInverse
abbrev 𝔭:=@QuadraticMap.map_add
abbrev 𝕇:=@MonoidHom.ker_eq_bot
abbrev 𝕌:=@Fintype.mem_piFinset
abbrev 𝕓:=@LinearMap.ker_eq_top
abbrev ã:=@Function.Surjective
abbrev Į:=@Subgroup.closure_le
abbrev ŵ:=@Finite.of_injective
abbrev Ἳ:=@LinearMap.congr_fun
abbrev Ὡ:=@Nat.add_le_add_left
abbrev ᾚ:=@Subgroup.zpowers_le
abbrev ΅:=@Nat.lt_two_pow_self
abbrev ⅎ:=@Module.finrank_prod
abbrev 𝒞:=@Finset.sum_range_id
abbrev 𝒠:=@Pi.single_induction
abbrev 𝔬:=@Submodule.comap_bot
abbrev 𝔳:=@Nat.mul_left_cancel
abbrev 𝕂:=@Nat.div_mul_le_self
abbrev 𝕈:=@MonoidHom.comap_bot
abbrev õ:=@Function.Injective
abbrev Š:=@DFunLike.congr_fun
abbrev ἡ:=@Nat.sub_add_cancel
abbrev ῢ:=@QuotientGroup.lift
abbrev 𝔫:=@LinearMap.ker_comp
abbrev 𝔻:=@Set.ncard_le_ncard
abbrev 𝔿:=@Nat.add_sub_cancel
abbrev 𝕍:=@Set.ncard_union_le
abbrev 𝕒:=@Finset.subset_univ
abbrev ă:=@QuotientGroup.mk'
abbrev ὀ:=@Submodule.span_le
abbrev ᾞ:=@Submodule.mem_top
abbrev 𝒩:=@Nat.succ_le_of_lt
abbrev 𝒷:=@Finset.sum_filter
abbrev 𝔪:=@MonoidHom.mem_ker
abbrev 𝔲:=@LinearMap.mem_ker
abbrev 𝕅:=@Nat.lt_succ_of_le
abbrev 𝕊:=@Function.comp_def
abbrev 𝕏:=@Submodule.mem_bot
abbrev ę:=@Fintype.ofFinite
abbrev ύ:=@IsPGroup.of_card
abbrev ἠ:=@QuadraticMap.ext
abbrev ἢ:=@Subgroup.mem_top
abbrev Ἴ:=@Fintype.card_fin
abbrev ὦ:=@Subgroup.mem_bot
abbrev ᾛ:=@Nat.card_zpowers
abbrev ῝:=@Fintype.card_coe
abbrev ῞:=@Classical.choice
abbrev ΰ:=@Subgroup.mul_mem
abbrev 𝒟:=@AddMonoidHom.ext
abbrev 𝒡:=@Module.evalEquiv
abbrev 𝒦:=@Nat.succ_ne_zero
abbrev 𝒬:=@Nat.le_add_right
abbrev 𝒸:=@Quotient.out_eq'
abbrev ὥ:=@Finite.of_equiv
abbrev Ί:=@LinearEquiv.ext
abbrev ῭:=@Nat.le_add_left
abbrev Ī:=@Nat.mul_le_mul
abbrev ᾟ:=@FreeGroup.lift
abbrev ᾡ:=@Set.range_comp
abbrev ᾢ:=@Nat.mul_div_le
abbrev ῥ:=@Additive.ofMul
abbrev 𝒥:=@Quotient.sound
abbrev 𝒵:=@Equiv.sum_comp
abbrev 𝒽:=@Quotient.exact
abbrev Ņ:=@LinearMap.ext
abbrev Œ:=@Nat.card_prod
abbrev ώ:=@MonoidHom.ext
abbrev ϐ:=@Nat.mul_assoc
abbrev ϒ:=@Quotient.mk''
abbrev ᾗ:=@Nat.add_assoc
abbrev Ῥ:=@Finset.le_sup
abbrev 𝒢:=@Pi.smul_apply
abbrev Ĩ:=@Nat.mul_comm
abbrev ŋ:=@Nat.card_fin
abbrev œ:=@LinearMap.id
abbrev ἅ:=@FiniteGrp.of
abbrev Ἷ:=@FreeGroup.of
abbrev ᾓ:=@Nat.add_comm
abbrev ᾔ:=@Pi.add_apply
abbrev ᾘ:=@Nat.card_sum
abbrev ῠ:=@Nat.card_pos
abbrev ῡ:=@Nat.ne_of_gt
abbrev ῦ:=@DFunLike.coe
abbrev 𝒧:=@Nat.succ_mul
abbrev 𝒰:=@Nat.cast_sub
abbrev 𝒱:=@MulEquiv.ext
abbrev 𝒶:=@Fin.addCases
abbrev 𝒺:=@Nat.succ_pos
abbrev 𝒾:=@Nat.cast_pow
abbrev Ë:=@Subtype.ext
abbrev Ę:=@Subtype.val
abbrev ϑ:=@Nat.pow_add
abbrev ἄ:=@Module.Dual
abbrev Ὠ:=@Nat.mul_add
abbrev Ὣ:=@Nat.pow_mul
abbrev ᾙ:=@Quotient.mk
abbrev ᾝ:=@Nat.le_succ
abbrev ᾠ:=@Nat.add_mul
abbrev 𝒨:=@Nat.cast_id
abbrev Ō:=@Equiv.Perm
abbrev ᾜ:=@Nat.sub_le
abbrev ϡ:=@ZMod.card
abbrev ἟:=@Pi.single
abbrev Ġ:=@Prod.ext
abbrev ž:=@Fin.tail
abbrev ἃ:=@Sum.elim
abbrev Ἕ:=@Prod.fst
abbrev ἞:=@Prod.snd
abbrev ὤ:=@Or.inl
abbrev ᾑ:=@Or.inr
abbrev 𝓂:=@frattini_le_comap_frattini_of_surjective
abbrev 𝓁:=@commutatorElement_mul_right_eq_mul_conj
abbrev 𝕙:=@commutatorElement_mul_left_eq_conj_mul
abbrev 𝓆:=@Finset.sum_le_sum_of_subset_of_nonneg
abbrev Ŷ:=@LinearMap.finrank_range_add_finrank_ker
abbrev ņ:=@mul_le_mul_of_nonneg_right
abbrev 𝕚:=@commutatorElement_inv_left
abbrev 𝕜:=@inv_eq_of_mul_eq_one_right
abbrev Đ:=@Nat.card_le_card_of_injective
abbrev Ἤ:=@mul_le_mul_of_nonneg_left
abbrev ῲ:=@inv_eq_of_mul_eq_one_left
abbrev 𝕛:=@injective_iff_map_eq_zero
abbrev 𝓋:=@Finset.sum_fiberwise_of_maps_to
abbrev 𝕘:=@card_linearIndependent
abbrev ſ:=@map_commutatorElement
abbrev ἣ:=@commutatorElement_def
abbrev ᾭ:=@commutatorElement_inv
abbrev 𝕗:=@mulEquivOfPrimeCardEq
abbrev ĕ:=@Nat.card_eq_fintype_card
abbrev Ϧ:=@mul_inv_cancel_right
abbrev ῷ:=@inv_mul_cancel_right
abbrev 𝒿:=@add_sub_cancel_right
abbrev 𝓊:=@mul_self_le_mul_self
abbrev ἤ:=@Module.card_eq_pow_finrank
abbrev Ώ:=@isIsomorphicSetoid
abbrev Ν:=@LinearIndependent
abbrev ά:=@Equiv.subtypeEquivRight
abbrev ῾:=@Subgroup.closure_induction
abbrev ö:=@Nat.mul_le_mul_right
abbrev Ċ:=@Nat.pow_le_pow_right
abbrev 𝓄:=@add_right_cancel
abbrev ð:=@Nat.mul_le_mul_left
abbrev Γ:=@Nat.pow_le_pow_left
abbrev Ξ:=@Module.finrank_fin_fun
abbrev Ϥ:=@Finset.sum_add_distrib
abbrev ᾥ:=@Subspace.dual_finrank_eq
abbrev Ό:=@add_left_cancel
abbrev ĉ:=@Subgroup.subset_closure
abbrev đ:=@QuotientGroup.mk'_surjective
abbrev ἦ:=@mul_inv_cancel
abbrev ὇:=@finSumFinEquiv
abbrev ῱:=@sub_add_cancel
abbrev ℁:=@dotProduct_add
abbrev 𝓇:=@sub_eq_add_neg
abbrev Ἀ:=@DFunLike.coe_injective
abbrev ᾤ:=@lt_trichotomy
abbrev ᾧ:=@Finset.prod_le_prod'
abbrev Ŗ:=@AddCommGroup
abbrev Ρ:=@Real.rpow_natCast
abbrev ϥ:=@Pi.single_apply
abbrev Ἡ:=@nsmul_eq_mul
abbrev ὰ:=@le_max_right
abbrev ᾮ:=@Finset.card_le_card
abbrev ῰:=@Module.finrank_self
abbrev ῶ:=@lt_of_not_ge
abbrev ῼ:=@dvd_pow_self
abbrev ´:=@min_eq_right
abbrev Ť:=@Nat.two_pow_pos
abbrev ϧ:=@le_antisymm
abbrev Ἂ:=@le_max_left
abbrev Ἢ:=@MonoidHom.map_closure
abbrev ὄ:=@DecidableEq
abbrev ᾩ:=@smul_eq_mul
abbrev ℃:=@Submodule.subset_span
abbrev 𝓀:=@mul_inv_rev
abbrev 𝓃:=@sub_eq_zero
abbrev 𝓅:=@min_eq_left
abbrev Ĥ:=@Nat.card_congr
abbrev ľ:=@QuotientGroup.eq_one_iff
abbrev Β:=@Finset.sum_le_sum
abbrev Ἃ:=@stabilizer
abbrev ἥ:=@top_unique
abbrev ὂ:=@Nat.card_sigma
abbrev ὆:=@mul_nonneg
abbrev Ὥ:=@Submodule.finrank_le
abbrev ᾦ:=@QuadraticMap.polar_comm
abbrev ℀:=@Matrix.add_mulVec
abbrev 𝓈:=@pow_nonneg
abbrev Ė:=@FreeGroup
abbrev ğ:=@Submodule
abbrev ō:=@Nat.card_zmod
abbrev Ŕ:=@sq_nonneg
abbrev Ἁ:=@Nat.prime_two
abbrev ἧ:=@zero_smul
abbrev Ὦ:=@Finset.card_univ
abbrev ᾪ:=@Finset.sum_congr
abbrev ᾫ:=@Finset.sum_const
abbrev ᾬ:=@Subgroup.index_ker
abbrev ῳ:=@CommGroup
abbrev ῴ:=@two_nsmul
abbrev Ὸ:=@MulAction
abbrev Ç:=@congrArg
abbrev é:=@congrFun
abbrev ŗ:=@Subgroup
abbrev Α:=@Nat.card_fun
abbrev ϓ:=@pow_succ
abbrev ϩ:=@Finset.mem_univ
abbrev Ἣ:=@Real.rpow_add
abbrev ὁ:=@mul_zero
abbrev ὃ:=@Module.finBasis
abbrev ὅ:=@Nat.cast_add
abbrev ὲ:=@Nat.cast_mul
abbrev ᾣ:=@add_smul
abbrev ü:=@pow_add
abbrev Ŏ:=@map_inv
abbrev ţ:=@QuotientGroup.ker_mk'
abbrev Ů:=@pow_two
abbrev ŷ:=@Commute
abbrev Ÿ:=@Nat.zero_le
abbrev Ο:=@pow_mul
abbrev Ϩ:=@Subgroup.zpowers
abbrev ἆ:=@mul_add
abbrev Ἠ:=@Finset.sum_mul
abbrev Ὤ:=@add_mul
abbrev ᾨ:=@Finset.mul_sum
abbrev ῵:=@pow_one
abbrev Ὼ:=@map_sub
abbrev Î:=@Finite
abbrev Ć:=@Finset
abbrev ī:=@MulAut
abbrev Ţ:=@Module
abbrev ἇ:=@if_pos
abbrev Ὧ:=@if_neg
abbrev É:=@Group
abbrev ᾯ:=@inv_mul_cancel
abbrev ť:=@mul_assoc
abbrev έ:=@add_assoc
abbrev į:=@zero_add
abbrev ĸ:=@add_zero
abbrev Ἥ:=@map_zero
abbrev ὴ:=@add_comm
abbrev ή:=@map_smul
abbrev ℄:=@one_smul
abbrev ì:=@map_mul
abbrev Ĺ:=@map_add
abbrev ŏ:=@map_one
abbrev Ź:=@one_mul
abbrev Ϫ:=@mul_one
abbrev Ď:=Multiplicative
abbrev ĺ:=Additive
abbrev Ě:=Fintype
abbrev ċ:=Matrix
abbrev Ē:=ZMod
abbrev À:=Fin
abbrev Á:=@Nat.card
abbrev Ä:=@Module.finrank (ZMod 2)
abbrev Å:=@Module.finrank
abbrev Ê:=@LinearMap.range
abbrev Í:=@LinearMap.ker
abbrev Ï:=Submodule (ZMod 2)
abbrev Ð:=@frattini
abbrev Ò:=@Set.range
abbrev Ó:=@QuadraticMap.polar
abbrev Ø:=Module (ZMod 2)
abbrev Û:=@Fintype.card
abbrev Ü:=@Subgroup.center
abbrev Ý:=@Subgroup.closure
abbrev Þ:=@Submodule.span
abbrev Æ:=@Multiplicative.toAdd
abbrev Õ:=@MulEquiv.toMonoidHom
abbrev Ö:=@Subgroup.subtype
abbrev Ù:=@LinearEquiv.toLinearMap
abbrev Ú:=@LE.le.trans_eq
abbrev ç:=@LinearEquiv.apply_symm_apply
abbrev è:=@LinearEquiv.symm_apply_apply
section
abbrev Â := Ē 2
lemma ý (a : Â) : a+a=0 := (show ∀ a : Â,a+a=0 by decide) a
lemma Ő (a : Â) : a=0 ∨ a=1 := (show ∀ a : Â,a=0 ∨ a=1 by decide) a
variable {G : Type*} [É G]
abbrev Τ (G : Type*) := G → Â
abbrev ġ (G : Type*) := G → G → Â
abbrev ı (G : Type*) := G → G → G → Â
def ć (F : ġ G) (x y z : G) : Â := F y z + F (x*y) z + F x (y*z) + F x y
structure ø (G : Type*) [É G] where
  val : ġ G
  ě : ∀ x,val 1 x=0
  Ĵ : ∀ x,val x 1=0
  Ὃ : ∀ x y z,ć val x y z=0
namespace ø
variable (c : ø G)
def prod (v w : G × Â) : G × Â := (v.1*w.1,v.2+w.2+c.1 v.1 w.1)
lemma ℈ (u v w : G×Â) : c.prod (c.prod u v) w = c.prod u (c.prod v w) := by
  apply Ġ (mul_assoc ..)
  have h := c.Ὃ u.1 v.1 w.1
  dsimp [ć] at h
  change u.2+v.2+c.1 u.1 v.1+w.2+c.1 (u.1*v.1) w.1 =
    u.2+(v.2+w.2+c.1 v.1 w.1)+c.1 u.1 (v.1*w.1)
  linear_combination h - (ý (c.1 v.1 w.1)) - (ý (c.1 u.1 (v.1*w.1)))
def Ã (x : G) : G×Â := (x,0)
def á : G×Â := (1,1)
def Č : G×Â := (1,0)
def de₁ (t : Τ (G×Â)) (x y : G×Â) : Â := t x + t y + t (c.prod x y)
def de₂ (F : ġ (G×Â)) (x y z : G×Â) : Â :=
  F y z + F (c.prod x y) z + F x (c.prod y z) + F x y
def bock (x y z : G) : Â :=
  c.1 x y*c.1 (x*y) z + c.1 y z*c.1 x (y*z)
def ď (u : ġ G) (a : Τ G) (b : Â) (x y : G×Â) : Â :=
  u x.1 y.1 + a x.1*y.2 + b*(x.2*y.2+(x.2+y.2)*c.1 x.1 y.1)
lemma ό (u : ġ G) (a : Τ G) (b : Â) (x y z : G×Â) :
    c.de₂ (c.ď u a b) x y z =
      ć u x.1 y.1 z.1 + a x.1*c.1 y.1 z.1 + b*c.bock x.1 y.1 z.1 +
      (a x.1+a y.1+a (x.1*y.1))*z.2 := by
  have h := c.Ὃ x.1 y.1 z.1
  dsimp [ć] at h
  dsimp [de₂,ď,prod,ć,bock]
  linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) (b*(x.2+y.2+z.2))*h
def ϭ (F : ġ (G×Â)) : Prop :=
  (∀x,F Č x=0) ∧ (∀x,F x Č=0)
def Ὄ (F : ġ (G×Â)) : Prop :=
  ∀ x y z, x.1=1 ∨ y.1=1 ∨ z.1=1 → c.de₂ F x y z=0
def Ἅ (F : ġ (G×Â)) (x : G×Â) : Â := x.2*F á (Ã x.1)
def clean (F : ġ (G×Â)) (x y : G×Â) : Â := F x y + c.de₁ (Ἅ F) x y
lemma 𝕞 (v : G×Â) : c.prod Č v=v := by
  cases v; simp [prod,Č,c.ě]
lemma 𝕟 (v : G×Â) : c.prod v Č=v := by
  cases v; simp [prod,Č,c.Ĵ]
lemma 𝓎 {F : ġ (G×Â)} (a : ϭ F) : ϭ (c.clean F) := by
  constructor
  · intro x
    rw [clean,de₁,c.𝕞,a.1]
    simp [Ἅ,Č,ý]
  · intro x
    rw [clean,de₁,c.𝕟,a.2]
    simp [Ἅ,Č,ý]
lemma ὺ (F : ġ (G×Â)) (x y z : G×Â) :
    c.de₂ (c.clean F) x y z = c.de₂ F x y z := by
  simp [de₂,clean,de₁,c.℈]
  ring_nf; simp [show (2:Â)=0 by decide]
lemma 𝓏 {F : ġ (G×Â)} (a : ϭ F) (x : G) : c.clean F á (Ã x)=0 := by
  simp [clean,Ἅ,de₁,á,Ã,prod,c.ě,show F (1,1) (1,0)=0 from a.2 _,ý]
end ø
end
open ø
section
namespace ø
variable {G : Type*} [É G] (c : ø G)
lemma ℉ (x : G) : c.prod á (Ã x)=(x,1) := by simp [á,Ã,prod,c.ě]
lemma 𝕠 (x : G) : c.prod (Ã x) á=(x,1) := by simp [á,Ã,prod,c.Ĵ]
lemma 𝕡 : c.prod (á (G:=G)) á=Č := by simp [á,Č,prod,c.ě,ý]
lemma 𝕢 (x y : G) (j : Â) : c.prod (Ã x) (y,j)=(x*y,j+c.1 x y) := by simp [Ã,prod]
lemma 𝕣 {x y : Â} (h : x+y=0) : x=y := by
  linear_combination h-(ý y)
lemma 𝓐 (F : ġ (G×Â)) (a : ϭ F) (b : c.Ὄ F)
    (d : ∀x,F á (Ã x)=0) :
    ∃ (u : ġ G) (chi : Τ G) (eps : Â), F=c.ď u chi eps ∧ (∀x,u 1 x=0) ∧ (∀x,u x 1=0) ∧ (∀x y,chi (x*y)=chi x+chi y) := by
  let eps := F á á
  let chi (x : G) := F (Ã x) á
  let u (x y : G) := F (Ã x) (Ã y)
  have e (x : G) (i : Â) : F á (x,i) = eps*i := by
    rcases Ő i with rfl|rfl
    · simpa [ὁ,Ã] using d x
    · rw [Ϫ]
      have h := b á á (Ã x) (ὤ rfl)
      simp [de₂,c.𝕡,c.℉,a.1,d] at h
      exact 𝕣 h
  have f (x y : G) (j : Â) :
      F (x,1) (y,j) = F (Ã x) (y,j) + eps*(j+c.1 x y) := by
    have h := b á (Ã x) (y,j) (ὤ rfl)
    simp [de₂,c.℉,c.𝕢,d,e] at h
    linear_combination h-(ý (F (Ã x) (y,j)))-(ý (eps*(j+c.1 x y)))
  have g (x y : G) : F (Ã x) (y,1)=u x y + chi x + eps*c.1 x y := by
    have h := b (Ã x) á (Ã y) (ᾑ (ὤ rfl))
    simp [de₂,c.𝕠,c.℉,d] at h
    have k := f x y 0
    simp  at k
    change F (x,1) (Ã y)=u x y + eps*c.1 x y at k
    rw [k] at h
    dsimp [chi]
    linear_combination h-(ý (u x y))-(ý (F (Ã x) á))-(ý (eps*c.1 x y))
  have l : F=c.ď u chi eps := by
    ext x y
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    rcases Ő i with rfl|rfl <;> rcases Ő j with rfl|rfl
    · simp [ď,zero_mul];rfl
    · simpa [ď,Ã,έ,ὴ,add_left_comm] using g x y
    · simpa [ď,u,Ã] using f x y 0
    · rw [f,g]
      dsimp [ď]
      ring_nf
  refine ⟨u,chi,eps,l,λ x↦a.1 _,λ x↦a.2 _,?_⟩
  intro x y
  have h := b (Ã x) (Ã y) á (ᾑ (ᾑ rfl))
  rw [l,c.ό] at h
  have m (x : G) : u x 1=0 := a.2 _
  simp [Ã,á,ć,bock,m,c.Ĵ,zero_mul] at h
  linear_combination h-(ý (chi x))-(ý (chi y))-(ý (u x y))
end ø
end
section
namespace ø
variable {G : Type*} [É G] (c : ø G)
def norm₂ (u : ġ G) : Prop := (∀x,u 1 x=0) ∧ (∀x,u x 1=0)
def norm₃ (z : ı G) : Prop := (∀x y,z 1 x y=0) ∧ (∀x y,z x 1 y=0) ∧ (∀x y,z x y 1=0)
def ℊ (a : Τ G) : Prop := ∀ x y,a (x*y)=a x+a y
def ℋ (z : ı G) : Prop :=
  ∃ F : ġ (G×Â),ϭ F ∧ ∀ x y w,c.de₂ F x y w=z x.1 y.1 w.1
lemma 𝕤 (z : ı G) (a : norm₃ z) :
    c.ℋ z ↔ ∃ (u : ġ G) (chi : Τ G) (eps : Â), norm₂ u ∧ ℊ chi ∧
      ∀ x y w,z x y w=ć u x y w + chi x*c.1 y w + eps*c.bock x y w := by
  constructor
  · rintro ⟨F,e,f⟩
    have b : c.Ὄ F := by
      intro x y w h
      rw [f]
      rcases h with h|h|h
      · rw [h,a.1]
      · rw [h,a.2.1]
      · rw [h,a.2.2]
    have hrel' : c.Ὄ (c.clean F) := λ x y w h ↦ (c.ὺ F x y w).trans (b _ _ _ h)
    obtain ⟨u,chi,eps,k,l,m,j⟩ := c.𝓐 (c.clean F) (c.𝓎 e) hrel' (c.𝓏 e)
    refine ⟨u,chi,eps,⟨l,m⟩,j,λ x y w↦?_⟩
    have h := (f (Ã x) (Ã y) (Ã w)).symm
    rw [←c.ὺ F,k,c.ό] at h
    simpa [Ã] using h
  · rintro ⟨u,chi,eps,g,j,f⟩
    have d : chi 1=0 := by simpa using j 1 1
    refine ⟨c.ď u chi eps,⟨?_,?_⟩,?_⟩
    · intro x; simp [ď,Č,g.1,d,c.ě]
    · intro x; simp [ď,Č,g.2,c.Ĵ]
    · intro x y w
      rw [c.ό,f,j]
      simp [ý]
end ø
end
section
variable (G : Type*) [É G]
def Ř : ò (Τ G) where
  carrier := {u | u 1=0}
  zero_mem' := rfl
  add_mem' := by intro x y a b; change x 1+y 1=0; rw [show x 1=0 from a,show y 1=0 from b,ĸ]
  smul_mem' := by intro k x a; change k*x 1=0; rw [show x 1=0 from a,ὁ]
def Ὅ : ò (ġ G) where
  carrier := {u | norm₂ u}
  zero_mem' := ⟨λ _↦rfl,λ _↦rfl⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨λ i↦(congrArg₂ (·+·) (a i) (c i)).trans (zero_add _),λ i↦(congrArg₂ (·+·) (b i) (d i)).trans (zero_add _)⟩
  smul_mem' := by
    rintro k x ⟨a,b⟩
    exact ⟨λ i↦(Ç (k*·) (a i)).trans (ὁ _),λ i↦(Ç (k*·) (b i)).trans (ὁ _)⟩
def û : ò (Τ G) where
  carrier := {u | ℊ u}
  zero_mem' := λ _ _ ↦ by change (0:Â)=0+0;simp
  add_mem' := by
    intro a b c d x y
    change a (x*y)+b (x*y)=(a x+b x)+(a y+b y)
    rw [c x y,d x y];abel
  smul_mem' := by
    intro k a c x y
    change k*a (x*y)=k*a x+k*a y
    rw [c x y,ἆ]
def 𝕥 : (Ř G) →ₗ[Â] (Ὅ G) where
  toFun g := ⟨λ x y ↦ g.1 y+g.1 (x*y)+g.1 x,by
    have hz : g.1 1=0 := g.2
    exact ⟨λ y↦by simp [hz,ý],λ x↦by simp [hz,ý]⟩⟩
  map_add' u v := by apply Ë;ext x y;change (u.1 y+v.1 y)+(u.1 (x*y)+v.1 (x*y))+(u.1 x+v.1 x)=_;dsimp;abel
  map_smul' k u := by apply Ë;ext x y;change k*_+k*_+k*_=k*(_+_+_);ring
def 𝓑 : (Ὅ G) →ₗ[Â] ı G := ⟨⟨λ u ↦ ć u.1, λ u v  ↦ by ext x y z;dsimp [ć];abel⟩, λ k u  ↦ by ext x y z;dsimp [ć];simp [ἆ]⟩
abbrev Ą := LinearMap.range (𝓑 G)
abbrev ÿ := LinearMap.ker (𝓑 G)
variable {G} (c : ø G)
def ℌ : (û G × Â) →ₗ[Â] ı G := ⟨⟨λ a x y w ↦ a.1.1 x*c.1 y w+a.2*c.bock x y w, λ a b  ↦ by ext x y w;dsimp;ring⟩, λ k a  ↦ by ext x y w;dsimp;ring⟩
def ů : (û G × Â) →ₗ[Â] ((ı G) ⧸ Ą G) :=
  (Ą G).mkQ.comp (ℌ c)
lemma 𝕦 {z : ı G} (b : norm₃ z) :
    c.ℋ z ↔ (Ą G).mkQ z ∈ Ê (ů c) := by
  rw [c.𝕤 z b]
  constructor
  · rintro ⟨u,a,e,f,g,h⟩
    refine ⟨(⟨a,g⟩,e),?_⟩
    apply (Ϡ (Ą G)).mpr
    refine ⟨⟨u,f⟩,?_⟩
    ext x y w
    change ć u x y w = (a x*c.1 y w+e*c.bock x y w)-z x y w
    rw [h]
    linear_combination ý (ć u x y w)
  · rintro ⟨⟨a,e⟩,j⟩
    obtain ⟨u,f⟩ := (Ϡ (Ą G)).mp j
    refine ⟨u.1,a.1,e,u.2,a.2,λ x y w↦?_⟩
    have d := é (é (é f x) y) w
    change ć u.1 x y w=(a.1 x*c.1 y w+e*c.bock x y w)-z x y w at d
    linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) d
lemma 𝕧 [Î G] :
    finrank Â (LinearMap.range (ů c)) +
      finrank Â (LinearMap.ker (ů c)) =
      finrank Â (û G)+1 := by
  have H := Ŷ (ů c)
  rw [ⅎ,῰] at H
  exact H
end
section
namespace ø
variable {G : Type*} [É G] (c : ø G)
def ß (_ : ø G) := G × Â
instance : É c.ß where
  one := Č
  mul := c.prod
  mul_assoc := c.℈
  one_mul x := by
    obtain ⟨x,j⟩ := x
    change c.prod Č (x,j)=(x,j)
    simp [prod,Č,c.ě]
  mul_one x := by
    obtain ⟨x,j⟩ := x
    change c.prod (x,j) Č=(x,j)
    simp [prod,Č,c.Ĵ]
  inv x := (x.1⁻¹,x.2+c.1 x.1⁻¹ x.1)
  inv_mul_cancel x := by
    obtain ⟨x,j⟩ := x
    change (x⁻¹*x,j+c.1 x⁻¹ x+j+c.1 x⁻¹ x)=Č
    rw [ᾯ]
    apply Ç (λ b:Â ↦ ((1:G),b))
    ring_nf
    simp [show (2:Â)=0 by decide]
instance [Î G] : Î c.ß := inferInstanceAs (Î (G×Â))
def Ĉ : c.ß →* G := ⟨⟨Ἕ, rfl⟩, λ _ _  ↦ rfl⟩
lemma ὎ : ã c.Ĉ := λ x ↦ ⟨Ã x,rfl⟩
lemma ᾲ : c.Ĉ.ker ≤ Ü c.ß := by
  rintro ⟨x,j⟩ (a : x=1)
  subst x
  apply mem_center_iff.mpr
  rintro ⟨y,k⟩
  change c.prod (y,k) (1,j) = c.prod (1,j) (y,k)
  simp [prod,c.ě,c.Ĵ,ὴ]
lemma ℎ [Î G] : Nat.card c.ß=2*Nat.card G := by
  change Nat.card (G×Â)=_
  rw [Œ,ō,Ĩ]
end ø
end
section
namespace ø
variable {G : Type*} [É G] (c : ø G)
def Υ (F : ġ (G×Â)) (x : G) : Â := F (Ã x) á+F á (Ã x)
def Ϯ (F : ġ (G×Â)) : Â := F á á
def Ἆ (F : ġ (G×Â)) (x y : G) : Â := c.clean F (Ã x) (Ã y)
lemma ℏ {F : ġ (G×Â)} (a : ϭ F) (b : c.Ὄ F) :
    ℊ (Υ F) ∧ norm₂ (c.Ἆ F) ∧
      c.clean F=c.ď (c.Ἆ F) (Υ F) (Ϯ F) := by
  have d : c.Ὄ (c.clean F) := λ x y z h↦ (c.ὺ F x y z).trans (b _ _ _ h)
  obtain ⟨u,l,m,n,o,p,q⟩ := c.𝓐 (c.clean F)
    (c.𝓎 a) d (c.𝓏 a)
  have e : l 1=0 := by simpa using q 1 1
  have f : c.Ἆ F=u := by
    ext x y
    change c.clean F (Ã x) (Ã y)=u x y
    rw [n]
    simp [ď,Ã]
  have g : Υ F=l := by
    ext x
    have j : F ((1,1) : G×Â) (1,0)=0 := a.2 _
    simpa [clean,Ἅ,de₁,á,Ã,prod,ď,Υ,j,c.Ĵ,p] using (é (é n (Ã x)) á)
  have k : Ϯ F=m := by
    have j : F ((1,1) : G×Â) (1,0)=0 := a.2 _
    simpa [clean,Ἅ,de₁,á,Ã,prod,ď,Ϯ,j,c.ě,o,e,ý] using (é (é n á) á)
  rw [f,g,k]
  exact ⟨q,⟨o,p⟩,n⟩
lemma ℐ (v : ÿ c.ß) : c.Ὄ v.1.1 := by
  intro x y z _
  exact é (é (é v.2 x) y) z
lemma ℑ (v : ÿ c.ß) : ϭ v.1.1 := v.1.2
def ℒ : (ÿ c.ß) →ₗ[Â] (û G × Â) where
  toFun v := (⟨Υ v.1.1,(c.ℏ (c.ℑ v) (c.ℐ v)).1⟩,Ϯ v.1.1)
  map_add' v w := by
    apply Ġ
    · apply Ë
      ext x
      change (v.1.1 (Ã x) á+w.1.1 (Ã x) á)+(v.1.1 á (Ã x)+w.1.1 á (Ã x)) = _
      dsimp [Υ];abel
    · rfl
  map_smul' k v := by
    apply Ġ
    · apply Ë
      ext x
      change k*v.1.1 (Ã x) á+k*v.1.1 á (Ã x)=k*(v.1.1 (Ã x) á+v.1.1 á (Ã x))
      ring
    · rfl
lemma 𝕨 : LinearMap.range (c.ℒ)=LinearMap.ker (ů c) := by
  ext p
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨g,j,k⟩ := c.ℏ (c.ℑ v) (c.ℐ v)
    apply (Ž _).mpr
    refine ⟨⟨c.Ἆ v.1.1,j⟩,?_⟩
    ext x y z
    have h : c.de₂ v.1.1 (Ã x) (Ã y) (Ã z)=0 :=
      é (é (é v.2 (Ã x)) (Ã y)) (Ã z)
    rw [←c.ὺ v.1.1,k,c.ό] at h
    simp [Ã] at h
    change ć _ x y z=Υ v.1.1 x*c.1 y z+Ϯ v.1.1*c.bock x y z
    linear_combination h-(ý (Υ v.1.1 x*c.1 y z))-(ý (Ϯ v.1.1*c.bock x y z))
  · intro f
    have a := (Ž (Ą G)).mp (show (ķ (p:=Ą G) (ℌ c p))=0 from f)
    obtain ⟨u,j⟩ := a
    have b : p.1.1 1=0 := by simpa using p.1.2 1 1
    have d : ϭ (c.ď u.1 p.1.1 p.2) := by
      exact ⟨λ x↦by simp [ď,Č,u.2.1,b,c.ě],
             λ x↦by simp [ď,Č,u.2.2,c.Ĵ]⟩
    let e : ÿ c.ß := ⟨⟨c.ď u.1 p.1.1 p.2,d⟩,by
      ext x y z
      change G×Â at x y z
      change c.de₂ (c.ď u.1 p.1.1 p.2) x y z=0
      rw [c.ό,p.1.2]
      have h := é (é (é j x.1) y.1) z.1
      change ć u.1 x.1 y.1 z.1=p.1.1 x.1*c.1 y.1 z.1+p.2*c.bock x.1 y.1 z.1 at h
      rw [h]
      ring_nf; simp [show (2:Â)=0 by decide]⟩
    refine ⟨e,?_⟩
    apply Ġ
    · apply Ë
      ext x
      change Υ (c.ď u.1 p.1.1 p.2) x=p.1.1 x
      simp [Υ,ď,Ã,á,u.2.1,u.2.2,c.ě,c.Ĵ,b]
    · change Ϯ (c.ď u.1 p.1.1 p.2)=p.2
      simp [Ϯ,ď,á,u.2.1,c.ě,b,ý]
end ø
end
lemma ø.cycles_twist_finrank {G : Type*} [É G] [Î G] (c : ø G) :
    finrank Â (ÿ c.ß) = finrank Â (ÿ G) +
      finrank Â (Ř G) + finrank Â (LinearMap.ker (ů c)) := by
  let d (u : ÿ G) (g : Ř G) (x y : G×Â) : Â := u.1.1 x.1 y.1 + c.de₁ (λ z ↦ z.2 * g.1 z.1) x y
  have f (u : ÿ G) (g : Ř G) : ϭ (d u g) :=
    ⟨λ x↦by simp [d,de₁,Č,prod,c.ě,u.1.2.1,ý],
     λ x↦by simp [d,de₁,Č,prod,c.Ĵ,u.1.2.2,ý]⟩
  have j (u : ÿ G) (g : Ř G) (x y z : G×Â) : c.de₂ (d u g) x y z = 0 := by
    have h := é (é (é u.2 x.1) y.1) z.1
    change ć u.1.1 x.1 y.1 z.1 = 0 at h
    simp [de₂,d,de₁,c.℈]; dsimp [prod] at *; dsimp [ć] at h
    linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) h
  let A : (ÿ G × Ř G) →ₗ[Â] ÿ c.ß :=
    ⟨⟨λ a ↦ ⟨⟨d a.1 a.2, f a.1 a.2⟩, funext λ x ↦ funext λ y ↦ funext λ z ↦ j a.1 a.2 x y z⟩,
      λ a b ↦ Ë (Ë (funext λ x ↦ funext λ y ↦ by change d (a.1+b.1) (a.2+b.2) x y = d a.1 a.2 x y + d b.1 b.2 x y; dsimp [d,de₁]; ring))⟩,
     λ k a ↦ Ë (Ë (funext λ x ↦ funext λ y ↦ by change d (k•a.1) (k•a.2) x y = k*d a.1 a.2 x y; dsimp [d,de₁]; ring))⟩
  have l (u : ÿ G) (g : Ř G) (x : G) : d u g á (Ã x) = g.1 x := by
    simp [d,de₁,á,Ã,prod,u.1.2.1,show g.1 1=0 from g.2,c.ě]
  have m (u : ÿ G) (g : Ř G) (x : G) : d u g (Ã x) á = g.1 x := by
    simp [d,de₁,á,Ã,prod,u.1.2.2,show g.1 1=0 from g.2,c.Ĵ]
  have n (u : ÿ G) (g : Ř G) (x y : G) : d u g (Ã x) (Ã y) = u.1.1 x y + c.1 x y * g.1 (x*y) := by
    simp [d,de₁,Ã,prod]
  have o : õ A := by
    rintro ⟨u,g⟩ ⟨v,h⟩ α
    have p (x y : G×Â) : d u g x y = d v h x y := Ç (λ a : ÿ c.ß ↦ a.1.1 x y) α
    have q : g = h := Ë (funext λ x ↦ (l u g x).symm.trans ((p á (Ã x)).trans (l v h x)))
    subst h
    exact Ç (λ a ↦ (a,g)) (Ë (Ë (funext λ x ↦ funext λ y ↦ by
      have e := p (Ã x) (Ã y); rwa [n,n,add_left_inj] at e)))
  have r : LinearMap.range A = LinearMap.ker c.ℒ := by
    ext v; constructor
    · rintro ⟨⟨u,g⟩,rfl⟩
      refine Ġ (Ë (funext λ x ↦ by change d u g (Ã x) á + d u g á (Ã x) = 0; rw [m,l,ý])) ?_
      change d u g á á = 0; simp [d,de₁,á,prod,c.ě,show g.1 1=0 from g.2,u.1.2.1]
    · intro h
      have p : Υ v.1.1 = 0 := Ç (λ a : û G × Â ↦ a.1.1) h
      have s : Ϯ v.1.1 = 0 := Ç ἞ h
      obtain ⟨_,β,α⟩ := c.ℏ (c.ℑ v) (c.ℐ v)
      rw [p,s] at α
      have t (x y : G×Â) : c.clean v.1.1 x y = c.Ἆ v.1.1 x.1 y.1 := by simpa [ď] using é (é α x) y
      let g : Ř G := ⟨λ x ↦ v.1.1 á (Ã x), v.1.2.2 _⟩
      let u : ÿ G := ⟨⟨c.Ἆ v.1.1, β⟩, by
        ext x y z
        have h' := (c.ὺ v.1.1 (Ã x) (Ã y) (Ã z)).trans (é (é (é v.2 (Ã x)) (Ã y)) (Ã z))
        change c.de₂ (c.clean v.1.1) (Ã x) (Ã y) (Ã z) = 0 at h'
        change ć (c.Ἆ v.1.1) x y z = 0; simpa [de₂,t,Ã,prod,ć] using h'⟩
      refine ⟨(u,g), Ë (Ë (funext λ x ↦ funext λ y ↦ ?_))⟩
      change c.Ἆ v.1.1 x.1 y.1 + c.de₁ (Ἅ v.1.1) x y = v.1.1 x y
      have w := t x y; dsimp [clean] at w
      linear_combination (ý (c.de₁ (Ἅ v.1.1) x y)) - w
  have h := Ŷ c.ℒ
  rw [c.𝕨,←r,⅏ o,ⅎ] at h; omega
section
variable (G : Type*) [É G]
def Ĳ : Ř G →ₗ[Â] ÿ G :=
  (𝕥 G).codRestrict _ (λ g↦by
    funext x y z
    change (g.1 z+g.1 (y*z)+g.1 y)+(g.1 z+g.1 ((x*y)*z)+g.1 (x*y))+
      (g.1 (y*z)+g.1 (x*(y*z))+g.1 x)+(g.1 y+g.1 (x*y)+g.1 x)=0
    rw [ť]
    ring_nf; simp [show (2:Â)=0 by decide])
abbrev ä := (ÿ G) ⧸ LinearMap.range (Ĳ G)
abbrev ú := finrank Â (ä G)
abbrev ř := finrank Â (û G)
def 𝕩 : (LinearMap.ker (Ĳ G)) ≃ₗ[Â] (û G) where
  toFun g := ⟨g.1.1,λ x y↦by
    have h := Ç (λ a : ÿ G↦a.1.1 x y) g.2
    change g.1.1 y+g.1.1 (x*y)+g.1.1 x=0 at h
    linear_combination h-(ý (g.1.1 y))-(ý (g.1.1 x))⟩
  invFun a := ⟨⟨a.1,by change a.1 1=0; simpa using a.2 1 1⟩,by
    apply Ë;apply Ë;funext x y
    change a.1 y+a.1 (x*y)+a.1 x=0
    rw [a.2];ring_nf; simp [show (2:Â)=0 by decide]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma ᾳ [Î G] :
    ú G + finrank Â (Ř G) = finrank Â (ÿ G)+ř G := by
  have a := (LinearMap.range (Ĳ G)).finrank_quotient_add_finrank
  have b := Ŷ (Ĳ G)
  rw [(𝕩 G).finrank_eq] at b
  change finrank Â (ä G) + finrank Â (LinearMap.range (Ĳ G)) = finrank Â (ÿ G) at a
  change finrank Â (ä G)+_=_+finrank Â (û G)
  omega
lemma ᾴ [Î G] : finrank Â (Ř G)+1=Nat.card G := by
  let _ := ę G
  let f : (G→Â) →ₗ[Â] Â := LinearMap.proj (1:G)
  have a : ã f := λ x↦⟨λ _↦x,rfl⟩
  have b : f.ker=Ř G := rfl
  have h := Ŷ f
  rw [b,ᾒ.mpr a,finrank_top,῰,Ῑ] at h
  rw [ĕ]
  exact (ᾓ ..).trans h
variable {G} (c : ø G)
def ℔ : û G →ₗ[Â] û c.ß := ⟨⟨λ a ↦ ⟨λ x↦a.1 x.1,λ x y↦a.2 x.1 y.1⟩, λ _ _  ↦ rfl⟩, λ _ _  ↦ rfl⟩
lemma 𝕪 : õ (℔ c) := by
  intro a b h;apply Ë;ext x
  exact Ç (λ f : û c.ß↦f.1 (Ã x)) h
def ὏ : Prop := ∀a : û c.ß,a.1 á=0
lemma 𝕫 (b : ὏ c) : ã (℔ c) := by
  intro a
  have d (x : G) (j : Â) : a.1 ((x,j) : G×Â)=a.1 (Ã x) := by
    rcases Ő j with rfl|rfl
    · rfl
    · have h := a.2 (á : c.ß) (Ã x)
      have e : c.prod á (Ã x)=(x,1) := by simp [prod,á,Ã,c.ě]
      change a.1 (c.prod á (Ã x))=_ at h
      rwa [e,b,į] at h
  have f (x y : G) : a.1 (Ã (x*y))=a.1 (Ã x)+a.1 (Ã y) := by
    have h := a.2 (Ã x) (Ã y)
    change a.1 (c.prod (Ã x) (Ã y))=_ at h
    simpa [Ã,prod,į,d] using h
  refine ⟨⟨λ x↦a.1 (Ã x),f⟩,?_⟩
  apply Ë;ext x
  exact (d x.1 x.2).symm
lemma 𝓒 (a : ὏ c) : ř c.ß=ř G :=
  (𝒜 (℔ c) ⟨𝕪 c,𝕫 c a⟩).finrank_eq.symm
end
section
variable {V W : Type*} [Ŗ V] [Ŗ W]
structure Ô (B : V →+ V →+ W) where
  Ã : V
  ï : W
namespace Ô
variable {B : V →+ V →+ W}
lemma ext {x y : Ô B} (a : x.Ã = y.Ã) (b : x.ï = y.ï) : x = y := by
  cases x
  cases y
  congr
instance : Mul (Ô B) :=
  ⟨λ x y ↦ ⟨x.Ã + y.Ã, x.ï + y.ï + B x.Ã y.Ã⟩⟩
instance : One (Ô B) := ⟨⟨0,0⟩⟩
instance : Inv (Ô B) :=
  ⟨λ x ↦ ⟨-x.Ã, -x.ï + B x.Ã x.Ã⟩⟩
@[simp] lemma mul_base (x y : Ô B) :
    (x*y).Ã = x.Ã + y.Ã := rfl
@[simp] lemma 𝕬 (x y : Ô B) :
    (x*y).ï = x.ï + y.ï + B x.Ã y.Ã := rfl
@[simp] lemma inv_base (x : Ô B) : (x⁻¹).Ã = -x.Ã := rfl
@[simp] lemma inv_fiber (x : Ô B) :
    (x⁻¹).ï = -x.ï + B x.Ã x.Ã := rfl
@[simp] lemma one_base : (1 : Ô B).Ã = 0 := rfl
@[simp] lemma one_fiber : (1 : Ô B).ï = 0 := rfl
instance : É (Ô B) where
  mul_assoc x y z := by
    apply Ô.ext <;> simp [Ĺ] <;> abel
  one_mul x := by
    apply Ô.ext <;> simp
  mul_one x := by
    apply Ô.ext <;> simp
  inv_mul_cancel x := by
    apply Ô.ext <;> simp
def projection (B : V →+ V →+ W) : Ô B →* Ď V where
  toFun x := Ğ x.Ã
  map_mul' _ _ := rfl
  map_one' := rfl
def ὐ (B : V →+ V →+ W) : Ô B ≃ V × W := ⟨λ x ↦ (x.Ã, x.ï), λ x ↦ ⟨x.1, x.2⟩, λ _ ↦ rfl, λ _ ↦ rfl⟩
lemma card (B : V →+ V →+ W) :
    Nat.card (Ô B) = Nat.card V * Nat.card W := by
  rw [Ĥ (ὐ B), Œ]
lemma № (x y : Ô B) :
    ⁅x, y⁆ = ⟨0, B x.Ã y.Ã - B y.Ã x.Ã⟩ := by
  rw [ἣ]
  apply Ô.ext <;> simp [Ĺ, map_neg]
  abel
lemma 𝕭 (w : W) :
    (⟨0,w⟩ : Ô B) ∈ Ü (Ô B) := by
  rw [mem_center_iff]
  intro y
  apply Ô.ext <;> simp
  abel
end Ô
end
lemma ύ (d : ℕ) :
    Nat.card ((i : À d) × À i.1) = d * (d - 1) / 2 := by
  rw [ὂ]
  simp
  exact (𝒝 (λ i : ℕ ↦ i) d).trans (𝒞 d)
section
abbrev V (d : ℕ) := À d → Ē 2
abbrev Ű (d : ℕ) := (Σ i : À d, À i.1) ⊕ À d
abbrev P (d s : ℕ) := Ű d → V s
variable {d s : ℕ}
def row : Ű d → À d := ἃ Sigma.fst id
def col : Ű d → À d :=
  ἃ (λ h ↦ ⟨h.2.1, h.2.isLt.trans h.1.isLt⟩) id
def Ĝ (a : P d s) : V d →+ V d →+ V s where
  toFun x :=
    { toFun := λ y ↦ ∑ l, (x (row l) * y (col l)) • a l
      map_zero' := by simp
      map_add' := by
        intro y z
        simp [ἆ, ᾣ, Ϥ] }
  map_zero' := by ext y; simp
  map_add' := by
    intro x y
    ext z
    simp [Ὤ, ᾣ, Ϥ]
abbrev G (a : P d s) := Ô (Ĝ a)
instance (a : P d s) : Î (G a) := ὥ _ (Ô.ὐ _).symm
end
section
variable {d s : ℕ}
lemma ℗ (a b : P d s) : Ĝ (a+b) = Ĝ a + Ĝ b := by
  apply 𝒟
  intro x
  apply 𝒟
  intro y
  change (∑ l, (x (row l) * y (col l)) • (a l+b l)) =
    (∑ l, (x (row l) * y (col l)) • a l) + ∑ l, (x (row l) * y (col l)) • b l
  simp [smul_add,Ϥ]
lemma Χ (v : V s) : v+v = 0 := by
  ext i
  exact (show ∀ z : Ē 2, z+z = 0 by decide) (v i)
def 𝕮 (A B : V d →+ V d →+ V s) :
    Ô (A + B.flip) ≃* Ô (A + B) where
  toFun x := ⟨x.Ã, x.ï + B x.Ã x.Ã⟩
  invFun x := ⟨x.Ã, x.ï - B x.Ã x.Ã⟩
  left_inv x := by apply Ô.ext; · rfl
                   exact 𝒿 _ _
  right_inv x := by apply Ô.ext; · rfl
                    exact ῱ _ _
  map_mul' x y := by
    apply Ô.ext
    · rfl
    · change (x.ï + y.ï + (A x.Ã y.Ã + B y.Ã x.Ã)) +
        B (x.Ã+y.Ã) (x.Ã+y.Ã) =
        (x.ï+B x.Ã x.Ã) + (y.ï+B y.Ã y.Ã) +
          (A x.Ã y.Ã + B x.Ã y.Ã)
      simp [Ĺ]
      nth_rewrite 2 [← add_zero (B x.Ã y.Ã)]
      rw [← Χ (B y.Ã x.Ã)]
      abel
def 𝕯 (a b : P d s) :
    Ô (Ĝ a + (Ĝ b).flip) ≃* G (a+b) := by
  unfold G
  rw [℗]
  exact 𝕮 (Ĝ a) (Ĝ b)
end
section
variable {d s : ℕ}
def æ (i : À d) : V d := ἟ i 1
lemma 𝕰 (l : Ű d) : col l ≤ row l := by
  rcases l with ⟨i,j⟩|i
  · exact j.isLt.le
  · exact le_rfl
lemma 𝕱 : õ (λ l : Ű d ↦ (row l,col l)) := by
  rintro (⟨i,j⟩|i) (⟨k,n⟩|k) h
  · obtain rfl : i = k := Ç Ἕ h
    have a : j.1 = n.1 := Ç (λ p ↦ (p.2 : À d).1) h
    obtain rfl : j = n := Fin.ext a
    rfl
  · have b : i = k := Ç Ἕ h
    have c : j.1 = k.1 := Ç (λ p ↦ (p.2 : À d).1) h
    have e := j.isLt
    subst k
    omega
  · have b : i = k := Ç Ἕ h
    have c : i.1 = n.1 := Ç (λ p ↦ (p.2 : À d).1) h
    have f := n.isLt
    subst i
    omega
  · obtain rfl : i = k := Ç Ἕ h
    rfl
lemma ϯ (a : P d s) (l : Ű d) :
    Ĝ a (æ (row l)) (æ (col l)) = a l := by
  change (∑ k, (æ (row l) (row k) * æ (col l) (col k)) • a k) = a l
  rw [𝔥 l]
  · simp [æ]
  · intro k c
    by_cases hr : row k = row l
    · have b : col k ≠ col l := λ b ↦ c (𝕱 <| Ġ hr b)
      simp [æ,ϥ,b]
    · simp [æ,ϥ,hr]
lemma ὼ (a : P d s) (i j : À d) (h : i < j) :
    Ĝ a (æ i) (æ j) = 0 := by
  apply sum_eq_zero
  intro l _
  by_cases hr : row l = i
  · have b : col l ≠ j := by
      intro b
      have c := 𝕰 l
      rw [hr,b] at c
      exact h.not_ge c
    simp [æ,ϥ,b]
  · simp [æ,ϥ,hr]
lemma 𝓓 {W : Type*} [Ŗ W] (b c : V d →+ W)
    (h : ∀ i, b (æ i) = c (æ i)) : b = c := by
  apply 𝒟
  intro x
  induction x using 𝒠 with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single i a =>
    have e : ∀ b : Ē 2, b=0 ∨ b=1 := by decide
    rcases e a with rfl|rfl
    · simp
    · exact h i
def Ψ (B : V d →+ V d →+ V s) : P d s := λ l ↦ B (æ (row l)) (æ (col l))
def Ω (B : V d →+ V d →+ V s) : P d s := λ l ↦
  if row l = col l then 0 else B (æ (col l)) (æ (row l))
lemma 𝓔 (B : V d →+ V d →+ V s) :
    B = Ĝ (Ψ B) + (Ĝ (Ω B)).flip := by
  apply 𝓓
  intro i
  apply 𝓓
  intro j
  change B (æ i) (æ j) = Ĝ (Ψ B) (æ i) (æ j) +
    Ĝ (Ω B) (æ j) (æ i)
  rcases ᾤ i j with Η | rfl | hji
  · let l : Ű d := .inl ⟨j,⟨i.1,Η⟩⟩
    rw [ὼ _ _ _ Η,į]
    change _ = Ĝ (Ω B) (æ (row l)) (æ (col l))
    rw [ϯ]
    simp [Ω,l,row,col,ne_of_gt Η]
  · let l : Ű d := .inr i
    change _ = Ĝ (Ψ B) (æ (row l)) (æ (col l)) +
      Ĝ (Ω B) (æ (row l)) (æ (col l))
    rw [ϯ,ϯ]
    simp [l,row,col,Ψ,Ω]
  · let l : Ű d := .inl ⟨i,⟨j.1,hji⟩⟩
    rw [ὼ _ _ _ hji,ĸ]
    change _ = Ĝ (Ψ B) (æ (row l)) (æ (col l))
    rw [ϯ]
    rfl
def 𝓕 (B : V d →+ V d →+ V s) :
    Ô B ≃* G (Ψ B + Ω B) := by
  let a {b c : V d →+ V d →+ V s} (h : b = c) : Ô b ≃* Ô c := h ▸ MulEquiv.refl _
  apply (a (𝓔 B)).trans
  exact 𝕯 _ _
end
section
structure ΢ (E : Type*) [É E] (d s : ℕ) where
  ň : Ď (V s) →* E
  proj : E →* Ď (V d)
  Ὁ : õ ň
  ℇ : ã proj
  ὶ : proj.ker = ň.range
  Ŧ : ∀ v : Ď (V s), ∀ x : E, ŷ (ň v) x
namespace ΢
variable {E : Type*} [É E] {d s : ℕ} (S : ΢ E d s)
def ē (w : V s) : E := S.ň (Ğ w)
def Ã (x : E) : V d := (S.proj x).toAdd
@[simp] lemma 𝓖 : S.ē 0 = 1 := S.ň.map_one
@[simp] lemma ℘ (a b : V s) : S.ē (a+b) = S.ē a * S.ē b := S.ň.map_mul ..
@[simp] lemma 𝓗 : S.Ã 1 = 0 := Ç Ľ S.proj.map_one
@[simp] lemma ℛ (x y : E) : S.Ã (x*y) = S.Ã x + S.Ã y :=
  Ç Ľ (S.proj.map_mul ..)
lemma ώ (v : V s) (x : E) : ŷ (S.ē v) x := S.Ŧ _ _
lemma 𝕲 : õ S.ē := λ _ _ h ↦ Ç Ľ (S.Ὁ h)
lemma 𝕳 (v : V s) : S.Ã (S.ē v) = 0 := by
  change S.ē v ∈ S.proj.ker
  rw [S.ὶ]
  exact ⟨_,rfl⟩
lemma 𝓘 {x : E} (a : S.Ã x = 0) : ∃ w : V s, S.ē w = x := by
  change x ∈ S.proj.ker at a
  rw [S.ὶ] at a
  exact a
lemma Ἄ : ã S.Ã := λ w ↦ S.ℇ (Ğ w)
lemma 𝕴 (x : E) : ∃ w, S.ē w = x*x := by
  apply S.𝓘
  rw [ℛ,Χ]
end ΢
end
lemma Ἇ {G : Type*} [É G] [Î G] {d : ℕ}
    (h : ∀ x : G, x*x=1) (a : Á G = 2^d) :
    Nonempty (G ≃* Ď (V d)) := by
  have b (x : G) : x⁻¹=x := ῲ (h x)
  let _ : ῳ G := { ‹É G› with
    mul_comm := λ x y ↦ by
      calc x*y = (x*y)⁻¹ := (b _).symm
           _ = y*x := by rw [𝓀,b,b] }
  let _ : Ţ (Ē 2) (ĺ G) := AddCommGroup.zmodModule (λ x ↦ by
    rw [ῴ]
    exact h x.toMul)
  let _ : Ě (ĺ G) := ę _
  have c := ἤ (K := Ē 2) (V := ĺ G)
  rw [← ĕ, ϡ] at c
  change Á G = 2^Å (Ē 2) (ĺ G) at c
  rw [a] at c
  have f : Å (Ē 2) (ĺ G) = d :=
    ᾖ (by decide : 2 ≤ 2) c.symm
  let e := (Module.finBasisOfFinrankEq (Ē 2) (ĺ G) f).equivFun
  exact ⟨e.toAddEquiv.toMultiplicativeRight⟩
def 𝕵 {G : Type*} [É G] (H : ŗ G) [H.Normal] {d s : ℕ}
    (a : H ≤ center G) (h : H ≃* Ď (V s))
    (q : G ⧸ H ≃* Ď (V d)) : ΢ G d s where
  ň := H.subtype.comp h.symm.toMonoidHom
  proj := q.toMonoidHom.comp (ă H)
  Ὁ := Subtype.val_injective.comp h.symm.injective
  ℇ := q.surjective.comp (đ H)
  ὶ := by
    ext x
    constructor
    · intro b
      exact ⟨h ⟨x,((ľ x).mp (q.injective (b.trans q.map_one.symm)))⟩,by simp⟩
    · rintro ⟨w,rfl⟩
      simp
  Ŧ v x := by
    have hcomm := mem_center_iff.mp (a (h.symm v).2) x
    exact hcomm.symm
section
namespace ΢
variable {E : Type*} [É E] {d s : ℕ}
variable (S : ΢ E d s) (σ : V d → E) (B : V d →+ V d →+ V s)
variable (hπ : ∀ x, S.Ã (σ x) = x)
variable (hmul : ∀ x y, σ x * σ y = S.ē (B x y) * σ (x+y))
include hmul in
lemma ℜ : σ 0 = 1 := by
  have a := hmul 0 0
  simp only [Ἥ,S.𝓖,Ź,į] at a
  exact mul_right_cancel (b := σ 0) (a.trans (one_mul _).symm)
include hπ in
lemma 𝓙 (z : E) : ∃ w, S.ē w * σ (S.Ã z) = z := by
  have a : S.Ã (z * (σ (S.Ã z))⁻¹) = 0 := by
    change (S.proj (z * (σ (S.Ã z))⁻¹)).toAdd = 0
    rw [ì, Ŏ]
    change S.Ã z + -S.Ã (σ (S.Ã z)) = 0
    rw [hπ,add_neg_cancel]
  obtain ⟨w,b⟩ := S.𝓘 a
  exact ⟨w, by rw [b, ť, ᾯ, Ϫ]⟩
def 𝕶 : Ô B →* E where
  toFun z := S.ē z.ï * σ z.Ã
  map_one' := by simp [ℜ S σ B hmul]
  map_mul' x y := by
    change S.ē (x.ï+y.ï+B x.Ã y.Ã)*σ (x.Ã+y.Ã) = _
    rw [S.℘, S.℘, ť, ť, ← hmul]
    rw [ť, (S.ώ y.ï (σ x.Ã)).symm.left_comm]
def 𝕷 : Ô B ≃* E := by
  apply Ὶ (𝕶 S σ B hmul)
  constructor
  · rintro ⟨u,w⟩ ⟨v,t⟩ h
    change S.ē w * σ u = S.ē t * σ v at h
    have a := Ç S.Ã h
    simp [S.ℛ, S.𝕳, hπ] at a
    subst v
    obtain rfl := S.𝕲 (mul_right_cancel h)
    rfl
  · intro z
    obtain ⟨w,b⟩ := S.𝓙 σ hπ z
    exact ⟨⟨S.Ã z,w⟩,b⟩
end ΢
end
lemma ΢.exists_bilinear_section {E : Type*} [É E] {d s : ℕ} (S : ΢ E d s) :
    ∃ (σ : V d → E) (B : V d →+ V d →+ V s),
      (∀ x, S.Ã (σ x) = x) ∧ (∀ x y, σ x * σ y = S.ē (B x y) * σ (x+y)) := by
  let e (g : E) (b : Ē 2) : E := if b=1 then g else 1
  have f (I : Ć (À d)) : ∃ (σ : V d → E) (B : V d →+ V d →+ V s),
      σ 0 = 1 ∧ (∀ x y, σ x * σ y = S.ē (B x y) * σ (x+y)) ∧
      (∀ x, S.Ã (σ x) = ∑ i ∈ I, ἟ i (x i)) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨λ _ ↦ 1, 0, rfl, λ _ _ ↦ by simp, λ _ ↦ by simp [S.𝓗]⟩
    | insert i I hi ih =>
      obtain ⟨σ, B, r, t, α⟩ := ih
      obtain ⟨g, β⟩ := S.Ἄ (æ i)
      obtain ⟨z, γ⟩ := S.𝕴 g
      have j (x : E) : ⁅g, x⁆ ∈ S.ň.range := by
        rw [← S.ὶ]; change S.proj ⁅g, x⁆ = 1
        simpa [ſ] using commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (S.proj g) (S.proj x))
      choose c he using j
      have k (x y : E) : c (x*y) = c x * c y := S.Ὁ (by
        have l := he y ▸ S.Ŧ (c y) x
        rw [he, S.ň.map_mul, he, he, 𝓁, mul_assoc ⁅g, x⁆ x,
          l.symm.eq, ← ť, Ϧ])
      have m (w : V s) : c (S.ē w) = 1 := S.Ὁ (by
        rw [he]; exact ((S.ώ w g).symm.commutator_eq).trans S.ň.map_one.symm)
      let L : V d →+ V s :=
        ⟨⟨λ x ↦ (c (σ x)).toAdd, by rw [r]; exact Ç Ľ (S.Ὁ (by rw [he, commutatorElement_one_right]; exact S.ň.map_one.symm))⟩,
          λ x y ↦ by have h := Ç c (t x y); rw [k, k, m, Ź] at h; exact Ç Ľ h.symm⟩
      let B' : V d →+ V d →+ V s :=
        ⟨⟨λ x ↦ ⟨⟨λ y ↦ x i • L y + (x i * y i) • z, by simp⟩, λ a b ↦ by simp [Ĺ, smul_add, ἆ, ᾣ]; abel⟩,
          by ext x; simp⟩, λ x y ↦ by ext v; simp [Ὤ, ᾣ]; abel⟩
      refine ⟨λ x ↦ σ x * e g (x i), B + B', by simp [r, e], λ x y ↦ ?_, λ x ↦ ?_⟩
      · have n (u : E) : g * u = S.ē (c u).toAdd * u * g := by change g*u = S.ň (c u)*u*g; rw [he, ἣ]; group
        have o : e g (x i) * σ y = S.ē (x i • L y) * σ y * e g (x i) := by
          rcases Ő (x i) with h|h <;> simp [e, h, L, n]
        have p : e g (x i) * e g (y i) = S.ē ((x i * y i) • z) * e g (x i + y i) := by
          rcases Ő (x i) with h|h <;> rcases Ő (y i) with h'|h' <;>
            simp [e, h, h', γ, show (1+1 : ZMod 2) = 0 by decide]
        have q : σ x * e g (x i) * (σ y * e g (y i)) = S.ē (B x y + x i • L y + (x i * y i) • z) * (σ (x+y) * e g (x i + y i)) := by
          calc _ = σ x * (e g (x i) * σ y) * e g (y i) := by group
            _ = (σ x * S.ē (x i • L y)) * (σ y * (e g (x i) * e g (y i))) := by rw [o]; group
            _ = S.ē (x i • L y) * ((σ x * σ y) * (e g (x i) * e g (y i))) := by rw [← (S.ώ _ _).eq]; group
            _ = S.ē (x i • L y) * (S.ē (B x y) * (σ (x+y) * S.ē ((x i * y i) • z)) * e g (x i + y i)) := by rw [t, p]; group
            _ = S.ē (x i • L y + B x y + (x i * y i) • z) * (σ (x+y) * e g (x i + y i)) := by rw [← (S.ώ _ _).eq]; simp [ť]
            _ = _ := by rw [add_comm (x i • L y)]
        exact q.trans (by congr 2; exact add_assoc _ _ _)
      · rw [S.ℛ, α, Finset.sum_insert hi, ὴ]
        congr 1; rcases Ő (x i) with h|h <;> simp [e, h, æ, β, S.𝓗]
  obtain ⟨σ, B, _, t, α⟩ := f univ
  exact ⟨σ, B, λ x ↦ (α x).trans (𝔦 x), t⟩
def È (E : Type*) [É E] : ŗ E :=
  closure (Set.range λ x : E ↦ x*x)
lemma 𝕸 : frattini (Ď (Ē 2)) = ⊥ := by
  let _ : Fact (Nat.card (Ď (Ē 2))).Prime := ⟨by
    change (Nat.card (Ē 2)).Prime
    rw [ō]
    decide⟩
  apply ϧ _ bot_le
  apply frattini_le_coatom
  refine ⟨bot_ne_top, ?_⟩
  intro H h
  exact H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt h)
instance squareCore_normal {E : Type*} [É E] : (È E).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply ἥ
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro h _ _ ⟨g,rfl⟩
  exact ĉ (⟨h*g*h⁻¹, by group⟩)
lemma 𝓚 {E : Type*} [É E] [Î E] : Ð E ≤ È E := by
  let K := È E
  let π := ă K
  have a (x : E ⧸ K) : x*x=1 := by
    obtain ⟨y,rfl⟩ := đ K x
    rw [← ì]
    exact (ľ _).mpr (ĉ ⟨y,rfl⟩)
  have b : IsPGroup 2 (E ⧸ K) := λ x ↦ ⟨1, by rw [῵,Ů]; exact a x⟩
  obtain ⟨n,k⟩ := b.exists_card_eq
  obtain ⟨e⟩ := Ἇ a k
  intro x j
  apply (ľ x).mp
  apply e.injective
  rw [ŏ]
  have c (i : À n) :
      ((e (π x)).toAdd i) = 0 := by
    let f : Ď (V n) →* Ď (Ē 2) :=
      { toFun := λ v ↦ Ğ ((Æ v) i)
        map_mul' := λ _ _ ↦ rfl
        map_one' := rfl }
    have d : ã f := λ v ↦ ⟨Ğ (λ _ ↦ (Æ v)),rfl⟩
    let ψ := f.comp ((Õ e).comp π)
    have g : ã ψ := d.comp (e.surjective.comp (đ K))
    have h := (𝓂 g) j
    rw [𝕸] at h
    exact Ç Ľ (ὦ.mp h)
  exact Ç Ğ (funext c)
lemma 𝕹 {G : Type*} [É G] [Î G] {p m : ℕ} [Fact p.Prime]
    (a : Nat.card G = p^m) (H : ŗ G) (b : IsCoatom H) : H.index = p := by
  let c := (Fact.out : p.Prime)
  have d := ύ a
  obtain ⟨h,l⟩ := (d.to_subgroup H).exists_card_eq
  have e : h < m := by
    have f : Nat.card H < Nat.card G := lt_of_le_of_ne (H.card_le_card_group) (λ k ↦ b.1 (H.eq_top_of_card_eq k))
    rw [l,a] at f
    exact ῶ (λ q ↦ f.not_ge (Ċ c.pos q))
  obtain ⟨J,n,o⟩ := Sylow.exists_subgroup_card_pow_succ (G := G)
    (a ▸ pow_dvd_pow p (show h+1 ≤ m by omega)) l
  have g : H ≠ J := by
    intro k
    rw [← k,l] at n
    exact (Nat.pow_lt_pow_right c.one_lt (Nat.lt_succ_self h)).ne n
  have j := H.index_mul_card
  rw [(b.2 J (lt_of_le_of_ne o g)),card_top] at n
  rw [n,l,ϓ,Ĩ (p^h) p] at j
  exact 𝔧 (Nat.pow_pos c.pos) j
lemma ὑ {G : Type*} [É G] [Î G] {m : ℕ}
    (a : Nat.card G = 2^m) :
    closure (Set.range (λ z : G ↦ z*z)) ≤ frattini G := by
  simp only [frattini,Order.radical,le_iInf_iff]
  intro H b
  apply (Į _).mpr
  rintro _ ⟨z,rfl⟩
  exact H.mul_self_mem_of_index_two (𝕹 a H b) z
lemma ϕ {G : Type*} [É G] [Î G] {m : ℕ}
    (h : Nat.card G = 2^m) : frattini G = È G :=
  ϧ 𝓚 (ὑ h)
section
variable {G : Type*} [É G] (c : ø G)
def ℞ : (û G) →ₗ[Â] (ı G ⧸ Ą G) :=
  (ů c).comp (LinearMap.inl Â _ _)
abbrev ᾵ := LinearMap.ker (℞ c)
def ᾶ : LinearMap.ker (ů c) →ₗ[Â] Â :=
  (LinearMap.snd Â _ _).comp (LinearMap.ker (ů c)).subtype
def ℟ := finrank Â (LinearMap.range (ᾶ c))
lemma 𝕺 : ℟ c ≤ 1 :=
  (Ὥ (Ê (ᾶ c))).trans_eq (῰ ..)
def 𝕻 : ᾵ c ≃ₗ[Â] (LinearMap.ker (ᾶ c)) where
  toFun a := ⟨⟨(a.1,0),a.2⟩,rfl⟩
  invFun p := ⟨p.1.1.1,by
    have hz : p.1.1.2=0 := p.2
    change ů c (p.1.1.1,0)=0
    rw [←hz];exact p.1.2⟩
  left_inv _ := rfl
  right_inv p := by
    apply Ë;apply Ë
    exact Ġ rfl (p.2).symm
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
lemma 𝕼 [Î G] :
    finrank Â (LinearMap.ker (ů c)) =
      finrank Â (᾵ c)+℟ c := by
  have h := Ŷ (ᾶ c)
  rw [←(𝕻 c).finrank_eq] at h
  exact h.symm.trans (ᾓ ..)
lemma 𝕽 [Î G] (a : ὏ c) :
    ú c.ß+1 = ú G + finrank Â (LinearMap.ker (ů c)) := by
  have b := ᾳ c.ß
  have d := ᾳ G
  have e := c.cycles_twist_finrank
  have f := ᾴ c.ß
  have g := ᾴ G
  rw [c.ℎ] at f
  rw [𝓒 c a] at b
  omega
lemma 𝓛 [Î G] (a : ὏ c) :
    ú c.ß+1=ú G+finrank Â (᾵ c)+℟ c ∧
      finrank Â (LinearMap.range (ů c))+ú c.ß=ř G+ú G := by
  have h := 𝕽 c a
  have h' := 𝕧 c
  refine ⟨by rw [h,𝕼,ᾗ],?_⟩
  change _=finrank Â (û G)+ú G
  omega
lemma 𝕾 [Î G] (h : (á : c.ß) ∈ Ð c.ß) : ὏ c := by
  intro a
  let f : c.ß →* Ď Â := {
    toFun := λ x↦Ğ (a.1 x)
    map_one' := by change a.1 1=0; simpa using a.2 1 1
    map_mul' := λ x y↦a.2 x y }
  have b : È c.ß ≤ f.ker := by
    apply (Į _).mpr
    rintro _ ⟨x,rfl⟩
    change a.1 (x*x)=0
    rw [a.2,ý]
  exact b (𝓚 h)
end
section
variable {G H J : Type*} [É G] [É H] [É J]
def 𝓜 (f : H→*G) : ı G →ₗ[Â] ı H where
  toFun θ x y z := θ (f x) (f y) (f z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def 𝓝 (f : H→*G) : Ὅ G →ₗ[Â] Ὅ H := ⟨⟨λ u ↦ ⟨λ x y↦u.1 (f x) (f y),⟨λ x↦by change u.1 (f 1) (f x)=0;rw [ŏ]; exact u.2.1 _, λ y↦by change u.1 (f y) (f 1)=0;rw [ŏ];exact u.2.2 _⟩⟩, λ _ _  ↦ rfl⟩, λ _ _  ↦ rfl⟩
def č (f : H→*G) : (ı G ⧸ Ą G) →ₗ[Â] (ı H ⧸ Ą H) :=
  (Ą G).mapQ (Ą H) (𝓜 f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨𝓝 f u,?_⟩
    funext x y z
    change u.1 (f y) (f z) + u.1 (f (x*y)) (f z)+u.1 (f x) (f (y*z))+u.1 (f x) (f y)=_
    simp only [ì];rfl)
lemma ℠ (f : H→*G) (g : J→*H) : č (f.comp g)=(č g).comp (č f) := by
  apply Ņ
  intro θ
  induction θ using Ϣ with
  | _ θ => rfl
lemma 𝕿 (c : ø G) :
    LinearMap.range (ů c) = LinearMap.ker (č c.Ĉ) := by
  ext v
  induction v using Ϣ with
  | _ θ =>
    have a : ķ (p:=Ą G) θ ∈ Í (č c.Ĉ) ↔ c.ℋ θ := by
      change ķ (p:=Ą c.ß) (𝓜 c.Ĉ θ)=0 ↔ _
      rw [Ž]
      constructor
      · rintro ⟨F,h⟩
        exact ⟨F.1,F.2,λ x y z ↦ é (é (é h x) y) z⟩
      · rintro ⟨F,j,h⟩
        exact ⟨⟨F,j⟩,funext (λ x↦funext (λ y↦funext (λ z↦h x y z)))⟩
    rw [a]
    apply Iff.symm
    by_cases hn : norm₃ θ
    · exact 𝕦 c hn
    · apply iff_of_false
      · rintro ⟨F,j,k⟩
        have b (g:G×Â) : F (1,0) g=0 := j.1 _
        have d (g:G×Â) : F g (1,0)=0 := j.2 _
        apply hn
        refine ⟨λ x y↦?_,λ x y↦?_,λ x y↦?_⟩
        · have h := (k Č (Ã x) (Ã y)).symm
          simpa [de₂,prod,Č,Ã,c.ě,b,ý] using h
        · have h := (k (Ã x) Č (Ã y)).symm
          change θ x 1 y=c.de₂ F (Ã x) Č (Ã y) at h
          simpa [de₂,prod,Č,Ã,c.ě,c.Ĵ,b,d,ý] using h
        · have h := (k (Ã x) (Ã y) Č).symm
          change θ x y 1=c.de₂ F (Ã x) (Ã y) Č at h
          simpa [de₂,prod,Č,Ã,c.Ĵ,d,ý] using h
      · rintro ⟨p,l⟩
        change ķ (p:=Ą G) (ℌ c p)=ķ θ at l
        obtain ⟨u,m⟩ := (Ϡ (Ą G)).mp l
        have e (x y z : G) : θ x y z = ć u.1 x y z+p.1.1 x*c.1 y z+p.2*c.bock x y z := by
          have h := é (é (é m x) y) z
          change ć u.1 x y z=p.1.1 x*c.1 y z+p.2*c.bock x y z-θ x y z at h
          linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) h
        have f : p.1.1 1=0 := by simpa using p.1.2 1 1
        apply hn
        refine ⟨λ x y↦?_,λ x y↦?_,λ x y↦?_⟩ <;>
          rw [e] <;> simp [ć,bock,c.Ĵ,c.ě,f,u.2.1,u.2.2,ý]
end
section
variable {A : Type*} [ῳ A]
def ἐ (θ : ı A) (x y z : A) : Â :=
  θ x y z+θ x z y+θ y x z+θ y z x+θ z x y+θ z y x
lemma 𝓞 (u : ġ A) (x y z : A) : ἐ (ć u) x y z=0 := by
  simp [ἐ,ć,mul_comm y x,mul_comm z x,mul_comm z y]
  ring_nf; simp [show (2:Â)=0 by decide]
def ℡ {I : Type*} (e : I → A) : (ı A ⧸ Ą A) →ₗ[Â] (I→I→I→Â) :=
  (Ą A).liftQ ({
    toFun := λ θ i j k ↦ ἐ θ (e i) (e j) (e k)
    map_add' := by intro θ σ;ext i j k;dsimp [ἐ];abel
    map_smul' := by intro r θ;ext i j k;dsimp [ἐ];ring
    } : ı A →ₗ[Â] (I→I→I→Â)) (by
    rintro _ ⟨u,rfl⟩
    ext i j k
    exact 𝓞 u.1 _ _ _)
def ἰ {X : Type*} (a : Τ X) (u : ġ X) (x y z : X) : Â := a x*u y z
def ᾷ {I : Type*} (a : I→Â) (B : I→I→Â) (i j k : I) : Â :=
  a i*B j k+a j*B i k+a k*B i j
def ὒ {X : Type*} (u : ġ X) (x y : X) := u x y+u y x
lemma 𝖀 {I : Type*} (e : I→A) (a : Τ A) (u : ġ A) :
    ℡ e ((Ą A).mkQ (ἰ a u)) =
      ᾷ (λ i↦a (e i)) (λ i j↦ ὒ u (e i) (e j)) := by
  ext i j k
  change ἐ (ἰ a u) (e i) (e j) (e k)=_
  dsimp [ἐ,ὒ,ἰ,ᾷ]
  ring
variable {Y : Type*} [É Y]
end
section
variable {E G : Type*} [É E] [É G]
lemma 𝓠 (F : E →* G) (Ħ : ã F)
    (Ŧ : F.ker ≤ Ü E) (a : Á F.ker=2) :
    ∃ c : ø G, ∃ e : E ≃* c.ß, ∀ x, c.Ĉ (e x)=F x := by
  classical
  let i : Ď Â ≃* F.ker := 𝕗
    (by change Á (Ē 2) = 2; simp) a
  let k (b : Â) : E := i (.ofAdd b)
  have g : k 0=1 := Ç Ę i.map_one
  have j (b d : Â) : k (b+d)=k b*k d := Ç Ę (i.map_mul (.ofAdd b) (.ofAdd d))
  have l : õ k := λ _ _ e ↦ Ç Ľ (i.injective (Ë e))
  have m (x : E) (b : Â) : x*k b=k b*x := mem_center_iff.mp (Ŧ (i (.ofAdd b)).2) x
  let s (x : G) : E := if x=1 then 1 else (Ħ x).choose
  have h1 : s 1=1 := ἇ rfl
  have o (x : G) : F (s x)=x := by
    by_cases hx : x=1
    · subst x; rw [h1,F.map_one]
    · simpa [s,hx] using (Ħ x).choose_spec
  let X (x : G) (b : Â) := k b * s x
  have p (x : G) (b : Â) : F (X x b)=x := by
    rw [F.map_mul,(show F (k b)=1 from (i (.ofAdd b)).2),o,Ź]
  have q (x : G) : õ (X x) := λ _ _ e ↦ l (mul_right_cancel e)
  have r (u : E) : ∃ b, X (F u) b=u := by
    let n : F.ker := ⟨u*(s (F u))⁻¹,by change F (_*_)=1; rw [F.map_mul,F.map_inv,o,ἦ]⟩
    refine ⟨(i.symm n).toAdd,?_⟩
    change (i (i.symm n) : E)*s (F u)=u
    rw [i.apply_symm_apply]
    exact ῷ u _
  have t (x y : G) : ∃ b, X (x*y) b=s x*s y := by
    obtain ⟨b,δ⟩ := r (s x*s y)
    rw [F.map_mul,o,o] at δ
    exact ⟨b,δ⟩
  let f (x y : G) := (t x y).choose
  have spec (x y : G) : X (x*y) (f x y)=s x*s y := (t x y).choose_spec
  have v (x y : G) (b d : Â) : X x b * X y d=X (x*y) (b+d+f x y) := by
    change (k b*s x)*(k d*s y)=k (b+d+f x y)*s (x*y)
    rw [j,j,mul_assoc (k b*k d) (k (f x y)),← show X (x*y) (f x y)=k (f x y)*s (x*y) from rfl,spec]
    rw [mul_assoc (k b) (s x),←mul_assoc (s x),m,ť,ť]
  have w (x : G) : X x 0=s x := by change k 0*s x=_;rw [g,Ź]
  let c : ø G := {
    val := f
    ě := λ x ↦ q x (by simpa [Ź,h1,w] using (spec 1 x))
    Ĵ := λ x ↦ q x (by simpa [Ϫ,h1,w] using (spec x 1))
    Ὃ := λ x y z ↦ by
      have eq := mul_assoc (X x 0) (X y 0) (X z 0)
      simp [v,ť] at eq
      dsimp [ć]
      linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) (q _ eq)
  }
  let α : c.ß →* E := {
    toFun := λ z ↦ X z.1 z.2
    map_one' := (w 1).trans h1
    map_mul' := λ x y ↦ (v _ _ _ _).symm
  }
  have β : Function.Bijective α := by
    constructor
    · rintro ⟨x,b⟩ ⟨y,d⟩ h
      change X x b=X y d at h
      have γ := (p x b).symm.trans ((Ç F h).trans (p y d))
      subst y
      exact Ġ rfl (q x h)
    · intro u
      obtain ⟨b,δ⟩ := r u
      exact ⟨((F u,b) : G×Â),δ⟩
  let e := Ὶ α β
  refine ⟨c,e.symm,λ x ↦ ?_⟩
  obtain ⟨u,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact (p u.1 u.2).symm
end
section
variable {E G H : Type*} [É E] [É G] [É H]
def ŀ (f : E→*G) : û G →ₗ[Â] û E where
  toFun a := ⟨λ x↦a.1 (f x),λ x y↦by
    change a.1 (f (x*y))=a.1 (f x)+a.1 (f y)
    rw [ì,a.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ὓ (f : E→*G) : ÿ G →ₗ[Â] ÿ E where
  toFun u := ⟨𝓝 f u.1,by
    funext x y z
    have h := é (é (é u.2 (f x)) (f y)) (f z)
    change ć u.1.1 (f x) (f y) (f z)=0 at h
    change u.1.1 (f y) (f z)+u.1.1 (f (x*y)) (f z)+u.1.1 (f x) (f (y*z))+u.1.1 (f x) (f y)=0
    simpa only [ì,ć] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def 𝖁 (i : E≃*G) : û G ≃ₗ[Â] û E :=
  𝔨 (ŀ i.toMonoidHom) (ŀ i.symm.toMonoidHom)
    (by ext a x;change a.1 (i.symm (i x))=a.1 x;rw [i.symm_apply_apply])
    (by ext a x;change a.1 (i (i.symm x))=a.1 x;rw [i.apply_symm_apply])
def 𝖂 (i : E≃*G) : ÿ G ≃ₗ[Â] ÿ E :=
  𝔨 (ὓ i.toMonoidHom) (ὓ i.symm.toMonoidHom)
    (by apply Ņ; intro a;apply Ë;apply Ë;funext x y
        change a.1.1 (i.symm (i x)) (i.symm (i y))=a.1.1 x y
        rw [i.symm_apply_apply,i.symm_apply_apply])
    (by apply Ņ; intro a;apply Ë;apply Ë;funext x y
        change a.1.1 (i (i.symm x)) (i (i.symm y))=a.1.1 x y
        rw [i.apply_symm_apply,i.apply_symm_apply])
lemma ™ (i : E≃*G) : ř E=ř G := (𝖁 i).finrank_eq.symm
lemma 𝓡 [Î E] [Î G] (i : E≃*G) : ú E=ú G := by
  have a := ᾳ E
  have b := ᾳ G
  have c := ᾴ E
  have d := ᾴ G
  rw [Ĥ i.toEquiv] at c
  rw [™ i,←(𝖂 i).finrank_eq] at a
  omega
lemma ℣ (i : E≃*G) : õ (č i.toMonoidHom) := by
  have d : 𝔩 (č i.symm.toMonoidHom) (č i.toMonoidHom) := by
    intro x
    induction x using Ϣ with
    | _ x =>
      apply Ç (ķ (p:=Ą G))
      ext a b c
      change x (i (i.symm a)) (i (i.symm b)) (i (i.symm c))=x a b c
      rw [i.apply_symm_apply,i.apply_symm_apply,i.apply_symm_apply]
  exact d.injective
lemma 𝖃 [Î E] [Î G] (f : E→*G) (a : ã f)
    (Ŧ : f.ker ≤ center E) (b : Nat.card f.ker=2) (d : f.ker ≤ frattini E) :
    finrank Â (LinearMap.ker (č f)) + ú E = ř G+ú G ∧ ř E=ř G := by
  obtain ⟨c,⟨i,l⟩⟩ := 𝓠 f a Ŧ b
  have e : c.Ĉ.comp (Õ i)=f := ώ l
  have g : (á:c.ß) ∈ Ð c.ß := by
    obtain ⟨u,m⟩ := i.surjective (á:c.ß)
    have h : u ∈ f.ker := by
      rw [𝔪,←l u,m];rfl
    have j : i u∈Ð c.ß := 𝓂 (φ:=(Õ i)) i.surjective (d h)
    rwa [m] at j
  have k := 𝕾 c g
  refine ⟨?_,(™ i).trans (𝓒 c k)⟩
  rw [𝓡 i,←e,℠,𝔫,Ϗ.mpr (℣ i),𝔬]
  rw [←𝕿 c]; exact (𝓛 c k).2
end
section
variable {E G : Type*} [É E] [É G]
def í (f : E→*G) : ä G →ₗ[Â] ä E :=
  (LinearMap.range (Ĳ G)).mapQ (LinearMap.range (Ĳ E)) (ὓ f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨⟨λ x↦u.1 (f x),by change u.1 (f 1)=0;rw [ŏ];exact u.2⟩,?_⟩
    apply Ë;apply Ë
    funext x y
    change u.1 (f y)+u.1 (f (x*y))+u.1 (f x)=u.1 (f y)+u.1 (f x*f y)+u.1 (f x)
    rw [ì])
def 𝖄 (a : û G) : ÿ G →ₗ[Â] ı G := ⟨⟨λ u ↦ ἰ a.1 u.1.1, λ u v  ↦ by ext x y z;change a.1 x*(u.1.1 y z+v.1.1 y z)=_;rw [ἆ];rfl⟩, λ k u  ↦ by ext x y z;change a.1 x*(k*u.1.1 y z)=k*(a.1 x*u.1.1 y z);ring⟩
def ħ (a : û G) : ä G →ₗ[Â] (ı G ⧸ Ą G) :=
  (LinearMap.range (Ĳ G)).mapQ (Ą G) (𝖄 a) (by
    rintro _ ⟨t,rfl⟩
    have ha : a.1 1=0 := by simpa using a.2 1 1
    have b : t.1 1=0 := t.2
    let u (x y : G) : Â := a.1 x*t.1 y
    refine ⟨⟨u,⟨λ x↦by simp [u,ha],λ x↦by simp [u,b]⟩⟩,?_⟩
    ext x y z
    change ć u x y z=a.1 x*(t.1 z+t.1 (y*z)+t.1 y)
    dsimp [ć,u]
    rw [a.2]
    ring_nf; simp [show (2:Â)=0 by decide])
lemma Ᾰ (f : E→*G) (a : û G) (v : ä G) :
    č f (ħ a v) = ħ (ŀ f a) (í f v) := by
  induction v using Ϣ with
  | _ u => rfl
lemma 𝖅 (c : ø G) (a : û G) :
    ħ a (ķ (⟨⟨c.1,⟨c.ě,c.Ĵ⟩⟩,
      funext λ x↦funext λ y↦funext λ z↦c.Ὃ x y z⟩ : ÿ G)) = ℞ c a := by
  apply Ç (ķ (p:=Ą G))
  ext x y z
  change a.1 x*c.1 y z = a.1 x*c.1 y z+0*_
  simp
end
section
variable {G : Type*} [É G] (c : ø G)
def ϖ : ä G := ķ (⟨⟨c.1,⟨c.ě,c.Ĵ⟩⟩,
      funext λ x↦funext λ y↦funext λ z↦c.Ὃ x y z⟩ : ÿ G)
lemma 𝖆 (h : ϖ c≠0) : ὏ c := by
  intro a
  by_contra hn
  have b (x : G) (i : Â) : a.1 ((x,i) : G×Â)=a.1 (Ã x)+i := by
    rcases Ő i with rfl|rfl
    · simp [Ã]
    · have d : c.prod (Ã x) á=(x,1) := by simp [prod,á,Ã,c.Ĵ]
      have b := a.2 (Ã x) á
      change a.1 (c.prod (Ã x) á)=_ at b
      rwa [d,((Ő _).resolve_left hn)] at b
  apply h
  apply (Ž _).mpr
  let t : Ř G := ⟨λ x↦a.1 (Ã x),by
    change a.1 (1:c.ß)=0
    simpa using a.2 1 1⟩
  refine ⟨t,?_⟩
  apply Ë;apply Ë;ext x y
  have e := a.2 (Ã x) (Ã y)
  change a.1 (c.prod (Ã x) (Ã y))=a.1 (Ã x)+a.1 (Ã y) at e
  change a.1 ((x*y,0+0+c.1 x y) : G×Â)=a.1 (Ã x)+a.1 (Ã y) at e
  rw [į,į,b] at e
  change a.1 (Ã y)+a.1 (Ã (x*y))+a.1 (Ã x)=c.1 x y
  linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) e
end
section
variable {G : Type*} [É G]
def ø.asCycle (c : ø G) : ÿ G :=
  ⟨⟨c.1,c.ě,c.Ĵ⟩,by funext x y z; exact c.Ὃ x y z⟩
def ϗ (z : ÿ G) : ø G :=
  ⟨z.1.1,z.1.2.1,z.1.2.2,
    λ x y w ↦ é (é (é z.2 x) y) w⟩
def 𝖇 (c h : ø G) (t : G → Â)
    (eq : ∀ x y, t y + t (x*y) + t x = c.1 x y - h.1 x y) : c.ß ≃* h.ß where
  toFun x := (x.1,x.2+t x.1)
  invFun x := (x.1,x.2+t x.1)
  left_inv x := Ġ rfl (by change x.2+t x.1+t x.1=x.2; rw [έ,ý,ĸ])
  right_inv x := Ġ rfl (by change x.2+t x.1+t x.1=x.2; rw [έ,ý,ĸ])
  map_mul' x y := by
    change ((x.1*y.1,x.2+y.2+c.1 x.1 y.1+t (x.1*y.1)) : G × Â) =
      (x.1*y.1,(x.2+t x.1)+(y.2+t y.1)+h.1 x.1 y.1)
    congr 1
    linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) -(eq x.1 y.1)
def Ϙ (x : ä G) : ø G :=
  ϗ ((ĩ (LinearMap.range (Ĳ G))) x).choose
lemma 𝖈 (c : ø G) :
    ∃ x : ä G, ∃ e : c.ß ≃* (Ϙ x).ß,
      ∀ g : c.ß, (Ϙ x).Ĉ (e g)=c.Ĉ g := by
  let x : ä G := ķ c.asCycle
  have h : (ķ c.asCycle : ä G) = ķ (((ĩ (Ê (Ĳ G))) x).choose) :=
    ((ĩ (Ê (Ĳ G))) x).choose_spec.symm
  obtain ⟨t,a⟩ := (Ϡ _).mp h
  have eq (y z : G) : t.1 z + t.1 (y*z) + t.1 y = c.1 y z - (Ϙ x).1 y z :=
    Ç (λ j : ÿ G ↦ j.1.1 y z) a
  exact ⟨x,𝖇 c (Ϙ x) t.1 eq,λ _ ↦ rfl⟩
end
abbrev å (d : ℕ) := Ď (À d → Â)
abbrev ὔ (d : ℕ) := Ű d → Â
def ű {d : ℕ} (u : ὔ d) : P d 1 := λ l _ ↦ u l
def 𝖉 {d : ℕ} (B : V d →+ V d →+ V 1) : ÿ (å d) :=
  ⟨⟨λ x y ↦ B x.toAdd y.toAdd 0,
    λ y ↦ by change B 0 y.toAdd 0=0; simp,
    λ x ↦ by change B x.toAdd 0 0=0; simp⟩,by
    funext x y z
    change B y.toAdd z.toAdd 0+B (x.toAdd+y.toAdd) z.toAdd 0+
      B x.toAdd (y.toAdd+z.toAdd) 0+B x.toAdd y.toAdd 0=0
    simp only [Ĺ,ᾕ,ᾔ]
    ring_nf; simp [show (2:Â)=0 by decide]⟩
def ἱ (d : ℕ) : ὔ d →ₗ[Â] ÿ (å d) where
  toFun u := 𝖉 (Ĝ (ű u))
  map_add' u v := by
    apply Ë;apply Ë;ext x y
    change Ĝ (ű u+ű v) (Æ x) (Æ y) 0=_
    rw [℗];rfl
  map_smul' a u := by
    rcases Ő a with rfl|rfl
    · simp [Ἥ]
      apply Ë; apply Ë; ext x y
      change Ĝ (0: P d 1) (Æ x) (Æ y) 0=0
      simp [Ĝ]
    · simp
def ὾ (d : ℕ) : ὔ d →ₗ[Â] ä (å d) :=
  (LinearMap.range (Ĳ (å d))).mkQ.comp (ἱ d)
lemma 𝖊 (d : ℕ) : õ (὾ d) := by
  apply Ϗ.mp
  apply le_bot_iff.mp
  intro u b
  obtain ⟨g,c⟩ := (Ž _).mp (b)
  let C (x y : V d) : Â := Ĝ (ű u) x y 0
  have eq (x y : V d) : g.1 (.ofAdd y) + g.1 (.ofAdd (x+y)) + g.1 (.ofAdd x)=C x y :=
    Ç (λ z : ÿ (å d) ↦ z.1.1 (.ofAdd x) (.ofAdd y)) c
  have a (x y : V d) : C x y=C y x := by
    rw [←eq,←eq y x,add_comm y x]
    abel
  have Ζ (x : V d) : C x x=0 := by
    rw [←eq,Χ]
    rw [show g.1 (.ofAdd 0)=0 from g.2,ĸ,ý]
  ext l
  rcases l with p | i
  · let k := (Sum.inl p : Ű d)
    calc
      u (.inl p) = C (æ (row k)) (æ (col k)) := (é (ϯ (ű u) k) 0).symm
      _ = C (æ (col k)) (æ (row k)) := a _ _
      _ = 0 := é (ὼ (ű u) _ _ p.2.isLt) 0
  · exact (é (ϯ (ű u) (.inr i)) 0).symm.trans (Ζ (æ i))
def 𝖋 {d : ℕ} (c : ø (å d)) : Ď (V 1) →* c.ß where
  toFun w := (1,w.toAdd 0)
  map_one' := rfl
  map_mul' u v := by
    change ((1 : å d),(Æ u) 0+(Æ v) 0) = c.prod (1,(Æ u) 0) (1,(Æ v) 0)
    simp [prod,c.ě]
def 𝓢 {d : ℕ} (c : ø (å d)) : ΢ c.ß d 1 where
  ň := 𝖋 c
  proj := c.Ĉ
  Ὁ := by
    intro w z h
    apply Multiplicative.toAdd.injective; ext j
    exact (Subsingleton.elim j (0:À 1)) ▸ (Ç ἞ h)
  ℇ := c.὎
  ὶ := by
    ext z
    constructor
    · intro h
      refine ⟨.ofAdd (λ _↦z.2),?_⟩
      exact Ġ (h.symm) rfl
    · rintro ⟨w,rfl⟩; rfl
  Ŧ w x := (mem_center_iff.mp (c.ᾲ (rfl)) x).symm
lemma 𝖌 {d : ℕ} (c : ø (å d)) :
    ∃ (B : V d →+ V d →+ V 1) (u : Τ (å d)), u 1=0 ∧
      ∀ x y : å d, u x + u y + c.1 x y = B (Æ x) (Æ y) 0 + u (x*y) := by
  obtain ⟨σ,B,e,f⟩ := (𝓢 c).exists_bilinear_section
  refine ⟨B,λ x ↦ (σ (Æ x)).2,Ç ἞ (΢.ℜ (𝓢 c) σ B f),?_⟩
  intro x y
  have h := Ç ἞ (f (Æ x) (Æ y))
  have b (a : å d) : (σ (Æ a)).1=a := Ç Ğ (e (Æ a))
  change (σ (Æ x)).2+(σ (Æ y)).2+c.1 (σ (Æ x)).1 (σ (Æ y)).1 =
    B (Æ x) (Æ y) 0+(σ ((Æ x)+(Æ y))).2+c.1 1 (σ ((Æ x)+(Æ y))).1 at h
  rw [b,b,c.ě,ĸ] at h
  exact h
lemma 𝓣 (d : ℕ) : ã (὾ d) := by
  intro z
  obtain ⟨b,rfl⟩ := ĩ (Ê (Ĳ (å d))) z
  let c := ϗ b
  obtain ⟨B,u,g,j⟩ := 𝖌 c
  let U := Ĝ (Ω B)
  let T := Ψ B+Ω B
  let t : ὔ d := λ l ↦ T l 0
  have a : ű t=T := by
    funext l i
    exact Ç (T l) (Subsingleton.elim (0:À 1) i)
  refine ⟨t,(Ϡ _).mpr ?_⟩
  let f : Ř (å d) := ⟨λ x ↦ u x+U (Æ x) (Æ x) 0,by
    change u 1+U 0 0 0=0; rw [g,U.map_zero];rfl⟩
  refine ⟨f,Ë (Ë (funext (λ x ↦ funext (λ y ↦ ?_))))⟩
  have e := Ç (λ Z : V d →+ V d →+ V 1 ↦ Z (Æ x) (Æ y) 0) (𝓔 B)
  change B (Æ x) (Æ y) 0=Ĝ (Ψ B) (Æ x) (Æ y) 0+U (Æ y) (Æ x) 0 at e
  have h := j x y
  change (u y+U (Æ y) (Æ y) 0)+(u (x*y)+U ((Æ x)+(Æ y)) ((Æ x)+(Æ y)) 0)+
    (u x+U (Æ x) (Æ x) 0)=Ĝ (ű t) (Æ x) (Æ y) 0 - c.1 x y
  rw [a,show Ĝ T=Ĝ (Ψ B)+U from ℗ ..]
  simp [Ĺ]
  linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) h + e
def ὐ (d : ℕ) : ὔ d ≃ₗ[Â] ä (å d) :=
  𝒜 (὾ d) ⟨𝖊 d,𝓣 d⟩
lemma ὿ (d : ℕ) : ú (å d)=d*(d-1)/2+d := by
  change finrank Â (ä (å d))=_
  rw [←(ὐ d).finrank_eq]
  rw [Ῑ,←ĕ]
  simp only [Ű,ᾘ,ύ,ŋ]
def Ᾱ (d : ℕ) : û (å d) ≃ₗ[Â] ἄ Â (V d) where
  toFun a :=
    let h : V d →+ Â := {
      toFun := λ x ↦ a.1 (.ofAdd x)
      map_zero' := by have h := a.2 1 1; change a.1 1=0; simpa using h
      map_add' x y := a.2 (.ofAdd x) (.ofAdd y)
    }
    h.toZModLinearMap 2
  invFun f := ⟨λ x↦f (Æ x),λ x y↦f.map_add (Æ x) (Æ y)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma 𝖍 {d r : ℕ} (a : À r → û (å d)) (h : Ν Â a) :
    ∃ (χ : Basis (À d) Â (û (å d))) (e : À d → å d)
      (idx : À r ↪ À d), (∀ i, χ (idx i) = a i) ∧
        ∀ i j, (χ i).1 (e j)=if i=j then 1 else 0 := by
  let J := h.linearIndepOn_id.extend (Set.subset_univ (Set.range a))
  let B : Basis J Â (û (å d)) := Basis.extend h.linearIndepOn_id
  let _ : Ě J := ę _
  let H := Ᾱ d
  have b : Fintype.card J=d := by
    rw [← Module.finrank_eq_card_basis B,H.finrank_eq,ᾥ,Ξ]
  let j := Fintype.equivFinOfCardEq b
  let χ := B.reindex j
  let D := χ.map H
  let e (i : À d) : å d := .ofAdd ((𝒡 Â (V d)).symm (D.dualBasis i))
  let c (i : À r) : J := ⟨a i,h.linearIndepOn_id.subset_extend _ ⟨i,rfl⟩⟩
  let f : À r ↪ À d := ⟨j ∘ c,j.injective.comp (λ _ _ g ↦ h.injective (Ç Ę g))⟩
  refine ⟨χ,e,f,λ i↦?_,λ i k↦?_⟩
  · change B.reindex j (j (c i))=a i
    rw [Basis.reindex_apply,j.symm_apply_apply]
    exact Basis.extend_apply_self h.linearIndepOn_id _
  · change D i ((𝒡 Â (V d)).symm (D.dualBasis k))=_
    rw [Module.apply_evalEquiv_symm_apply,D.dualBasis_apply_self]
lemma 𝓤 {d r : ℕ} (a : À r → û (å d))
    (h : Ν Â a) :
    ∃ (φ : å d ≃* å d) (idx : À r ↪ À d),
      ∀ i (x : å d), (a i).1 (φ x)=(Æ x) (idx i) := by
  obtain ⟨χ,_,idx,c,_⟩ := 𝖍 a h
  let D := χ.map (Ᾱ d)
  let L := (𝒡 Â (V d)).trans D.dualBasis.equivFun
  let φ := L.symm.toAddEquiv.toMultiplicative
  refine ⟨φ,idx,λ i x↦?_⟩
  rw [←c i]
  change D (idx i) (L.symm (Æ x))=_
  have b := é ((ç L) (Æ x)) (idx i)
  simpa [L,LinearEquiv.trans_apply,Basis.dualBasis_equivFun,
    Module.evalEquiv_apply,Module.Dual.eval_apply] using b
abbrev K := Ē 2
abbrev Q (d s : ℕ) := QuadraticMap K (V d) (V s)
abbrev L (d : ℕ) := V d ≃ₗ[K] V d
def ù {d : ℕ} (i : À d) : V d := ἟ i 1
lemma 𝖎 {d : ℕ} (w : V d) : w+w = 0 := by
  ext i
  have h : ∀ z : K, z+z = 0 := by decide
  exact h (w i)
lemma ℥ {d s : ℕ} {f g : V d → V s} (c : f 0 = g 0)
    (e : ∀ x y, f x = g x → f y = g y → f (x+y) = g (x+y))
    (j : ∀ i, f (ù i) = g (ù i)) (x : V d) : f x = g x := by
  induction x using 𝒠 with
  | zero => exact c
  | add a b ha hb' => exact e a b ha hb'
  | single i x =>
    have h : ∀ b : K, b=0 ∨ b=1 := by decide
    rcases h x with rfl | rfl
    · simpa [Pi.single_zero] using c
    · exact j i
abbrev ϰ (d : ℕ) := À d ⊕ ((i : À d) × À i.1)
def Ω {d s : ℕ} (q : Q d s) : ϰ d → V s :=
  ἃ (λ i ↦ q (ù i))
    (λ z ↦ polar q (ù z.1) (ù ⟨z.2.1, z.2.isLt.trans z.1.isLt⟩))
lemma Ὰ {d s : ℕ} : õ (@Ω d s) := by
  intro q r f
  have a (i : À d) : q (ù i) = r (ù i) := é f (.inl i)
  have b (i j : À d) (h : j < i) : polar q (ù i) (ù j) =
      polar r (ù i) (ù j) := é f (.inr ⟨i,⟨j.1,h⟩⟩)
  have c (i j : À d) : polar q (ù i) (ù j) =
      polar r (ù i) (ù j) := by
    rcases ᾤ i j with h | rfl | h
    · rw [ᾦ q, ᾦ r]
      exact b j i h
    · simp only [polar_self, ῴ, 𝖎]
    · exact b i j h
  have e (x y : V d) : polar q x y = polar r x y := by
    apply ℥ _ _ _ x
    · simp
    · intro u v g k
      simp only [QuadraticMap.polar_add_left,g,k]
    · intro i
      apply ℥ _ _ (c i) y
      · simp
      · intro u v g k
        simp only [QuadraticMap.polar_add_right, g,k]
  apply ἠ
  intro x
  apply ℥ _ _ a x
  · simp
  · intro u v g k
    rw [𝔭 q, 𝔭 r, g, k, e]
lemma 𝖏 (d s : ℕ) :
    Nat.card (Q d s) ≤ 2^(s*(d+d*(d-1)/2)) := by
  have a : Nat.card (ϰ d) = d + d*(d-1)/2 := by
    rw [ϰ, ᾘ, ŋ, ὂ]
    simp only [ŋ]
    congr 1
    exact (𝒝 (λ i : ℕ ↦ i) d).trans (𝒞 d)
  simpa only [Α, a, V, ŋ, ō, ← Ο] using (Đ (@Ω d s) Ὰ)
lemma Ά (d : ℕ) : 2^(d*(d-1)) ≤ Nat.card (L d) := by
  let e : GL (À d) K ≃* L d := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (V d))
  rw [← Ĥ e.toEquiv, Matrix.card_GL_field (𝔽 := K) d, ϡ]
  cases d with
  | zero => simp
  | succ n =>
    have a (i : À (n+1)) : 2^n ≤ 2^(n+1)-2^i.1 := by
      have b : 2^i.1 ≤ 2^n := à (by omega)
      rw [Nat.pow_succ]
      omega
    calc
      2^((n+1)*(n+1-1)) = ∏ c : À (n+1), 2^n := by simp [← Ο, Ĩ]
      _ ≤ _ := ᾧ (λ i _ ↦ a i)
abbrev ą (d s : ℕ) := L d × L s
def change {d s : ℕ} (g : ą d s) (q : Q d s) : Q d s :=
  g.2.toLinearMap.compQuadraticMap (q.comp g.1.symm.toLinearMap)
instance {d s : ℕ} : Ὸ (ą d s) (Q d s) where
  smul := change
  one_smul q := by ext x; rfl
  mul_smul g h q := by ext x; rfl
instance forms_finite (d s : ℕ) : Î (Q d s) :=
  ŵ (@Ω d s) Ὰ
instance linear_finite (d : ℕ) : Î (L d) :=
  ŵ (λ e : L d ↦ (e : V d → V d)) (by intro f g h; exact Ί (λ v ↦ é h v))
abbrev ŉ (d s : ℕ) := MulAction.orbitRel.Quotient (ą d s) (Q d s)
def Ų {s : ℕ} (b : L s) : ğ K (V s) :=
  LinearMap.ker (b.toLinearMap - œ)
lemma 𝖐 {s : ℕ} (b : L s) (w : V s) :
    w ∈ Ų b ↔ b w = w := 𝓃
abbrev Ś {d s : ℕ} (a : L d) (b : L s) := {q : Q d s // ∀ x, b (q x) = q (a x)}
lemma ᾀ (d : ℕ) : Á (L d) ≤ 2^(d*d) := by
  have c : õ (λ a : L d ↦ (Ù a)) := by
    intro a b g
    exact Ί (λ x ↦ Ἳ g x)
  let : Î (V d →ₗ[K] V d) := ŵ (λ f ↦ (f : V d → V d)) Ἀ
  have e := Đ _ c
  rw [natCard_eq_pow_finrank (K := K) (V := V d →ₗ[K] V d),῜] at e
  simpa [V,K] using e
def ᾁ {k s : ℕ} (t : ϰ k → V s) (i j : À k) : V s :=
  if h : j < i then t (.inr ⟨i,⟨j.1,h⟩⟩)
  else if i=j then t (.inl i) else 0
def 𝓥 {k s : ℕ} (t : ϰ k → V s) : V k →ₗ[K] V k →ₗ[K] V s :=
  LinearMap.mk₂ K (λ a b c ↦ ∑ i, ∑ j, a i * b j * ᾁ t i j c)
    (by intro a b y; funext c; simp [Ὤ,Ϥ])
    (by intro x a b; funext c; simp [ᾨ,ť])
    (by intro a b y; funext c; simp [ἆ,Ὤ,Ϥ])
    (by intro x a b; funext c; simp only [𝒢,ᾩ,ᾨ]; apply ᾪ rfl; intro i _; apply ᾪ rfl; intro j _; ring)
lemma 𝓦 {k s : ℕ} (t : ϰ k → V s) (i j : À k) :
    𝓥 t (ù i) (ù j) = ᾁ t i j := by
  ext c
  change (∑ a, ∑ b, ù i a * ù j b * ᾁ t a b c) = _
  simp [ù, ϥ, ite_mul, mul_ite, Finset.sum_ite_eq']
lemma 𝖑 {k s : ℕ} :
    õ (λ t : ϰ k → V s ↦ 𝒣 (𝓥 t)) := by
  intro t u b
  funext z
  rcases z with i | ⟨i,j⟩
  · have eq := Ç (λ f : Q k s ↦ f (ù i)) b
    simpa [LinearMap.BilinMap.toQuadraticMap_apply,𝓦,ᾁ,lt_self_iff_false,
      dite_false,ite_true] using eq
  · let l : À k := ⟨j.1,j.isLt.trans i.isLt⟩
    have a : l < i := j.isLt
    simpa [𝔮,𝓦,ᾁ,a,
      not_lt_of_ge (le_of_lt a),ne_of_lt a,l] using (Ç (λ f : Q k s ↦ Ó f (ù i) (ù l)) b)
lemma ἑ (k s : ℕ) : Nat.card (Q k s) = 2^(s*(k+k*(k-1)/2)) := by
  apply Nat.le_antisymm (𝖏 k s)
  have a : Nat.card (ϰ k) = k + k*(k-1)/2 := by
    rw [ϰ, ᾘ, ŋ, ὂ]
    simp only [ŋ]
    congr 1
    exact (𝒝 (λ i : ℕ ↦ i) k).trans (𝒞 k)
  simpa only [Α,a,V,ŋ,ō,←Ο] using (Đ _ (@𝖑 k s))
def 𝓧 {d : ℕ} (a : L d) (k : ℕ) : Prop :=
  ∃ (u : V k →ₗ[K] V d) (c : V d →ₗ[K] V k), (∀ x, c (u x) = 0) ∧ (∀ x, c (a (u x)) = x)
lemma 𝓨 {d s k : ℕ} {a : L d} (b : L s) (e : 𝓧 a k) :
    Á (Ś a b) * 2^(s*(k+k*(k-1)/2)) ≤ 2^(s*(d+d*(d-1)/2)) := by
  obtain ⟨u,c,zero,w⟩ := e
  let g (p : Ś a b × Q k s) : Q d s := p.1.1 + p.2.comp c
  have h : õ g := by
    rintro ⟨q,t⟩ ⟨r,v⟩ o
    have j (x : V d) : q.1 x + t (c x) = r.1 x + v (c x) :=
      Ç (λ f : Q d s ↦ f x) o
    have l (x : V k) : q.1 (u x) = r.1 (u x) := by simpa [zero] using j (u x)
    have m : t = v := by
      apply ἠ
      intro x
      have := j (a (u x))
      rw [w,←q.2,←r.2,l] at this
      exact Ό this
    subst v
    refine Ġ ?_ rfl
    apply Ë
    apply ἠ
    intro x
    exact 𝓄 (j x)
  have n := Đ g h
  rw [Œ,ἑ,ἑ] at n
  exact n
lemma 𝓩 {m n r : ℕ} (f : V m →ₗ[K] V n) (h : Ä (Ê f) ≤ r) :
    ∃ t : (V m →ₗ[K] V r) × (V r →ₗ[K] V n), t.2.comp t.1 = f := by
  obtain ⟨i, a⟩ := finrank_le_iff_exists_linearMap.mp (by simpa [Ξ] using h : Ä (Ê f) ≤ Ä (V r))
  obtain ⟨p, b⟩ := i.exists_leftInverse_of_injective (Ϗ.mpr a)
  exact ⟨⟨i.comp f.rangeRestrict, (Ê f).subtype.comp p⟩, Ņ λ x ↦ Ç Ę (Š b (f.rangeRestrict x))⟩
lemma ᾼ (d r : ℕ) : Nat.card (V d →ₗ[K] V r) = 2^(d*r) := by
  rw [Ĥ (toMatrix' : (V d →ₗ[K] V r) ≃ₗ[K] ċ (À r) (À d) K).toEquiv]
  change Á (À r → À d → Ē 2) = _; simp [Ο]
lemma ℧ (d r : ℕ) :
    Á {a : L d // Ä (Ê ((Ù a) - œ)) ≤ r} ≤ 2^(2*d*r) := by
  let _ (p q : ℕ) : Î (V p →ₗ[K] V q) := ὥ _ toMatrix'.symm.toEquiv
  have c (a : {a : L d // Ä (Ê ((Ù a) - œ)) ≤ r}) := 𝓩 (r := r) (a.1.toLinearMap - œ) a.2
  have e : õ (λ a ↦ (c a).choose) := λ a b f ↦ Ë (LinearEquiv.toLinearMap_injective (sub_left_inj.mp
    ((c a).choose_spec.symm.trans ((Ç (λ z : (V d →ₗ[K] V r) × (V r →ₗ[K] V d) ↦ z.2.comp z.1) f).trans (c b).choose_spec))))
  exact (Đ _ e).trans_eq (by rw [Œ,ᾼ,ᾼ,←ü]; congr 1; ring)
lemma 𝖒 (d t r : ℕ) : Á {A : ċ (À d) (À t) K // A.rank ≤ r} ≤ 2^(r*(d+t)) := by
  let _ (p q : ℕ) : Î (V p →ₗ[K] V q) := ὥ _ toMatrix'.symm.toEquiv
  have a (A : {A : ċ (À d) (À t) K // A.rank ≤ r}) := 𝓩 (r := r) A.1.mulVecLin A.2
  have b : õ (λ A ↦ (a A).choose) := λ A B h ↦ Ë (Matrix.toLin'.injective (by
    simpa [Matrix.toLin'_apply'] using (a A).choose_spec.symm.trans ((Ç (λ z : (V t →ₗ[K] V r) × (V r →ₗ[K] V d) ↦ z.2.comp z.1) h).trans (a B).choose_spec)))
  exact (Đ _ b).trans_eq (by rw [Œ,ᾼ,ᾼ,←ü]; congr 1; ring)
lemma ℨ {ι M : Ñ} [Ŗ M] [Ţ K M] [Module.Finite K M]
    (f : ι → M) (k : ℕ) (a : k ≤ finrank K (span K (Set.range f))) :
    ∃ e : À k ↪ ι, Ν K (f ∘ e) := by
  obtain ⟨T, g, m, _, n⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (Ò f)
  let j : À k ↪ T := (Fin.castLEEmb ((Ú a) m.symm)).trans T.equivFin.symm.toEmbedding
  have b (i : À k) : ∃ z : ι, f z = (j i).1 := g (j i).2
  choose z hz using b
  have c : (f ∘ z) = λ i ↦ (j i).1 := funext hz
  have d : Ν K (f ∘ z) := by
    rw [c]
    exact n.comp j j.injective
  exact ⟨⟨z,λ i l h ↦ d.injective (Ç f h)⟩, d⟩
lemma 𝖓 {d t k : ℕ} (A : ċ (À d) (À t) K) (a : k ≤ A.rank) :
    ∃ rows : À k ↪ À d, ∃ cols : À k ↪ À t, IsUnit (A.submatrix rows cols) := by
  obtain ⟨rows, e⟩ := ℨ A.row k (A.rank_eq_finrank_span_row ▸ a)
  let B := A.submatrix rows id
  have b : Ν K B.row := e
  have c : k ≤ finrank K (span K (Set.range B.col)) := by
    rw [← B.rank_eq_finrank_span_cols, b.rank_matrix, Ἴ]
  obtain ⟨cols, f⟩ := ℨ B.col k c
  exact ⟨rows,cols,𝔯.mp f⟩
lemma 𝖔 {J : Ñ} [Ě J] (W : ğ K (J→K)) :
    ∃p : À (finrank K W) ↪ J,õ (λ w : W↦λ i↦w.1 (p i)) := by
  let B := ὃ K W
  let r := finrank K W
  let A : ċ (À r) J K := λ i j↦(B i).1 j
  have a : Ν K A.row := B.linearIndependent.map' W.subtype W.ker_subtype
  have b : r ≤ finrank K (span K (Set.range A.col)) := by
    rw [← A.rank_eq_finrank_span_cols,a.rank_matrix,Ἴ]
  obtain ⟨p,d⟩ := ℨ A.col r b
  let M := A.submatrix id p
  have Č : IsUnit M := 𝔯.mp d
  have c (w : W) : Matrix.vecMul (λ i↦B.repr w i) M = λ i↦w.1 (p i) := by
    ext j
    change (∑ i,(B.repr w) i * (B i).1 (p j))=w.1 (p j)
    simpa only [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,𝒢,ᾩ] using (Ç (λ z : W↦z.1 (p j)) (B.sum_repr w))
  refine ⟨p,?_⟩
  intro w z eq
  exact B.repr.injective (Finsupp.ext (λ i↦é (Matrix.vecMul_injective_iff_isUnit.mpr Č ((c w).trans (eq.trans (c z).symm))) i))
lemma 𝓪 {I J : Ñ} [Ě I] [Ě J] (W : ğ K (J→K))
    (U : I→ğ K (J→K)) (ň : ∀i,U i ≤ W) (a : J→Ć I) (h : ℕ)
    (b : ∀j,(a j).card ≤ h)
    (Ἧ : ∀i (w:U i) j,i∉a j→w.1 j=0) :
    (∑i,finrank K (U i)) ≤ h*finrank K W := by
  obtain ⟨p,k⟩ := 𝖔 W
  let r := Ä W
  have c (i : I) : Ä (U i) ≤ (â (λ j:À r↦i∈a (p j))).card := by
    let S := {j : À r // i∈a (p j)}
    let f : U i →ₗ[K] (S→K) :=
      { toFun := λ v j↦v.1 (p j.1),map_add' := λ _ _↦rfl,map_smul' := λ _ _↦rfl }
    have d : õ f := by
      intro x y eq
      let e (v : U i) : W := ⟨v.1,ň i v.2⟩
      have g : e x=e y := k (funext (λ j ↦ by
        by_cases hj : i∈a (p j)
        · exact é eq ⟨j,hj⟩
        · exact (Ἧ i x (p j) hj).trans (Ἧ i y (p j) hj).symm))
      exact Ë (Ç (λ o : W↦o.1) g)
    simpa only [Module.finrank_pi,῰,ᾫ,Ὦ,ᾩ,Ϫ,
      S,Fintype.card_subtype,card_filter] using (finrank_le_finrank_of_injective d)
  calc
    _ ≤ ∑i,(â (λ j:À r↦i∈a (p j))).card := Β (λ i _↦c i)
    _ = ∑j : À r,(a (p j)).card := by
      simp only [card_filter]
      rw [sum_comm]
      apply ᾪ rfl
      intro j _
      simp
    _ ≤ ∑_j : À r,h := Β (λ j _↦b _)
    _ = _ := by simp [r,Ĩ]
abbrev ś (J : Ñ) (p : ℕ) := {s : Ć J // s.card=p}
def ϊ {J : Ñ} [ὄ J] (i : J) : (ś J 2→K) →ₗ[K] (ś J 3→K) where
  toFun v s := if hi:i∈s.1 then v ⟨s.1.erase i,by rw [Finset.card_erase_of_mem hi,s.2]⟩ else 0
  map_add' x y := by ext s;by_cases h : i∈s.1 <;> simp [h]
  map_smul' c x := by ext s;by_cases h : i∈s.1 <;> simp [h]
lemma 𝓫 {J : Ñ} [ὄ J] (i : J) (w : ś J 2→K) (s : ś J 3) (h : i∉s.1) :
    ϊ i w s=0 := by simp [ϊ,h]
lemma 𝓬 {J : Ñ} [ὄ J] (i : J) (w : ś J 2→K) (s : ś J 2) (h : i∉s.1) :
    ϊ i w ⟨insert i s.1,by rw [𝒤 h,s.2]⟩=w s := by
  simp [ϊ,h]
lemma 𝖕 {I J : Ñ} [Ě I] [Ě J] [ὄ J] (a : I↪J)
    (F : ğ K (ś J 2→K)) (W : ğ K (ś J 3→K))
    (span : ∀i,(F.map (ϊ (a i))) ≤ W) :
    Fintype.card I*finrank K F ≤ 2*finrank K F+3*finrank K W := by
  let T (i : I) := (ϊ (a i)).comp F.subtype
  let R (i : I) := LinearMap.range (T i)
  let N (i : I) := (LinearMap.ker (T i)).map F.subtype
  let b {p : ℕ} (s : ś J p) := â (λ i : I↦a i∈s.1)
  have c {p : ℕ} (s : ś J p) : (b s).card ≤ p := by
    let f (i : ↥(b s)) : ↥s.1 := ⟨a i.1,(mem_filter.mp i.2).2⟩
    have d : õ f := λ x y h↦Ë (a.injective (Ç Ę h))
    simpa [῝,s.2] using Fintype.card_le_of_injective f d
  have e (i) : R i ≤ W := by
    rintro _ ⟨f,rfl⟩
    exact span i ⟨f.1,f.2,rfl⟩
  have out := 𝓪 W R e (b (p:=3)) 3 c (by
    intro i v s o
    obtain ⟨f,q⟩ := v.2
    rw [←q]
    exact 𝓫 _ _ _ (by simpa [b] using o))
  have g (i) : N i ≤ F := by rintro _ ⟨x,_,rfl⟩;exact x.2
  have j := 𝓪 F N g (b (p:=2)) 2 c (by
    intro i v s o
    obtain ⟨x,r,eq⟩ := v.2
    have k : a i∉s.1 := by simpa [b] using o
    let t : ś J 3 := ⟨insert (a i) s.1,by rw [𝒤 k,s.2]⟩
    rw [← eq]
    have l : (T i x) t=0 := é (r) t
    exact (𝓬 _ _ _ k).symm.trans l)
  have m (i : I) : finrank K (R i) + finrank K (N i)=finrank K F := by
    have f := 𝔰 F.subtype F.subtype_injective (LinearMap.ker (T i))
    rw [←f.finrank_eq]
    exact Ŷ _
  have n : (∑i,finrank K (R i))+(∑i,finrank K (N i))= Fintype.card I*finrank K F := by
    rw [←Ϥ];simp [m]
  omega
abbrev ϱ (d : ℕ) := ś (À d) 2 → Â
abbrev 𝓭 (d : ℕ) := ś (À d) 3 → Â
def ϲ {d : ℕ} (i j : À d) (h : i ≠ j) : ś (À d) 2 := ⟨{i,j},Finset.card_pair h⟩
def ἒ (d : ℕ) : ϱ d →ₗ[Â] ὔ d where
  toFun w l := match l with
    | .inl ⟨i,j⟩ => w (ϲ i ⟨j.1,lt_trans j.isLt i.isLt⟩ (Fin.ne_of_gt j.isLt))
    | .inr _ => 0
  map_add' x y := by ext l;cases l <;> rfl
  map_smul' c x := by ext l;cases l <;> rfl
def ἓ (d : ℕ) : ϱ d →ₗ[Â] ä (å d) := (὾ d).comp (ἒ d)
def ā {d : ℕ} (i : À d) : å d := Ğ (æ i)
lemma 𝓮 {d : ℕ} (w : ϱ d) {i j : À d} (h : j < i) :
    (ἱ d (ἒ d w)).1.1 (ā i) (ā j) = w (ϲ i j h.ne') := by
  let l : Ű d := .inl ⟨i,⟨j.1,h⟩⟩
  exact é (ϯ (ű (ἒ d w)) l) 0
lemma 𝓯 {d : ℕ} (w : ϱ d) {i j : À d} (h : i < j) :
    (ἱ d (ἒ d w)).1.1 (ā i) (ā j) = 0 :=
  é (ὼ (ű (ἒ d w)) _ _ h) 0
lemma ℩ {d : ℕ} (w : ϱ d) (i j : À d) (h : i≠j) :
    ὒ ((ἱ d (ἒ d w)).1.1) (ā i) (ā j) = w (ϲ i j h) := by
  rcases lt_or_gt_of_ne h with Η|hji
  · rw [ὒ,𝓯 _ Η,𝓮 _ Η,į]
    congr 1
    exact Ë (Finset.pair_comm _ _)
  · rw [ὒ,𝓯 _ hji,𝓮 _ hji,ĸ]
structure 𝖖 {d : ℕ} (s : ś (À d) 3) where
  i : À d
  j : À d
  k : À d
  Η : i≠j
  ί : i≠k
  ὸ : j≠k
  Ἧ : s.1={i,j,k}
def ᾽ {d : ℕ} (s : ś (À d) 3) : 𝖖 s :=
  ῞ (by obtain ⟨i,j,k,h₁,h₂,h₃,h₄⟩ := Finset.card_eq_three.mp s.2; exact ⟨⟨i,j,k,h₁,h₂,h₃,h₄⟩⟩)
def 𝓰 (d : ℕ) : (À d→À d→À d→Â) →ₗ[Â] 𝓭 d where
  toFun θ s := θ (᾽ s).i (᾽ s).j (᾽ s).k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def K (d : ℕ) : (ı (å d) ⧸ Ą (å d)) →ₗ[Â] 𝓭 d :=
  (𝓰 d).comp (℡ ā)
set_option maxHeartbeats 3000000 in
lemma 𝖗 {d : ℕ} (a : û (å d)) (i : À d)
    (b : ∀j,a.1 (ā j) = if j=i then 1 else 0) (w : ϱ d) :
    K d (ħ a (ἓ d w)) = ϊ i w := by
  change 𝓰 d (℡ ā ((Ą (å d)).mkQ (ἰ a.1 ((ἱ d (ἒ d w)).1.1))))=_
  rw [𝖀]; ext s; let t := ᾽ s
  change ᾷ (λ j↦(a.1 (ā j))) (λ j k↦ὒ ((ἱ d (ἒ d w)).1.1) (ā j) (ā k)) t.i t.j t.k = ϊ i w s
  rw [ᾷ,℩ _ _ _ t.ὸ,℩ _ _ _ t.ί,℩ _ _ _ t.Η,b,b,b]
  have c (x y z : À d) (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (he : s.1 = insert x (ϲ y z hyz).1) :
      w (ϲ y z hyz) = ϊ x w s :=
    (𝓬 x w (ϲ y z hyz) (by simp [ϲ,hxy,hxz])).symm.trans (Ç (ϊ x w) (Ë he : s = ⟨insert x (ϲ y z hyz).1, by rw [←he]; exact s.2⟩).symm)
  rcases eq_or_ne t.i i with rfl|h
  · simp [t.Η.symm,t.ί.symm]; exact c t.i t.j t.k t.ὸ t.Η t.ί t.Ἧ
  rcases eq_or_ne t.j i with rfl|h'
  · simp [h,t.ὸ.symm]; exact c t.j t.i t.k t.ί t.Η.symm t.ὸ (t.Ἧ.trans (Finset.insert_comm ..))
  rcases eq_or_ne t.k i with rfl|h''
  · simp [h,h']; exact c t.k t.i t.j t.Η t.ί.symm t.ὸ.symm (by rw [t.Ἧ]; ext; simp [ϲ]; tauto)
  simp [h,h',h'']; exact (𝓫 _ _ _ (by rw [t.Ἧ]; simp [Ne.symm h,Ne.symm h',Ne.symm h''])).symm
section
variable {Y : Ñ} [É Y] [Î Y] {d r : ℕ}
def Å (a : À r→û Y) :
    ä Y →ₗ[Â] (À r→ı Y ⧸ Ą Y) :=
  LinearMap.pi (λ i↦ħ (a i))
omit [Î Y] in
lemma 𝖘 (f : Y→*å d) (b : À r↪À d)
    (a : À r→û (å d)) (c : ∀i j,(a i).1 (ā j)=if j=b i then 1 else 0) :
    let H := (Å (λ i↦ŀ f (a i))).comp ((í f).comp (ἓ d))
    (r-2)*finrank Â (LinearMap.ker H) ≤ 3*finrank Â (LinearMap.ker (č f)) := by
  let F := LinearMap.ker ((Å (λ i↦ŀ f (a i))).comp ((í f).comp (ἓ d)))
  let W := (LinearMap.ker (č f)).map (K d)
  have e (i : À r) : F.map (ϊ (b i)) ≤ W := by
    rintro _ ⟨w,g,rfl⟩
    refine ⟨ħ (a i) (ἓ d w),?_,𝖗 _ _ (c i) _⟩
    change č f (ħ (a i) (ἓ d w))=0
    rw [Ᾰ]
    exact é (g) i
  have h := 𝖕 b F W e
  rw [Ἴ] at h
  change r*finrank Â F ≤ 2*finrank Â F+3*finrank Â W at h
  have z := Submodule.finrank_map_le (K d) (LinearMap.ker (č f))
  change finrank Â W ≤ _ at z
  change (r-2)*finrank Â F ≤ _
  by_cases hr : 2 ≤ r
  · have eq := Nat.sub_mul r 2 (finrank Â F)
    omega
  · simp [῟ (by omega : r ≤ 2)]
omit [Î Y] in
lemma 𝖙 {S : Ñ} [Ŗ S] [ñ S] [Î S]
    (f : Y→*å d) (b : À r↪À d) (a : À r→û (å d))
    (c : ∀i j,(a i).1 (ā j)=if j=b i then 1 else 0)
    (e : S→ₗ[Â] ä Y) (g : ϱ d→ₗ[Â] S)
    (k : e.comp g=(í f).comp (ἓ d))
    (l : ä Y) (m : 2 < r) (n : ℕ)
    (o : finrank Â (LinearMap.ker (č f)) ≤ n) :
    Nat.card {x : S // ∀i,ħ (ŀ f (a i)) (l+e x)=0} * 2^(d.choose 2)
     ≤ Nat.card S * 2^(3*n/(r-2)) := by
  let C := Å (λ i↦ŀ f (a i))
  let T := C.comp e
  let U := T.comp g
  let P := {x : S // ∀i,ħ (ŀ f (a i)) (l+e x)=0}
  have Ż := 𝖘 f b a c
  rw [←k] at Ż
  have p : finrank Â (LinearMap.ker U)≤ 3*n/(r-2) := by
    apply (Ἵ (by omega : 0 < r-2)).2
    rw [Ĩ]
    exact Ż.trans (ð _ o)
  have q := Ŷ U
  have s := Ŷ T
  have t : finrank Â (LinearMap.range U) ≤ finrank Â (LinearMap.range T) :=
    finrank_mono (𝔱 _ _)
  have u : finrank Â (ϱ d)=d.choose 2 := by
    rw [Ῑ,Fintype.card_finset_len,Ἴ]
  rw [u] at q
  have v : finrank Â (LinearMap.ker T)+d.choose 2 ≤ finrank Â S + 3*n/(r-2) := by omega
  have w : Nat.card P ≤ Nat.card (LinearMap.ker T) := by
    by_cases non : Nonempty P
    · let y := ῞ non
      have α (x : P) : C (l+e x.1)=0 := funext x.2
      let β (x : P) : LinearMap.ker T := ⟨x.1-y.1,by
        rw [𝔲,Ὼ,𝓃]
        exact Ό (a:=C l) ((map_add C _ _).symm.trans
          ((α x).trans ((α y).symm.trans (map_add C _ _))))⟩
      exact Đ β (λ x z h↦Ë (sub_left_inj.mp (Ç Ę h)))
    · have : IsEmpty P := not_nonempty_iff.mp non
      simp
  apply (ö _ w).trans
  rw [natCard_eq_pow_finrank (K:=Â) (V:=LinearMap.ker T),natCard_eq_pow_finrank (K:=Â) (V:=S),ō,←ü,←ü]
  exact à v
end
section
variable {Y : Ñ} [É Y] [Î Y] {d r : ℕ}
lemma 𝖚 (f : Y→*å d) (a : À r→û (å d))
    (c : Ν Â a) (e : ä Y) (k : 2 < r) (l : ℕ)
    (m : Ä (Í (č f)) ≤ l) :
    Á {x : Ê (í f) //
      ∀i,ħ (ŀ f (a i)) (e+x.1)=0} * 2^(d.choose 2)
      ≤ Á (Ê (í f)) * 2^(3*l/(r-2)) := by
  obtain ⟨φ,β,γ⟩ := 𝓤 a c
  let g := φ.symm.toMonoidHom.comp f
  let b (i : À r) := ŀ φ.toMonoidHom (a i)
  have n (i : À r) (j : À d) : (b i).1 (ā j)=if j=β i then 1 else 0 := by
    change (a i).1 (φ (ā j))=_
    rw [γ]
    simp only [ā,æ]
    split <;> rename_i h <;> simp_all
  have o (i : À r) : ŀ g (b i)=ŀ f (a i) := by
    apply Ë;ext x
    change (a i).1 (φ (φ.symm (f x)))=_
    rw [φ.apply_symm_apply]
    rfl
  let I := Ê (í f)
  let p := (í φ.symm.toMonoidHom).comp (ἓ d)
  let q : ϱ d→ₗ[Â] I := (í f).rangeRestrict.comp p
  have s : I.subtype.comp q=(í g).comp (ἓ d) := by
    have eq : í g=(í f).comp (í φ.symm.toMonoidHom) := by
      apply Ņ;intro z
      induction z using Ϣ with
      | _ v => rfl
    rw [eq];rfl
  have u : Ä (Í (č g)) ≤ l := by
    rw [show č g=(č f).comp (č φ.symm.toMonoidHom) from ℠ ..]
    let A := č f
    let B := č φ.symm.toMonoidHom
    let X := Í (A.comp B)
    let t : X →ₗ[Â] Í A := (B.comp X.subtype).codRestrict _ (λ x↦x.2)
    have w : õ t := λ x y eq↦Ë (℣ φ.symm (Ç Ę eq))
    exact (finrank_le_finrank_of_injective w).trans m
  let : Î (ä Y) := š _ (ĩ _)
  have α := 𝖙 g β b n I.subtype q s e k l u
  simpa only [o,Submodule.subtype_apply] using α
end
def ℬ {G : Type*} (θ : ı G) (x y : G) : Â := θ x x y+θ x y x+θ y x x
lemma 𝖛 {G : Type*} [ῳ G] (g : Ὅ G) (x y : G) (a : x*x=1) :
    ℬ (ć g.1) x y=0 := by
  dsimp [ℬ,ć]
  rw [a,g.2.1,g.2.2,mul_comm y x]
  ring_nf; simp [show (2:Â)=0 by decide]
lemma 𝖜 {G : Type*} [É G] (g : Ὅ G) (x : G) (a : x*x=1) :
    ć g.1 x x x=0 := by simp [ć,a,g.2.1,g.2.2,ý]
lemma 𝓱 {d : ℕ} (i : À d) : ā i*ā i=1 :=
  Ç Ğ (Χ (æ i))
lemma 𝖝 {d : ℕ} (a : û (å d)) (k : À d)
    (b : ∀i,(a.1 (ā i))=if i=k then 1 else 0) : õ (ħ a) := by
  apply Ϗ.mp
  apply le_bot_iff.mp
  intro v s
  obtain ⟨w,rfl⟩ := 𝓣 d v
  let z := ἱ d w
  let u (i j : À d) := z.1.1 (ā i) (ā j)
  let θ := ἰ a.1 z.1.1
  obtain ⟨g,t⟩ := (Ž (Ą (å d))).mp
    (show (Ą (å d)).mkQ θ=0 from s)
  have eq : ć g.1=θ := t
  have c (i j : À d) : a.1 (ā i)*u i j + a.1 (ā i)*u j i + a.1 (ā j)*u i i=0 := by
    change ℬ θ (ā i) (ā j)=0
    rw [←eq]
    exact 𝖛 _ _ _ (𝓱 i)
  have e (i j l : À d) : a.1 (ā i)*(u j l+u l j)+a.1 (ā j)*(u i l+u l i)+
      a.1 (ā l)*(u i j+u j i)=0 := by
    have h := 𝓞 g.1 (ā i) (ā j) (ā l)
    rw [eq] at h
    dsimp [ἐ,θ,ἰ] at h
    simpa [u,ἆ,έ] using h
  have f : a.1 (ā k)=1 := by simp [b]
  have Ζ (i : À d) : u i i=0 := by
    by_cases h : i=k
    · subst i
      have h := 𝖜 g (ā k) (𝓱 k)
      rw [eq] at h
      change a.1 (ā k)*u k k=0 at h
      simpa [f,Ź] using h
    · simpa [b,h] using c i k
  have m (i j : À d) (ne : i≠j) : u i j+u j i=0 := by
    by_cases hi : i=k
    · subst i
      simpa [f,Ζ] using c k j
    by_cases hj : j=k
    · subst j
      simpa [f,Ζ,ὴ] using c k i
    simpa [b,hi,hj] using e k i j
  have n : w=0 := by
    ext slot
    rcases slot with p|i
    · let l : Ű d := .inl p
      have o : col l < row l := p.2.isLt
      have q : u (row l) (col l)=w l := é (ϯ (ű w) l) 0
      have r : u (col l) (row l)=0 := é (ὼ (ű w) _ _ o) 0
      simpa [q,r,l] using (m (row l) (col l) o.ne')
    · exact (é (ϯ (ű w) (.inr i)) 0).symm.trans (Ζ i)
  change ὾ d w=0
  rw [n,Ἥ]
lemma 𝓲 {S : Type*} [Ŗ S] [ñ S] [Î S]
    (L : ò S) (P : S→Prop) (m n : ℕ)
    (a : ∀s : S,Á {x : L // P (s+x.1)}*m ≤ Á L*n) :
    Á {x : S // x∉L ∧ P x}*m ≤ Á {x : S // x∉L}*n := by
  let X := {s : S // s∉L}
  let G := {s : S // s∉L ∧ P s}
  let := ę X
  let := ę L
  let e : ((s : X) × {x : L // P (s.1+x.1)}) ≃ G×L := {
    toFun z := (⟨z.1.1+z.2.1.1,λ h↦z.1.2 ((L.add_mem_iff_left z.2.1.2).mp h),z.2.2⟩,z.2.1)
    invFun z := ⟨⟨z.1.1-z.2.1,λ h↦z.1.2.1 (by simpa [῱] using L.add_mem h z.2.2)⟩,
      ⟨z.2,by simpa [῱] using z.1.2.2⟩⟩
    left_inv := by
      rintro ⟨⟨x,h⟩,⟨l,d⟩⟩
      apply Sigma.ext (Ë (𝒿 x l.1))
      apply (Subtype.heq_iff_coe_eq (by intro u;change P (x+l.1-l.1+u.1) ↔ _;rw [𝒿])).2
      rfl
    right_inv := by rintro ⟨⟨x,h⟩,⟨l,d⟩⟩;simp  }
  have h := Β (s:=univ) (λ x (_ : x∈univ) ↦ a (x : X).1)
  rw [←Ἠ] at h
  have b : (∑x:X,Á {l : L // P (x.1+l.1)})=Á G*Á L := by
    rw [←Œ,←Ĥ e]
    rw [ὂ]
  rw [b,ᾫ,Ὦ,←ĕ,ᾩ] at h
  have c : (Á G*m)*Á L≤(Á X*n)*Á L := by
    convert h using 1 <;> ac_rfl
  exact ϣ c ῠ
lemma 𝖞 {d : ℕ} (a : û (å d)) (c : a≠0) : õ (ħ a) := by
  obtain ⟨φ,i,l⟩ := 𝓤 (λ _ : À 1↦a) (linearIndependent_unique_iff.mpr c)
  let b := ŀ φ.toMonoidHom a
  have e (j : À d) : b.1 (ā j)=if j=i 0 then 1 else 0 := by
    change a.1 (φ (ā j))=_
    rw [l (0:À 1)]
    simp [ā,æ,ϥ,eq_comm]
  have f := 𝖝 b (i 0) e
  intro x y h
  have eq := Ç (č φ.toMonoidHom) h
  rw [Ᾰ,Ᾰ] at eq
  have g := Ç (í φ.symm.toMonoidHom) (f eq)
  have k (z : ä (å d)) : í φ.symm.toMonoidHom (í φ.toMonoidHom z)=z := by
    induction z using Ϣ with
    | _ u =>
      apply Ç (ķ (p:=Ê (Ĳ (å d))))
      apply Ë;apply Ë;ext x y
      change u.1.1 (φ (φ.symm x)) (φ (φ.symm y))=_
      rw [φ.apply_symm_apply,φ.apply_symm_apply]
  exact (k x).symm.trans (g.trans (k y))
lemma 𝖟 {S T : Type*} [Ŗ S] [ñ S] [Î S]
    [Ŗ T] [ñ T] (f : S→ₗ[Â] T) (c : T) :
    Nat.card {x : S // c+f x=0}≤Nat.card (LinearMap.ker f) := by
  let P := {x : S // c+f x=0}
  by_cases h : Nonempty P
  · let b := ῞ h
    let m (x : P) : Í f := ⟨x.1-b.1,by
      rw [𝔲,Ὼ,𝓃]
      exact Ό (x.2.trans b.2.symm)⟩
    exact Đ m (λ x y h↦Ë (sub_left_inj.mp (Ç Ę h)))
  · have : IsEmpty P := not_nonempty_iff.mp h
    simp
lemma À0 {Y : Ñ} [É Y] [Î Y] {d : ℕ} (f : Y→*å d)
    (a : û (å d)) (b : a≠0) (c : ä Y) (g : ℕ)
    (j : finrank Â (LinearMap.ker (č f)) ≤ g) :
    Nat.card {x : LinearMap.range (í f) // ħ (ŀ f a) (c+x.1)=0} *
      2^(ú (å d)) ≤ Nat.card (LinearMap.range (í f))*2^g := by
  let : Î (ä Y) := š _ (ĩ _)
  let : Î (ä (å d)) := š _ (ĩ _)
  let S := LinearMap.range (í f)
  let T := (ħ (ŀ f a)).comp S.subtype
  let W := T.comp (í f).rangeRestrict
  let k : LinearMap.ker W →ₗ[Â] LinearMap.ker (č f) :=
    ((ħ a).comp (LinearMap.ker W).subtype).codRestrict _ (λ x↦by
      change č f (ħ a x.1)=0
      rw [Ᾰ]
      exact x.2)
  have h : finrank Â (LinearMap.ker W) ≤ g :=
    (finrank_le_finrank_of_injective (f:=k) (λ x y eq↦Ë (𝖞 a b (Ç (λ t:LinearMap.ker (č f)↦t.1) eq)))).trans j
  have l := Ŷ W
  have m := Ŷ T
  have n : finrank Â (LinearMap.range W) ≤ finrank Â (LinearMap.range T) :=
    finrank_mono (𝔱 _ _)
  have e : finrank Â (LinearMap.ker T)+ú (å d) ≤ finrank Â S+g := by
    unfold ú;omega
  simp only [Ĺ]
  apply (ö _ (𝖟 T (ħ (ŀ f a) c))).trans
  rw [natCard_eq_pow_finrank (K:=Â) (V:=S),natCard_eq_pow_finrank (K:=Â) (V:=LinearMap.ker T),ō,←ü,←ü]
  exact à e
def 𝓳 (n : ℕ) : Set (Quotient (Ώ FiniteGrp.{0})) :=
  ᾙ _ '' {G : FiniteGrp.{0} | Nat.card G = n}
lemma À1 (n : ℕ) : (𝓳 n).Finite := by
  let f (t : {t : À n → À n → À n // ∃ s : É (À n), s.mul = t}) :=
    ᾙ (Ώ FiniteGrp.{0}) (@ἅ (À n) t.2.choose inferInstance)
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨G, c, rfl⟩
  let e : À n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans (finCongr c)).symm
  let t : {t : À n → À n → À n // ∃ s : É (À n), s.mul = t} := ⟨e.group.mul, e.group, rfl⟩
  refine ⟨t, 𝒥 ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    ({ e with map_mul' := λ a b ↦ (Ç e (é (é t.2.choose_spec a) b)).trans (e.apply_symm_apply _) } :
      @ἅ (À n) t.2.choose inferInstance ≃* G).toGrpIso⟩⟩
lemma ℭ {G : Ñ} [É G] (u : G) (a : u ∈ center G) :
    (Ϩ u).Normal where
  conj_mem n hn g := by
    rwa [(mem_center_iff.mp ((ᾚ.mpr a) hn) g),Ϧ]
lemma ℮ {G : Ñ} [É G] {u : G}
    [_n : (Ϩ u).Normal] {p k : ℕ} (a : 0 < p)
    (b : orderOf u = p) (h : Nat.card G = p^(k+1)) :
    Nat.card (G ⧸ Ϩ u) = p^k := by
  apply 𝔳 a
  calc
    p * Nat.card (G ⧸ Ϩ u) = Nat.card (Ϩ u) * (Ϩ u).index := by
      rw [ᾛ, b, 𝔴]
    _ = Nat.card G := Subgroup.card_mul_index _
    _ = p*p^k := by rw [h, ϓ, mul_comm]
section
variable {p m : ℕ} {G Q : Ñ} [É G] [É Q] [Î G] [Î Q]
lemma ℯ (a : p.Prime) (c : IsPGroup p G)
    (N : ŗ G) [N.Normal] (d : p ∣ Nat.card N) :
    ∃ u : G, u ∈ N ∧ u ∈ center G ∧ orderOf u = p := by
  let _ : Fact p.Prime := ⟨a⟩
  have hp' := c.of_equiv ConjAct.toConjAct
  have f : (1 : N) ∈ MulAction.fixedPoints (ConjAct G) N := λ _ ↦ smul_one _
  obtain ⟨b,n,o⟩ := hp'.exists_fixed_point_of_prime_dvd_card_of_fixed_point N d f
  let C := N ⊓ Ü G
  have j : (b : G) ∈ Ü G := by
    apply mem_center_iff.mpr
    intro g
    have h := Ç ((↑) : N → G) (n (ConjAct.toConjAct g))
    exact mul_inv_eq_iff_eq_mul.mp h
  have l := (Subgroup.nontrivial_iff_exists_ne_one C).mpr
    ⟨b,⟨b.2,j⟩,λ e ↦ o (Ë e.symm)⟩
  obtain ⟨k,q,r⟩ := (c.to_subgroup C).nontrivial_iff_card.mp l
  obtain ⟨u,s⟩ := exists_prime_orderOf_dvd_card' (G := C) p (r ▸ ῼ _ (ῡ q))
  exact ⟨u,u.2.1,u.2.2,(Subgroup.orderOf_coe u).trans s⟩
omit [Î G] [Î Q] in
lemma ὕ (a : p.Prime) {e : ℕ} (b : Nat.card G = p^(m+e))
    (c : Nat.card Q = p^m) (f : G →* Q) (d : ã f) :
    Nat.card f.ker = p^e := by
  apply 𝔳 (n := p^m) (pow_pos a.pos _)
  calc
    p^m * Á f.ker = f.ker.index * Á f.ker := by
      rw [ᾬ,MonoidHom.range_eq_top_of_surjective f d]
      simp [c]
    _ = Á G := f.ker.index_mul_card
    _ = p^m * p^e := b.trans (ü _ _ _)
end
lemma À2 {U V W : Type*} [Ŗ U] [Ŗ V] [Ŗ W]
    [ñ U] [ñ V] [ñ W] [Î U] [Î V]
    (f : U →ₗ[Â] V) (g : V →ₗ[Â] W) :
    finrank Â (LinearMap.ker (g.comp f)) ≤
      finrank Â (LinearMap.ker g)+finrank Â (LinearMap.ker f) := by
  let h : (LinearMap.ker (g.comp f)) →ₗ[Â] (LinearMap.ker g) :=
    (f.comp (LinearMap.ker (g.comp f)).subtype).codRestrict _ (λ u↦u.2)
  let k : (LinearMap.ker h) →ₗ[Â] (LinearMap.ker f) := {
    toFun := λ x↦⟨x.1.1,Ç Ę x.2⟩
    map_add' := λ _ _↦rfl
    map_smul' := λ _ _↦rfl }
  have a := Ŷ h
  have b := Ὥ (LinearMap.range h)
  have c := finrank_le_finrank_of_injective (f := k)
    (show õ k from λ _ _ h↦Ë (Ë (Ç (λ z : LinearMap.ker f↦z.1) h)))
  omega
lemma ᾂ {Q Y : Ñ} [É Q] [Î Q] [É Y] [Î Y] {m : ℕ}
    (b : Nat.card Q=2^m) (j : ℕ) (c : Nat.card Y=2^(m+j))
    (f : Y→*Q) (d : ã f) (e : f.ker ≤ frattini Y) :
    finrank Â (LinearMap.ker (č f)) + ú Y ≤ j*ř Q+ú Q ∧ ř Y=ř Q := by
  induction j generalizing Y with
  | zero =>
    let i := Ὶ f ((𝔵 f).2 ⟨d,c.trans b.symm⟩)
    have g := Ϗ.mpr (℣ i)
    change finrank Â (LinearMap.ker (č i.toMonoidHom))+_≤_ ∧ _
    have h : finrank Â (LinearMap.ker (č i.toMonoidHom))=0 := by rw [g];exact finrank_bot ..
    exact ⟨by rw [h,į,zero_mul,į];exact (𝓡 i).le,™ i⟩
  | succ j ih =>
    obtain ⟨u,α,β,γ⟩ := ℯ Ἁ (ύ c) f.ker
      ((ὕ Ἁ c b f d) ▸ ῼ 2 (𝒦 j))
    let N := Ϩ u
    let _ : N.Normal := ℭ u β
    let q := ă N
    have l := đ N
    have n : N ≤ f.ker := ᾚ.mpr α
    let F := ῢ N f n
    have o : ã F := λ x↦by obtain ⟨a,rfl⟩ := d x;exact ⟨q a,rfl⟩
    have p : F.ker ≤ frattini (Y ⧸ N) := by
      intro w z
      obtain ⟨a,rfl⟩ := l w
      exact 𝓂 l (e (z))
    obtain ⟨δ,ε⟩ := ih (℮ ê γ (k:=m+j) c) F o p
    have r : q.ker=N := ţ _
    have s : Nat.card q.ker=2 := by rw [r];exact (ᾛ u).trans γ
    have t : q.ker ≤ center Y := r.le.trans (ᾚ.mpr β)
    obtain ⟨one,ζ⟩ := 𝖃 q l t s (r.le.trans (n.trans e))
    have v : F.comp q=f := rfl
    let _ : Î (ı Q ⧸ Ą Q) := š _ (ĩ (Ą Q))
    let _ : Î (ı (Y ⧸ N) ⧸ Ą (Y ⧸ N)) := š _ (ĩ (Ą (Y ⧸ N)))
    have y := À2 (č F) (č q)
    rw [←℠,v] at y
    change finrank Â (LinearMap.ker (č F))+ú (Y ⧸ N) ≤ j*ř Q+ú Q at δ
    change ř (Y ⧸ N)=ř Q at ε
    rw [ε] at one
    rw [𝒧]
    exact ⟨by omega,ζ.trans ε⟩
lemma ὖ (d : ℕ) : Nat.card (å d)=2^d := by
  change Nat.card (À d→Â)=_
  rw [Α,ō,ŋ]
lemma ὗ (d : ℕ) : ř (å d)=d := by
  change finrank Â (û (å d))=_
  rw [(Ᾱ d).finrank_eq,ᾥ,Ξ]
set_option maxHeartbeats 500000 in
lemma À3 {Y : Ñ} [É Y] [Î Y] {d n r : ℕ}
    (c : Nat.card Y=2^(d+n)) (f : Y→*å d) (e : ã f)
    (g : f.ker ≤ frattini Y) (A : ò (û Y)) (j : finrank Â A=r)
    (k : ä Y) (l : 2 < r) :
    Nat.card {x : LinearMap.range (í f) // ∀a : A,ħ a.1 (k+x.1)=0} * 2^(d.choose 2)
    ≤ Nat.card (LinearMap.range (í f))*2^(3*(d*n+(d*(d-1)/2+d)-ú Y)/(r-2)) := by
  let : Î (ä Y) := š _ (ĩ _)
  obtain ⟨s,t⟩ := ᾂ (ὖ d) n c f e g
  rw [ὗ,὿,Ĩ n d] at s
  have m : finrank Â (LinearMap.ker (č f))≤ d*n+(d*(d-1)/2+d)-ú Y := by omega
  let F := ŀ f
  have o : õ F := by
    intro a b eq
    apply Ë;funext x
    obtain ⟨y,rfl⟩ := e x
    exact Ç (λ χ : û Y↦χ.1 y) eq
  have p := (𝔶 t.symm).1 o
  let B := (ὃ Â A).reindex (finCongr j)
  choose a ha using λ i↦p (B i).1
  have q : Ν Â a := by
    apply LinearIndependent.of_comp F
    have eq : F ∘ a = λ i↦(B i).1 := funext ha
    rw [eq]
    exact B.linearIndependent.map' A.subtype A.ker_subtype
  let T := {x : LinearMap.range (í f) // ∀i,ħ (ŀ f (a i)) (k+x.1)=0}
  let ň (x : ({x : LinearMap.range (í f) // ∀z : A,ħ z.1 (k+x.1)=0})) : T := ⟨x.1,λ i↦by change ħ (F (a i)) _=0;rw [ha];exact x.2 (B i)⟩
  exact (ö _ (Đ ň (λ x z h↦Ë (Ç (λ v:T↦v.1) h)))).trans (𝖚 f a q k l _ m)
def Θ (b r : ℕ) : ℕ := ∏i ∈ range r,(b-2^i)
lemma À4 (b r : ℕ) : Θ b r ≤ b^r := by
  have h := ᾧ (s:=range r) (f:=λ i↦b-2^i) (g:=λ _↦b)
    (λ i _↦ᾜ _ _)
  simpa [Θ] using h
lemma À5 (b r : ℕ) (h : 2^r ≤ b) :
    b^r*b ≤ Θ b r*b+(2^r-1)*b^r := by
  induction r with
  | zero => simp [Θ]
  | succ r ih =>
    have a := (à (ᾝ r)).trans h
    have c := ἡ (show 1 ≤ 2^r from Ť _)
    have d := ἡ (show 1 ≤ 2^(r+1) from Ť _)
    have e : Θ b (r+1)=Θ b r*(b-2^r) := 𝔷 ..
    simp [e,ϓ]
    rw [ϓ] at d
    nlinarith [(ö b (ih a)),(ö (2^r*b) (À4 b r)),Ç (λ t↦t*(Θ b r*b)) (ἡ a),
      Ç (λ t↦t*(b^r*b)) c,Ç (λ t↦t*(b^r*b)) d]
lemma À6 (k r : ℕ) (a : r ≤ k) :
    2^(k*r) ≤ 4*(∏i : À r,(2^k-2^i.1)) := by
  rw [Fin.prod_univ_eq_prod_range (λ i : ℕ↦2^k-2^i) r]
  change 2^(k*r) ≤ 4*Θ (2^k) r
  rw [Ο]
  cases r with
  | zero => simp [Θ]
  | succ n =>
    let b := 2^k
    have c : 2^n*2 ≤ b := by simpa [ϓ] using (Ċ (n:=2) (by decide) a)
    have d : b^n*b ≤ 2*(Θ b n)*b := by
      nlinarith [(À5 b n (by omega)),ö (b^n) c,Ç (λ t↦t*b^n) (ἡ (show 1 ≤ 2^n from Ť _))]
    have e : 0 < b := by dsimp [b];positivity
    have f := (ϣ d e)
    have g : b ≤ 2*(b-2^n) := by omega
    have h : Θ b (n+1)=Θ b n*(b-2^n) := 𝔷 ..
    change b^(n+1) ≤ _
    rw [ϓ,h]
    nlinarith [(Ī f g)]
abbrev ϋ (k r : ℕ) := ∏i : À r,(2^k-2^i.1)
lemma 𝓴 {X T : Type*} [Î X] [Ŗ T] [ñ T] [Î T]
    (S : X→ò T) {r a M B : ℕ} (b : r ≤ a) (c : a ≤ finrank Â T)
    (d : ∀v : À r→T,Ν Â v →
      Nat.card {x : X // ∀i,v i ∈ S x} * M ≤ B) :
    Nat.card {x : X // a ≤ finrank Â (S x)} * ϋ a r * M ≤
      ϋ (finrank Â T) r * B := by
  let e := {x : X // a ≤ Ä (S x)}
  let g := {v : À r→T // Ν Â v}
  let _ := ę e
  let _ := ę g
  let R (x : e) (v : g) := ∀i,v.1 i∈S x.1
  let left (x : e) := (univ : Ć g).bipartiteAbove R x
  let right (v : g) := (univ : Ć e).bipartiteBelow R v
  have j (x : e) : ϋ a r ≤ (left x).card := by
    let U := S x.1
    let f (v : {u : À r→U // Ν Â u}) : left x :=
      ⟨⟨λ i↦(v.1 i).1,v.2.map' _ U.ker_subtype⟩,mem_filter.mpr ⟨ϩ _,λ i↦(v.1 i).2⟩⟩
    have k : õ f := by
      intro u v h
      apply Ë
      funext i
      exact Ë (Ç (λ z : left x↦z.1.1 i) h)
    have le := Đ f k
    rw [𝕘 (b.trans x.2),ϡ,Ἶ] at le
    exact (ᾧ (λ (i : À r) _↦ Nat.sub_le_sub_right (Ċ (n:=2) (by decide) x.2) (2^i.1))).trans le
  have l (v : g) : (right v).card*M ≤ B := by
    let f (x : right v) : {z : X // ∀i,v.1 i∈S z} :=
      ⟨x.1.1,(mem_filter.mp x.2).2⟩
    have k : õ f := λ _ _ h↦Ë (Ë (Ç (λ t : {z : X // ∀i,v.1 i∈S z}↦t.1) h))
    have le := Đ f k
    rw [Ἶ] at le
    exact (ö _ le).trans (d v.1 v.2)
  have m := (univ : Ć e).card_nsmul_le_sum _ _ (λ x _↦ j x)
  have o := (univ : Ć g).sum_le_card_nsmul _ _ (λ v _↦l v)
  have p : (∑x : e,(left x).card)=(∑v : g,(right v).card) :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  simp only [Ἡ,Ὦ] at m o
  rw [←Ἠ,←p] at o
  have q := (ö M m).trans o
  rw [←ĕ,←ĕ] at q
  simpa only [𝒨,g,e,𝕘 (b.trans c),ϡ,ϋ] using q
section
variable {G : Type*} [É G]
def ι (v : ä G) : û G →ₗ[Â] (ı G ⧸ Ą G) where
  toFun a := ħ a v
  map_add' a b := by
    induction v using Ϣ with
    | _ u =>
      change (Ą G).mkQ _ = (Ą G).mkQ _+(Ą G).mkQ _
      rw [←Ĺ];congr 1;ext x y z
      change (a.1 x+b.1 x)*u.1.1 y z=a.1 x*u.1.1 y z+b.1 x*u.1.1 y z
      rw [Ὤ]
  map_smul' k a := by
    induction v using Ϣ with
    | _ u =>
      change (Ą G).mkQ _ = k • (Ą G).mkQ _
      rw [←ή];congr 1;ext x y z
      change (k*a.1 x)*u.1.1 y z=k*(a.1 x*u.1.1 y z)
      rw [ť]
def Ι (v : ä G) := finrank Â (LinearMap.ker (ι v))
lemma À7 (c : ø G) : Ι (ϖ c)=finrank Â (᾵ c) := by
  have eq : ι (ϖ c)=℞ c := Ņ (𝖅 c)
  rw [Ι,eq]
end
lemma À8 {Y : Ñ} [É Y] [Î Y] {d n : ℕ}
    (c : Nat.card Y=2^(d+n)) (f : Y→*å d) (e : ã f)
    (g : f.ker ≤ frattini Y) (j : 1 ≤ d) (k : ä Y) :
    Nat.card {x : LinearMap.range (í f) // 0 < Ι (k+x.1)} * 2^(d*(d-1)/2+d) ≤
      (2^d-1) * (Nat.card (LinearMap.range (í f))*2^(d*n+(d*(d-1)/2+d)-ú Y)) := by
  let : Î (ä Y) := š _ (ĩ _)
  obtain ⟨α,β⟩ := ᾂ (ὖ d) n c f e g
  rw [ὗ,὿,Ĩ n d] at α
  have l : finrank Â (û Y)=d := β.trans (ὗ d)
  let o := d*n+(d*(d-1)/2+d)-ú Y
  have p : finrank Â (LinearMap.ker (č f)) ≤ o := by dsimp [o];omega
  have q : õ (ŀ f) := by
    intro a b eq;apply Ë;ext x;obtain ⟨y,rfl⟩ := e x
    exact Ç (λ h : û Y↦h.1 y) eq
  have s := (𝔶 β.symm).1 q
  let L := LinearMap.range (í f)
  let S (x : L) := LinearMap.ker (ι (k+x.1))
  have h := 𝓴 S (r:=1) (a:=1) le_rfl (l ▸ j)
    (M:=2^(ú (å d))) (B:=Nat.card L*2^o) (by
      intro v w
      obtain ⟨a,γ⟩ := s (v 0)
      have t : a≠0 := λ eq↦w.ne_zero 0 (γ.symm.trans (eq ▸ map_zero _))
      let I := {x : L // ∀i,v i∈S x}
      let T := {x : L // ħ (ŀ f a) (k+x.1)=0}
      let m (x : I) : T := ⟨x.1,by rw [γ];exact x.2 0⟩
      have u := Đ m (λ x y eq↦Ë (Ç (λ z:T↦z.1) eq))
      exact (ö _ u).trans (À0 f a t k _ p))
  simpa only [S,Ι,Nat.succ_le_iff,ϋ,Fin.prod_univ_one,Fin.val_zero,pow_zero,
    l,὿,one_pow,show 2^1-1=1 by decide,Ϫ] using h
lemma 𝓵 {G H F : Ñ} [É G] [É H] [Î G] [É F]
    (q : G →* H) (a : q.ker ≤ Ð G) (x : F →* G) (h : ã (q.comp x)) :
    ã x := by
  apply ὧ.mp; apply frattini_nongenerating; apply ἥ; intro g _
  obtain ⟨w,c⟩ := h (q g)
  have b : g*(x w)⁻¹ ∈ q.ker := by change q (g*(x w)⁻¹)=1; rw [ì,Ŏ,←show q (x w) = q g from c,ἦ]
  simpa using (x.range ⊔ Ð G).mul_mem ((show Ð G ≤ x.range ⊔ Ð G from le_sup_right) (a b)) ((show x.range ≤ x.range ⊔ Ð G from le_sup_left) ⟨w,rfl⟩)
section
abbrev W (q s : ℕ) := V q × V s
abbrev ϙ (n : ℕ) := (i : À n) × À i.1
abbrev ὘ (q n : ℕ) := ϙ q ⊕ (À q × À n)
abbrev ŧ (q n s : ℕ) := (὘ q n → W q s) × (ϙ n → W q s)
abbrev ᾿ (q n s : ℕ) := (὘ q n → W q s) × (ϙ n → V s)
variable {q n s : ℕ}
def ℰ (a : ŧ q n s) : ᾿ q n s := (a.1, λ b ↦ (a.2 b).2)
def ℱ (a : ŧ q n s) (c : À q) (i : À n) : W q s := a.1 (.inr (c,i))
def Ŋ (a : ϙ n) : À n := ⟨a.2.1, lt_trans a.2.isLt a.1.isLt⟩
def ᾃ (b : W q s →+ V q) (d : À n → W q s →+ Â)
    (a : ŧ q n s) : Prop :=
  ∀ e : ϙ n, ∀ c : À q, b (a.2 e) c =
    d e.1 (ℱ a c (Ŋ e)) - d (Ŋ e) (ℱ a c e.1)
lemma À9 (a : W q s →+ V q)
    (h : õ (λ v : V q ↦ a (v,0)))
    {u v : W q s} (b : u.2 = v.2) (c : a u = a v) : u = v := by
  apply Ġ _ b
  apply h
  have d : u = (u.1,0) + (0,u.2) := by simp
  have e : v = (v.1,0) + (0,v.2) := by simp
  calc
    a (u.1,0) = a u - a (0,u.2) := by conv => rhs; rw [d,Ĺ]; simp
    _ = a v - a (0,v.2) := by rw [c,b]
    _ = a (v.1,0) := by conv => lhs; rw [e,Ĺ]; simp
lemma ῀ (d : W q s →+ V q) (f : À n → W q s →+ Â)
    (h : õ (λ v : V q ↦ d (v,0)))
    {a b : ŧ q n s} (g : ᾃ d f a) (j : ᾃ d f b)
    (e : ℰ a = ℰ b) : a = b := by
  have k : a.1 = b.1 := Ç (λ w : ᾿ q n s ↦ w.1) e
  have l : ∀ m, (a.2 m).2 = (b.2 m).2 := é (Ç (λ w : ᾿ q n s ↦ w.2) e)
  apply Ġ k
  funext m
  apply À9 d h (l m)
  funext c
  rw [g m c, j m c]
  simp [ℱ,k]
lemma Á0 (q n s : ℕ) :
    Nat.card (᾿ q n s) * 2^(q*(n*(n-1)/2)) = Nat.card (ŧ q n s) := by
  change Nat.card ((὘ q n → W q s) × (ϙ n → V s)) * _ =
    Nat.card ((὘ q n → W q s) × (ϙ n → W q s))
  rw [Œ,Œ,ϐ]
  apply Ç (Nat.card (὘ q n → W q s) * ·)
  simp only [W,V,Α,Œ,ŋ,ō,
    ← ü, ← Ο, ύ n]
  congr 1
  ring
lemma Á1 (c : W q s →+ V q) (d : À n → W q s →+ Â)
    (h : õ (λ v : V q ↦ c (v,0))) :
    Á {a : ŧ q n s // ᾃ c d a} * 2^(q*(n*(n-1)/2))
      ≤ Á (ŧ q n s) := by
  have e : õ (λ a : {a : ŧ q n s // ᾃ c d a} ↦ ℰ a.1) :=
    λ a b f ↦ Ë (῀ c d h a.2 b.2 f)
  simpa only [Á0] using ö (2^(q*(n*(n-1)/2))) (Đ _ e)
end
section
variable {G : Type*} [É G]
def ῁ (G : Type*) [É G] : Prop :=
  ∀ a b c : G, ⁅⁅a,b⁆,c⁆ ∈ center G
lemma ῂ (a : G) {v : G} (b : v ∈ center G) : a*v*a⁻¹=v := by
  rw [mem_center_iff.mp b a, Ϧ]
lemma Á2 {v : G} (a : v ∈ center G) (b c : G) :
    ⁅v*b,c⁆ = ⁅b,c⁆ := by
  have d := (mem_center_iff.mp a ⁅b,c⁆).symm
  have e : ŷ v c := (mem_center_iff.mp a c).symm
  rw [𝕙, d, Ϧ, e.commutator_eq, Ϫ]
lemma Ⅎ (H : ῁ G) (a b c : G) :
    ⁅⁅a⁻¹,b⁆,c⁆ = ⁅⁅b,a⁆,c⁆ := by
  have h : ⁅a⁻¹,⁅b,a⁆⁆ ∈ Ü G := by
    rw [← ᾭ]
    exact (Ü G).inv_mem (H b a a⁻¹)
  have d : a⁻¹*⁅b,a⁆*a = ⁅a⁻¹,⁅b,a⁆⁆ * ⁅b,a⁆ := by
    rw [ἣ (a⁻¹) ⁅b,a⁆]
    group
  rw [𝕚,d,Á2 h]
lemma Á3 (H : ῁ G) (x y z : G) :
    ⁅⁅x,y⁆,z⁆ * ⁅⁅z,x⁆,y⁆ * ⁅⁅y,z⁆,x⁆ = 1 := by
  have h := conj_commutatorElement_left_commutatorElement_mul y x z
  rw [Ⅎ H y x z, Ⅎ H z y x, Ⅎ H x z y] at h
  have a : y*⁅⁅x,y⁆,z⁆*y⁻¹ * (z*⁅⁅y,z⁆,x⁆*z⁻¹) * (x*⁅⁅z,x⁆,y⁆*x⁻¹) = 1 := by
    simpa [ť] using h
  rw [ῂ y (H x y z),ῂ z (H y z x),ῂ x (H z x y)] at a
  simpa [ť, (mem_center_iff.mp (H y z x) ⁅⁅z,x⁆,y⁆)] using a
lemma Á4 (H : ῁ G) (a b c : G) :
    ⁅⁅b,a⁆,c⁆ = ⁅⁅a,b⁆,c⁆⁻¹ := by
  rw [← ᾭ a b, 𝕚]
  rw [← ᾭ ⁅a,b⁆ c]
  simpa using ῂ (⁅a,b⁆⁻¹) ((Ü G).inv_mem (H a b c))
lemma Á5 (H : ῁ G) (x y z : G) :
    ⁅⁅y,z⁆,x⁆ = ⁅⁅x,z⁆,y⁆ * ⁅⁅x,y⁆,z⁆⁻¹ := by
  have a := Á3 H x y z
  rw [Á4 H x z y] at a
  exact (eq_inv_of_mul_eq_one_right a).trans (by simp)
end
section
variable {G : Type*} [É G]
abbrev 𝓶 (G : Type*) [É G] := (⊤ : ŗ G).lowerCentralSeries 1
def ῃ (x y : G) : 𝓶 G :=
  ⟨⁅x,y⁆,𝔸 (ἢ x) (ἢ y)⟩
end
section
abbrev Ă := Ď Â
def ℳ {X Y Z : Type*} [É X] [É Y] [É Z]
    (f : X →* Y) (a : ã f) (g : X →* Z) (b : f.ker ≤ g.ker) : Y →* Z :=
  f.liftOfSurjective a ⟨g,b⟩
lemma 𝓷 {X Y Z : Type*} [É X] [É Y] [É Z]
    (f : X →* Y) (a : ã f) (g : X →* Z) (b : f.ker ≤ g.ker) (x : X) :
    ℳ f a g b (f x)= g x := by
  exact Ç (λ u : {g : X →* Z // f.ker ≤ g.ker} ↦ u.1 x) ((f.liftOfSurjective a).left_inv (⟨g,b⟩ : {g : X →* Z // f.ker ≤ g.ker}))
lemma Á6 {U V Q R B : Type*} [É U] [É V] [É Q] [É R] [ῳ B]
    (f : U →* Q) (b : ã f) (g : V →* R) (c : ã g)
    (a : U →* (V →* B)) (d : f.ker ≤ a.ker) (e : ∀u,g.ker ≤ (a u).ker) :
    ∃ t : Q →* (R →* B), ∀u v, t (f u) (g v) = a u v := by
  let h (u : U) := ℳ g c (a u) (e u)
  have j (u : U) (v : V) : h u (g v)=a u v := 𝓷 ..
  let t : U →* (R →* B) := {
    toFun := h
    map_one' := by
      apply ώ
      intro r
      obtain ⟨v,rfl⟩ := c r
      rw [j,a.map_one]; rfl
    map_mul' u w := by
      apply ώ
      intro r
      obtain ⟨v,rfl⟩ := c r
      change h (u*w) (g v) = h u (g v) * h w (g v)
      rw [j,j,j,a.map_mul]; rfl }
  have k : f.ker ≤ t.ker := by
    intro u l
    apply ώ
    intro r
    obtain ⟨v,rfl⟩ := c r
    change h u (g v)=1
    rw [j,show a u=1 from d l]; rfl
  refine ⟨ℳ f b t k,λ u v ↦ ?_⟩
  rw [𝓷]; exact j u v
variable {E Q : Type*} [É E] [É Q]
end
lemma 𝓸 {G : Type*} [É G] (K : ŗ G) [hn : K.Normal]
    (c : Á K = 2) : K ≤ Ü G := by
  intro x l
  apply mem_center_iff.mpr
  intro y
  by_cases h : x=1
  · simp [h]
  let a : K := ⟨x,l⟩
  let b : K := ⟨y*x*y⁻¹,hn.conj_mem _ l y⟩
  have d : a ≠ 1 := λ e ↦ h (Ç Ę e)
  have f : b ≠ 1 := by
    intro m
    have g : y*x*y⁻¹=1 := Ç Ę m
    have he' : (y*x*y⁻¹)*y = y := by rw [g, Ź]
    exact h (by simpa using he')
  have j := (Nat.card_eq_two_iff' (1 : K)).mp c
  have eq : b=a := j.unique f d
  have k : y*x*y⁻¹=x := Ç Ę eq
  simpa using Ç (· * y) k
lemma Á7 {A B : Type*} [Î A] [Î B] (f : A → B)
    (M : ℕ) (h : ∀ b : B, Nat.card {a : A // f a = b} ≤ M) :
    Nat.card A ≤ Nat.card B * M := by
  let : Ě B := ę B
  calc
    Á A = ∑ b : B, Á {a : A // f a = b} := by
      rw [← ὂ]
      exact (Ĥ (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ c : B, M := Β (λ b _ ↦ h b)
    _ = Á B * M := by simp 
lemma ĵ {G H : Type*} [É G] [É H] (f : G →* H) (a : ã f) :
    (È G).map f = È H := by
  rw [È,È,Ἢ]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨f g,(f.map_mul ..).symm⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨x,rfl⟩ := a g
    exact ⟨x*x,⟨x,rfl⟩,f.map_mul ..⟩
section
def Ì (G : Type*) [É G] : ŗ G :=
  closure (Set.range (λ x : È G ↦ x.1*x.1) ∪
    Set.range (λ z : È G × G ↦ ⁅z.1.1,z.2⁆))
lemma ἔ {G H : Type*} [É G] [É H] (q : G →* H) (a : ã q) :
    (Ì G).map q ≤ Ì H := by
  rw [Ì,Ἢ,Į]
  have h (u : È G) : q u.1 ∈ È H :=
    (ĵ q a).le (show q u.1 ∈ (È G).map q from ⟨_,u.2,rfl⟩)
  rintro _ ⟨_,(⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩),rfl⟩
  · rw [ì]
    exact ĉ (.inl ⟨⟨q u.1,h u⟩,rfl⟩)
  · rw [ſ]
    exact ĉ (.inr ⟨(⟨q u.1,h u⟩,q x),rfl⟩)
instance {G : Type*} [É G] : (Ì G).Characteristic :=
  𝔹.mpr λ e ↦ ἔ e.toMonoidHom e.surjective
lemma Á8 {G : Type*} [É G] [Î G] {m : ℕ} (a : Nat.card G=2^m)
    (b : frattini G ≤ center G) (c : ∀u:frattini G,u*u=1) : Ì G=⊥ := by
  apply eq_bot_iff.mpr
  rw [Ì,Į]
  have d := ϕ a
  rintro _ (⟨v,rfl⟩|⟨⟨v,x⟩,rfl⟩)
  · let w : Ð G := ⟨v.1,d.ge v.2⟩
    exact ὦ.mpr (Ç Ę (c w))
  · exact ὦ.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_center_iff.mp (b (d.ge v.2)) x).symm)
variable {G Q : Ñ} [É G] [É Q] [Î G] [Î Q] {m : ℕ}
omit [Î Q] in
lemma 𝓹 (a : Á Q=2^m) (j : ℕ) (b : Á G=2^(m+(j+1)))
    (f : G →* Q) (c : ã f) :
    ∃ (Y : FiniteGrp.{0}) (q : G →* Y) (k : Y →* Q), ã q ∧
      ã k ∧ k.comp q=f ∧ Á Y=2^(m+1) := by
  induction j generalizing G with
  | zero => exact ⟨ἅ G,MonoidHom.id G,f,𝔺,c,rfl,b⟩
  | succ j ih =>
    obtain ⟨u,e,g,h⟩ := ℯ Ἁ (ύ b) f.ker
      ((ὕ Ἁ b a f c) ▸ ῼ 2 (𝒦 _))
    let N := Ϩ u
    let _ : N.Normal := ℭ u g
    let π := ă N
    let F := ῢ N f (ᾚ.mpr e)
    have d : ã F := λ y ↦ by
      obtain ⟨x,rfl⟩ := c y
      exact ⟨π x,rfl⟩
    obtain ⟨Y,q,k,l,n,o,p⟩ := ih (℮ ê h (k := m+(j+1)) b) F d
    exact ⟨Y,q.comp π,k,l.comp (đ N),n,
      by rw [←MonoidHom.comp_assoc,o];rfl,p⟩
omit [Î G] [Î Q] in
lemma 𝓺 {Y : Type*} [É Y] (q : G →* Y) (a : ã q)
    (k : Y →* Q) (f : G →* Q) (b : k.comp q=f) : k.ker ≤ f.ker.map q := by
  intro y c
  obtain ⟨x,rfl⟩ := a y
  exact ⟨x,b ▸ c,rfl⟩
end
section
variable {F Q : Ñ} [É F] [É Q]
def Ϛ (π : F →* Q) (g : F) (r : π.ker) : π.ker :=
  ⟨g*r.1*g⁻¹,(inferInstance : π.ker.Normal).conj_mem _ r.2 _⟩
def ĝ (π : F →* Q) : ŗ (π.ker →* Ă) where
  carrier := {chi | ∀g r,chi (Ϛ π g r)=chi r}
  one_mem' := λ _ _ ↦ rfl
  mul_mem' := by intro a b c d g r; change a _ * b _ = a r * b r; rw [c g r,d g r]
  inv_mem' := by intro a c g r; change (a _)⁻¹ = (a r)⁻¹; rw [c g r]
instance {π : F →* Q} [Group.FG F] [Î Q] : Î (ĝ π) := by
  have hf : Group.FG π.ker := inferInstance
  obtain ⟨ι,_,f,hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hf
  let C (a : ĝ π) (i : ι) : Ă := a.1 (f (Ἷ i))
  apply ŵ C
  intro a b he
  apply Ë
  have h : a.1.comp f=b.1.comp f := ext_hom _ _ (λ i ↦ é he i)
  apply ώ
  intro r
  obtain ⟨v,rfl⟩ := hf r
  exact Š h v
instance (π : F →* Q) : Ţ (Ē 2) (ĺ (ĝ π)) :=
  AddCommGroup.zmodModule (λ x ↦ by
    rw [ῴ]
    apply Ë
    apply ώ
    intro r
    change x.toMul.1 r * x.toMul.1 r=1
    exact (show ∀v : Ă,v*v=1 by decide) _)
def ῄ (π : F →* Q) (r : π.ker) : ĺ (ĝ π) →ₗ[Ē 2] Ē 2 :=
  (show ĺ (ĝ π) →+ Ē 2 from
    { toFun := λ a ↦ (a.toMul.1 r).toAdd
      map_zero' := rfl
      map_add' := λ _ _ ↦ rfl }).toZModLinearMap 2
lemma Á9 (π : F →* Q) (a : ĺ (ĝ π)) (h : ∀r,ῄ π r a = 0) : a=0 := by
  apply Ë
  apply ώ
  intro r
  exact (show (a.toMul.1 r).toAdd=0 from h r)
end
section
variable {d m : ℕ} {Q : Ñ} [É Q] [Î Q]
def ℴ (π : Ė (À d) →* Q) :=
  finrank (Ē 2) (ĺ (ĝ π))
end
section
variable {d : ℕ} {Q : Ñ} [É Q] [Î Q]
abbrev ϛ (π : Ė (À d) →* Q) := ἄ (Ē 2) (ĺ (ĝ π))
def ϳ (π : Ė (À d) →* Q) : π.ker →* Ď (ϛ π) where
  toFun r := .ofAdd (ῄ π r)
  map_one' := by
    apply Multiplicative.ofAdd.injective
    apply Ņ
    intro a
    exact Ç Ľ (a.toMul.1.map_one)
  map_mul' r s := by
    apply Multiplicative.ofAdd.injective
    apply Ņ
    intro a
    exact Ç Ľ (a.toMul.1.map_mul r s)
lemma Â0 (π : Ė (À d) →* Q) : ã (ϳ π) := by
  let W : ğ (Ē 2) (ϛ π) := {
    carrier := Ò (ῄ π)
    zero_mem' := ⟨1,Ç Ľ (ϳ π).map_one⟩
    add_mem' := by rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩;exact ⟨r*s,Ç Ľ ((ϳ π).map_mul r s)⟩
    smul_mem' := by
      rintro k _ ⟨r,rfl⟩
      rcases (show ∀k:Ē 2,k=0 ∨ k=1 by decide) k with rfl|rfl
      · rw [ἧ];exact ⟨1,Ç Ľ (ϳ π).map_one⟩
      · rw [℄];exact ⟨r,rfl⟩ }
  have c : W.dualCoannihilator=⊥ := by
    apply le_bot_iff.mp
    intro a g
    apply Á9 π
    intro r
    exact (Submodule.mem_dualCoannihilator a).mp g _ (⟨r,rfl⟩)
  have e : W=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [c] at h
    simpa using h
  intro b
  have f : (Æ b) ∈ W := e.ge ᾞ
  obtain ⟨r,j⟩ := f
  exact ⟨r,Ç Ğ j⟩
def Ϝ (π : Ė (À d) →* Q) := (ϳ π).ker.map π.ker.subtype
instance (π : Ė (À d) →* Q) : (Ϝ π).Normal where
  conj_mem := by
    rintro _ ⟨w,b,rfl⟩ g
    refine ⟨Ϛ π g w,?_,rfl⟩
    apply Multiplicative.ofAdd.injective
    apply Ņ
    intro a
    have h := Ç (λ v : Ď (ϛ π) ↦ (Æ v) a)
      (b)
    exact (Ç Ľ (a.toMul.2 g w)).trans h
abbrev Ũ (π : Ė (À d) →*Q) := Ė (À d) ⧸ Ϝ π
def ᾄ (π : Ė (À d) →*Q) : Ũ π →*Q :=
  ῢ _ π (λ _ ⟨w,_,eq⟩ ↦ eq ▸ w.2)
omit [Î Q] in
lemma Â1 (π : Ė (À d) →*Q) (a : ã π) :
    ã (ᾄ π) := λ z ↦ by
  obtain ⟨x,rfl⟩ := a z
  exact ⟨ă _ x,rfl⟩
lemma ῅ (π : Ė (À d) →*Q) (a : ã π) :
    Nat.card (Ũ π)=2^(ℴ π)*Nat.card Q := by
  rw [←𝔴,Ϝ,Subgroup.index_map_subtype,ᾬ,ᾬ,
    ὧ.mpr (Â0 π),ὧ.mpr a,card_top,card_top]
  congr 1
  change Á (ϛ π)=_
  let _ : Î (ϛ π) := ŵ (λ f : ϛ π ↦ (f : _ → Ē 2)) Ἀ
  let _ := ę (ϛ π)
  have h := ἤ (K := Ē 2) (V := ϛ π)
  rw [←ĕ,ϡ] at h
  simpa [ϛ,ᾥ,ℴ] using h
omit [Î Q] in
lemma Â2 (π : Ė (À d) →*Q) : (ᾄ π).ker ≤ Ü (Ũ π) := by
  intro z c
  obtain ⟨u,rfl⟩ := đ (Ϝ π) z
  let w : π.ker := ⟨u,c⟩
  apply mem_center_iff.mpr
  intro a
  obtain ⟨v,rfl⟩ := đ (Ϝ π) a
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [←ſ]
  apply (ľ _).mpr
  let g := Ϛ π v w * w⁻¹
  refine ⟨g,?_,rfl⟩
  change ϳ π g=1
  have h : ϳ π (Ϛ π v w)=ϳ π w := by
    apply Multiplicative.ofAdd.injective
    apply Ņ
    intro b
    exact Ç Ľ (b.toMul.2 v w)
  rw [show g=Ϛ π v w*w⁻¹ from rfl,ì,Ŏ,h,ἦ]
omit [Î Q] in
lemma Â3 (π : Ė (À d) →*Q) (v : (ᾄ π).ker) : v*v=1 := by
  apply Ë
  obtain ⟨u,c⟩ := đ (Ϝ π) v.1
  have b : π u=1 := by change ᾄ π (ă (Ϝ π) u)=1;rw [c];exact v.2
  change v.1*v.1=1
  rw [←c,←ì]
  apply (ľ _).mpr
  let w : π.ker := ⟨u,b⟩
  refine ⟨w*w,?_,rfl⟩
  change ϳ π (w*w)=1
  rw [ì]
  apply Multiplicative.ofAdd.injective
  apply Ņ
  intro a
  exact (show ∀x : Ē 2,x+x=0 by decide) (ῄ π w a)
end
section
variable {d : ℕ} {Q : Ñ} [É Q]
def ϴ (π : Ė (À d) →* Q) := Nat.log 2 (Nat.card (Ì (Ũ π)))
lemma ᾅ (U : Type*) [É U] : 𝓶 U ≤ È U := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  have a (z : U) : z*z∈È U := ĉ ⟨z,rfl⟩
  have b : ⁅x,y⁆=((x*x)*((x⁻¹*y)*(x⁻¹*y)))*(y⁻¹*y⁻¹) := by rw [ἣ];group
  rw [b]
  exact ΰ _ (ΰ _ (a x) (a (x⁻¹*y))) (a y⁻¹)
lemma Ὑ (U : Type*) [É U] :
    let Y := U ⧸ Ì U
    È Y ≤ Ü Y ∧ ∀v:È Y,v*v=1 := by
  let π := ă (Ì U)
  have a := đ (Ì U)
  have b (v : È (U ⧸ Ì U)) : ∃u:È U, π u.1=v.1 := by
    obtain ⟨y,e,f⟩ := ((ĵ π a).ge v.2)
    exact ⟨⟨y,e⟩,f⟩
  constructor
  · intro v c
    obtain ⟨u,g⟩ := b ⟨v,c⟩
    apply mem_center_iff.mpr
    intro y
    obtain ⟨w,rfl⟩ := a y
    rw [←show π u.1=v from g]
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [←ſ]
    exact (ľ _).mpr (ĉ (.inr ⟨(u,w),rfl⟩))
  · intro v
    obtain ⟨u,g⟩ := b v
    apply Ë
    change v.1*v.1=1
    rw [←g,←ì]
    exact (ľ _).mpr (ĉ (.inl ⟨u,rfl⟩))
lemma ℵ [Î Q] {m : ℕ} (π : Ė (À d) →* Q) (a : ã π)
    (b : Nat.card Q=2^m) : Nat.card (Ì (Ũ π))=2^(ϴ π) := by
  have c := ῅ π a
  rw [b,←ü] at c
  let _ : Î (Ũ π) := ῤ (c ▸ ῡ (Ť _))
  obtain ⟨j,e⟩ := ((ύ c).to_subgroup (Ì (Ũ π))).exists_card_eq
  rw [ϴ,e,Nat.log_pow î]
end
section
variable {d m : ℕ} {Q : Ñ} [É Q] [Î Q]
lemma ὚ {G H : Type*} [É G] [É H] (f : G →* H) (a : ã f) :
    (Ì G).map f=Ì H := by
  apply ϧ (ἔ f a)
  have b (w : È H) : ∃u:È G,f u.1=w.1 := by
    obtain ⟨x,c,e⟩ := (ĵ f a).ge w.2
    exact ⟨⟨x,c⟩,e⟩
  apply (Į _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · obtain ⟨w,g⟩ := b u
    exact ⟨w.1*w.1,ĉ (.inl ⟨w,rfl⟩),by rw [ì,g]⟩
  · obtain ⟨v,rfl⟩ := a x
    obtain ⟨w,g⟩ := b u
    exact ⟨⁅w.1,v⁆,ĉ (.inr ⟨(w,v),rfl⟩),by rw [ſ,g]⟩
lemma ᾆ (Y : Type*) [É Y] : Ì Y ≤ È Y := by
  apply (Į _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · exact (È Y).mul_mem u.2 u.2
  · exact ᾅ Y (ῃ u.1 x).2
omit [Î Q] in
lemma Â4 (π : Ė (À d) →* Q)
    {Y : Ñ} [É Y] (k : Y →* Q) (e : Á k.ker=2)
    (f : k.ker ≤ Ü Y) (F : Ė (À d) →* Y) (j : k.comp F=π) :
    ∃ h : Ũ π →* Y,h.comp (ă (Ϝ π))=F := by
  have l (r : π.ker) : F r.1∈k.ker := j ▸ r.2
  let b : k.ker ≃* Ă := 𝕗 e (ō 2)
  let a := (Õ b).comp ((F.comp π.ker.subtype).codRestrict k.ker l)
  have n (g : Ė (À d)) (r : π.ker) : a (Ϛ π g r)=a r := by
    apply Ç b
    apply Ë
    change F (g*r.1*g⁻¹)=F r.1
    rw [ì,ì,Ŏ,mem_center_iff.mp (f (l r)) (F g),Ϧ]
  let c : ĝ π := ⟨a,n⟩
  have o : Ϝ π ≤ F.ker := by
    rintro _ ⟨r,p,rfl⟩
    exact Ç Ę (b.injective (((Ç (λ v : Ď (ϛ π) ↦ (Æ v) (ῥ c)) (p))).trans b.map_one.symm))
  exact ⟨ῢ _ F o,rfl⟩
lemma Â5 (π : Ė (À d) →* Q) (b : ã π)
    (c : Á Q=2^m) (e : ϴ π=0)
    {G : Ñ} [É G] [Î G] (j : ℕ) (l : Á G=2^(m+(j+1)))
    (f : G →* Q) (n : ã f) (o : f.ker ≤ Ì G) : False := by
  have p := (Ì (Ũ π)).eq_bot_of_card_eq
    (by rw [ℵ π b c,e,pow_zero])
  obtain ⟨Y,q,k,w,y,eq,z⟩ := 𝓹 c j l f n
  have r : Á k.ker=2 := by simpa using ὕ Ἁ z c k y
  have s := (𝓺 q w k f eq).trans ((map_mono (f := q) o).trans (ἔ q w))
  choose x hx using λ i : À d ↦ y (π (Ἷ i))
  let F := ᾟ x
  have t : k.comp F=π := ext_hom _ _ (λ i ↦ by simpa [F] using hx i)
  obtain ⟨h,α⟩ := Â4 π k r (𝓸 _ r) F t
  have u : ã h := by
    intro a
    obtain ⟨g,rfl⟩ := (𝓵 k (s.trans ((ᾆ Y).trans (ὑ z))) F (t ▸ b)) a
    exact ⟨ă _ g,Š α g⟩
  have v := ὚ h u
  rw [p,Subgroup.map_bot] at v
  simp [(ϧ (s.trans v.ge) bot_le)] at r
end
def ϵ {X : Type*} (ch : ℕ → X → Ć X) : ℕ → ℕ → X → ℕ
  | 0, _, _ => 1
  | k+1, i, x => ∑ y ∈ ch i x, ϵ ch k (i+1) y
def ϝ (U k : ℕ) := 100 * ∑ j ∈ range (min k U), j
lemma Â6 (U k : ℕ) : ϝ U (k+1) = ϝ U k + (if k < U then 100*k else 0) := by
  by_cases hk : k < U
  · simp [ϝ,hk,𝓅 hk.le,Finset.sum_range_succ,Ὠ]
  · have h := Nat.le_of_not_gt hk
    simp [ϝ,hk,´ h,´ (h.trans (ᾝ k))]
lemma Â7 (U k : ℕ) : ϝ U k ≤ 50*U*(U+1) := by
  have a : (∑ j ∈ range (min k U), j) ≤ ∑ j ∈ range U,j :=
    𝓆 (Finset.range_mono (min_le_right ..)) (by simp)
  unfold ϝ
  nlinarith [(Finset.sum_range_id_mul_two U),a,(ð U (show U-1 ≤ U+1 by omega))]
lemma Â8 {i k t α B A h : ℕ} (a : i+(k+1)=t) (b : h ≤ B+A*i) :
    h + min k α*h + (k-α)*(B+A*(t-α)) ≤ min (k+1) α*h+((k+1)-α)*(B+A*(t-α)) := by
  by_cases hl : k < α
  · rw [𝓅 hl.le,𝓅 (𝒩 hl),῟ hl.le,
      ῟ (𝒩 hl)]
    simp [𝒧,ᾓ]
  · have c := Nat.le_of_not_gt hl
    rw [´ c,´ (c.trans (ᾝ k))]
    have d := b.trans (Ὡ (ð _ (by omega : i ≤ t-α)) _)
    rw [show k+1-α=(k-α)+1 by omega, ᾠ, Ź]
    omega
lemma Â9 {X : Type*} (a : ℕ → X → Ć X) (Ĭ : ℕ → X → ℕ)
    (ź : ℕ → X → X → ℕ) (c : ℕ → X → ℕ) (t b α B A d U : ℕ)
    (e : ∀ i < t, ∀x, Ĭ i x ≤ B+A*i)
    (g : ∀ i < t, ∀x, c i x ≤ 2^(b+Ĭ i x))
    (j : ∀ i < t, ∀x, ∀ y ∈ a i x, Ĭ (i+1) y ≤ Ĭ i x+ź i x y)
    (l : ∀ i u, i+(u+1)=t → ∀x, (∑ y ∈ a i x, 2^(min u α*ź i x y)) ≤
      c i x*((d+3)*2^(if u < U then 100*u else 0))) (Ŀ : X) :
    ϵ a t 0 Ŀ ≤ (d+3)^t * 2^(t*(b+Ĭ 0 Ŀ)+(t-α)*(B+A*(t-α))+50*U*(U+1)) := by
  let C := B+A*(t-α)
  have m (k i : ℕ) (hi : i+k=t) (x : X) :
      ϵ a k i x ≤ (d+3)^k * 2^(k*b+min k α*Ĭ i x+(k-α)*C+ϝ U k) := by
    induction k generalizing i x with
    | zero => simp [ϵ,ϝ]
    | succ k ih =>
      let z := min k α
      let h := Ĭ i x
      let L := k*b+z*h+(k-α)*C+ϝ U k
      let w := if k < U then 100*k else 0
      have n : i < t := by omega
      have f (y) (hy : y ∈ a i x) : ϵ a k (i+1) y ≤
          ((d+3)^k*2^L)*2^(z*ź i x y) := by
        apply (ih (i+1) (by omega) y).trans
        rw [ϐ,←ü]
        apply ð
        apply à
        have hg' := ð z (j i n x y hy)
        change k*b+z*Ĭ (i+1) y+(k-α)*C+ϝ U k ≤ _
        dsimp [L,h]
        rw [Ὠ] at hg'
        omega
      have o := Â8 (α:=α) hi (e i n x)
      calc
        _ ≤ ∑ y ∈ a i x, ((d+3)^k*2^L)*2^(z*ź i x y) := Β f
        _ = ((d+3)^k*2^L)*(∑ y ∈ a i x, 2^(z*ź i x y)) := (ᾨ ..).symm
        _ ≤ ((d+3)^k*2^L)*(2^(b+h)*((d+3)*2^w)) := ð _ ((l i k hi x).trans (ö _ (g i n x)))
        _ = (d+3)^(k+1)*2^(L+(b+h)+w) := by rw [ϓ (d+3),ü,ü]; ring
        _ ≤ _ := by
          apply ð
          apply à
          dsimp [L,h,z,w,C]
          rw [Â6,𝒧 k b]
          omega
  apply (m t 0 (by simp) Ŀ).trans
  apply ð
  apply à
  have p := ö (Ĭ 0 Ŀ) (min_le_left t α)
  have q := Â7 U t
  dsimp [C]
  rw [Ὠ t b (Ĭ 0 Ŀ)]
  omega
section
structure Ķ (Q : Ñ) [É Q] (m : ℕ) where
  ë : FiniteGrp.{0}
  Ε : ë →* Q
  Ħ : ã Ε
  ϔ : Ε.ker ≤ Ì ë
  ĥ : ℕ
  İ : Nat.card ë=2^(m+ĥ)
  ź : ℕ
variable {Q : Ñ} [É Q] {m : ℕ}
def ἲ [Î Q] (a : Nat.card Q=2^m) : Ķ Q m :=
  ⟨ἅ Q,MonoidHom.id Q,𝔺,by
    intro g hg; exact (show g=1 from hg) ▸ (Ì Q).one_mem,0,a,0⟩
abbrev ϶ (x : Ķ Q m) :=
  {z : ä x.ë // (Ϙ z).Ĉ.ker ≤ Ì (Ϙ z).ß}
def Ϸ (x : Ķ Q m) (a : ϶ x) : Ķ Q m := by
  let c := Ϙ a.1
  have b : (x.Ε.comp c.Ĉ).ker ≤ Ì c.ß := by
    have eq := 𝒪 a.2; rw [὚ c.Ĉ c.὎] at eq
    exact (Subgroup.comap_mono (f:=c.Ĉ) x.ϔ).trans eq.le
  refine ⟨ἅ c.ß,x.Ε.comp c.Ĉ,x.Ħ.comp c.὎,b,x.ĥ+1,?_,Ι a.1⟩
  rw [show Nat.card (ἅ c.ß)=Nat.card c.ß from rfl,c.ℎ,x.İ,
    ←ᾗ,ϓ,Ĩ]
def Ł (i : ℕ) (x : Ķ Q m) : Ć (Ķ Q m) := by
  letI : Î (ä x.ë) := š _ (ĩ _)
  letI := ę (϶ x)
  exact if i=x.ĥ then univ.image (Ϸ x) else ∅
lemma ῆ {i : ℕ} {x y : Ķ Q m} : y∈Ł i x ↔ i=x.ĥ ∧ ∃a,y=Ϸ x a := by
  let : Î (ä x.ë) := š _ (ĩ _)
  let := ę (϶ x)
  by_cases h : i=x.ĥ
  · simp [Ł,h,eq_comm]
  · simp [Ł,h]
def Ὓ {X T : Type*} [ὄ T] (labels : X→T) (ch : ℕ→X→Ć X) :
    ℕ→ℕ→X→Ć T
  | 0,_,x => {labels x}
  | k+1,i,x => (ch i x).biUnion (λ y↦Ὓ labels ch k (i+1) y)
lemma Ã0 {X T : Type*} [ὄ T] (a : X→T) (b : ℕ→X→Ć X)
    (t i : ℕ) (x : X) : (Ὓ a b t i x).card ≤ ϵ b t i x := by
  induction t generalizing i x with
  | zero => simp [Ὓ,ϵ]
  | succ t ih =>
    exact Finset.card_biUnion_le.trans (Β (λ y _↦ih (i+1) y))
abbrev ℶ := Quotient (Ώ FiniteGrp.{0})
def ῇ (x : Ķ Q m) : ℶ := ᾙ _ x.ë
lemma 𝓻 [ὄ ℶ] {G : Ñ} [É G] [Î G] (t : ℕ) (x : Ķ Q m)
    (d : Nat.card G=2^(m+x.ĥ+t)) (f : G→*x.ë) (h : ã f)
    (l : f.ker ≤ Ì G) :
    ᾙ (Ώ FiniteGrp.{0}) (ἅ G) ∈ Ὓ ῇ Ł t x.ĥ x := by
  induction t generalizing G x with
  | zero =>
    let e := Ὶ f ((𝔵 f).2 ⟨h,d.trans x.İ.symm⟩)
    exact Finset.mem_singleton.mpr (𝒥 ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩)
  | succ j ih =>
    obtain ⟨Y,q,k,β,γ,δ,ε⟩ := 𝓹 x.İ j d f h
    have n : Á k.ker=2 := by simpa using ὕ Ἁ ε x.İ k γ
    have o : k.ker ≤ Ì Y :=
      (𝓺 q β k f δ).trans ((map_mono (f:=q) l).trans (ἔ q β))
    obtain ⟨ζ,η,θ⟩ := 𝓠 k γ (𝓸 _ n) n
    obtain ⟨z,ι,κ⟩ := 𝖈 ζ; let e := η.trans ι; have p (g) := (κ (η g)).trans (θ g)
    let c := Ϙ z
    have ϔ : c.Ĉ.ker ≤ Ì c.ß := by
      intro a α
      obtain ⟨b,rfl⟩ := e.surjective a
      have r := (p b).symm.trans α
      exact ἔ (Õ e) e.surjective ⟨b,o r,rfl⟩
    let a : ϶ x := ⟨z,ϔ⟩
    let y := Ϸ x a
    let g := (Õ e).comp q
    have s : g.ker ≤ Ì G := by
      intro b r;apply l
      change f b=1
      rw [←δ,MonoidHom.comp_apply]
      have u := e.injective ((show e (q b)=1 from r).trans e.map_one.symm)
      rw [u,ŏ]
    have v : Á G=2^(m+y.ĥ+j) := by
      change Á G=2^(m+(x.ĥ+1)+j)
      convert d using 2; omega
    have w := ih y v g (e.surjective.comp β) s
    exact Finset.mem_biUnion.mpr ⟨y,ῆ.mpr ⟨rfl,⟨a,rfl⟩⟩,w⟩
def ũ (Q : Ñ) [É Q] (m t : ℕ) : Set ℶ :=
  {v | ∃G : FiniteGrp.{0}, Nat.card G=2^(m+t) ∧
    (∃ f : G→*Q,ã f ∧ f.ker ≤ Ì G) ∧ ᾙ _ G=v}
lemma Ã1 [Î Q] (a : Á Q=2^m) (t : ℕ) :
    (ũ Q m t).ncard ≤ ϵ Ł t 0 (ἲ a) := by
  let v := ἲ a
  have sub : ũ Q m t ⊆ ↑(Ὓ ῇ Ł t 0 v) := by
    rintro _ ⟨G,b,⟨f,c,d⟩,rfl⟩
    exact 𝓻 t v b f c d
  exact ((𝔻 sub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)).trans
    (Ã0 ῇ Ł t 0 v)
end
section
variable {Y V : Ñ} [É Y] [É V] (p : Y →* V) (hk : p.ker = È Y)
include hk in
lemma Ã2 (a : ĝ p) :
    Ì Y ≤ a.1.ker.map p.ker.subtype := by
  apply (Į _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · let w : p.ker := ⟨u.1,by rw [hk];exact u.2⟩
    refine ⟨w*w,?_,rfl⟩
    change a.1 (w*w)=1
    rw [ì]
    exact (show ∀ t : Ă,t*t=1 by decide) _
  · let w : p.ker := ⟨u.1,by rw [hk];exact u.2⟩
    refine ⟨w*Ϛ p x w⁻¹,?_,?_⟩
    · change a.1 (_*_)=1
      rw [ì,a.2,Ŏ,ἦ]
    · change u.1*(x*u.1⁻¹*x⁻¹)=⁅u.1,x⁆
      rw [ἣ];group
def Ã3 :
    (È (Y ⧸ Ì Y) →* Ă) ≃ ĝ p := by
  let q := ă (Ì Y)
  let W := È (Y ⧸ Ì Y)
  have b : (È Y).map q=W := ĵ q (đ (Ì Y))
  let f := (q.comp p.ker.subtype).codRestrict W (λ w ↦ b ▸ (show q w.1 ∈ (È Y).map q from ⟨w.1,hk ▸ w.2,rfl⟩))
  have d : ã f := by
    intro z
    obtain ⟨w,l,h⟩ := b.ge z.2
    exact ⟨⟨w,hk ▸ l⟩,Ë h⟩
  let g (c : W →* Ă) : ĝ p := ⟨c.comp f,λ x w ↦ by
    apply Ç c
    apply Ë
    change q (x*w.1*x⁻¹)=q w.1
    have j : q x*q w.1=q w.1*q x := mem_center_iff.mp ((Ὑ Y).1 (f w).2) (q x)
    rw [ì,ì,Ŏ,j,Ϧ]⟩
  apply Equiv.ofBijective g
  constructor
  · intro u v j
    apply ώ
    intro x
    obtain ⟨y,rfl⟩ := d x
    exact Ç (λ a : ĝ p ↦ a.1 y) j
  · intro a
    have k : f.ker ≤ a.1.ker := by
      intro w l
      have h : q w.1=1 := Ç Ę (l)
      obtain ⟨v,m,e⟩ := Ã2 p hk a ((ľ _).mp h)
      exact (Ë e) ▸ m
    exact ⟨f.liftOfSurjective d ⟨a.1,k⟩,Ë (f.liftOfRightInverse_comp _ _ _)⟩
lemma Ã4 {A : Ñ} [É A] [Î A] {s : ℕ}
    (b : ∀x:A,x*x=1) (c : Nat.card A=2^s) :
    Nat.card (A →* Ă)=2^s := by
  obtain ⟨e⟩ := Ἇ b c
  let h : (å s →* Ă) ≃ û (å s) := {
    toFun f := ⟨λ x↦(f x).toAdd,λ x y↦f.map_mul x y⟩
    invFun a := { toFun := λ x↦.ofAdd (a.1 x)
                  map_one' := by change a.1 1=0;simpa using a.2 1 1
                  map_mul' := a.2 }
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Ĥ ((e.monoidHomCongrLeftEquiv.trans h).trans (Ᾱ s).toEquiv)]
  let _ : Î (ἄ Â (V s)) := ŵ ῦ Ἀ
  let _ := ę (ἄ Â (V s))
  rw [ĕ,ἤ (K:=Â),ᾥ,Ξ,ϡ]
include hk in
lemma Ã5 {s : ℕ} [Î Y] [Î V]
    (a : Nat.card (È (Y ⧸ Ì Y))=2^s) :
    finrank Â (ĺ (ĝ p))=s := by
  let _ := ę (ĺ (ĝ p))
  have h : Nat.card (ĺ (ĝ p))=2^s :=
    (Ĥ (Ã3 p hk).symm).trans
      (Ã4 (Ὑ Y).2 a)
  rw [ĕ,ἤ (K:=Â),ϡ] at h
  exact ᾖ (by decide : 2 ≤ 2) h
end
section
variable {Y V : Ñ} [É Y] [É V] (p : Y →* V)
structure 𝓼 where
  s : V → Y
  one : s 1=1
  right : ∀x,p (s x)=x
def 𝓽 (a : ã p) : 𝓼 p := by
  classical
  let s (x : V) : Y := if x=1 then 1 else (a x).choose
  refine ⟨s,ἇ rfl,λ x ↦ ?_⟩
  dsimp [s]
  split
  · rename_i hx;rw [hx,ŏ]
  · exact (a x).choose_spec
variable {p} (S : 𝓼 p)
def ἕ (y : Y) : p.ker :=
  ⟨y*(S.s (p y))⁻¹,by change p (_*_)=1;rw [ì,Ŏ,S.right,ἦ]⟩
def ϸ (x y : V) : p.ker :=
  ⟨S.s x*S.s y*(S.s (x*y))⁻¹,by change p (_*_)=1;rw [ì,ì,Ŏ,S.right,S.right,S.right,ἦ]⟩
variable (a : ĺ (ĝ p))
def ł (y : Y) : Â := (a.toMul.1 (ἕ S y)).toAdd
def ἳ (x y : V) : Â := (a.toMul.1 (ϸ S x y)).toAdd
lemma ℷ : ł S a 1=0 := by
  have h : ἕ S 1=1 := Ë (by simp [ἕ,S.one])
  simp [ł,h]
lemma 𝓾 (w : p.ker) : ł S a w.1=(a.toMul.1 w).toAdd := by
  have h : ἕ S w.1=w := Ë (by simp [ἕ,show p w.1=1 from w.2,S.one])
  simp [ł,h]
lemma Ὲ (x y : Y) :
    ł S a (x*y)=ł S a x+ł S a y+ἳ S a (p x) (p y) := by
  have eq : ἕ S (x*y)=ἕ S x * Ϛ p (S.s (p x)) (ἕ S y) *
      ϸ S (p x) (p y) := by
    apply Ë
    change x*y*(S.s (p (x*y)))⁻¹=(x*(S.s (p x))⁻¹*(S.s (p x)*(y*(S.s (p y))⁻¹)*(S.s (p x))⁻¹))*
      (S.s (p x)*S.s (p y)*(S.s (p x*p y))⁻¹)
    rw [ì];group
  rw [ł,eq,a.toMul.1.map_mul,a.toMul.1.map_mul,a.toMul.2]
  rfl
def ἴ : ÿ V :=
  ⟨⟨ἳ S a,λ x ↦ by
      have e : ϸ S 1 x=1 := Ë (by simp [ϸ,S.one])
      simp [ἳ,e],
    λ x ↦ by
      have e : ϸ S x 1=1 := Ë (by simp [ϸ,S.one])
      simp [ἳ,e]⟩,by
    funext x y z
    change ć (ἳ S a) x y z=0
    have h := Ç (ł S a) (mul_assoc (S.s x) (S.s y) (S.s z))
    simp only [Ὲ,ì,S.right] at h
    dsimp only [ć]
    linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) h⟩
def Έ : ĺ (ĝ p) →+ ä V := ⟨⟨λ a ↦ ķ (ἴ S a), Ç (ķ (p:=LinearMap.range (Ĳ V))) (show ἴ S 0=0 by rfl)⟩, λ a b  ↦ Ç (ķ (p:=LinearMap.range (Ĳ V))) (show ἴ S (a+b)=ἴ S a+ἴ S b by rfl)⟩
lemma Ã6 (a : ĺ (ĝ p)) : Έ S a ∈ Í (í p) := by
  apply (Ž _).mpr
  refine ⟨⟨ł S a,ℷ S a⟩,?_⟩
  apply Ë;apply Ë;ext x y
  change ł S a y+ł S a (x*y)+ł S a x=ἳ S a (p x) (p y)
  rw [Ὲ]
  ring_nf; simp [show (2:Â)=0 by decide]
lemma Ã7
    (b : ∀ χ : Y→*Ă,p.ker ≤ χ.ker) : õ (Έ S) := by
  apply (𝕛 _).mpr
  intro a e
  obtain ⟨t,c⟩ := (Ž _).mp (show (ķ (ἴ S a) : ä V)=0 from e)
  have ht' (x y : V) : t.1 y+t.1 (x*y)+t.1 x=ἳ S a x y :=
    Ç (λ z : ÿ V ↦ z.1.1 x y) c
  let χ : Y →* Ă := {
    toFun y := .ofAdd (ł S a y+t.1 (p y))
    map_one' := by change ł S a 1+t.1 (p 1)=0;rw [ŏ,ℷ,į];exact t.2
    map_mul' x y := by
      change ł S a (x*y)+t.1 (p (x*y))=(ł S a x+t.1 (p x))+(ł S a y+t.1 (p y))
      rw [Ὲ,ì,←ht']
      ring_nf; simp [show (2:Â)=0 by decide] }
  apply Ë;apply ώ;intro w
  have d := b χ w.2
  change ł S a w.1+t.1 (p w.1)=0 at d
  rw [𝓾,show p w.1=1 from w.2,show t.1 1=0 from t.2,ĸ] at d
  exact d
lemma Ã8 (x : ä V) (b : x ∈ Í (í p)) :
    ∃ a : ĺ (ĝ p),Έ S a=x := by
  obtain ⟨z,rfl⟩ := ĩ (Ê (Ĳ V)) x
  obtain ⟨t,f⟩ := (Ž _).mp (show (ķ (ὓ p z) : ä Y)=0 from b)
  let c := ϗ z
  have d (u v : Y) : t.1 v+t.1 (u*v)+t.1 u=c.1 (p u) (p v) :=
    Ç (λ z : ÿ Y ↦ z.1.1 u v) f
  have left (v : Y) (w : p.ker) : t.1 (w.1*v)=t.1 w.1+t.1 v := by
    have h := d w.1 v
    rw [show p w.1=1 from w.2,c.ě] at h
    linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) h
  have right (v : Y) (w : p.ker) : t.1 (v*w.1)=t.1 v+t.1 w.1 := by
    have h := d v w.1
    rw [show p w.1=1 from w.2,c.Ĵ] at h
    linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) h
  let χ : p.ker →* Ă := {
    toFun w := .ofAdd (t.1 w.1)
    map_one' := t.2
    map_mul' w v := left v.1 w }
  have e (g : Y) (w : p.ker) : χ (Ϛ p g w)=χ w := by
    have h := left g (Ϛ p g w)
    change t.1 (g*w.1*g⁻¹*g)=t.1 (g*w.1*g⁻¹)+t.1 g at h
    rw [ῷ,right g w] at h
    change t.1 (g*w.1*g⁻¹)=t.1 w.1
    linear_combination -h
  refine ⟨(ῥ (⟨χ,e⟩ : ĝ p)),(Ϡ _).mpr ?_⟩
  refine ⟨⟨λ v↦t.1 (S.s v),by change t.1 (S.s 1)=0;rw [S.one];exact t.2⟩,?_⟩
  apply Ë;apply Ë;ext u v
  have h := d (S.s u) (S.s v)
  rw [S.right,S.right] at h
  have l := left (S.s (u*v)) (ϸ S u v)
  change t.1 (S.s u*S.s v*(S.s (u*v))⁻¹*S.s (u*v))=t.1 (ϸ S u v).1+t.1 (S.s (u*v)) at l
  rw [ῷ] at l
  change t.1 (S.s v)+t.1 (S.s (u*v))+t.1 (S.s u)=t.1 (ϸ S u v).1-c.1 u v
  linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) h-l
def Ã9 (b : ã p)
    (c : ∀ χ : Y→*Ă,p.ker ≤ χ.ker) :
    ĺ (ĝ p) ≃ₗ[Â] LinearMap.ker (í p) := by
  let S := 𝓽 p b
  exact 𝒜 (((Έ S).toZModLinearMap 2).codRestrict _ (Ã6 S)) ⟨λ _ _ e ↦ Ã7 S c (Ç Ę e),
    λ y ↦ by obtain ⟨a,d⟩ := Ã8 S y.1 y.2;exact ⟨a,Ë d⟩⟩
end
abbrev þ (d : ℕ) := d + d*(d-1)/2
lemma Ϲ (d : ℕ) : 2*þ d = d^2+d := by
  cases d with
  | zero => decide
  | succ n =>
    have a : 2*((n+1)*n/2)=(n+1)*n := by
      rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
      · have h' : (n+1)*n=2*((n+1)*k) := by rw [h];ring
        rw [h',𝔾 _ (by decide)]
      · have h' : (n+1)*n=2*((k+1)*n) := by rw [h];ring
        rw [h',𝔾 _ (by decide)]
    dsimp only [þ]
    simp only [𝔿] at *
    nlinarith only [a]
lemma Ä0 {Y : Ñ} [É Y] (χ : Y→* Ă) :
    È Y≤χ.ker := by
  apply (Į _).mpr
  rintro _ ⟨u,rfl⟩
  change χ (u*u)=1
  rw [ì]
  exact (show ∀v : Ă,v*v=1 by decide) _
lemma ℸ {Y : Ñ} [É Y] [Î Y] {d s : ℕ}
    (p : Y→*å d) (a : ã p) (b : p.ker=È Y)
    (c : Nat.card (È (Y ⧸ Ì Y))=2^s) :
    finrank Â (LinearMap.range (í p))+s=d*(d+1)/2 := by
  have e := Ŷ (í p)
  have f := (Ã9 a (λ χ ↦ b ▸ Ä0 χ)).finrank_eq
  rw [Ã5 p b c] at f; change _ = ú (å d) at e; rw [←f,὿] at e
  rw [e]
  have h := Ϲ d
  dsimp [þ] at h
  have eq : d*(d+1)=d^2+d := by ring
  rw [eq,←h]
  omega
section
variable {Y : Ñ} [É Y] [Î Y]
lemma Ä1 {d n r a : ℕ} (c : Nat.card Y=2^(d+n))
    (f : Y→*å d) (e : ã f) (g : f.ker ≤ frattini Y)
    (z : ä Y) (j : 2 < r) (k : r ≤ a) (l : a ≤ d) :
    Nat.card {x : LinearMap.range (í f) // a ≤ Ι (z+x.1)} *
      ϋ a r * 2^(d.choose 2) ≤ ϋ d r *
      (Nat.card (LinearMap.range (í f))*2^(3*(d*n+(d*(d-1)/2+d)-ú Y)/(r-2))) := by
  let : Î (ä Y) := š _ (ĩ _)
  have m : finrank Â (û Y)=d :=
    (ᾂ (ὖ d) n c f e g).2.trans (ὗ d)
  let L := LinearMap.range (í f)
  let S (x : L) := LinearMap.ker (ι (z+x.1))
  have o (v : À r→û Y) (h : Ν Â v) :
      Nat.card {x : L // ∀i,v i∈S x}*2^(d.choose 2) ≤
        Nat.card L*2^(3*(d*n+(d*(d-1)/2+d)-ú Y)/(r-2)) := by
    let A := span Â (Set.range v)
    have p : finrank Â A=r := by unfold A;rw [finrank_span_eq_card h,Ἴ]
    let q (x : {x : L // ∀i,v i∈S x}) :
        {x : L // ∀b : A,ħ b.1 (z+x.1)=0} :=
      ⟨x.1,λ b↦by
        have sub : A ≤ S x.1 := ὀ.mpr (λ y ⟨i,s⟩↦s ▸ x.2 i)
        exact sub b.2⟩
    have s : õ q := λ _ _ u↦Ë (Ç (λ w : {x : L // ∀b : A,ħ b.1 (z+x.1)=0}=>w.1) u)
    exact (ö _ (Đ q s)).trans
      (À3 c f e g A p z j)
  have t := 𝓴 S k (l.trans_eq m.symm) o
  rw [m] at t
  exact t
lemma Ä2 (d r : ℕ) : ϋ d r ≤ 2^(d*r) := by
  have h := ᾧ (s:=(univ : Ć (À r)))
    (f:=λ i↦2^d-2^i.1) (g:=λ _↦2^d) (λ i _↦ᾜ _ _)
  simpa [ϋ,Ο] using h
lemma Ä3 {c z a d r M k : ℕ} (b : r ≤ a) (e : a ≤ d)
    (h : c*ϋ a r*M ≤ ϋ d r*(z*2^k)) :
    c*M ≤ z*2^(2+r*(d-a)+k) := by
  have f := ð 4 (h.trans (ö _ (Ä2 d r)))
  have eq : d*r=a*r+r*(d-a) := by
    nlinarith [Ç (λ t↦t*r) (ἡ e)]
  rw [eq,ü] at f
  apply ϣ (c:=2^(a*r)) _ (Ť _)
  rw [ü,ü]
  nlinarith [(ö (c*M) (À6 a r b)),f]
lemma Ä4 {d n r a : ℕ} (b : Á Y=2^(d+n))
    (f : Y→*å d) (c : ã f) (e : f.ker ≤ Ð Y)
    (g : 2 < r) (h : r ≤ a) (j : a ≤ d) :
    Á {x : ä Y // x∉Ê (í f) ∧ a ≤ Ι x} * 2^(d.choose 2) ≤
      Á {x : ä Y // x∉Ê (í f)} *
        2^(2+r*(d-a)+3*(d*n+(d*(d-1)/2+d)-ú Y)/(r-2)) := by
  let : Î (ä Y) := š _ (ĩ _)
  exact 𝓲 _ (a ≤ Ι ·) _ _ (λ z↦
    Ä3 h j (Ä1 b f c e z g h j))
end
section
variable {Q : Ñ} [É Q] {m d s : ℕ}
lemma Ä5 (x : Ķ Q m) (a : Ì Q=⊥) :
    Nonempty ((x.ë ⧸ Ì x.ë) ≃* Q) := by
  have b : Ì x.ë ≤ x.Ε.ker := by
    intro u c
    have h := ἔ x.Ε x.Ħ ⟨u,c,rfl⟩
    rw [a] at h; exact h
  exact ⟨(𝕀 (ϧ b x.ϔ)).trans
    (𝕁 x.Ε x.Ħ)⟩
lemma 𝓿 (x : Ķ Q m) (a : Ì Q=⊥) (c : Nat.card (È Q)=2^s) :
    Nat.card (È (x.ë ⧸ Ì x.ë))=2^s := by
  obtain ⟨e⟩ := Ä5 x a
  have b := Ĥ (e.subgroupMap (È _)).toEquiv
  change Á (È _) = Á ((È _).map (Õ e)) at b
  rw [ĵ (Õ e) e.surjective] at b
  exact b.trans c
def Ū (p : Q →* å d) (x : Ķ Q m) := p.comp x.Ε
lemma ᾇ (p : Q →* å d) (a : p.ker=È Q) (x : Ķ Q m) :
    (Ū p x).ker=È x.ë := by
  have eq := 𝒪 (x.ϔ.trans (ᾆ x.ë))
  rwa [ĵ x.Ε x.Ħ,←a] at eq
instance finite_h₂ (G : Type*) [É G] [Î G] : Î (ä G) :=
  š _ (ĩ _)
lemma 𝔀 (i : ℕ) (x : Ķ Q m) (P : ä x.ë→Prop) (b : Ķ Q m→Prop)
    [DecidablePred b] (h : ∀z : ϶ x,b (Ϸ x z)→P z.1) :
    ((Ł i x).filter b).card ≤ Á {z : ä x.ë // P z} := by
  let S := (Ł i x).filter b
  have c (y : S) : ∃ a : ϶ x, y.1=Ϸ x a :=
    (ῆ.mp (mem_filter.mp y.2).1).2
  let a (y : S) := (c y).choose
  have ha (y : S) : y.1=Ϸ x (a y) := (c y).choose_spec
  let e (y : S) : {z : ä x.ë // P z} :=
    ⟨(a y).1,h _ ((ha y) ▸ (mem_filter.mp y.2).2)⟩
  have f : õ e := by
    intro y w eq
    have eq' : a y=a w := Ë (Ç (λ z : {z : ä x.ë // P z}↦z.1) eq)
    exact Ë ((ha y).trans ((Ç (Ϸ x) eq').trans (ha w).symm))
  simpa only [Ἶ,S] using Đ e f
lemma Ä6 (i : ℕ) (x : Ķ Q m) : (Ł i x).card ≤ 2^(ú x.ë) := by
  simpa [
    natCard_eq_pow_finrank (K:=Â) (V:=ä x.ë),ō,ú] using (𝔀 i x (λ _↦True) (λ _↦True) (λ _ _↦trivial))
lemma ℹ {G : Type*} [É G] (z : ä G) : ϖ (Ϙ z)=z :=
  (ĩ (LinearMap.range (Ĳ G)) z).choose_spec
lemma Ä7 (i : ℕ) {x y : Ķ Q (d+s)} (a : y∈Ł i x)
    (p : Q→*å d) (b : ã p) (c : p.ker=È Q) :
    y.ź ≤ d := by
  obtain ⟨_,z,rfl⟩ := ῆ.mp a
  have e : Nat.card x.ë=2^(d+(s+x.ĥ)) := by rw [x.İ,ᾗ]
  have f := (ᾂ (ὖ d) (s+x.ĥ) e (Ū p x) (b.comp x.Ħ)
    ((ᾇ p c x).le.trans (ὑ e))).2.trans (ὗ d)
  exact (Ὥ _).trans_eq f
def Ĭ (b i : ℕ) (x : Ķ Q m) := if i=x.ĥ then ú x.ë-b else 0
lemma Ä8 {b i : ℕ} {x y : Ķ Q m} (e : y∈Ł i x) (f : ∀a : ϶ x, a.1≠0) :
    Ĭ b (i+1) y ≤ Ĭ b i x+y.ź := by
  obtain ⟨rfl,z,rfl⟩ := ῆ.mp e
  let c := Ϙ z.1
  have g := (𝓛 c (𝖆 _ ((ℹ z.1) ▸ f z))).1
  rw [←À7,ℹ] at g
  have h := 𝕺 c
  have j : (Ϸ x z).ĥ=x.ĥ+1 := rfl
  simp only [Ĭ,j,if_true]; change ú c.ß-b ≤ ú x.ë-b+Ι z.1; omega
end
section
variable {Y V : Ñ} [É Y] [É V] (p : Y→*V) (c : ø Y)
lemma 𝔁 : ϖ c ∈ Ê (í p) ↔
    ∃ b : ø V, ∃ f : c.ß →* b.ß, b.Ĉ.comp f=p.comp c.Ĉ ∧
      f á=á := by
  constructor
  · rintro ⟨x,n⟩
    obtain ⟨z,rfl⟩ := ĩ (Ê (Ĳ V)) x
    let b := ϗ z
    obtain ⟨t,r⟩ := (Ϡ _).mp (show (ķ (ὓ p z) : ä Y)=ķ c.asCycle from n)
    have d (x y : Y) : t.1 y+t.1 (x*y)+t.1 x=b.1 (p x) (p y)-c.1 x y :=
      Ç (λ a : ÿ Y ↦ a.1.1 x y) r
    let f : c.ß →* b.ß := {
      toFun v := (p v.1,v.2+t.1 v.1)
      map_one' := Ġ p.map_one (by change 0+t.1 1=0;rw [į];exact t.2)
      map_mul' x y := Ġ (p.map_mul x.1 y.1) (by
        change x.2+y.2+c.1 x.1 y.1+t.1 (x.1*y.1)=(x.2+t.1 x.1)+(y.2+t.1 y.1)+b.1 (p x.1) (p y.1)
        linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) d x.1 y.1) }
    exact ⟨b,f,rfl,Ġ p.map_one (by change 1+t.1 1=1;rw [show t.1 1=0 from t.2,ĸ])⟩
  · rintro ⟨b,f,o,q⟩
    have e (v : c.ß) : (f v).1=p v.1 := Š o v
    let g (x : Y) : c.ß := (x,0)
    let j : c.ß := á
    let t (x : Y) := (f (g x)).2
    have k : t 1=0 := Ç (λ z : b.ß ↦ z.2) f.map_one
    have l (v : Y) (i : Â) : (f ((v,i) : c.ß)).2=t v+i := by
      rcases Ő i with rfl|rfl
      · exact (add_zero _).symm
      · have m : ((v,1) : c.ß)=g v*j := by
          change (v,1)=c.prod (v,0) (1,1)
          simp [prod,c.Ĵ]
        rw [m,f.map_mul,show f j=á from q]
        change (f (g v)).2+1+b.1 (f (g v)).1 1=t v+1
        rw [b.Ĵ,ĸ]
    refine ⟨ϖ b,(Ϡ _).mpr ?_⟩
    refine ⟨⟨t,k⟩,?_⟩
    apply Ë;apply Ë;ext u v
    have h := Ç (λ z : b.ß↦z.2) (f.map_mul (g u) (g v))
    change (f ((u*v,0+0+c.1 u v):c.ß)).2=(f (g u)).2+(f (g v)).2+b.1 (f (g u)).1 (f (g v)).1 at h
    rw [į,į,l,e (g u),e (g v)] at h
    change t (u*v)+c.1 u v=t u+t v+b.1 (p u) (p v) at h
    change t v+t (u*v)+t u=b.1 (p u) (p v)-c.1 u v
    linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) h
lemma 𝔂 {X : Ñ} [É X] (b : ø X) (k : b.Ĉ.ker) :
    k.1*k.1=1 := by
  rcases k with ⟨⟨x,i⟩,h⟩
  change x=1 at h
  subst x
  change b.prod (1,i) (1,i)=(1,0)
  simp [prod,b.ě,ý]
lemma Ä9 {X : Ñ} [É X] (b : ø X) :
    (á : b.ß) ∈ b.Ĉ.ker := rfl
lemma Å0 {X E : Ñ} [É X] [É E]
    (b : ø X) (f : E →* b.ß) (a : ∀x:X,x*x=1) :
    Ì E ≤ f.ker := by
  have d : È E ≤ (b.Ĉ.comp f).ker := by
    apply (Į _).mpr
    rintro _ ⟨y,rfl⟩
    change (b.Ĉ.comp f) (y*y)=1
    rw [ì];exact a _
  apply (Į _).mpr
  rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
  · change f (w.1*w.1)=1
    rw [f.map_mul]
    exact 𝔂 b ⟨f w.1,d w.2⟩
  · change f ⁅w.1,x⁆=1
    rw [ſ,commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp (b.ᾲ (d w.2)) (f x)).symm
lemma Å1 (d : ã p)
    (a : ĝ (p.comp c.Ĉ))
    (e : (a.1 ⟨á,show p 1=1 from map_one p⟩).toAdd=1) :
    ϖ c ∈ Ê (í p) := by
  let g := p.comp c.Ĉ
  let S := 𝓽 g (d.comp c.὎)
  let A := ῥ a
  let b := ϗ (ἴ S A)
  let f : c.ß →* b.ß := {
    toFun x := (g x,ł S A x)
    map_one' := Ġ g.map_one (ℷ S A)
    map_mul' x y := Ġ (g.map_mul x y) (Ὲ S A x y) }
  apply (𝔁 p c).mpr
  refine ⟨b,f,rfl,Ġ (map_one p) ?_⟩
  exact (𝓾 S A ⟨á,show p 1=1 from map_one p⟩).trans e
end
section
lemma Å2 {A : Ñ} [É A] [Î A]
    (a : ∀x:A,x*x=1) (w : A) (b : w≠1) :
    ∃ χ : A →* Ă,(χ w).toAdd=1 := by
  have c : IsPGroup 2 A := λ u ↦ ⟨1,by simpa [῵,Ů] using a u⟩
  obtain ⟨s,e⟩ := c.exists_card_eq
  obtain ⟨i⟩ := Ἇ a e
  have d : ∃ j, (i w).toAdd j≠0 := by
    by_contra! h
    exact b (i.injective ((funext h).trans i.map_one.symm))
  obtain ⟨j,f⟩ := d
  let χ : A →* Ă :=
    (show Ď (V s) →* Ă from
      { toFun := λ x↦.ofAdd ((Æ x) j)
        map_one' := rfl
        map_mul' _ _ := rfl }).comp (Õ i)
  exact ⟨χ,(Ő _).resolve_left f⟩
variable {E Y V : Ñ} [É E] [É Y] [É V]
lemma Å3 (f : E→*Y) (a : ã f)
    (b : f.ker ≤ Ü E) (c : ∀x:f.ker,x.1*x.1=1)
    (w : E) (d : f w∈È Y) :
    let q := ă (Ì E)
    q w∈Ü (E ⧸ Ì E) ∧ q w*q w=1 := by
  let q := ă (Ì E)
  have g := đ (Ì E)
  obtain ⟨v,n,e⟩ := (ĵ f a).ge d
  let k : f.ker := ⟨v⁻¹*w,by change f (_*_)=1;rw [ì,Ŏ,e,ᾯ]⟩
  have eq : w=v*k.1 := by simp [k]
  have h := (Ὑ E).1
    ((ĵ q g).le ⟨v,n,rfl⟩)
  have j : q v*q v=1 := Ç Ę ((Ὑ E).2
    ⟨q v,(ĵ q g).le ⟨v,n,rfl⟩⟩)
  have l : q k.1∈Ü (E ⧸ Ì E) := by
    apply mem_center_iff.mpr
    intro z
    obtain ⟨x,rfl⟩ := g z
    rw [←ì,←ì,mem_center_iff.mp (b k.2) x]
  have m : q k.1*q k.1=1 := (q.map_mul ..).symm.trans (by rw [c k,ŏ])
  change q w∈_ ∧ q w*q w=1
  rw [eq,q.map_mul]
  refine ⟨(Ü _).mul_mem h l,?_⟩
  have hcomm : ŷ (q v) (q k.1) := (mem_center_iff.mp h _).symm
  calc
    q v * q k.1 * (q v * q k.1) = (q v*q k.1)^2 := (Ů _).symm
    _ = q v ^ 2*q k.1^2 := hcomm.mul_pow 2
    _ = 1 := by rw [Ů,Ů,j,m,Ź]
lemma Å4 [Î E] (p : Y→*V) (b : p.ker=È Y)
    (f : E→*Y) (c : ã f) (d : f.ker ≤ Ü E)
    (j : ∀x:f.ker,x.1*x.1=1) (z : f.ker) (k : z.1∉Ì E) :
    ∃ a : ĝ (p.comp f),(a.1 ⟨z.1,by change p (f z.1)=1;rw [show f z.1=1 from z.2,ŏ]⟩).toAdd=1 := by
  let q := ă (Ì E)
  let g := p.comp f
  let W := g.ker.map q
  let h := (q.comp g.ker.subtype).codRestrict W (λ x↦⟨x.1,x.2,rfl⟩)
  have l (w : g.ker) := Å3 f c d j w.1 (b ▸ (w.2))
  have m (v : W) : v*v=1 := by
    obtain ⟨w,s,e⟩ := v.2
    apply Ë
    change v.1*v.1=1
    rw [←e]
    exact (l ⟨w,s⟩).2
  let n : g.ker := ⟨z.1,by change p (f z.1)=1;rw [show f z.1=1 from z.2,ŏ]⟩
  have o : h n≠1 := by
    intro r;apply k
    exact (ľ _).mp (Ç Ę r)
  obtain ⟨χ,t⟩ := Å2 m (h n) o
  refine ⟨⟨(χ.comp h),?_⟩,t⟩
  intro x w
  apply Ç χ
  apply Ë
  change q (x*w.1*x⁻¹)=q w.1
  rw [ì,ì,Ŏ,mem_center_iff.mp (l w).1 (q x),Ϧ]
end
lemma ℺ {Y : Ñ} [É Y] [Î Y] {d : ℕ} (p : Y→*å d)
    (g : ã p) (j : p.ker=È Y) (c : ø Y) :
    (á : c.ß) ∈ Ì c.ß ↔ ϖ c ∉ Ê (í p) := by
  constructor
  · intro k h
    obtain ⟨b,f,_,l⟩ := (𝔁 p c).mp h
    have e : f (á : c.ß)=1 := Å0 b f (λ x ↦ show (Æ x)+(Æ x)=0 from Χ _) k
    rw [l] at e; exact (by decide : (1:Â)≠0) (Ç (λ w : b.ß ↦ w.2) e)
  · intro h; by_contra k
    obtain ⟨a,m⟩ := Å4 p j c.Ĉ c.὎ c.ᾲ (𝔂 c) ⟨á,Ä9 c⟩ k
    exact h (Å1 p c g a m)
def tail {X : Type*} (S : Ć X) (a : X → ℕ) (j : ℕ) := (S.filter (λ x ↦ j ≤ a x)).card
lemma Å5 {X : Type*} (e : ℕ → X → Ć X) (h : ℕ → X → ℕ)
    (a : ℕ → X → X → ℕ) (K : ℕ → X → ℕ) {d s t b Δ : ℕ}
    (l : 10000 ≤ d) (m : s ≤ d) (n : 1000*Δ ≤ d+1000) (o : 2*(s+t) ≤ d+2*Δ+1)
    (p : ∀ i < t, ∀x, h i x ≤ (2*s+1)*s+2*s*i)
    (q : ∀ i < t, ∀x, (e i x).card ≤ 2^(b+h i x))
    (α : ∀ i < t, ∀x, ∀y∈e i x, h (i+1) y ≤ h i x + a i x y)
    (β : ∀ i < t, ∀x, ∀y∈e i x, a i x y ≤ d)
    (γ : ∀ i < t, ∀x, K i x ≤ d*(s+i)+s)
    (δ : ∀ i < t, ∀x, tail (e i x) (a i x) 1*2^((d-1)*(d-2)/2) ≤ 2^(b+h i x)*2^(d+K i x))
    (ε : ∀ i < t, ∀x, ∀r j : ℕ, 3 ≤ r → r ≤ j → j ≤ d →
      tail (e i x) (a i x) j*2^(d*(d-1)/2) ≤ 2^(b+h i x)*2^(3+r*(d-j)+3*K i x/(r-2)))
    (Ŀ : X) :
    let w := t-(d/2-1000); let U := 2*Δ+12
    ϵ e t 0 Ŀ ≤ (d+3)^t * 2^(t*(b+h 0 Ŀ)+(2*s+1)*w*(s+w)+50*U*(U+1)) := by
  have ζ (i u) (hi : i+(u+1)=t) (x : X) :
      (∑ y ∈ e i x,2^(min u (d/2-1000)*a i x y)) ≤ 2^(b+h i x)*((d+3)*2^(if u < 2*Δ+12 then 100*u else 0)) := by
    have η : i < t := by omega
    let S := e i x; let f := a i x; let M := 2^(b+h i x); let θ := K i x
    have hK' : θ ≤ d*(s+i)+s := γ i η x
    have ι : 5*θ ≤ 3*d^2 := by
      have κ : 2*(s+i) ≤ d+2*Δ+1 := by omega
      nlinarith [ð d κ, ð d n, hK', m, ð d l]
    have ν (j r : ℕ) (hjr : r ≤ j) : (S.filter (λ y ↦ f y = j)).card ≤ tail S f r :=
      ᾮ λ y P ↦ mem_filter.mpr ⟨(mem_filter.mp P).1, (mem_filter.mp P).2 ▸ hjr⟩
    have ξ {j r k E pay : ℕ} (hjr : r ≤ j) (hk : k+pay ≤ E) (htt : tail S f r * 2^E ≤ M*2^pay) :
        (S.filter (λ y ↦ f y = j)).card * 2^k ≤ M := by
      apply ϣ (c := 2^pay) _ (by positivity)
      rw [ϐ,←ü]; exact (Ī (ν j r hjr) (à hk)).trans htt
    let z := min u (d/2-1000); let ρ := if u < 2*Δ+12 then 100*u else 0
    have σ : z ≤ u := min_le_left ..; have τ : z ≤ d/2-1000 := min_le_right ..
    have υ : d-1+1 = d := by omega
    have φ (j : ℕ) (Q : j ≤ d) : (S.filter (λ y ↦ f y = j)).card * 2^(z*j) ≤ M * 2^ρ := by
      by_cases hnear : u < 2*Δ+12
      · change _ ≤ M*2^(if _ then _ else _); rw [ἇ hnear]
        by_cases hj100 : 100 ≤ j
        · have χ : z*j + (3+100*(d-100)+3*θ/98) ≤ d*(d-1)/2 := by
            have ψ : 20*u ≤ 9*d := by omega
            have ω : 20*(z*j) ≤ 9*d^2 := by nlinarith [Ī σ Q, ö d ψ]
            have A := 𝕂 (3*θ) 98
            apply (Ἵ ê).mpr
            nlinarith [ω, A, Ç (d*·) υ, ð d l, ᾜ d 100, ι, l]
          exact (ξ hj100 χ (ε i η x 100 100 (by decide) le_rfl (by omega))).trans (ῧ _ (by positivity))
        · exact Ī ((𝕃 _ _).trans (q i η x))
            (à (by rw [Ĩ 100]; exact Ī σ (by omega)))
      · change _ ≤ M*2^(if _ then _ else _); rw [Ὧ hnear,pow_zero,Nat.mul_one]
        by_cases hj0 : j = 0
        · simpa [hj0] using (𝕃 S (λ y ↦ f y = 0)).trans (q i η x)
        by_cases hmid : d/100 ≤ j
        · have B : z*j + (3+(d/100)*(d-j)+3*θ/(d/100-2)) ≤ d*(d-1)/2 := by
            have C : 3*θ/(d/100-2) ≤ 400*d := by
              let r := d/100-2; let v := 3*θ/r
              have D : d ≤ 200*r := by dsimp [r]; omega
              exact 𝕄 (by nlinarith [ι, ö v D, ð 200 (𝕂 (3*θ) r), Ÿ (d^2)]) (by omega)
            have F : (d/2-1000)*j+(d/2-1000)*(d-j) = (d/2-1000)*d := by rw [←Ὠ,Nat.add_sub_of_le Q]
            apply (Ἵ ê).mpr
            nlinarith [ö j τ, ö (d-j) (show d/100 ≤ d/2-1000 by omega), F, C, ð d (show (d/2-1000)*2+2000 ≤ d by omega), Ç (d*·) υ, l]
          exact ξ le_rfl B (ε i η x (d/100) j (by omega) hmid Q)
        · have G : z*j + (d+θ) ≤ (d-1)*(d-2)/2 := by
            have H : d = (d-2)+2 := by omega
            have J : d-1 = (d-2)+1 := by omega
            have κ := ð d (show 2*(s+i)+2*u+1 ≤ d+2*Δ by omega)
            have D := ð d (show 2*Δ+12 ≤ u by omega)
            have L := ð u (show 2*(d/100) ≤ d by omega)
            have ω := Ī σ (show j ≤ d/100 by omega)
            apply (Ἵ ê).mpr; rw [J]
            nlinarith [κ,D,L,ω,hK',m,H,Ç (λ v : ℕ ↦ v*v) H,Ÿ d]
          exact ξ (by omega) G (δ i η x)
    have N : ∀ y ∈ S, f y ∈ range (d+1) := λ y P ↦ mem_range.mpr (𝕅 (β i η x y P))
    change (∑ y ∈ S, 2^(z*f y)) ≤ M*((d+3)*2^ρ)
    rw [←Finset.sum_fiberwise_of_maps_to' N (λ j ↦ 2^(z*j))]
    exact ((Β (g := λ _ ↦ M*2^ρ) λ j Q ↦ by simpa using φ j (Nat.le_of_lt_succ (mem_range.mp Q))).trans_eq (by simp)).trans
      ((ö (M*2^ρ) (by omega : d+1 ≤ d+3)).trans_eq (by ring))
  dsimp only
  apply (Â9 e h a (λ i x ↦ 2^(b+h i x)) t b (d/2-1000) ((2*s+1)*s) (2*s) d (2*Δ+12)
    p (λ _ _ _ ↦ le_refl _) α ζ Ŀ).trans
  apply ð; apply à
  let w := t-(d/2-1000)
  have O : w*((2*s+1)*s+2*s*w) ≤ (2*s+1)*w*(s+w) := by nlinarith only [Ÿ (w^2)]
  exact Ῠ (Ὡ O _) _
section
structure ἵ (d s : ℕ) where
  ë : FiniteGrp.{0}
  İ : Nat.card ë=2^(d+s)
  Ň : ë →* å d
  Ħ : ã Ň
  Ὀ : Ň.ker=È ë
  ᾰ : Ì ë=⊥
  ϫ : Nat.card (È ë)=2^s
variable {d s : ℕ} (R : ἵ d s)
abbrev Κ := Ķ R.ë (d+s)
abbrev Ļ (d s : ℕ) := d*(d+1)/2-s
lemma ℻ (d : ℕ) : d*(d-1)/2+d=d*(d+1)/2 := by
  have h := Ϲ d
  dsimp [þ] at h
  rw [show d*(d+1)=d^2+d by ring,←h]
  omega
lemma Å6 (x : Κ R) :
    finrank Â (LinearMap.range (í (Ū R.Ň x)))=Ļ d s := by
  have h := ℸ (Ū R.Ň x) (R.Ħ.comp x.Ħ) (ᾇ R.Ň R.Ὀ x) (𝓿 x R.ᾰ R.ϫ)
  dsimp [Ļ];omega
lemma 𝔃 (x : Κ R) : Ļ d s ≤ ú x.ë := by
  rw [←Å6 R x]
  exact Ὥ _
lemma ℼ (x : Κ R) : Ļ d s+Ĭ (Ļ d s) x.ĥ x=ú x.ë := by
  simp [Ĭ]
  have h := 𝔃 R x
  omega
lemma 𝔄 (x : Κ R) (a : ϶ x) :
    a.1∉Ê (í (Ū R.Ň x)) := by
  rw [←ℹ a.1]
  exact (℺ (Ū R.Ň x) (R.Ħ.comp x.Ħ) (ᾇ _ R.Ὀ x) _).mp (a.2 rfl)
def Ż (i : ℕ) (x : Κ R) := if i=x.ĥ then d*(s+i)+(d*(d-1)/2+d)-ú x.ë else 0
lemma Å7 (i : ℕ) (x : Κ R) : Ż R i x ≤ d*(s+i)+s := by
  by_cases h : i=x.ĥ
  · rw [Ż,ἇ h,℻]
    have a := 𝔃 R x
    dsimp [Ļ] at a
    omega
  · simp [Ż,h]
lemma 𝔅 {i : ℕ} (x : Κ R) (P : ä x.ë→Prop)
    (b : Κ R→Prop) [DecidablePred b]
    (c : ∀a : ϶ x,b (Ϸ x a)→P a.1) {n k : ℕ}
    (e : Á {z:ä x.ë // z∉Ê (í (Ū R.Ň x)) ∧ P z}*n ≤
      Á {z:ä x.ë // z∉Ê (í (Ū R.Ň x))}*k) :
    ((Ł i x).filter b).card*n ≤ 2^(ú x.ë)*k := by
  have h := 𝔀 i x (λ z↦z∉Ê (í (Ū R.Ň x)) ∧ P z) b (λ a h↦And.intro (𝔄 R x a) (c a h))
  apply ((ö n h).trans e).trans
  apply ö k
  have f := Đ
    (Ę : {z:ä x.ë // z∉Ê (í (Ū R.Ň x))}→ä x.ë)
    Subtype.val_injective
  rwa [natCard_eq_pow_finrank (K:=Â) (V:=ä x.ë),ō] at f
lemma ℽ (x : Κ R) : Nat.card x.ë=2^(d+(s+x.ĥ)) := by
  rw [x.İ,ᾗ]
lemma 𝔆 (x : Κ R) : (Ū R.Ň x).ker ≤ Ð x.ë :=
  (ᾇ _ R.Ὀ x).le.trans (ὑ (ℽ R x))
lemma Å8 {i r j : ℕ} (x : Κ R) (a : 3 ≤ r) (b : r ≤ j) (c : j ≤ d) :
    tail (Ł i x) Ķ.ź j * 2^(d*(d-1)/2) ≤
      2^(Ļ d s+Ĭ (Ļ d s) i x)*2^(3+r*(d-j)+3*Ż R i x/(r-2)) := by
  by_cases hi : i=x.ĥ
  · subst i
    have e := Ä4 (ℽ R x) (Ū R.Ň x) (R.Ħ.comp x.Ħ) (𝔆 R x)
      (by omega : 2 < r) b c
    rw [Nat.choose_two_right] at e
    have h := 𝔅 R (i:=x.ĥ) x (λ z↦j ≤ Ι z) (λ v↦j ≤ v.ź) (λ _ h↦h) e
    rw [ℼ,Ż,ἇ rfl]
    exact h.trans (ð _ (à (by omega)))
  · simp [tail,Ł,hi]
lemma Å9 {i : ℕ} (x : Κ R) (a : 1 ≤ d) :
    tail (Ł i x) Ķ.ź 1 * 2^((d-1)*(d-2)/2) ≤
      2^(Ļ d s+Ĭ (Ļ d s) i x)*2^(d+Ż R i x) := by
  by_cases hi : i=x.ĥ
  · subst i
    let L := Ê (í (Ū R.Ň x))
    let D := d*(d-1)/2
    have b : Á {z : ä x.ë // z∉L ∧ 0 < Ι z}*2^(D+d) ≤
        Á {z : ä x.ë // z∉L}*2^(d+(d*(s+x.ĥ)+(D+d)-ú x.ë)) := by
      apply 𝓲
      intro z
      have h := À8 (ℽ R x) (Ū R.Ň x) (R.Ħ.comp x.Ħ) (𝔆 R x) a z
      apply h.trans
      rw [ü]
      exact (ö _ (ᾜ ..)).trans_eq (by ring)
    have c : (d-1)*(d-2)/2 ≤ D+d := (Nat.div_le_div_right (Ī (ᾜ ..) (by omega))).trans (𝒬 ..)
    rw [ℼ,Ż,ἇ rfl]
    exact (ð _ (à c)).trans (𝔅 R (i:=x.ĥ) x (λ z↦0 < Ι z) (λ v↦1 ≤ v.ź) (λ _ h↦h) b)
  · simp [tail,Ł,hi]
end
lemma ᾈ {G H : Type*} [É G] [É H] (f : G→*H) :
    (È G).map f ≤ È H := by
  rw [È,Ἢ,Į]
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact (map_mul f x x).symm ▸ ĉ ⟨f x,rfl⟩
lemma ℾ {G H : Type*} [É G] [É H] (f : G→*H) :
    (Ì G).map f ≤ Ì H := by
  rw [Ì,Ἢ,Į]
  have a (x : È G) : f x.1∈È H := ᾈ f ⟨x.1,x.2,rfl⟩
  rintro _ ⟨_,(⟨x,rfl⟩|⟨⟨x,y⟩,rfl⟩),rfl⟩
  · rw [ì];exact ĉ (.inl ⟨⟨_,a x⟩,rfl⟩)
  · rw [ſ];exact ĉ (.inr ⟨(⟨_,a x⟩,f y),rfl⟩)
lemma Ç0 (G : Type*) [É G] : (È G).Characteristic :=
  𝔹.mpr (λ e↦ᾈ (Õ e))
lemma 𝔇 {G : Type*} [É G] (H : ŗ G) (h : È G ≤ H) :
    H.Normal := by
  constructor
  intro x a g
  have e : g*x*g⁻¹=⁅g,x⁆*x := by rw [ἣ];group
  exact e ▸ H.mul_mem (h (ᾅ G (ῃ g x).2)) a
lemma Ç1 {G : Ñ} [É G] [Î G] {m : ℕ}
    (a : Nat.card G=2^m) (h : È G ≤ Ì G) : È G=⊥ := by
  induction m generalizing G with
  | zero =>
    have b := a
    have c : Subsingleton G := (Nat.card_eq_one_iff_unique.mp b).1
    exact eq_bot_iff.mpr (λ x _↦ὦ.mpr (c.elim x 1))
  | succ m ih =>
    obtain ⟨u,_,l,n⟩ := ℯ Ἁ (ύ a) ⊤
      (by rw [card_top,a];exact ῼ _ (𝒦 _))
    let N := Ϩ u
    let _ : N.Normal := ℭ u l
    let q := ă N
    have d := đ N
    have e : È (G ⧸ N) ≤ Ì (G ⧸ N) := by
      rw [←ĵ q d,←὚ q d]
      exact map_mono h
    have f := ih (℮ ê n a) e
    have g : È G ≤ N := (ţ N) ▸
      (Ῡ _).mp ((ĵ q d).trans f)
    have j : Nat.card N=2 := (ᾛ u).trans n
    have k : N ≤ center G := ᾚ.mpr l
    have æ (x : N) : x*x=1 := by
      simpa [j,Ů] using (pow_card_eq_one' (x:=x))
    have z := Á8 a (by rw [ϕ a];exact g.trans k)
      (λ x↦by
        have b := g ((ϕ a).le x.2)
        exact Ë (Ç (λ z : N↦z.1) (æ ⟨x.1,b⟩)))
    exact eq_bot_iff.mpr (h.trans z.le)
lemma 𝔈 {G : Ñ} [É G] [Î G] {m : ℕ} (a : Á G=2^m)
    (H : ŗ G) (b : È G ≤ H)
    (c : È G≤(È H).map (Ö H) ⊔ Ì G) :
    (È H).map (Ö H)=È G := by
  let := 𝔇 H b
  let := Ç0 H
  let K := (È H).map (Ö H)
  let q := ă K
  have d := đ K
  have e := (Ῡ _).mpr (ţ K).ge
  have le := map_mono (f:=q) c
  rw [ĵ q d,Subgroup.map_sup,e,bot_sup_eq,὚ q d] at le
  obtain ⟨n,h⟩ := ((ύ a).to_quotient K).exists_card_eq
  have g : È G ≤ q.ker := (Ῡ _).mp ((ĵ q d).trans (Ç1 h le))
  exact ϧ (ᾈ (Ö H)) (g.trans (ţ K).le)
lemma 𝔉 {G : Type*} [É G] (H : ŗ G) (a : È G ≤ H)
    (b : (È H).map (Ö H)=È G) :
    (Ì H).map (Ö H)=Ì G := by
  let := 𝔇 H a
  let K := (Ì H).map (Ö H)
  let q := ă K
  let h := q.comp (Ö H)
  have c (x : H) (hx : x∈Ì H) : h x=1 := (ľ _).mpr ⟨x,hx,rfl⟩
  have Ἦ (x : È H) : h x.1*h x.1=1 := by
    rw [←ì]
    exact c _ (ĉ (.inl ⟨x,rfl⟩))
  have Ŧ (x : È H) (y : H) : h x.1*h y=h y*h x.1 := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [←ſ]
    exact c _ (ĉ (.inr ⟨(x,y),rfl⟩))
  have d (g : G) (x : H) (hx : x∈È H) :
      q (g*x.1*g⁻¹)=h x := by
    let h' := q.comp ((MulAut.conj g).toMonoidHom.comp (Ö H))
    apply MonoidHom.eqOn_closure (f:=h') (g:=h) (s:=Ò (λ y : H↦y*y)) _ hx
    rintro _ ⟨y,rfl⟩
    let n := ⁅g,y.1⁆
    obtain ⟨w,m,o⟩ := (b.ge (ᾅ G (ῃ g y.1).2))
    have j : g*y.1*g⁻¹=w.1*y.1 := by rw [←show n=w.1 from o.symm];dsimp [n,ἣ];group
    have eq : h' y =h w*h y := by change q (g*y.1*g⁻¹)=q w.1*q y.1;rw [j,ì]
    rw [ì,ì,eq]
    have k := Ŧ ⟨w,m⟩ y
    calc
      h w*h y*(h w*h y) = (h w*(h y*h w))*h y := by group
      _ = (h w*h w)*(h y*h y) := by rw [←k];group
      _ = h y*h y := by rw [Ἦ ⟨w,m⟩,Ź]
  refine ϧ (ℾ (Ö H)) ?_
  change Ì G ≤ K
  rw [←ţ K,Ì,Į]
  rintro _ (⟨x,rfl⟩|⟨⟨x,g⟩,rfl⟩)
  · obtain ⟨v,p,e⟩ := b.ge x.2
    change q (x.1*x.1)=1
    rw [←e,ì]
    exact Ἦ ⟨v,p⟩
  · obtain ⟨v,p,e⟩ := b.ge x.2
    have l := d g v p
    change q (g*v.1*g⁻¹)=q v.1 at l
    rw [ì,ì,Ŏ] at l
    have k := mul_inv_eq_iff_eq_mul.mp l
    change q ⁅x.1,g⁆=1
    rw [←e,ſ]
    exact commutatorElement_eq_one_iff_mul_comm.mpr k.symm
def Ὴ {G : Type*} [É G] (c : ø G) (H : ŗ G) : ø H :=
  ϗ (ὓ H.subtype c.asCycle)
lemma Ç2 {G : Ñ} [É G] [Î G] {m : ℕ}
    (a : Nat.card G=2^m) (H : ŗ G) (b : È G ≤ H)
    (d : (È H).map H.subtype=È G) (c : ø G) :
    á∈Ì (Ὴ c H).ß ↔ á∈Ì c.ß := by
  let M := H.comap c.Ĉ
  let e : (Ὴ c H).ß ≃* M := ⟨⟨λ z ↦ ⟨(z.1.1,z.2),z.1.2⟩, λ z ↦ (⟨z.1.1,z.2⟩,z.1.2), λ _ ↦ rfl, λ _ ↦ rfl⟩, λ _ _ ↦ rfl⟩
  constructor
  · intro p; exact ℾ M.subtype ⟨_, ℾ e.toMonoidHom ⟨_, p, rfl⟩, rfl⟩
  · intro h
    have f : Nat.card c.ß = 2^(m+1) := by rw [c.ℎ,a,ϓ,Ĩ]
    have g : c.Ĉ.ker ≤ Ì c.ß := by
      rintro ⟨x,t⟩ (p : x = 1); subst x; rcases Ő t with rfl|rfl; exact Subgroup.one_mem _; exact h
    have j : È c.ß ≤ M := λ x p ↦ b (ᾈ c.Ĉ ⟨x,p,rfl⟩)
    let k : M →* H := (c.Ĉ.comp M.subtype).codRestrict H (λ x ↦ x.2)
    have l : ã k := λ x ↦ by obtain ⟨y,q⟩ := c.὎ x.1; exact ⟨⟨y, show c.Ĉ y ∈ H from q ▸ x.2⟩, Ë q⟩
    have n : È c.ß ≤ (È M).map M.subtype ⊔ Ì c.ß := λ x p ↦ by
      obtain ⟨v,r,s⟩ := d.ge (ᾈ c.Ĉ ⟨x,p,rfl⟩)
      obtain ⟨w,u,o⟩ := (ĵ k l).ge r
      have ew' : c.Ĉ w.1 = c.Ĉ x := (Ç Ę o).trans s
      have z : x * w.1⁻¹ ∈ c.Ĉ.ker := by rw [𝔪,ì,Ŏ,ew',ἦ]
      simpa [ῷ] using ΰ _
        ((show Ì c.ß ≤ _ from le_sup_right) (g z))
        ((show (È M).map M.subtype ≤ _ from le_sup_left) ⟨w,u,rfl⟩)
    obtain ⟨x,p,s⟩ := (𝔉 M j (𝔈 f M j n)).ge h
    rw [show x = e (á : (Ὴ c H).ß) from Ë s] at p
    obtain ⟨y,q,α⟩ := (὚ e.toMonoidHom e.surjective).ge p
    exact e.injective α ▸ q
lemma Ç3 {I G : Ñ} [Ě I] [É G] [Î G] (f : I→G)
    (a : closure (Set.range f)=⊤) :
    ∃S : Ć I, closure (f '' (S : Set I))=⊤ ∧ 2^S.card ≤ Nat.card G := by
  let H (S : Ć I) := closure (f '' (S : Set I))
  let C := â (λ S : Ć I↦2^S.card ≤ Nat.card (H S))
  have ne : C.Nonempty := ⟨∅,mem_filter.mpr ⟨ϩ _,by simp [H]⟩⟩
  obtain ⟨S,r,s⟩ := C.exists_max_image (λ S↦Nat.card (H S)) ne
  have b := (mem_filter.mp r).2
  have c : H S=⊤ := by
    by_contra h
    have d : ∃i,f i∉H S := by
      by_contra! hall
      exact h (ἥ (a ▸ (Į (H S)).mpr (by rintro _ ⟨i,rfl⟩;exact hall i)))
    obtain ⟨i,t⟩ := d
    let T := insert i S
    have e : i∉S := λ u↦t (ĉ ⟨i,u,rfl⟩)
    have sub : H S ≤ H T := Subgroup.closure_mono (Set.image_mono (by intro x q;exact Finset.mem_insert_of_mem q))
    have g : ¬H T ≤ H S := λ v↦t (v (ĉ ⟨i,Finset.mem_insert_self ..,rfl⟩))
    let j := (H S).relIndex (H T)
    have k : 0 < j := ῠ
    have l : j≠1 := λ v↦ g (Subgroup.relIndex_eq_one.mp v)
    have eq : j*Nat.card (H S)=Nat.card (H T) := by
      rw [←Ĥ (𝒭 sub).toEquiv]
      exact ((H S).subgroupOf (H T)).index_mul_card
    have m : 2*Nat.card (H S) ≤ Nat.card (H T) := eq ▸ ö _ (show 2 ≤ j by omega)
    have n : T∈C := mem_filter.mpr ⟨ϩ _,by
      rw [show T.card=S.card+1 from 𝒤 e,pow_succ',Ĩ 2]
      exact (ö 2 b).trans ((Ĩ ..).le.trans m)⟩
    have o := s T n
    have p := ῠ (α:=H S)
    omega
  refine ⟨S,c,b.trans (H S).card_le_card_group⟩
lemma 𝔊 {d p : ℕ} (a : 0 < p) {G : Type*} [É G] (z : À d → G)
    (b : ∀ i, z i^p=1) (c : Pairwise λ i j ↦ ŷ (z i) (z j)) :
    Nat.card (closure (Set.range z)) ≤ p^d := by
  let S (i : À d) := Ϩ (z i)
  have e : Pairwise (λ i j : À d ↦ ∀ (x:S i) (y:S j), ŷ ((S i).subtype x) ((S j).subtype y)) := by
    change Pairwise (λ i j : À d ↦ ∀ (x:S i) (y:S j), ŷ (x:G) (y:G))
    intro i j h x y
    obtain ⟨u,k⟩ := x.2
    obtain ⟨v,l⟩ := y.2
    rw [←k,←l]
    exact ((c h).zpow_left _).zpow_right _
  let f := MonoidHom.noncommPiCoprod (λ i ↦ (S i).subtype) e
  let _ (i : À d) : Î (S i) := ῤ (by
    rw [ᾛ]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,a,b i⟩).orderOf_pos.ne')
  have g (i : À d) : Nat.card (S i) ≤ p := by
    rw [ᾛ]
    exact Nat.le_of_dvd a (orderOf_dvd_of_pow_eq_one (b i))
  have sub : closure (Set.range z) ≤ f.range := by
    apply (Į _).mpr
    rintro _ ⟨i,rfl⟩
    rw [MonoidHom.noncommPiCoprod_range (λ i ↦ (S i).subtype) (hcomm := e)]
    apply (le_iSup (λ i : À d ↦ (S i).subtype.range) i)
    exact ⟨⟨z i,Subgroup.mem_zpowers _⟩,rfl⟩
  let _ : Î f.range := š f.rangeRestrict f.rangeRestrict_surjective
  calc
    _ ≤ Nat.card f.range := Đ _ (Subgroup.inclusion_injective sub)
    _ ≤ Nat.card ((i:À d) → S i) := Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
    _ = ∏ i : À d, Nat.card (S i) := Nat.card_pi
    _ ≤ ∏ _ : À d, p := ᾧ (λ i _ ↦ g i)
    _ = _ := by simp
lemma Ç4 {Y : Ñ} [É Y] (x y : Y ⧸ È Y) : ŷ x y := by
  have h (a : Y ⧸ È Y) : a*a=1 := by
    obtain ⟨w,rfl⟩ := đ (È Y) a
    rw [←ì]
    exact (ľ _).mpr (ĉ ⟨w,rfl⟩)
  have b (a : Y ⧸ È Y) : a⁻¹=a := ῲ (h a)
  exact calc x*y = (x*y)⁻¹ := (b _).symm
             _ = y*x := by rw [𝓀,b,b]
lemma Ç5 (Y : Ñ) [É Y] [Î Y] {s : ℕ}
    (a : Nat.card (È (Y ⧸ Ì Y))=2^s) :
    ∃ H : ŗ Y, È Y ≤ H ∧
      È Y ≤ (È H).map H.subtype ⊔ Ì Y ∧
      (È Y).relIndex H ≤ 2^s := by
  let _ := ę Y
  let Q := Y ⧸ Ì Y
  let π := ă (Ì Y)
  let b (y:Y) : È Q := ⟨π y*π y,ĉ ⟨π y,rfl⟩⟩
  have c : closure (Set.range b)=⊤ := by
    let D := closure (Set.range b)
    have d : È Q ≤ D.map (È Q).subtype := by
      apply (Į _).mpr
      rintro _ ⟨w,rfl⟩
      obtain ⟨y,rfl⟩ := đ (Ì Y) w
      exact ⟨b y,ĉ ⟨y,rfl⟩,rfl⟩
    apply ἥ
    intro z _
    obtain ⟨v,o,h⟩ := d z.2
    exact (Ë h : v=z) ▸ o
  obtain ⟨T,q,r⟩ := Ç3 b c
  let p := ă (È Y)
  let e := (Fintype.equivFin T).symm
  let z (i : À (Fintype.card T)) := p (e i).1
  let R := closure (Set.range z)
  let H := R.comap p
  have f (y:Y) (n:y∈T) : y∈H := by
    exact ĉ (⟨e.symm ⟨y,n⟩,by simp [z]⟩)
  have g : p.ker=È Y := ţ _
  refine ⟨H,g ▸ Subgroup.ker_le_comap _ _,?_,?_⟩
  · let D := (È H).map H.subtype
    let L := D.map π
    have d : (È Q) ≤ L := by
      have sub : closure (b '' (T:Set Y)) ≤ L.comap (È Q).subtype := by
        apply (Į _).mpr
        rintro _ ⟨y,n,rfl⟩
        let w : H := ⟨y,f y n⟩
        exact ⟨y*y,⟨w*w,ĉ ⟨w,rfl⟩,rfl⟩,map_mul π y y⟩
      rw [q] at sub
      exact λ x t↦sub (ἢ (⟨x,t⟩:È Q))
    have k : (È Y).map π ≤ D.map π := (ĵ π (đ _)).le.trans d
    have h := (Subgroup.map_le_iff_le_comap).mp k
    rwa [Subgroup.comap_map_eq,ţ] at h
  · have l (i) : (z i)^2=1 := by
      rw [Ů,←show p ((e i).1*(e i).1)=z i*z i from map_mul ..]
      exact (ľ _).mpr (ĉ ⟨(e i).1,rfl⟩)
    have m := 𝔊 ê z l (λ i j _↦Ç4 ..)
    rw [←g,𝒮,Subgroup.map_comap_eq_self_of_surjective (đ _) _]
    exact m.trans ((῝ T) ▸ a ▸ r)
lemma Ç6 {G : Ñ} [É G] [Î G] {m d s j : ℕ}
    (a : Nat.card G=2^m) (b : Nat.card (È (G ⧸ Ì G))=2^s)
    (g : Nat.card (Ì G)=2^j) (f : G→*å d) (l : ã f)
    (n : f.ker=È G) :
    ú G - (d*(d+1)/2-s) ≤ (2*s+1)*s+2*s*j := by
  have o (A : Ñ) [É A] : Nat.card (È (A ⧸ Ì A)) = (Ì A).relIndex (È A) := by
    rw [←ĵ (ă (Ì A)) (đ _),←𝒮,ţ]
  obtain ⟨H,B,C,D⟩ := Ç5 G b
  have q := 𝔈 a H B C; have r := 𝔉 H B q
  have v : Nat.card (È (H ⧸ Ì H))=2^s := by
    rw [o,←𝕆 _ _ H.subtype_injective,r,q,←o,b]
  have w : Nat.card (È G)=2^(s+j) := by
    rw [o] at b
    have eq : (Ì G).relIndex (È G)*Nat.card (Ì G)=Nat.card (È G) := by
      rw [←Ĥ (𝒭 (ᾆ G)).toEquiv]; exact ((Ì G).subgroupOf (È G)).index_mul_card
    rw [←eq,b,g,ü]
  have z : Nat.card (È H)=2^(s+j) := by rw [←Subgroup.card_map_of_injective H.subtype_injective,q,w]
  have α : (È H).index ≤ 2^s := by
    have e := 𝕆 (È H) ⊤ H.subtype_injective
    rw [q,←range_eq_map,H.range_subtype,Subgroup.relIndex_top_right] at e; exact e.ge.trans D
  obtain ⟨k,E⟩ := (((ύ a).to_subgroup H).to_quotient (È H)).exists_card_eq
  change (È H).index = 2^k at E
  have β (x : H ⧸ È H) : x*x = 1 := by
    obtain ⟨y,rfl⟩ := đ _ x; rw [←ì]; exact (ľ _).mpr (ĉ ⟨y,rfl⟩)
  obtain ⟨F⟩ := Ἇ β E
  let p := F.toMonoidHom.comp (ă (È H))
  have γ : ã p := F.surjective.comp (đ _)
  have δ : p.ker = È H := by rw [←comap_ker,𝕇 _ F.injective,𝕈,ţ]
  have ε : Nat.card H=2^(k+(s+j)) := by rw [←(È H).index_mul_card,E,z,←ü]
  let : Î (ä G) := š _ (ĩ _)
  let : Î (ä H) := š _ (ĩ _)
  have ζ : (LinearMap.range (í p)).comap (í H.subtype) = LinearMap.range (í f) := by
    ext x; induction x using Ϣ with
    | _ u =>
      let c := ϗ u
      change ϖ (Ὴ c H) ∈ LinearMap.range (í p) ↔ ϖ c ∈ LinearMap.range (í f)
      exact not_iff_not.mp (((℺ p γ δ _).symm.trans (Ç2 a H B q c)).trans (℺ f l n c))
  let η := (LinearMap.range (í f)).mapQ (LinearMap.range (í p)) (í H.subtype) ζ.ge
  have θ : finrank Â (ä G ⧸ LinearMap.range (í f)) ≤ finrank Â (ä H ⧸ LinearMap.range (í p)) :=
    finrank_le_finrank_of_injective (f:=η) (Ϗ.mp (eq_bot_iff.mpr λ t ↦ by
      induction t using Ϣ with
      | _ t => intro ω; apply (Ž _).mpr; exact ζ.le ((Ž (LinearMap.range (í p))).mp ω)))
  have ι := Ὺ (LinearMap.range (í f))
  have κ := Ὺ (LinearMap.range (í p))
  have ν := (ᾂ (ὖ k) (s+j) ε p γ (δ.le.trans (ὑ ε))).1
  rw [ὗ,὿] at ν
  have ξ : k*(k-1)/2+k = k*(k+1)/2 := by
    have h := Ϲ k; dsimp [þ] at h
    have ρ : k*(k+1)=k^2+k := by ring
    rw [ρ,←h]; omega
  rw [ξ] at ν; change _ = ú H at κ
  have σ := ℸ f l n b
  have τ := ℸ p γ δ v
  have υ := (Ὢ î).mp (E ▸ α)
  change _ = ú G at ι
  have φ : ú G + s ≤ d*(d+1)/2 + (s*(s+1) + s*j) := by nlinarith only [θ,ι,κ,σ,τ,ν,ð (s+j) υ]
  have χ : s ≤ d*(d+1)/2 := by omega
  have ψ : s*(s+1)+s*j ≤ (2*s+1)*s+2*s*j := by nlinarith only [Ÿ (s*s), Ÿ (s*j)]
  omega
lemma Ή (d : ℕ) : 2*(d*(d-1)/2) = d*(d-1) := by
  rw [mul_comm 2,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self d)]
lemma Ç7 (n q : ℕ) : q*(q-1)/2 + q*n + n*(n-1)/2 = (n+q)*(n+q-1)/2 := by
  cases n with
  | zero => simp
  | succ n =>
    cases q with
    | zero => simp
    | succ q =>
      have a := Ή (q+1)
      have b := Ή (n+1)
      have c := Ή (n+1+(q+1))
      have d : n+1+(q+1)-1 = n+q+1 := by omega
      simp [d] at a b c ⊢
      nlinarith [a,b,c]
lemma Ç8 (q n s : ℕ) :
    Nat.card (ŧ q n s) = 2^((q+s)*((n+q)*((n+q)-1)/2)) := by
  simp only [ŧ,὘,W,V,Œ,Α,ᾘ,ŋ,ō,
    ύ,← ü,← Ο,← Ὠ,Ç7]
section
variable {d s : ℕ}
def ė (B : V d →+ V d →+ V s) : Q d s :=
  𝒣
    (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B).toZModLinearMap 2)
def Ç9 (g : ą d s) (B : V d →+ V d →+ V s) : V d →+ V d →+ V s := ⟨⟨λ x ↦ g.2.toAddMonoidHom.comp ((B (g.1.symm x)).comp g.1.symm.toAddMonoidHom), by ext; simp⟩, λ _ _  ↦ by ext; simp⟩
def È0 (g : ą d s) (B : V d →+ V d →+ V s) :
    Ô B ≃* Ô (Ç9 g B) where
  toFun x := ⟨g.1 x.Ã, g.2 x.ï⟩
  invFun x := ⟨g.1.symm x.Ã, g.2.symm x.ï⟩
  left_inv _ := by apply Ô.ext <;> simp
  right_inv _ := by apply Ô.ext <;> simp
  map_mul' x y := by
    apply Ô.ext
    · exact map_add _ _ _
    · change g.2 (x.ï+y.ï+B x.Ã y.Ã) =
        g.2 x.ï + g.2 y.ï + g.2 (B (g.1.symm (g.1 x.Ã)) (g.1.symm (g.1 y.Ã)))
      simp
lemma È1 {B C : V d →+ V d →+ V s} (h : ∀ x, B x x = C x x) :
    Ψ B + Ω B = Ψ C + Ω C := by
  funext l
  rcases l with ⟨i,j⟩ | i
  · let k : À d := ⟨j.1, j.isLt.trans i.isLt⟩
    have b : k < i := j.isLt
    change B (æ i) (æ k) + (if i = k then 0 else B (æ k) (æ i)) =
      C (æ i) (æ k) + (if i = k then 0 else C (æ k) (æ i))
    simp [Ὧ (ne_of_gt b)]
    have H := h (æ i + æ k)
    simp [Ĺ] at H
    rw [h (æ i),h (æ k)] at H
    apply Ό (a := C (æ i) (æ i) + C (æ k) (æ k))
    convert H using 1 <;> abel
  · change B (æ i) (æ i) + (if i=i then 0 else _) =
      C (æ i) (æ i) + (if i=i then 0 else _)
    simpa using h (æ i)
def È2 {B C : V d →+ V d →+ V s} (h : ∀ x, B x x = C x x) :
    Ô B ≃* Ô C := by
  let e := 𝓕 B
  rw [(È1 h)] at e
  exact e.trans (𝓕 C).symm
end
section
variable {d : ℕ} {Q : Ñ} [É Q]
variable (π : Ė (À d) →* Q)
def ĭ (c : ø Q) : Ė (À d) →* c.ß :=
  ᾟ (λ i ↦ (π (Ἷ i),0))
lemma ℿ (c : ø Q) (w : Ė (À d)) : (ĭ π c w).1=π w := by
  have a : c.Ĉ.comp (ĭ π c)=π := ext_hom _ _ (λ i ↦ by
    exact Ç (λ z : c.ß ↦ z.1) (lift_apply_of (β := c.ß) (f := λ j : À d ↦ ((π (Ἷ j),0) : c.ß)) (x := i)))
  exact Š a w
lemma 𝔋 (c : ø Q) (u v : Ė (À d)) :
    (ĭ π c (u*v)).2=(ĭ π c u).2+(ĭ π c v).2+c.1 (π u) (π v) := by
  rw [ì]
  change _+_+c.1 (ĭ π c u).1 (ĭ π c v).1=_
  rw [ℿ,ℿ]
def È3 (c : ø Q) : π.ker →* Ă where
  toFun w := .ofAdd (ĭ π c w.1).2
  map_one' := Ç (λ z : c.ß ↦ Ğ z.2) (ĭ π c).map_one
  map_mul' u v := by
    change (ĭ π c (u.1*v.1)).2= (ĭ π c u.1).2+(ĭ π c v.1).2
    rw [𝔋,show π u.1=1 from u.2,c.ě,ĸ]
def ῌ (c : ø Q) : ĝ π :=
  ⟨È3 π c,by
    intro g w
    have h : ĭ π c w.1 ∈ c.Ĉ.ker := (ℿ π c w.1).trans w.2
    have hc := mem_center_iff.mp (c.ᾲ h) (ĭ π c g)
    change Ğ (ĭ π c (g*w.1*g⁻¹)).2=Ğ (ĭ π c w.1).2
    rw [ì,ì,Ŏ,hc,Ϧ]⟩
def Ϻ (s : Q → Ė (À d)) (a : ∀x,π (s x)=x) (x y : Q) : π.ker :=
  ⟨s x*s y*(s (x*y))⁻¹,by change π _=1;rw [ì,ì,Ŏ,a,a,a,ἦ]⟩
lemma 𝔌 (s : Q → Ė (À d)) (a : ∀x,π (s x)=x) (c : ø Q) (x y : Q) :
    (ĭ π c (s x)).2+(ĭ π c (s y)).2+c.1 x y =
      ((ῌ π c).1 (Ϻ π s a x y)).toAdd+(ĭ π c (s (x*y))).2 := by
  have h : s x*s y=(Ϻ π s a x y).1*s (x*y) := by simp [Ϻ]
  change _=(ĭ π c (Ϻ π s a x y).1).2+(ĭ π c (s (x*y))).2
  simpa only [𝔋,a,show π (Ϻ π s a x y).1=1 from (Ϻ π s a x y).2,
    c.ě,ĸ] using (Ç (λ z : Ė (À d) ↦ (ĭ π c z).2) h)
lemma È4 [Î Q] (b : ã π) : ú Q ≤ ℴ π := by
  classical
  let s (x : Q) : Ė (À d) := if x=1 then 1 else (b x).choose
  have hs (x : Q) : π (s x)=x := by
    dsimp [s];split
    · rename_i h;rw [h,ŏ]
    · exact (b x).choose_spec
  let g (x : ä Q) := ((ĩ (Ê (Ĳ Q))) x).choose
  let f (x : ä Q) := ῌ π (ϗ (g x))
  have j : õ f := by
    intro x y n
    let c := ϗ (g x)
    let h := ϗ (g y)
    let t (z : Q) := (ĭ π c (s z)).2 - (ĭ π h (s z)).2
    have k : t 1=0 := by simp [t,s];exact sub_self (0:Â)
    have l (u v : Q) : t v+t (u*v)+t u=c.1 u v-h.1 u v := by
      have m := 𝔌 π s hs c u v
      have he' : (ῌ π c).1 (Ϻ π s hs u v)=
        (ῌ π h).1 (Ϻ π s hs u v) :=
        Ç (λ a : ĝ π ↦ a.1 (Ϻ π s hs u v)) n
      rw [he'] at m
      dsimp [t]
      linear_combination (norm := (ring_nf; simp [show (2:Â)=0 by decide])) m-(𝔌 π s hs h u v)
    have o : (ķ (g x) : ä Q)=ķ (g y) := by
      apply (Ϡ _).mpr
      refine ⟨⟨t,k⟩,?_⟩
      apply Ë
      apply Ë
      ext u v
      exact l u v
    exact ((ĩ (Ê (Ĳ Q))) x).choose_spec.symm.trans
      (o.trans ((ĩ (Ê (Ĳ Q))) y).choose_spec)
  let _ : Î (ÿ Q) := ŵ (λ a : ÿ Q ↦ a.1.1) (λ _ _ e ↦ Ë (Ë e))
  let _ : Î (ä Q) := š _ (ĩ (Ê (Ĳ Q)))
  let _ := ę (ä Q)
  let _ := ę (ĺ (ĝ π))
  have p := Đ (λ x ↦ ῥ (f x)) (Additive.ofMul.injective.comp j)
  have q := ἤ (K := Â) (V := ä Q)
  have r := ἤ (K := Â) (V := ĺ (ĝ π))
  rw [←ĕ,ϡ] at q r
  rw [q,r] at p
  exact (Ὢ î).mp p
end
lemma È5 {d s : ℕ} {Q : Ñ} [É Q] [Î Q]
    (π : Ė (À d) →* Q) (c : ã π) (f : Nat.card Q=2^(d+s)) :
    ú Q+s ≤ d*(d+1)/2+ϴ π := by
  have k := ῅ π c; rw [f,←ü] at k
  let _ := ῤ (k ▸ ῡ (Ť _))
  let Y := Ũ π ⧸ Ì (Ũ π)
  let g := (ă (Ì (Ũ π))).comp (ă (Ϝ π))
  have l : ã g := (đ _).comp (đ _)
  let u (i : À d) := g (Ἷ i)
  have m : closure (Set.range u)=⊤ := by
    rw [show Set.range u = Set.range (g ∘ Ἷ) from rfl,ᾡ,←Ἢ,𝒯,𝕉 g l]
  obtain ⟨J,K⟩ := Ὑ (Ũ π)
  have o : ∀ {A ι : Ñ} [É A] [Î A] [Ě ι] (v : ι → A),
      (∀ a : A, a*a=1) → closure (Set.range v)=⊤ → Nat.card A ≤ 2^(Fintype.card ι) := by
    intro A ι _ _ _ v ω G
    have r (a b : A) : ŷ a b := by
      have t (x : A) : x⁻¹=x := 𝕜 (ω x)
      exact (t (a*b)).symm.trans ((𝓀 a b).trans (by rw [t,t]))
    let e := Fintype.equivFin ι
    have w := 𝔊 ê (v ∘ e.symm) (λ i ↦ by rw [Ů]; exact ω _) (λ _ _ _ ↦ r _ _)
    have α : closure (Set.range (v ∘ e.symm)) = ⊤ := by rw [ᾡ,e.symm.range_eq_univ,Set.image_univ]; exact G
    rwa [α,Ĥ Subgroup.topEquiv.toEquiv] at w
  have β : Nat.card (Y ⧸ È Y) ≤ 2^d := by
    let q := ă (È Y)
    have γ (z : Y ⧸ È Y) : z*z=1 := by
      obtain ⟨y,rfl⟩ := đ _ z
      rw [←ì]; exact (ľ _).mpr (ĉ ⟨y,rfl⟩)
    have δ : closure (Set.range (q ∘ u))=⊤ := by
      rw [ᾡ,←Ἢ,m,𝕉 q (đ _)]
    simpa using o (q ∘ u) γ δ
  let T := (i : À d) × À i.1
  let ε : À d ⊕ T → Y := ἃ (λ i ↦ u i * u i) (λ p ↦ ⁅u p.1, u ⟨p.2.1, p.2.2.trans p.1.2⟩⁆)
  let H := closure (Set.range ε)
  have ζ : H ≤ È Y := (Į _).mpr (by
    rintro _ ⟨i|p,rfl⟩
    · exact ĉ ⟨u i,rfl⟩
    · exact ᾅ Y (𝔸 (ἢ _) (ἢ _)))
  have η : H.Normal := ⟨λ n L y ↦ by
    have θ : y * n * y⁻¹ = n := by rw [(mem_center_iff.mp (J (ζ L)) y),Ϧ]
    rwa [θ]⟩
  have κ : È Y ≤ H := by
    let ν := ă H
    have ξ (i j : À d) : ŷ (ν (u i)) (ν (u j)) := by
      rcases ᾤ j i with h|rfl|h
      · exact commutatorElement_eq_one_iff_mul_comm.mp (by rw [←ſ]; exact (ľ _).mpr (ĉ ⟨.inr ⟨i,⟨j.1,h⟩⟩,rfl⟩))
      · exact Commute.refl _
      · exact (commutatorElement_eq_one_iff_mul_comm.mp (by rw [←ſ]; exact (ľ _).mpr (ĉ ⟨.inr ⟨j,⟨i.1,h⟩⟩,rfl⟩))).symm
    have r (x y : Y) : ŷ (ν x) (ν y) := by
      have ρ : x ∈ closure (Set.range u) := m ▸ ἢ x
      induction ρ using ῾ with
      | mem _ h =>
        obtain ⟨i,rfl⟩ := h
        have σ : y ∈ closure (Set.range u) := m ▸ ἢ y
        induction σ using ῾ with
        | mem _ h' => obtain ⟨j,rfl⟩ := h'; exact ξ i j
        | one => rw [ŏ]; exact Commute.one_right _
        | mul _ _ _ _ ha K => rw [ì]; exact ha.mul_right K
        | inv _ _ ih => rw [Ŏ]; exact ih.inv_right
      | one => rw [ŏ]; exact Commute.one_left _
      | mul _ _ _ _ ha K => rw [ì]; exact ha.mul_left K
      | inv _ _ ih => rw [Ŏ]; exact ih.inv_left
    have τ (x : Y) : ν x * ν x = 1 := by
      have ρ : x ∈ closure (Set.range u) := m ▸ ἢ x
      induction ρ using ῾ with
      | mem _ h => obtain ⟨i,rfl⟩ := h; rw [←ì]; exact (ľ _).mpr (ĉ ⟨.inl i,rfl⟩)
      | one => simp
      | mul a b _ _ ha K => rw [ì,show ν a*ν b*(ν a*ν b)=(ν a*ν b)^2 from (Ů _).symm,(r a b).mul_pow 2,Ů,Ů,ha,K,Ϫ]
      | inv a _ ih => rw [Ŏ,𝕜 ih]; exact ih
    exact (Į _).mpr (by rintro _ ⟨y,rfl⟩; exact (ľ _).mp (by change ν (y*y)=1; rw [ì]; exact τ y))
  have υ : Nat.card (È Y) ≤ 2^(d*(d+1)/2) := by
    have φ : closure (Set.range (λ a : À d ⊕ T ↦ (⟨ε a,ζ (ĉ ⟨a,rfl⟩)⟩ : È Y))) = ⊤ := by
      have χ : ∀ x, (ρ : x ∈ H) → (⟨x,ζ ρ⟩ : È Y) ∈ closure (Set.range (λ a : À d ⊕ T ↦ (⟨ε a,ζ (ĉ ⟨a,rfl⟩)⟩ : È Y))) := by
        intro x ρ
        induction ρ using ῾ with
        | mem _ h => obtain ⟨a,rfl⟩ := h; exact ĉ ⟨a,rfl⟩
        | one => exact Subgroup.one_mem _
        | mul _ _ _ _ ha K => exact ΰ _ ha K
        | inv _ _ ih => exact Subgroup.inv_mem _ ih
      exact ἥ λ ⟨x,ρ⟩ _ ↦ χ x (κ ρ)
    have ψ : Fintype.card (À d ⊕ T) = d*(d+1)/2 := by
      rw [Fintype.card_sum,Ἴ,←ĕ,ύ]
      have ω := Ή d
      have B : d*(d+1) = d*(d-1)+2*d := by cases d with | zero => rfl | succ n => simp; ring
      omega
    exact ψ ▸ o _ K φ
  have C : Nat.card Y ≤ 2^(d+d*(d+1)/2) := by
    rw [(È Y).card_eq_card_quotient_mul_card_subgroup,ü]; exact Ī β υ
  have D := (Ì (Ũ π)).card_eq_card_quotient_mul_card_subgroup
  rw [῅ π c,f,ℵ π c f,←ü] at D
  have E : 2^(d+s+ú Q) ≤ 2^(d+d*(d+1)/2+ϴ π) :=
    (à (by have := È4 π c; omega)).trans
      (D.le.trans ((ö _ C).trans_eq (ü ..).symm))
  have F := (Ὢ î).mp E
  omega
def ὜ (d z : ℝ) := z*d*(d+1)/2-d^2-z^2
def Ὕ (m : ℝ) := 2*m^3/27-4*m^2/9
def Λ (d s t : ℕ) := s+t-d/2
def Μ (d s t : ℕ) :=
  let w := t-(d/2-1000)
  let U := 2*Λ d s t+12
  (2*s+1)*w*(s+w)+50*U*(U+1)
lemma È6 {d s t : ℕ} (a : 2000 ≤ d) :
    let y := max 0 ((s:ℝ)+t-d/2)
    (Μ d s t : ℝ) ≤ 3*y^3+10000000000*(y^2+y+1) := by
  dsimp; let y := max 0 ((s:ℝ)+t-d/2); let Δ : ℝ := Λ d s t
  have b : 0 ≤ y := Ἂ _ _
  have c : Δ ≤ y+1 := by
    have e : (d:ℝ) ≤ 2*(d/2:ℕ)+1 := by exact_mod_cast (show d ≤ 2*(d/2)+1 by omega)
    by_cases hl : d/2 ≤ s+t
    · dsimp [Δ,Λ]; rw [𝒰 hl,ὅ]; linarith [ὰ (0:ℝ) ((s:ℝ)+t-d/2), e]
    · dsimp [Δ,Λ]; rw [῟ (by omega : s+t ≤ d/2),Nat.cast_zero]; linarith [Ἂ (0:ℝ) ((s:ℝ)+t-d/2)]
  have f : Μ d s t ≤ 3*(Λ d s t+1001)^3+50*(2*Λ d s t+12)*(2*Λ d s t+13) := by
    unfold Μ; dsimp only
    let g := Λ d s t; let w := t-(d/2-1000)
    have j : (2*s+1)*w*(s+w) ≤ 3*(g+1001)^3 := by
      by_cases h : w = 0
      · simp [h]
      · have e : s+w ≤ g+1001 := by dsimp [w,g,Λ] at *; omega
        nlinarith only [Ī (Ī (show 2*s+1 ≤ 3*(g+1001) by omega) (show w ≤ g+1001 by omega)) e]
    exact Ῠ j _
  have k : (Μ d s t : ℝ) ≤ 3*(Δ+1001)^3+50*(2*Δ+12)*(2*Δ+13) := by dsimp [Δ]; exact_mod_cast f
  have l : 0 ≤ Δ := by dsimp [Δ]; positivity
  nlinarith only [b, Ŕ y, pow_le_pow_left₀ (by positivity : 0≤Δ+1001) (show Δ+1001 ≤ y+1002 by linarith) 3,
    mul_le_mul (show 2*Δ+12 ≤ 2*y+14 by linarith) (show 2*Δ+13 ≤ 2*y+15 by linarith) (by linarith) (by linarith), k]
lemma È7 {d z e k a : ℝ} (b : 1000000000000 ≤ d) (c : 0 ≤ k)
    (f : z=d/2+e) (g : -d/1000 ≤ e) (h : e ≤ d/1000)
    (j : a ≤ 3*(max 0 e)^3+10000000000*((max 0 e)^2+(max 0 e)+1)) :
    ὜ d z+a+k*d*z ≤ Ὕ (d+z)+(2*k/9)*(d+z)^2+
      (1+k/3)^2*d+10000000000 := by
  have l : 0 ≤ d := by linarith
  have m : ὜ d z + k*d*z - Ὕ (d+z) - (2*k/9)*(d+z)^2 =
      (5/6+k/3)*d*e - (d/3+5/9+2*e/27+2*k/9)*e^2 := by rw [f]; unfold ὜ Ὕ; ring
  have n : 0 ≤ d/3+5/9+2*e/27+2*k/9 := by linarith
  by_cases he : e ≤ 0
  · rw [max_eq_left he] at j
    have o := mul_nonpos_of_nonneg_of_nonpos (show 0≤(5/6+k/3)*d by positivity) he
    have p := ὆ n (Ŕ e)
    have q := ὆ (Ŕ (1+k/3)) l
    linarith [m,j,o,p,q]
  · have r := le_of_not_ge he
    rw [max_eq_right r] at j
    have o := ņ h (Ŕ e)
    have p := ņ b (Ŕ e)
    have q := ņ b r
    have s := ὆ r (Ŕ e)
    have t := ὆ c (Ŕ e)
    have u := ὆ l (Ŕ (e/2-(1+k/3)))
    have v := ὆ l (Ŕ e)
    nlinarith [m,j,o,p,q,s,t,u,v,Ŕ e, ὆ l r]
section
variable {d s : ℕ} (R : ἵ d s)
lemma È8 (π : Ė (À d) →* R.ë) (c : ã π)
    {t Δ : ℕ} (e : 10000 ≤ d) (f : s ≤ d) (g : 1000*Δ ≤ d+1000) (k : 2*(s+t) ≤ d+2*Δ+1) :
    let w := t-(d/2-1000)
    let U := 2*Δ+12
    (ũ R.ë (d+s) t).ncard ≤
      (d+3)^t*2^(t*(Ļ d s+ϴ π)+(2*s+1)*w*(s+w)+50*U*(U+1)) := by
  have h := Å5 Ł (Ĭ (Ļ d s)) (λ _ _ y↦y.ź) (Ż R)
    (b:=Ļ d s) e f g k
    (λ i _ x ↦ by
      by_cases hi : i=x.ĥ
      · subst i
        have l : Ì x.ë ≤ x.Ε.ker := λ u p ↦ by have h := ἔ x.Ε x.Ħ ⟨u,p,rfl⟩; rwa [R.ᾰ] at h
        have m := ὕ Ἁ x.İ R.İ x.Ε x.Ħ; rw [ϧ x.ϔ l] at m
        simpa [Ĭ,if_true] using Ç6 x.İ (𝓿 x R.ᾰ R.ϫ) m (Ū R.Ň x) (R.Ħ.comp x.Ħ) (ᾇ R.Ň R.Ὀ x)
      · simp [Ĭ,hi])
    (λ i _ x ↦ by
      by_cases hi : i=x.ĥ
      · subst i; rw [ℼ]; exact Ä6 _ _
      · classical
        simp [Ł,hi])
    (λ i _ x y q ↦ Ä8 q (λ a v ↦ 𝔄 R x a (v ▸ Submodule.zero_mem _)))
    (λ i _ x y q↦Ä7 i q R.Ň R.Ħ R.Ὀ)
    (λ i _ x↦Å7 R i x) (λ i _ x↦Å9 R x (by omega)) (λ i _ x r j↦Å8 R (r:=r) (j:=j) x)
    (ἲ R.İ)
  have n : Ĭ (Ļ d s) 0 (ἲ R.İ) ≤ ϴ π := by
    have o := È5 π c R.İ
    rw [show Ĭ (Ļ d s) 0 (ἲ R.İ)=ú R.ë-(d*(d+1)/2-s) by simp [Ĭ,ἲ,Ļ];rfl]
    omega
  exact (Ã1 R.İ t).trans (h.trans (ð _ (à (Ῠ (Ῠ (ð t (Ὡ n _)) _) _))))
end
lemma È9 (Q : Ñ) [É Q] [Î Q] {m : ℕ} (a : Á Q=2^m) (t : ℕ) :
    (ũ Q m t).Finite := by
  let v := ἲ a
  apply (Ὓ ῇ Ł t 0 v).finite_toSet.subset
  rintro _ ⟨G,b,⟨f,c,d⟩,rfl⟩
  exact 𝓻 t v b f c d
lemma É0 (G : Ñ) [É G] :
    Nat.card (È G)=Nat.card (È (G ⧸ Ì G))*Nat.card (Ì G) := by
  rw [←ĵ (ă (Ì G)) (đ _),←𝒮,
    ţ]
  rw [←Ĥ (𝒭 (ᾆ G)).toEquiv]
  exact ((Ì G).subgroupOf (È G)).index_mul_card.symm
def ᾉ {G : Type*} [É G] (N : ŗ G) [N.Characteristic] :
    ī G →* ī (G ⧸ N) where
  toFun e := QuotientGroup.congr N N e (Subgroup.characteristic_iff_map_eq.mp inferInstance e)
  map_one' := by apply 𝒱; rintro ⟨x⟩; rfl
  map_mul' _ _ := by apply 𝒱; rintro ⟨x⟩; rfl
lemma 𝔍 {G : Ñ} [É G] [Î G] {d : ℕ}
    (q : G →* Ď (V d)) (a : ã q) (b : q.ker ≤ Ð G) :
    ∃ g : À d → G, Ý (Ò g) = ⊤ := by
  choose g hg using λ i : À d ↦ a (Ğ (æ i))
  have c : ã (q.comp (ᾟ g)) := ὧ.mp (ἥ λ y _ ↦ by
    have e : y = ∏ i : À d, Ğ (἟ i ((Æ y) i)) := by
      rw [←ofAdd_sum, 𝔦]; rfl
    rw [e]; refine Subgroup.prod_mem _ λ i _ ↦ ?_
    rcases Ő ((Æ y) i) with h|h
    · simp [h]
    · exact ⟨Ἷ i, by simp [h, hg, æ]⟩)
  refine ⟨g, ?_⟩
  have f := ὧ.mpr (𝓵 q b (ᾟ g) c)
  rw [range_eq_map, ←𝒯, Ἢ, ←ᾡ] at f
  simpa [𝕊, lift_apply_of] using f
lemma 𝔎 {P : Ñ} [É P] [Î P] {m d s : ℕ} (c : Nat.card P=2^m)
    (h : (frattini P).index=2^d) (l : Nat.card (frattini (P ⧸ Ì P))=2^s) :
    ∃ (q : Q d s) (v : P ⧸ frattini P ≃* Ď (V d))
        (w : frattini (P ⧸ Ì P) ≃* Ď (V s)),
      (∀x : P,(w.symm (Ğ (q (v (ă (frattini P) x)).toAdd)) : (P ⧸ Ì P))=
        (ă (Ì P) x)^2) ∧
      (∀ k : ℕ, Nat.card (ī P)^k ≤ 2^(k*d*(m-d))*
        Nat.card (ŭ (ą d s) q)^k) ∧
      ∃ B : V d →+ V d →+ V s, q=ė B ∧
        Nonempty (Ô B ≃* (P ⧸ Ì P)) := by
  obtain ⟨b,D⟩ := ((ύ c).to_quotient (Ì P)).exists_card_eq
  have o := Ὑ P; dsimp at o; rw [←ϕ D] at o
  let π := ă (Ì P)
  let φ := (ă (frattini (P ⧸ Ì P))).comp π
  have p := đ (Ì P)
  have r : (frattini P).map π=frattini (P ⧸ Ì P) := by
    rw [ϕ c,ϕ D]; exact ĵ π p
  have α : φ.ker=frattini P := by
    rw [←comap_ker,ţ,←r,𝒪 (by rw [ţ,ϕ c]; exact ᾆ P)]
  let e := (𝕀 α.symm).trans (𝕁 φ ((đ _).comp p))
  obtain ⟨w⟩ := Ἇ o.2 l
  have β (x : (P ⧸ Ì P) ⧸ frattini (P ⧸ Ì P)) : x*x=1 := by
    obtain ⟨y,rfl⟩ := đ _ x
    rw [←ì]; apply (ľ _).mpr; rw [ϕ D]; exact ĉ ⟨y,rfl⟩
  obtain ⟨E⟩ := Ἇ β ((Ĥ e.toEquiv).symm.trans h)
  let v := e.trans E
  let S := 𝕵 (frattini (P ⧸ Ì P)) o.1 w E
  obtain ⟨σ,B,F,G⟩ := S.exists_bilinear_section
  let q := ė B
  have γ (x : P) : (w.symm (Ğ (q (v (ă (frattini P) x)).toAdd)) : (P ⧸ Ì P))=(π x)^2 := by
    obtain ⟨t,ι⟩ := S.𝓙 σ F (π x)
    have hsq' : (S.ē t * σ (S.Ã (π x)))*(S.ē t * σ (S.Ã (π x))) = S.ē (B (S.Ã (π x)) (S.Ã (π x))) := by
      rw [ť,(S.ώ t _).symm.left_comm,←ť,←S.℘,Χ,S.𝓖,Ź,G,Χ,S.ℜ σ B G,Ϫ]
    rwa [ι,←Ů,eq_comm] at hsq'
  refine ⟨q,v,w,γ,(λ k ↦ ?_),B,rfl,⟨S.𝕷 σ B F G⟩⟩
  let δ {X : Ñ} [É X] {n : ℕ} (j : X ≃* Ď (V n)) (u : ī X) : L n :=
    let f : V n ≃+ V n := MulEquiv.toAdditive (j.symm.trans (u.trans j))
    { f with map_smul' := ZMod.map_smul f.toAddMonoidHom }
  have ε {X : Ñ} [É X] {n : ℕ} (j : X ≃* Ď (V n)) (u : ī X) (x : X) :
      δ j u (j x).toAdd = (j (u x)).toAdd := by change (j (u (j.symm (j x)))).toAdd = _; rw [j.symm_apply_apply]
  let f := ᾉ (frattini P)
  let Ã (x : P) := (v (ă (frattini P) x)).toAdd
  let ζ (u : ī P) : ą d s :=
    (δ v (f u), δ w (𝒲 (frattini (P ⧸ Ì P)) (ᾉ (Ì P) u)))
  have η (u : ī P) : ζ u ∈ ŭ (ą d s) q := by
    rw [𝕋]; apply ἠ; intro t
    obtain ⟨x,H⟩ := đ (frattini P) (v.symm (Ğ ((ζ u).1.symm t)))
    have θ : Ã x = (ζ u).1.symm t := (Ç (λ z ↦ (v z).toAdd) H).trans (Ç Ľ (v.apply_symm_apply _))
    have ι : (ζ u).1 (Ã x) = t := by rw [θ,LinearEquiv.apply_symm_apply]
    let z := w.symm (Ğ (q (Ã x)))
    have κ : 𝒲 (frattini (P ⧸ Ì P)) (ᾉ (Ì P) u) z =
        w.symm (Ğ (q (Ã (u x)))) := Ë (by
      change ᾉ (Ì P) u (z : P ⧸ Ì P) = _; rw [γ x,map_pow,γ]; rfl)
    have ν := ε w (𝒲 (frattini (P ⧸ Ì P)) (ᾉ (Ì P) u)) z
    dsimp [z] at ν; rw [w.apply_symm_apply] at ν
    change (ζ u).2 (q ((ζ u).1.symm t)) = q t
    rw [←θ,show (ζ u).2 (q (Ã x)) = q (Ã (u x)) from ν.trans ((Ç (λ y ↦ (w y).toAdd) κ).trans (Ç Ľ (w.apply_symm_apply _))),
      ←show (ζ u).1 (Ã x) = Ã (u x) from ε v (f u) (ă (frattini P) x),ι]
  choose ξ hp using (f.rangeRestrict_surjective : ã f.rangeRestrict)
  let ρ (x : f.range) : ŭ (ą d s) q := ⟨ζ (ξ x),η _⟩
  have τ : õ ρ := λ x y eq ↦ Ë ((Ç Ę (hp x)).symm.trans
    ((𝒱 λ z ↦ v.injective (Ç Ğ ((ε v _ z).symm.trans
      ((Š (Ç (λ z ↦ z.1.1) eq) _).trans (ε v _ z))))).trans (Ç Ę (hp y))))
  obtain ⟨g,J⟩ := 𝔍 (v.toMonoidHom.comp (ă (frattini P)))
    (v.surjective.comp (đ _))
    (by rw [←comap_ker,𝕇 _ v.injective,𝕈,ţ])
  have υ : Nat.card f.ker ≤ Nat.card (frattini P)^d := by
    let χ (a : f.ker) (i : À d) : frattini P := ⟨(g i)⁻¹ * a.1 (g i), (ľ _).mp (by
      change ă (frattini P) _ = 1
      rw [ì,Ŏ,show ă (frattini P) (a.1 (g i)) = ă (frattini P) (g i) from Š a.2 (ă (frattini P) (g i)),ᾯ])⟩
    have ψ : õ χ := λ a b eq ↦ Ë (MulEquiv.toMonoidHom_injective
      (MonoidHom.eq_of_eqOn_dense J (by rintro _ ⟨i,rfl⟩; exact mul_left_cancel (Ç Ę (é eq i)))))
    exact (Đ χ ψ).trans_eq (by rw [Α,ŋ])
  have ω : Nat.card (ī P) ≤ Nat.card (ŭ (ą d s) q) * Nat.card (frattini P)^d := by
    rw [show Nat.card (ī P) = Nat.card f.range * Nat.card f.ker by rw [←ᾬ,Subgroup.index_mul_card]]
    exact Ī (Đ ρ τ) υ
  obtain ⟨K,M⟩ := ((ύ c).to_subgroup (frattini P)).exists_card_eq
  have A := (frattini P).index_mul_card; rw [h,M,c,←ü] at A
  have C := ᾖ (by decide : 2 ≤ 2) A
  rw [M,show K = m-d by omega] at ω
  exact (Γ ω _).trans_eq (by rw [Nat.mul_pow,←Ὣ,←Ὣ,Ĩ]; congr 2; ring)
section
variable {G X : Type*} [Ě G] [Ě X]
def Ϟ (a : G → Ć X) (x : X) : Ć G := â (λ g↦x∈a g)
def ἖ {h : ℕ} (a : G → Ć X) (t : À h → G) : Ć X := â (λ x↦∀ i,x∈a (t i))
lemma 𝔏 (a : G → Ć X) (h : ℕ) :
    (∑ x : X,(Ϟ a x).card^h)=∑ t : À h → G,(἖ a t).card := by
  have b (x : X) : (Ϟ a x).card^h=∑ t : À h → G, if ∀ i,x∈a (t i) then 1 else 0 := by
    rw [←𝒳,show piFinset (λ _ : À h↦Ϟ a x) =
      â (λ t : À h → G↦∀ i,x∈a (t i)) by ext t;simp [Ϟ]]; simp
  simp_rw [b]; rw [sum_comm]; congr 1; ext t; simp [἖]
lemma É1 [É G] [Ὸ G X] (h u : ℕ) (_ : 0 < u) (B : Ć G)
    (a : ∀ g∉B,(â (λ x : X↦g • x=x)).card*(Fintype.card G)^h*u ≤ Fintype.card X)
    (c : ∀ g∈B,g≠1 → (â (λ x : X↦g • x=x)).card*B.card^h*u ≤ Fintype.card X) :
    (∑ x : X,Nat.card (ŭ G x)^h)*u ≤ Fintype.card X*(u+2) := by
  let d (g : G) := â (λ x : X↦g • x=x)
  let F (g : G) := (d g).card
  let L := (univ \ B).sup F; let H := (B.erase 1).sup F
  have e : L*(Fintype.card G)^h*u ≤ Fintype.card X := by
    rcases (univ \ B).eq_empty_or_nonempty with w|hne
    · simp [L,w]
    · obtain ⟨g,r,eq⟩ := Ύ _ hne F; rw [show L = F g from eq]; exact a g (Finset.mem_sdiff.mp r).2
  have j : H*B.card^h*u ≤ Fintype.card X := by
    rcases (B.erase 1).eq_empty_or_nonempty with w|hne
    · simp [H,w]
    · obtain ⟨g,r,eq⟩ := Ύ _ hne F; rw [show H = F g from eq]; exact c g (Finset.mem_of_mem_erase r) (Finset.ne_of_mem_erase r)
  have k (x : X) : (Ϟ d x).card=Nat.card (ŭ G x) := by
    simpa using Ĥ (ά (λ g↦by simp [Ϟ,d]) :
      ↥(Ϟ d x) ≃ ŭ G x)
  let T (s : Ć G) := piFinset (λ _ : À h↦s)
  have l : (∑ x : X,Nat.card (ŭ G x)^h) ≤ Fintype.card X + L*(Fintype.card G)^h + H*B.card^h := by
    simp_rw [←k]; rw [𝔏]
    have m (t : À h → G) : (἖ d t).card ≤
        (if t∈T {1} then Fintype.card X else 0)+L+(if t∈T B then H else 0) := by
      by_cases z : t∈T {1}
      · have := card_le_univ (἖ d t); simp [ἇ z]; omega
      have sub (i : À h) : ἖ d t ⊆ d (t i) := λ x y ↦ (mem_filter.mp y).2 i
      by_cases b : t∈T B
      · have n : ¬∀ i, t i ∈ ({1} : Ć G) := λ h ↦ z (𝕌.mpr h)
        obtain ⟨i,v⟩ := not_forall.mp n
        have o : ∀ i, t i ∈ B := by simpa [T] using b
        simp [ἇ b,Ὧ z]
        exact (ᾮ (sub i)).trans
          ((Ῥ (f:=F) (Finset.mem_erase.mpr ⟨by simpa using v, o i⟩)).trans (῭ ..))
      · have o : ¬∀ i, t i ∈ B := by simpa [T] using b
        obtain ⟨i,v⟩ := not_forall.mp o
        simpa [Ὧ z,Ὧ b,į,ĸ] using (ᾮ (sub i)).trans
          (Ῥ (f:=F) (Finset.mem_sdiff.mpr ⟨ϩ _, v⟩))
    apply (Β (λ t _↦m t)).trans_eq
    have p (s : Ć G) : (T s).card = s.card ^ h := 𝒳 _ _
    simp [Ϥ, Finset.sum_ite_mem, p, Ĩ]
  have q := ö u l; rw [ᾠ,ᾠ] at q; nlinarith [q,e,j]
end
abbrev ő (A B h : ℕ) := 64*A*h*(B+1)+8
abbrev ų (h B : ℕ) := h*(1+B^2)+1
abbrev ἗ (A B h : ℕ) := ő A B h * (16*A*ő A B h*ų h B + 8*ų h B + 8)
abbrev ū (d A B h : ℕ) := d/ő A B h
abbrev Ŭ (d A : ℕ) := d^2/(32*A)
abbrev ὞ (d s A B h : ℕ) := h*(2*d*ū d A B h+2*s*ū d A B h)
abbrev Ἐ (d s h : ℕ) := h*(d^2+s^2)
lemma ῍ (d A B h : ℕ) : 4*ū d A B h ≤ d :=
  (ö _ (show 4 ≤ ő A B h by dsimp [ő]; omega)).trans (ᾢ ..)
lemma É2 {d s A B h f r : ℕ} (a : 1 ≤ A) (b : s ≤ B*d) (_ : 4 ≤ d)
    (c : r ≤ ū d A B h) (e : r+f=d) : ὞ d s A B h+Ŭ d A ≤ þ f := by
  have g : 8*A*(὞ d s A B h+Ŭ d A) ≤ d^2 := by
    have j := ö d (ᾢ d (ő A B h))
    dsimp [ő] at j
    nlinarith only [ð (64*A*h*ū d A B h) (Ὡ b d), j, ᾢ (d^2) (32*A), Ÿ (ū d A B h*d)]
  have hf' : d ≤ 2*f := by have := ῍ d A B h; omega
  nlinarith only [g, (Γ hf' 2).trans (show (2*f)^2 ≤ 8*þ f by have := Ϲ f; nlinarith only [this]), ö (8*(὞ d s A B h+Ŭ d A)) a]
lemma É3 {d s A B h f r : ℕ} (a : 0 < A) (b : d ≤ A*s) (c : s ≤ B*d) (e : 4 ≤ d)
    (g : r ≤ ū d A B h) (j : r+f=d) : ὞ d s A B h+Ŭ d A ≤ s*(f-1) := by
  have k : 8*A*(὞ d s A B h+Ŭ d A) ≤ d^2 := by
    have l := ö d (ᾢ d (ő A B h))
    dsimp [ő] at l
    nlinarith only [ð (64*A*h*ū d A B h) (Ὡ c d), l, ᾢ (d^2) (32*A), Ÿ (ū d A B h*d)]
  have hf' : d ≤ 2*(f-1) := by have := ῍ d A B h; omega
  exact 𝕄 (by nlinarith only [Ī b hf', k, Ÿ (A*s*(f-1))]) (by omega : 0 < 8*A)
lemma É4 {d s A B h f r u : ℕ} (a : s ≤ B*d) (b : ἗ A B h ≤ d)
    (c : r ≤ ū d A B h) (e : r+f=d) (g : ū d A B h < u) : Ἐ d s h+Ŭ d A ≤ u*þ f := by
  have j : 16*A*ő A B h*ų h B+8*ų h B+8 ≤ ū d A B h :=
    (Ἵ (by dsimp [ő]; omega)).mpr (by simpa [἗,Ĩ] using b)
  have k := ῍ d A B h
  have l : d ≤ 2*f := by omega
  have m : Ἐ d s h+Ŭ d A ≤ ų h B*d^2 := by nlinarith only [ð h (Γ a 2), Nat.div_le_self (d^2) (32*A)]
  have n : d^2 ≤ 8*þ f := by nlinarith only [Γ l 2, Ϲ f]
  exact m.trans ((ð (ų h B) n).trans (by simpa [←ϐ,Ĩ (ų h B) 8] using ö (þ f) (show 8*ų h B ≤ u by omega)))
lemma É5 {d s A B h r k : ℕ} (a : d ≤ A*s) (b : s ≤ B*d)
    (c : ἗ A B h ≤ d) (e : ū d A B h < r) (f : r ≤ 2*k+2) : Ἐ d s h+Ŭ d A ≤ s*þ k := by
  let M := ő A B h; let C := ų h B
  have g : 16*A*M*C+8*C+8 ≤ ū d A B h := (Ἵ (by dsimp [M,ő]; omega)).mpr (by simpa [἗,Ĩ] using c)
  have j := (Nat.lt_mul_div_succ d (by dsimp [M,ő]; omega : 0 < M)).le.trans (ð M (𝒩 e))
  have l : 8*A*M*C ≤ k := by rw [show 16*A*M*C=2*(8*A*M*C) by ring] at g; omega
  have m : Ἐ d s h+Ŭ d A ≤ C*d^2 := by dsimp [C,Ἐ,Ŭ,ų]; nlinarith only [ð h (Γ b 2), Nat.div_le_self (d^2) (32*A)]
  have n : r ≤ 4*k := by omega
  have o : C*d^2 ≤ s*þ k := by nlinarith only [ö (s*k) l, ð (2*C) (Ī a (j.trans (ð M n))), ð s (Ϲ k).symm.le, Ÿ (s*k)]
  exact m.trans o
lemma ῎ {d : ℕ} (a : L d) :
    Ä (Ê ((Ù a) - œ)) +
      Ä (Ų a) = d := ((Ù a) - œ).finrank_range_add_finrank_ker.trans (by simp [V])
abbrev Ģ {d : ℕ} (a : L d) := finrank K (LinearMap.range (a.toLinearMap - œ))
lemma ῏ (d : ℕ) : finrank K (V d) = d := by
  simp [V]
lemma ⅀ {d : ℕ} (W : ğ K (V d)) :
    (W : Set (V d)).ncard = 2^finrank K W := by
  let _ := ę W
  change Nat.card W = _
  rw [ĕ, ἤ (K := K), ϡ]
lemma É6 {d k : ℕ} (a : L d) (W : ğ K (V d))
    (b : finrank K W ≤ 2*k)
    (c : 2*k+2 < finrank K (LinearMap.range (a.toLinearMap-œ))) :
    ∃ v : V d, v ∉ W ∧ a v ∉ W ∧ a v-v ∉ W := by
  let f := a.toLinearMap - œ
  let T := W.comap f
  let U := W.comap a.toLinearMap
  have e := f.range.finrank_le.trans_eq (῏ _)
  have j : T ≠ ⊤ := by
    intro ζ
    have l : f.range ≤ W := by
      rintro _ ⟨x,rfl⟩
      exact (show x ∈ T by rw [ζ]; trivial)
    have := finrank_mono l
    change 2*k+2 < finrank K f.range at c
    omega
  have m := (Submodule.finrank_lt j).trans_eq (῏ d)
  have o : finrank K U ≤ 2*k := by
    let g : U →ₗ[K] W := (a.toLinearMap.comp U.subtype).codRestrict W (λ x ↦ x.2)
    have p : õ g := λ x y h ↦ Ë (a.injective (Ç Ę h))
    exact (finrank_le_finrank_of_injective p).trans b
  change 2*k+2 < finrank K f.range at c
  let n := d-3
  have q : d = n+3 := by dsimp [n]; omega
  have r : 2*k ≤ n := by omega
  have s : finrank K T ≤ n+2 := by omega
  by_contra! hen
  have t : (Set.univ : Set (V d)) ⊆ (W : Set (V d)) ∪ U ∪ T := by
    intro v _
    by_cases h : v ∈ W
    · exact ὤ (ὤ h)
    by_cases h' : a v ∈ W
    · exact ὤ (ᾑ h')
    exact ᾑ (hen v h h')
  have u := 𝔻 t
  have w := 𝕍 (W : Set (V d)) U
  have z := 𝕍 ((W : Set (V d)) ∪ U) T
  simp [Set.ncard_univ, V] at u
  rw [⅀,⅀] at w
  rw [⅀] at z
  have α := Ċ (n := 2) (by decide) (b.trans r)
  have β := Ċ (n := 2) (by decide) (o.trans r)
  have γ := Ċ (n := 2) (by decide) s
  have δ : 2^d = 2^n*8 := by rw [q,ϑ]
  rw [δ] at u
  rw [ϑ] at γ
  have ε := Ť n
  omega
def ϻ {k d : ℕ} (a : L d) (u : V k →ₗ[K] V d) :=
  u.coprod (a.toLinearMap.comp u)
def É7 {k d : ℕ} (u : V k →ₗ[K] V d) (b : V d) : V (k+1) →ₗ[K] V d where
  toFun x := x 0 • b + u (ž x)
  map_add' x y := by
    change (x 0+y 0) • b + u (ž x + ž y) = _
    rw [ᾣ,Ĺ]
    abel
  map_smul' z x := by
    change (z * x 0) • b + u (z • ž x) = z • (x 0 • b + u (ž x))
    rw [mul_smul,ή,smul_add]
lemma É8 {k d : ℕ} (a : L d) (u : V k →ₗ[K] V d)
    (c : (ϻ a u).ker = ⊥)
    (e : 2*k+2 < Ä (Ê ((Ù a)-œ))) :
    ∃ u' : V (k+1) →ₗ[K] V d, (ϻ a u').ker = ⊥ := by
  let W := (ϻ a u).range
  have f : Ä W ≤ 2*k := by
    simpa [ⅎ,῏,two_mul] using (ϻ a u).finrank_range_le
  obtain ⟨b,p,q,r⟩ := É6 a W f e
  refine ⟨É7 u b,𝒴.mpr ?_⟩
  rintro ⟨x,y⟩ h
  change (x 0 • b + u (ž x)) + a (y 0 • b + u (ž y)) = 0 at h
  rw [Ĺ,ή] at h
  have g : x 0 • b + y 0 • a b ∈ W := by
    have j : x 0 • b + y 0 • a b = -((ϻ a u) (ž x, ž y)) := by
      change _ = -(u (ž x) + a (u (ž y)))
      apply eq_neg_of_add_eq_zero_left
      simpa [έ,add_left_comm,ὴ] using h
    rw [j]
    exact W.neg_mem ⟨_,rfl⟩
  have l (z : K) : z=0 ∨ z=1 := (show ∀ w : K, w=0 ∨ w=1 by decide) z
  have m : x 0 = 0 ∧ y 0 = 0 := by
    rcases l (x 0) with m|m <;> rcases l (y 0) with s|s
    · exact ⟨m,s⟩
    · exact False.elim (q (by simpa [m,s] using g))
    · exact False.elim (p (by simpa [m,s] using g))
    · apply False.elim (r ?_)
      have n : -b=b := by
        ext i
        exact (show ∀ w : K, -w=w by decide) (b i)
      simpa [m,s,𝓇,n,ὴ] using g
  simp [m.1,m.2] at h
  have o : (ž x,ž y) = (0 : V k × V k) :=
    (𝒴.mp c) _ h
  apply Ġ
  · ext i
    exact Fin.cases m.1 (é (Ç Ἕ o)) i
  · ext i
    exact Fin.cases m.2 (é (Ç ἞ o)) i
lemma 𝔐 {d : ℕ} (a : L d) : ∃ k,
    finrank K (LinearMap.range (a.toLinearMap-œ)) ≤ 2*k+2 ∧ 𝓧 a k := by
  let P (k : ℕ) := ∃ u : V k →ₗ[K] V d, (ϻ a u).ker = ⊥
  have Ã : P 0 := ⟨0,𝒴.mpr (λ x _ ↦ Subsingleton.elim _ _)⟩
  let k := Nat.findGreatest P d
  obtain ⟨u,c⟩ := Nat.findGreatest_spec (Ÿ d) Ã
  refine ⟨k,?_,?_⟩
  · by_contra! h
    have b := (LinearMap.range (a.toLinearMap-œ)).finrank_le.trans_eq (῏ d)
    exact (Nat.findGreatest_is_greatest (P := P) (n := d) (k := k+1) (Nat.lt_succ_self _) (by omega)) (É8 a u c h)
  · obtain ⟨g,e⟩ := (ϻ a u).exists_leftInverse_of_injective c
    refine ⟨u,(LinearMap.snd K (V k) (V k)).comp g,?_,?_⟩
    · intro x
      simpa [ϻ] using (Ç ἞ (Ἳ e (x,0)))
    · intro x
      simpa [ϻ] using (Ç ἞ (Ἳ e (0,x)))
lemma 𝔑 {d s : ℕ} (a : L d) (b : L s) :
    let f := Ä (Ų a)
    Á (Ś a b) * 2^(Ģ b*(f+f*(f-1)/2)) ≤ Á (Q d s) := by
  let f := Ä (Ų a)
  let e : Ų a ≃ₗ[K] V f := (ὃ K _).equivFun
  let u := (Ų a).subtype.comp e.symm.toLinearMap
  have k (x : V f) : a (u x) = u x := (𝖐 a _).mp (e.symm x).2
  obtain ⟨c,γ⟩ := u.exists_leftInverse_of_injective
    (Ϗ.mpr ((Ų a).subtype_injective.comp e.symm.injective))
  have l (x : V f) : c (u x) = x := Ἳ γ x
  let D := (Ù b) - œ
  let r := Ģ b
  let w : D.range ≃ₗ[K] V r := (ὃ K _).equivFun
  obtain ⟨j,δ⟩ := D.rangeRestrict.exists_rightInverse_of_surjective (ᾒ.mpr D.surjective_rangeRestrict)
  let t := j.comp w.symm.toLinearMap
  have m (x : V r) : D (t x)=(w.symm x).1 := Ç Ę (Ἳ δ (w.symm x))
  let n (p : Ś a b × Q f r) : Q d s := p.1.1+t.compQuadraticMap (p.2.comp c)
  have o (q : Ś a b) (z : Q f r) (x : V f) : D (n (q,z) (u x))=(w.symm (z x)).1 := by
    change D (q.1 (u x)+t (z (c (u x))))=_
    rw [l,Ĺ,m]
    change (b (q.1 (u x))-q.1 (u x))+_=_
    rw [q.2,k,sub_self,į]
  have α : õ n := by
    rintro ⟨q,z⟩ ⟨g,y⟩ h
    have β : z=y := by
      apply ἠ
      intro x
      apply w.symm.injective
      apply Ë
      rw [←o q z x,h,o g y x]
    subst y
    refine Ġ (Ë (ἠ λ x ↦ ?_)) rfl
    exact 𝓄 (by exact Ç (λ v : Q d s↦v x) h : q.1 x+t (z (c x))=g.1 x+t (z (c x)))
  simpa [Œ,ἑ] using Đ n α
lemma É9 {d s : ℕ} (a : L d) (b : L s) (c : b ≠ 1) :
    let f := Ä (Ų a)
    Á (Ś a b) * 2^(f+f*(f-1)/2) ≤ 2^(s*(d+d*(d-1)/2)) := by
  have e : 1 ≤ Ģ b := by
    by_contra h0; dsimp [Ģ] at h0
    have g : (b.toLinearMap - œ).range = ⊥ := 𝕎.mp (by omega)
    exact c (Ί λ v ↦ 𝓃.mp ((𝕏 K).mp (g ▸ ⟨v,rfl⟩)))
  rw [←ἑ]
  exact (ð _ (à (Nat.le_mul_of_pos_left _ e))).trans (𝔑 a b)
lemma 𝔒 {d s : ℕ} (a : L d) :
    let r := finrank K (LinearMap.range (a.toLinearMap-œ))
    Nat.card (Ś a (1 : L s))*2^(s*r*(d-2*r)) ≤ Nat.card (Q d s) := by
  let Δ := a.toLinearMap-œ
  let B := Δ.range
  let F := Δ.ker
  let r := finrank K B
  obtain ⟨l,ι⟩ := B.subtype.exists_leftInverse_of_injective (Ϗ.mpr B.subtype_injective)
  let v := l.comp F.subtype
  let W := v.ker
  let u : W →ₗ[K] V d := F.subtype.comp W.subtype
  obtain ⟨c,κ⟩ := u.exists_leftInverse_of_injective (Ϗ (f:=u) |>.mpr
    (F.subtype_injective.comp W.subtype_injective))
  have e (w : W) : l (u w)=0 := w.2
  have g (w : W) : c (u w)=w := Ἳ κ w
  have j (b : B) : l b.1=b := Ἳ ι b
  have k (w : W) : a (u w)=u w := 𝓃.mp (show a (u w)-u w=0 from w.1.2)
  have m : d-2*r ≤ finrank K W := by
    have n := Δ.finrank_range_add_finrank_ker
    have o := v.finrank_range_add_finrank_ker
    have α := Ὥ v.range
    rw [Ξ] at n
    change r+finrank K F=d at n
    change finrank K v.range+finrank K W=finrank K F at o
    change finrank K v.range ≤ r at α
    omega
  let M := B →ₗ[K] W →ₗ[K] V s
  let β (t : M) := 𝒣 (t.compl₁₂ l c)
  let γ (p : Ś a (1 : L s) × M) : Q d s := p.1.1+β p.2
  have δ (q : Ś a (1 : L s)) (b : B) (w : W) :
      polar q.1 b.1 (u w)=0 := by
    obtain ⟨x,ν⟩ := b.2
    have ε (y : V d) : q.1 (a y)=q.1 y := (q.2 y).symm
    have ζ : polar q.1 (a x) (u w)=polar q.1 x (u w) := by
      change q.1 (a x+u w)-q.1 (a x)-q.1 (u w)=_
      rw [←k w,←Ĺ,ε,ε,k];rfl
    rw [←ν]
    change ((QuadraticMap.polarBilin q.1) (a x-x)) (u w)=0
    rw [Ὼ]
    exact 𝓃.mpr ζ
  have ῀ (q : Ś a (1 : L s)) (t : M) (b : B) (w : W) :
      polar (γ (q,t)) b.1 (u w)=t b w := by
    have add (q z : Q d s) (x y : V d) : polar (q+z) x y=
        polar q x y+polar z x y := by
      simp [polar,add_apply];abel
    rw [add,δ,į]
    rw [𝔮]
    change t (l b.1) (c (u w))+t (l (u w)) (c b.1)=_
    rw [j,g,e,Ἥ,LinearMap.zero_apply,ĸ]
  have η : õ γ := by
    rintro ⟨q,t⟩ ⟨p,z⟩ θ
    have eq : t=z := Ņ (λ b↦Ņ (λ w↦
      (῀ q t b w).symm.trans (θ ▸ ῀ p z b w)))
    subst z
    exact Ġ (Ë (𝓄 (θ))) rfl
  have İ : Nat.card M=2^(s*r*finrank K W) := by
    rw [natCard_eq_pow_finrank (K:=K),ō,῜,῜,
      Ξ]
    congr 1;dsimp [r];ring
  have h := Đ γ η
  rw [Œ,İ] at h
  exact (ð _ (à (ð (s*r) m))).trans h
lemma Ê0 {d s : ℕ} (a : L d) (b : a≠1) (c : 4*Ģ a ≤ d) :
    Á (Ś a (1 : L s)) * 2^(s*(Ä (Ų a)-1)) ≤ Á (Q d s) := by
  have e : 1 ≤ Ģ a := by
    by_contra h0; dsimp [Ģ] at h0
    have f : (a.toLinearMap - œ).range = ⊥ := 𝕎.mp (by omega)
    exact b (Ί λ v ↦ 𝓃.mp ((𝕏 K).mp (f ▸ ⟨v,rfl⟩)))
  have g : s*(Ä (Ų a)-1) ≤ s*Ģ a*(d-2*Ģ a) := by
    have h : Ä (Ų a)-1 ≤ Ģ a*(d-2*Ģ a) := by
      let r := Ģ a; let u := d-2*r
      have j : u+2*r = d := ἡ (by dsimp [r]; omega)
      have k : 2*r ≤ u := by omega
      have l : r + Ä (Ų a) = d := (῎ a)
      by_cases h : r = 1
      · change Ä (Ų a) - 1 ≤ r * u; rw [h, Ź]; omega
      · have m : 2 ≤ r := by dsimp [r]; omega
        have n := ö u m
        change Ä (Ų a) - 1 ≤ r * u; omega
    simpa [ϐ] using ð s h
  exact (ð _ (à g)).trans (𝔒 a)
lemma Ê1 {d s A B h : ℕ} (c : 0 < A) (j : d ≤ A*s) (l : s ≤ B*d)
    (n : max (἗ A B h) (32*A) ≤ d) [Ě (Q d s)] :
    (∑ q : Q d s,Nat.card (ŭ (ą d s) q)^h) ≤ 2*Fintype.card (Q d s) := by
  let _ := ę (ą d s)
  have o := (Ἂ ..).trans n
  have p : 32*A ≤ d := (ὰ ..).trans n
  let R := ū d A B h
  let r := â (λ g : ą d s↦Ģ g.1 ≤ R ∧ Ģ g.2 ≤ R)
  have t : 4 ≤ d := by
    have m : 8 ≤ ő A B h := ῭ ..
    have hd' := Ī m (show 1 ≤ 16*A*ő A B h*ų h B+8*ų h B+8 by omega)
    change ő A B h*(16*A*ő A B h*ų h B+8*ų h B+8) ≤ d at o; omega
  have u : Fintype.card (ą d s)^h ≤ 2^(Ἐ d s h) := by
    have v := Ī (ᾀ d) (ᾀ s)
    rw [←Œ,←ϑ] at v
    rw [←ĕ,show Ἐ d s h = (d*d+s*s)*h by dsimp [Ἐ];ring,Ὣ]
    exact Γ v _
  have w : r.card^h ≤ 2^(὞ d s A B h) := by
    let f (g : r) : {a : L d // Ģ a ≤ R} × {b : L s // Ģ b ≤ R} :=
      (⟨g.1.1,(mem_filter.mp g.2).2.1⟩,⟨g.1.2,(mem_filter.mp g.2).2.2⟩)
    have y : r.card ≤ 2^(2*d*R+2*s*R) := by
      have β := Đ f (λ _ _ e ↦ Ë (Ġ (Ç (λ z ↦ z.1.1) e) (Ç (λ z ↦ z.2.1) e)))
      rw [Œ] at β
      simpa [ĕ,῝,ϑ] using β.trans (Ī (℧ d R) (℧ s R))
    change r.card^h ≤ 2^(h*(2*d*R+2*s*R)); rw [Ĩ h,Ὣ]; exact Γ y _
  have γ (g : ą d s) (F : Ć (Q d s)) (hF : ∀ q, q ∈ F ↔ g • q = q) : F.card = Nat.card (Ś g.1 g.2) := by
    let e : F ≃ Ś g.1 g.2 := ά (λ q ↦ by
      rw [hF]
      exact ⟨λ κ x ↦ by have h := Ç (λ z : Q d s ↦ z (g.1 x)) κ; change g.2 (q (g.1.symm (g.1 x))) = q (g.1 x) at h; rwa [g.1.symm_apply_apply] at h,
        λ h ↦ ἠ λ x ↦ (h (g.1.symm x)).trans (Ç q (g.1.apply_symm_apply x))⟩)
    exact (Ἶ F).symm.trans (Ĥ e)
  have δ := É1 (G:=ą d s) (X:=Q d s) h (2^(Ŭ d A)) (Ť _) r
    (λ g ν ↦ by
      rw [γ g _ (by simp),←ĕ (α:=Q d s)]
      apply (ö _ (ð _ u)).trans; rw [ϐ,←ϑ]
      by_cases ρ : Ģ g.1 ≤ R
      · exact (ð _ (à (É4 l o ρ (῎ g.1)
          (ῶ (λ h ↦ ν (mem_filter.mpr ⟨ϩ _,ρ,h⟩)))))).trans (𝔑 g.1 g.2)
      · obtain ⟨k,θ,ι⟩ := 𝔐 g.1; rw [ἑ]
        exact (ð _ (à (É5 j l o (ῶ ρ) θ))).trans (𝓨 g.2 ι))
    (λ g ν ξ ↦ by
      rw [γ g _ (by simp),←ĕ (α:=Q d s)]
      apply (ö _ (ð _ w)).trans; rw [ϐ,←ϑ]
      have ε := (mem_filter.mp ν).2.1
      by_cases hb : g.2=1
      · rw [hb]; exact (ð _ (à
          (É3 c j l t ε (῎ g.1)))).trans
          (Ê0 g.1 (λ ρ ↦ ξ (Ġ ρ hb)) ((ð 4 ε).trans (῍ d A B h)))
      · rw [ἑ]; exact (ð _ (à
          (É2 c l t ε (῎ g.1)))).trans (É9 g.1 g.2 hb))
  have ζ : 1 ≤ Ŭ d A := (Ἵ (by omega)).mpr (by rw [Ź]; exact p.trans (by have := ð d (show 1 ≤ d by omega); nlinarith [this]))
  have η : 2 ≤ 2^(Ŭ d A) := à ζ
  exact ϣ (δ.trans ((ð _ (by omega : 2^(Ŭ d A)+2 ≤ 2*2^(Ŭ d A))).trans_eq (by ring))) (Ť _)
abbrev Ŝ (n : ℕ) := 𝓳 n
def Ā {n : ℕ} (c : Ŝ n) : FiniteGrp.{0} := c.2.choose
lemma Ὗ {n : ℕ} (c : Ŝ n) : Nat.card (Ā c) = n := c.2.choose_spec.1
instance classFintype (n : ℕ) : Ě (Ŝ n) := (À1 n).fintype
def Ê2 (k : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ a : ℕ in atTop, f a ^ 27 * 2^(12*a^2) ≤ 2^(2*a^3+6*k*a^2+C*a)
def ἶ (m d : ℕ) : Prop :=
  1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d
def ⅁ {m : ℕ} (c : Ŝ (2^m)) :=
  Nat.log 2 (frattini (Ā c)).index
def ŕ (m d s : ℕ) := {c : Ŝ (2^m) //
  (frattini (Ā c)).index=2^d ∧
  Nat.card (frattini (Ā c ⧸ Ì (Ā c)))=2^s}
instance (m d s : ℕ) : Ě (ŕ m d s) := by
  unfold ŕ
  exact ę _
def ἀ (m d s k : ℕ) : ℕ :=
  ∑ x : ŕ m d s, Nat.card (ī (Ā x.1))^k
lemma Ê3 {X : Type*} (T : Ć X) (Ϭ : X→ℕ) (k : ℕ) {A U : ℝ}
    (a : (T.card:ℝ) ≤ 2^A)
    (b : ∑x∈T,(Ϭ x:ℝ)^(k*1000) ≤ 2^U) :
    ∑x∈T,(Ϭ x:ℝ)^k ≤ 2^(A+(U-A)/1000) := by
  let w (x:X) := (Ϭ x:ℝ)^k
  have h := pow_sum_le_card_mul_sum_pow (s:=T) (f:=w) (λ x _↦by dsimp [w];positivity) 999
  have c := pow_le_pow_left₀ (by positivity : 0 ≤ (T.card:ℝ)) a 999
  have d : ∑x∈T,w x^1000 ≤ 2^U := by simpa [w,←Ο] using b
  apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) (by positivity)
  have e : 0≤∑x∈T,w x^1000 := sum_nonneg (λ x _↦𝓈 (𝓈 (Nat.cast_nonneg _) _) _)
  apply (h.trans (mul_le_mul c d e (𝓈 (Real.rpow_pos_of_pos (by norm_num) _).le _))).trans_eq
  rw [←𝕐 (by norm_num : 0≤(2:ℝ)),←Ἣ (by norm_num : (0:ℝ) < 2),
    ←𝕐 (by norm_num : 0≤(2:ℝ))]
  congr 1
  push_cast
  ring
section
variable {G : Type*} [É G] {q n s : ℕ}
def ģ (i : À q) : À (n+q) := Fin.natAdd n i
def ĳ (i : À n) : À (n+q) := Fin.castAdd q i
end
def ó {d t : ℕ} (M : ċ (À d) (À t) K) (x : V d) (w : V t) : K :=
  x ⬝ᵥ M.mulVec w
def Ń {d t : ℕ} (M : ċ (À d) (À t) K) (F : Q d t) : Prop :=
  ∀ x y z : V d, ó M x (polar F y z) =
    ó M y (polar F x z) - ó M z (polar F x y)
lemma ᾊ {d t : ℕ} (M : ċ (À d) (À t) K) (i : À d) (w : V t) :
    ó M (ù i) w = M.mulVec w i := by
  simp [ó,ù,dotProduct,ϥ]
def ż {q s : ℕ} (v : Ō (À (q+s))) (w : V (q+s)) : W q s :=
  (λ i ↦ w (v (὇ (.inl i))), λ j ↦ w (v (὇ (.inr j))))
def Ἑ {q s : ℕ} (v : Ō (À (q+s))) : W q s →ₗ[K] V (q+s) := ⟨⟨λ p ↦ λ j ↦ ἃ p.1 p.2 (finSumFinEquiv.symm (v.symm j)), λ x y  ↦ by ext j; simp ; cases finSumFinEquiv.symm (v.symm j) <;> rfl⟩, λ c x  ↦ by ext j; simp ; cases finSumFinEquiv.symm (v.symm j) <;> rfl⟩
lemma ῐ {q s : ℕ} (v : Ō (À (q+s))) (w : V (q+s)) :
    Ἑ v (ż v w) = w := by
  ext j
  have a (z : À q ⊕ À s) :
      ἃ (ż v w).1 (ż v w).2 z = w (v (὇ z)) := by
    cases z <;> rfl
  change ἃ _ _ _ = w j
  rw [a]
  simp
lemma Ê4 {q s : ℕ} (v : Ō (À (q+s))) : õ (ż v) :=
  λ _ _ h ↦ (ῐ v _).symm.trans ((Ç (Ἑ v) h).trans (ῐ v _))
def Ê5 {n k : ℕ} (r : À k → À n) : V n →ₗ[K] V k := ⟨⟨λ x ↦ x ∘ r, λ _ _  ↦ rfl⟩, λ _ _  ↦ rfl⟩
def ὠ {n q s : ℕ} (M : ċ (À (n+q)) (À (q+s)) K)
    (u : Ō (À (n+q))) (v : Ō (À (q+s))) : W q s →+ V q :=
  ((Ê5 (u ∘ ģ)).comp (M.mulVecLin.comp (Ἑ v))).toAddMonoidHom
def ᾋ {n q s : ℕ} (M : ċ (À (n+q)) (À (q+s)) K)
    (u : Ō (À (n+q))) (v : Ō (À (q+s))) (i : À n) : W q s →+ K :=
  ((LinearMap.proj (u (ĳ i))).comp (M.mulVecLin.comp (Ἑ v))).toAddMonoidHom
lemma Ê6 {n q s : ℕ} (M : ċ (À (n+q)) (À (q+s)) K)
    (u : Ō (À (n+q))) (v : Ō (À (q+s))) (w : V (q+s)) (i : À q) :
    ὠ M u v (ż v w) i = ó M (ù (u (ģ i))) w := by
  rw [ᾊ]
  change M.mulVec (Ἑ v (ż v w)) _ = _
  rw [ῐ]
  rfl
lemma 𝔓 {n q s : ℕ} (M : ċ (À (n+q)) (À (q+s)) K)
    (u : Ō (À (n+q))) (v : Ō (À (q+s))) (w : V (q+s)) (i : À n) :
    ᾋ M u v i (ż v w) = ó M (ù (u (ĳ i))) w := by
  rw [ᾊ]
  change M.mulVec (Ἑ v (ż v w)) _ = _
  rw [ῐ]
lemma Ê7 {n q s : ℕ} (M : ċ (À (n+q)) (À (q+s)) K)
    (u : Ō (À (n+q))) (v : Ō (À (q+s))) (x : V q) :
    ὠ M u v (x,0) = (M.submatrix (u ∘ ģ) (λ i : À q ↦ v (὇ (.inl i)))).mulVec x := by
  ext i
  let f (j : À (q+s)) := M (u (ģ i)) j * Ἑ v (x,0) j
  change ∑ j, f j = _
  rw [← 𝒵 v f, ← 𝒵 ὇ (λ j ↦ f (v j)), Fintype.sum_sum_type]
  simp [f,Ἑ,Matrix.mulVec,dotProduct,Matrix.submatrix]
lemma Ê8 {n q s : ℕ} (M : ċ (À (n+q)) (À (q+s)) K) (h : q ≤ M.rank) :
    ∃ u : Ō (À (n+q)), ∃ v : Ō (À (q+s)),
      õ (λ x : V q ↦ ὠ M u v (x,0)) := by
  obtain ⟨f,g,k⟩ := 𝖓 M h
  let a (i : À q) : À (q+s) := ὇ (.inl i)
  have b : õ (@ģ q n) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (Ç Fin.val h))
  obtain ⟨u,l⟩ := 𝕑 (@ģ q n) f b f.injective
  obtain ⟨v,m⟩ := 𝕑 a g
    (finSumFinEquiv.injective.comp Sum.inl_injective) g.injective
  have c : u ∘ ģ = f := funext l
  have d : (λ i : À q ↦ v (὇ (.inl i))) = g := funext m
  refine ⟨u,v,λ x y e ↦ ?_⟩
  simp only [Ê7,c,d] at e
  exact Matrix.mulVec_injective_iff_isUnit.mpr k e
def ϟ {q n t : ℕ} (u : Ō (À (n+q))) (F : Q (n+q) t) (i j : À (n+q)) :=
  polar F (ù (u i)) (ù (u j))
def ⅂ {q n s t : ℕ} (u : Ō (À (n+q))) (f : V t → W q s)
    (F : Q (n+q) t) : ŧ q n s :=
  (ἃ
    (λ z ↦ f (ϟ (q:=q) (n:=n) u F (ģ z.1) (ģ (Ŋ z))))
    (λ z ↦ f (ϟ (q:=q) (n:=n) u F (ģ z.1) (ĳ z.2))),
    λ z ↦ f (ϟ (q:=q) (n:=n) u F (ĳ z.1) (ĳ (Ŋ z))))
lemma 𝔔 {X : Ñ} {k : ℕ} {f g : À k → À k → X}
    (b : ∀ i j, f i j = f j i) (c : ∀ i j, g i j = g j i) (d : ∀ i, f i i = g i i)
    (e : ∀ a : ϙ k, f a.1 (Ŋ a) = g a.1 (Ŋ a)) :
    ∀ i j, f i j = g i j := by
  have l (i j : À k) (h : j < i) : f i j = g i j := e ⟨i,⟨j.1,h⟩⟩
  intro i j
  rcases ᾤ i j with h | rfl | h
  · exact (b i j).trans ((l j i h).trans (c j i))
  · exact d i
  · exact l i j h
set_option maxHeartbeats 1400000 in
lemma Ê9 {q n s t : ℕ} (u : Ō (À (n+q))) (f : V t → W q s)
    (a : õ f) {F G : Q (n+q) t} (Ζ : ∀ i, F (ù i) = G (ù i))
    (h : ⅂ (q:=q) (n:=n) (s:=s) u f F = ⅂ (q:=q) (n:=n) (s:=s) u f G) : F=G := by
  let P := ϟ (q:=q) (n:=n) u F
  let T := ϟ (q:=q) (n:=n) u G
  have b (i j) : P i j=P j i := ᾦ F _ _
  have c (i j) : T i j=T j i := ᾦ G _ _
  have d (i) : P i i=T i i := by simp [P,T,ϟ,polar_self,Ζ]
  have e (ij : ϙ q) : P (ģ ij.1) (ģ (Ŋ ij)) = T (ģ ij.1) (ģ (Ŋ ij)) :=
    a (Ç (λ z : ŧ q n s ↦ z.1 (.inl ij)) h)
  have k (ij : ϙ n) : P (ĳ ij.1) (ĳ (Ŋ ij)) = T (ĳ ij.1) (ĳ (Ŋ ij)) :=
    a (Ç (λ z : ŧ q n s ↦ z.2 ij) h)
  have l (i : À q) (j : À n) : P (ģ i) (ĳ j)= T (ģ i) (ĳ j) :=
    a (Ç (λ z : ŧ q n s ↦ z.1 (.inr (i,j))) h)
  have m (i j : À q) : P (ģ i) (ģ j)=T (ģ i) (ģ j) :=
    𝔔 (f:=λ i j ↦ P (ģ i) (ģ j)) (g:=λ i j ↦ T (ģ i) (ģ j))
      (λ _ _ ↦ b _ _) (λ _ _ ↦ c _ _) (λ _ ↦ d _) e i j
  have o (i j : À n) : P (ĳ i) (ĳ j)=T (ĳ i) (ĳ j) :=
    𝔔 (f:=λ i j ↦ P (ĳ i) (ĳ j)) (g:=λ i j ↦ T (ĳ i) (ĳ j))
      (λ _ _ ↦ b _ _) (λ _ _ ↦ c _ _) (λ _ ↦ d _) k i j
  have p (i j : À (n+q)) : P i j = T i j := by
    induction i using 𝒶 with
    | left i =>
      induction j using 𝒶 with
      | left j => exact o i j
      | right j => exact (b _ _).trans ((l j i).trans (c _ _))
    | right i =>
      induction j using 𝒶 with
      | left j => exact l i j
      | right j => exact m i j
  apply Ὰ
  funext z
  rcases z with i | z
  · exact Ζ i
  · change Ó F (ù z.1) (ù (Ŋ z)) = Ó G (ù z.1) (ù (Ŋ z))
    obtain ⟨i,r⟩ := u.surjective z.1
    obtain ⟨j,v⟩ := u.surjective (Ŋ z)
    simpa [P,T,ϟ,r,v] using p i j
lemma Ë0 {d t q : ℕ} (M : ċ (À d) (À t) K) (a : q ≤ M.rank) :
    Á {F : Q d t // Ń M F} * 2^(q*((d-q)*(d-q-1)/2)) ≤ 2^(t*þ d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (a.trans M.rank_le_height)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (a.trans M.rank_le_width)
  simp only [𝔿]
  obtain ⟨u,v,h⟩ := Ê8 M a
  let D := À (n+q) → V (q+s)
  let C := {z : ŧ q n s // ᾃ (ὠ M u v) (ᾋ M u v) z}
  let f (x : {F : Q (n+q) (q+s) // Ń M F}) : D × C :=
    (λ i ↦ x.1 (ù i), ⟨⅂ (q:=q) (n:=n) (s:=s) u (ż v) x.1, λ j c ↦ by
      change ὠ M u v (ż v (ϟ (q:=q) u x.1 (ĳ j.1) (ĳ (Ŋ j)))) c =
        ᾋ M u v j.1 (ż v (ϟ (q:=q) u x.1 (ģ c) (ĳ (Ŋ j)))) -
        ᾋ M u v (Ŋ j) (ż v (ϟ (q:=q) u x.1 (ģ c) (ĳ j.1)))
      rw [Ê6,𝔓,𝔓]; exact x.2 _ _ _⟩)
  have b : õ f := λ x y e ↦ Ë (Ê9 u (ż v) (Ê4 v)
    (é (Ç Ἕ e)) (Ç (λ z : D × C ↦ z.2.1) e))
  have g := ö (2^(q*(n*(n-1)/2))) (Đ f b)
  rw [Œ,ϐ] at g
  exact g.trans ((ð _ (Á1 (ὠ M u v) (ᾋ M u v) h)).trans_eq (by
    simp only [D,V,Α,ŋ,ō,Ç8,←Ο,←ü,þ,Ὠ]))
abbrev Ἒ (d t : ℕ) := ċ (À d) (À t) K
lemma 𝔕 (G X : Type*) [É G] [Ě G] [Ě X] [Ὸ G X]
    [Ě (orbitRel.Quotient G X)] (S : Ć (orbitRel.Quotient G X)) (k : ℕ) :
    (∑o∈S,Nat.card (Ἃ G o.out)^k)*Fintype.card G =
      ∑x : X,if ϒ x∈S then Nat.card (Ἃ G x)^(k+1) else 0 := by
  let e := selfEquivSigmaOrbits G X
  let F (x:X) := if ϒ x∈S then Nat.card (Ἃ G x)^(k+1) else 0
  rw [←e.symm.sum_comp F,Fintype.sum_sigma,Ἠ]
  have a : â (λ o↦o∈S)=S := by ext;simp
  conv_lhs => rw [←a,𝒷]
  apply ᾪ rfl
  intro o _
  have b (x : orbit G o.out) : ϒ x.1=o :=
    (𝒥 x.2).trans (𝒸 o)
  have c (x : orbit G o.out) : F x.1=
      if o∈S then Nat.card (Ἃ G o.out)^(k+1) else 0 := by
    simp only [F,b]
    rw [Ĥ (stabilizerEquivStabilizerOfOrbitRel x.2).toEquiv]
  change _=∑x:orbit G o.out,F x.1
  simp only [c,ᾫ,Ὦ,Ἡ]
  by_cases ho : o∈S
  · simp only [ho,ἇ]
    rw [←card_orbit_mul_card_stabilizer_eq_card_group G o.out,ϓ,
      ←ĕ (α:=Ἃ G o.out)]
    ac_rfl
  · simp [ho]
lemma 𝔖 (G X : Type*) [É G] [Ě G] [Ě X] [Ὸ G X]
    [Ě (orbitRel.Quotient G X)] (l : ℕ) :
    (∑ o : orbitRel.Quotient G X,Á (Ἃ G o.out)^l)*Û G =
      ∑ x : X,Á (Ἃ G x)^(l+1) := by
  simpa using 𝔕 G X univ l
lemma Ë1 (d s r : ℕ) :
    Á {F : Q d s // ∃ M : Ἒ d s, M.rank=r ∧ Ń M F} *
       2^(r*((d-r)*(d-r-1)/2)) ≤ 2^(s*þ d+r*(d+s)) := by
  let : Î (Q d s) := ŵ _ (@Ὰ d s)
  let E := {M : Ἒ d s // M.rank=r}
  let := ę E
  let P (a:E) := {F : Q d s // Ń a.1 F}
  let T := {F : Q d s // ∃ M : Ἒ d s,M.rank=r ∧ Ń M F}
  let f (x:T) : (a:E) × P a := ⟨⟨x.2.choose,x.2.choose_spec.1⟩,⟨x.1,x.2.choose_spec.2⟩⟩
  have b : õ f := λ _ _ e↦Ë (Ç (λ t : (a:E) × P a↦t.2.1) e)
  have c := (Đ
    (λ e : E↦(⟨e.1,e.2.le⟩:{M : Ἒ d s // M.rank ≤ r}))
    (λ _ _ h↦Ë (Ç (λ z : {M : Ἒ d s // M.rank ≤ r}↦z.1) h))).trans (𝖒 d s r)
  have h := ö (2^(r*((d-r)*(d-r-1)/2))) (Đ f b)
  rw [ὂ,Ἠ] at h
  have g (a:E) : Á (P a)*2^(r*((d-r)*(d-r-1)/2)) ≤ 2^(s*þ d) := Ë0 a.1 a.2.ge
  apply (h.trans (Β (λ a _↦g a))).trans
  rw [ᾫ,Ὦ,←ĕ,ᾩ,ü,Ĩ (2^(s*þ d))]
  exact ö _ c
lemma Ë2 (d s t r : ℕ) (D : ℝ) (a : 10000 ≤ d) (b : 1 ≤ r) (c : r ≤ s)
    (e : (s:ℝ)+t ≤ 51*(d:ℝ)/100) :
    let C : ℝ := (r*((d-r)*(d-r-1)/2):ℕ)
    let A : ℝ := s*D+r*(d+s)-C
    let U : ℝ := s*D+d^2
    A+(U-A)/1000+t*(D-s+(s+1)*r)-(d^2+s^2-d-s) ≤ (s+t)*D-d^2-(s+t)^2-21*d^2/400 := by
  have f : s ≤ d := by exact_mod_cast (show (s:ℝ) ≤ d by linarith [show (0:ℝ) ≤ t by positivity,show (0:ℝ) ≤ d by positivity])
  have g : (((d-r)*((d-r)-1)/2:ℕ):ℝ) = (((d-r:ℕ):ℝ)^2-(d-r:ℕ))/2 := by
    have h := Ϲ (d-r); dsimp [þ] at h
    have j : 2*(((d-r:ℕ):ℝ)+(((d-r)*((d-r)-1)/2:ℕ):ℝ))=((d-r:ℕ):ℝ)^2+(d-r:ℕ) := by exact_mod_cast h
    linarith
  have k : ((r*((d-r)*(d-r-1)/2):ℕ):ℝ)=(r:ℝ)*(((d:ℝ)-r)^2-((d:ℝ)-r))/2 := by
    rw [ὲ,g,𝒰 (c.trans f)]; ring
  rw [k]
  have hd' : (10000:ℝ) ≤ d := by exact_mod_cast a
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast b
  have hrs' : (r:ℝ) ≤ s := by exact_mod_cast c
  have l : (0:ℝ) ≤ d := by linarith
  have m : (0:ℝ) ≤ s := by positivity
  have n : (0:ℝ) ≤ t := by positivity
  have o : (0:ℝ) ≤ r := by linarith
  have p := 𝓊 (by positivity : (0:ℝ) ≤ s+t) e
  have q : (t:ℝ)*(s+1) ≤ 0.067*(d:ℝ)^2 := by nlinarith only [ņ hd' l,p,Ŕ ((t:ℝ)-s),n,m,e]
  have u : (t:ℝ)*(s+t) ≤ 0.261*(d:ℝ)^2 := by nlinarith only [ņ (show (t:ℝ) ≤ s+t by linarith) (by positivity : (0:ℝ) ≤ s+t),p,Ŕ (d:ℝ)]
  have v : (d:ℝ)+s ≤ 0.001*(d:ℝ)^2 := by nlinarith only [ņ hd' l,e,n]
  have w := ņ q o
  have x := Ἤ v o
  by_cases y : r ≤ 7
  · have hl' : (r:ℝ) ≤ 7 := by exact_mod_cast y
    have z : 0.45*(d:ℝ)^2 ≤ (((d:ℝ)-r)^2-((d:ℝ)-r))/2 := by nlinarith only [𝓊 (by positivity : (0:ℝ) ≤ 0.99*d) (by linarith : 0.99*(d:ℝ) ≤ d-r),ņ hd' l,hr']
    nlinarith only [Ἤ z o,w,x,v,u,ņ hr' (Ŕ (d:ℝ)),Ŕ (d:ℝ)]
  · have α : (8:ℝ) ≤ r := by exact_mod_cast (show 8 ≤ r by omega)
    have z : 0.115*(d:ℝ)^2 ≤ (((d:ℝ)-r)^2-((d:ℝ)-r))/2 := by nlinarith only [𝓊 (by positivity : (0:ℝ) ≤ 0.49*d) (by linarith : 0.49*(d:ℝ) ≤ d-r),ņ hd' l,hr']
    nlinarith only [Ἤ z o,w,x,v,u,ņ α (Ŕ (d:ℝ)),Ŕ (d:ℝ)]
lemma Ë3 {d s z : ℕ} (b : 64 ≤ d) (a : L d)
    (c : 64*z ≤ s*d*Ģ a) :
    Nat.card (Ś a (1 : L s))*2^z ≤ Nat.card (Q d s) := by
  let r := Ģ a
  by_cases h : 4*r ≤ d
  · have e : d ≤ 64*(d-2*r) := by omega
    have f := ð (s*r) e
    have g : z ≤ s*r*(d-2*r) := by nlinarith [f,c]
    exact (ð _ (à g)).trans (𝔒 a)
  · obtain ⟨k,o,p⟩ := 𝔐 a
    change r ≤ 2*k+2 at o
    have j : 2*r ≤ 5*k := by omega
    have l : d ≤ 4*r := by omega
    have m : 1 ≤ k := by omega
    have div : k*(k-1) ≤ 2*(k*(k-1)/2)+1 := by omega
    have n : d*r ≤ 64*(k+k*(k-1)/2) := by nlinarith [(Ī j j),(ö r l),(Ç (k*·) (show k-1+1=k by omega)),div,m]
    have g : z ≤ s*(k+k*(k-1)/2) := by nlinarith [c,(ð s n)]
    rw [ἑ]
    exact (ð _ (à g)).trans (𝓨 1 p)
def ἷ {d s : ℕ} (q : Q d s) : ŗ (L d) :=
  (ŭ (ą d s) q).comap (MonoidHom.inl (L d) (L s))
lemma Ë4 {d s : ℕ} (q : Q d s) (a : L d) :
    a∈ἷ q ↔ ∀x,q x=q (a x) := by
  constructor
  · intro h x
    have eq := Ç (λ z : Q d s↦z (a x)) h
    change q (a.symm (a x))=q (a x) at eq
    rwa [(è a)] at eq
  · intro h;apply ἠ;intro x
    exact (h (a.symm x)).trans (Ç q ((ç a) x))
lemma Ë5 {d s h : ℕ} (b : 64 ≤ d) (k : 0 < h) (l : 192*h ≤ s)
    [Ě (Q d s)] :
    (∑q : Q d s,Á (ἷ q)^h) ≤ 2*Û (Q d s) := by
  let := ę (L d)
  let m (a : L d) := â (λ q : Q d s↦∀x,q x=q (a x))
  let n (t : À h→L d) := (἖ m t).card
  let R (t : À h→L d) := univ.sup (λ i↦Ģ (t i))
  let S (r : ℕ) := â (λ t : À h→L d ↦ R t=r)
  let Z := Û (Q d s)
  have o (a : L d) : (m a).card=Á (Ś a (1:L s)) := by
    let e : m a ≃ Ś a (1:L s) := ά (λ q↦by change q∈â _ ↔ _; simp [mem_filter])
    simpa using Ĥ e
  have p (r : ℕ) : (S r).card ≤ 2^(2*d*r*h) := by
    let T := â (λ a : L d↦Ģ a ≤ r)
    have u : T.card ≤ 2^(2*d*r) := by
      rw [←Ἶ,Ĥ (ά (λ _↦by simp [T]) : T ≃ {a : L d // Ģ a ≤ r})]
      exact ℧ d r
    have sub : S r ⊆ piFinset (λ _ : À h↦T) := λ t u ↦ 𝕌.mpr λ i ↦
      mem_filter.mpr ⟨ϩ _, (Ῥ (f:=λ j↦Ģ (t j)) (ϩ i)).trans_eq (mem_filter.mp u).2⟩
    have c := ᾮ sub; rw [𝒳] at c; rw [Ὣ]; exact c.trans (Γ u _)
  have v (r : ℕ) (hr : 0 < r) : (∑t∈S r,n t)*2^d ≤ Z := by
    have w (t) (u : t∈S r) : n t*2^d*2^(2*d*r*h) ≤ Z := by
      have : Nonempty (À h) := Fin.pos_iff_nonempty.mp k
      obtain ⟨i,_,η⟩ := Ύ univ 𝒹 (λ i↦Ģ (t i))
      have eq : Ģ (t i)=r := η.symm.trans (mem_filter.mp u).2
      have Ż : 64*(2*d*r*h+d) ≤ s*d*Ģ (t i) := by
        rw [eq]; nlinarith [ö (d*r) l, ῧ d hr, ῧ (d*r) k]
      have sub : ἖ m t ⊆ m (t i) := λ q θ ↦ by simp [἖] at θ; exact θ i
      have y := (ᾮ sub).trans_eq (o (t i))
      simpa [ϐ,←ϑ,ᾓ d] using (ö _ y).trans ((Ë3 b _ Ż).trans_eq ĕ)
    have z := (S r).sum_le_card_nsmul _ _ w; rw [←Ἠ,←Ἠ,Ἡ,𝒨] at z
    exact ϣ (z.trans ((ö Z (p r)).trans_eq (Ĩ ..))) (Ť _)
  have α : (∑t∈S 0,n t) ≤ Z := by
    have β : (S 0).card ≤ 1 := by simpa using p 0
    simpa [Ἡ] using ((S 0).sum_le_card_nsmul _ _ (λ t _↦card_le_univ _)).trans (ö Z β)
  have γ := (range d).sum_le_card_nsmul _ _ (λ i _↦v (i+1) (𝒺 _))
  rw [←Ἠ,card_range,Ἡ,𝒨] at γ
  have δ : (∑i∈range d,∑t∈S (i+1),n t) ≤ Z := ϣ
    (γ.trans ((ö Z ΅.le).trans_eq (Ĩ ..))) (Ť _)
  have ε := 𝓋 (s:=(univ : Ć (À h→L d))) (t:=range (d+1)) (g:=R)
    (λ t _↦mem_range.mpr (𝕅 (Finset.sup_le λ i _↦by have h' := (Ê ((t i).toLinearMap-œ)).finrank_le; simpa [Ξ] using h'))) n
  change (∑j∈range (d+1),∑t∈S j,n t)=∑t,n t at ε; rw [sum_range_succ'] at ε
  have ζ (q : Q d s) : (Ϟ m q).card=Á (ἷ q) := by
    simpa using Ĥ (ά (λ a↦by simp [Ϟ,m,Ë4]) : Ϟ m q ≃ ἷ q)
  simp_rw [←ζ]; rw [𝔏]; change (∑t,n t) ≤ 2*Z; omega
lemma Ë6 {d s : ℕ} (q : Q d s) :
    Á (ŭ (ą d s) q) ≤ 2^(s*s)*Á (ἷ q) := by
  let S := ŭ (ą d s) q
  let p := (MonoidHom.snd (L d) (L s)).comp (Ö S)
  let f (x : p.ker) : ἷ q :=
    ⟨x.1.1.1,by
      have a := x.2
      change (x.1.1.1,1)∈S
      rw [←a];exact x.1.2⟩
  have b : õ f := by
    intro x y e
    apply Ë;apply Ë
    exact Ġ (Ç (λ t : ἷ q ↦ t.1) e)
      ((x.2).trans (y.2).symm)
  have c := Ī (p.range.card_le_card_group.trans (ᾀ s)) (Đ f b)
  rwa [←ᾬ,p.ker.index_mul_card] at c
lemma Ë7 {d s l : ℕ} (a : 64 ≤ d) (b : 192*(l+1) ≤ s)
    (c : s ≤ d) (e : max (἗ (2*(l+1)) 1 (l+1)) (32*(2*(l+1))) ≤ d)
    (S : Ć (ŉ d s)) :
    (∑o∈S,Nat.card (ŭ (ą d s) o.out)^l)*2^(s*s)≤
      2^(s*(d+d*(d-1)/2)) := by
  classical
  let := ę (Q d s)
  let := ę (ą d s)
  let := ę (ŉ d s)
  let M := ∑o∈S,Nat.card (ŭ (ą d s) o.out)^l
  let Z := Nat.card (Q d s)
  let f := d*(d-1)+s*(s-1)
  have g : 2^f ≤ Fintype.card (ą d s) := by
    rw [←ĕ];change 2^(d*(d-1)+s*(s-1)) ≤ Nat.card (L d × L s)
    rw [ϑ,Œ]
    exact Ī (Ά d) (Ά s)
  have j := (ð M g).trans
    (((ö _ (𝓆 (𝕒 S) (by simp))).trans_eq (𝔖 (ą d s) (Q d s) l)))
  have k : Z=2^(s*(d+d*(d-1)/2)) := ἑ _ _
  rw [←k]
  have m (x : ℕ) : x*(x-1)+x=x*x := by cases x with | zero => rfl | succ n => simp; ring
  have p {A B L K : ℕ} (h : A*2^L ≤ B*2^K) (hk : K+s*s ≤ L) : A*2^(s*s) ≤ B := ϣ (by rw [ϐ,←ü,ᾓ (s*s)]; exact (ð _ (à hk)).trans h) (Ť _)
  have r := m d; have t := m s
  have u := ð d a
  by_cases large : d ≤ 2*(l+1)*s
  · have v := Ê1 (h:=l+1) (A:=2*(l+1)) (B:=1)
        (by omega) large (by simpa using c) e
    have upper' : M*2^f ≤ Z*2^1 := by
      simpa [Z,ĕ,῵,Ĩ 2] using (j.trans v)
    exact p upper' (by dsimp [f];nlinarith [r,t,u,c,a])
  · have w : (∑q : Q d s,Nat.card (ŭ (ą d s) q)^(l+1)) ≤ 2*Fintype.card (Q d s)*2^(s*s*(l+1)) := by
      have y := Β (s:=univ) (λ (q : Q d s) _↦Γ (Ë6 q) (l+1))
      simp_rw [Nat.mul_pow,←Ὣ] at y; rw [←ᾨ] at y
      exact y.trans ((ð _ (Ë5 a (𝒺 l) b)).trans_eq (Ĩ ..))
    have z := j.trans w
    have upper' : M*2^f ≤ Z*2^(1+s*s*(l+1)) := by
      apply z.trans_eq
      rw [ü 2 1,῵]
      dsimp [Z];rw [ĕ];ac_rfl
    apply p upper'
    dsimp [f]
    nlinarith [(ö s (Nat.le_of_lt (ῶ large))),(ð d c),r,t,u,a,c]
def ᾌ {d t : ℕ} (M : ċ (À d) (À t) K)
    (a : L d) (b : L t) :=
  (toMatrix' a.symm.toLinearMap)ᵀ * (M * toMatrix' b.symm.toLinearMap)
lemma Ń.change {d t : ℕ} {M : ċ (À d) (À t) K} {F : Q d t}
    (h : Ń M F) (a : L d) (b : L t) :
    Ń (ᾌ M a b) ((a,b) • F) := by
  have c (x : V d) (w : V t) : ó (ᾌ M a b) x w = ó M (a.symm x) (b.symm w) := by
    simp only [ó,ᾌ,←Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,𝒻,𝒻]; rfl
  have e (x y : V d) : polar ((a,b) • F) x y = b (polar F (a.symm x) (a.symm y)) := by
    change b (F (a.symm (x+y))) - b (F (a.symm x)) - b (F (a.symm y)) = _; simp [polar,Ĺ,Ὼ]
  intro x y z; simp [e,c,b.symm_apply_apply]; exact h _ _ _
section
variable {d t : ℕ}
lemma 𝔗 {k : ℕ} (f g : V k → K) (a : f 0=g 0)
    (c : ∀u v,f (u+v)=f u+f v) (e : ∀u v,g (u+v)=g u+g v)
    (h : ∀i,f (ù i)=g (ù i)) (x : V k) : f x=g x := by
  induction x using 𝒠 with
  | zero => exact a
  | add u v hu hv => rw [c,e,hu,hv]
  | single i b =>
    rcases (show ∀ b : K,b=0 ∨ b=1 by decide) b with rfl|rfl
    · simpa [Pi.single_zero] using a
    · exact h i
def ⅃ (b : Ď (V t) →* (Ď (V d) →* Ă)) :
    ċ (À d) (À t) K := λ i j ↦ (b (.ofAdd (ù j)) (.ofAdd (ù i))).toAdd
lemma Ë8 (b : Ď (V t) →* (Ď (V d) →* Ă)) (x : V d) (w : V t) :
    ó (⅃ b) x w = (b (.ofAdd w) (.ofAdd x)).toAdd := by
  let M := ⅃ b
  apply 𝔗 (λ x ↦ ó M x w) (λ x ↦ (b (.ofAdd w) (.ofAdd x)).toAdd) _ _ _ _ x
  · simp [ó]
  · intro u v
    exact add_dotProduct u v _
  · intro u v
    exact Ç Ľ ((b (.ofAdd w)).map_mul (.ofAdd u) (.ofAdd v))
  · intro i
    apply 𝔗 (λ w ↦ ó M (ù i) w) (λ w ↦ (b (.ofAdd w) (.ofAdd (ù i))).toAdd) _ _ _ _ w
    · simp [ó]
    · intro u v
      simp [ᾊ,Matrix.mulVec_add]
    · intro u v
      exact Ç (λ h : Ď (V d) →* Ă ↦ (h (.ofAdd (ù i))).toAdd)
        (b.map_mul (.ofAdd u) (.ofAdd v))
    · intro j
      rw [ᾊ]
      change (∑ k,M i k * (἟ j 1 : V t) k)=M i j
      simp [ϥ]
def ŝ (F : Q d t) : ğ K (V t) :=
  span K (Set.range (λ p : V d × V d ↦ polar F p.1 p.2))
end
section
variable {d t : ℕ} (B : V d →+ V d →+ V t)
def Ŵ (w : V t) : Ô B := ⟨0,w⟩
def ᾍ (x : V d) : Ô B := ⟨x,0⟩
lemma 𝔘 (w v : V t) : Ŵ B (w+v) = Ŵ B w * Ŵ B v := by
  apply Ô.ext <;> simp [Ŵ]
def Ë9 (H : ŗ (Ô B)) : ğ K (V t) where
  carrier := {w | Ŵ B w ∈ H}
  zero_mem' := H.one_mem
  add_mem' hu hv := by rw [Set.mem_ofPred_eq,𝔘];exact H.mul_mem hu hv
  smul_mem' k w hw := by
    rcases (show ∀ z : K,z=0 ∨ z=1 by decide) k with rfl|rfl
    · rw [ἧ];exact H.one_mem
    · rwa [℄]
lemma Ì0 (x y : V d) :
    ⁅ᾍ B x,ᾍ B y⁆ = Ŵ B (polar (ė B) x y) := by
  rw [Ô.№]
  apply Ô.ext
  · rfl
  · change B x y - B y x = B (x+y) (x+y) - B x x - B y y
    simp [Ĺ]
    have h (w : V t) : -w=w := by ext i; exact (show ∀b : K,-b=b by decide) (w i)
    rw [𝓇,h]
    abel
lemma ⅄ : ã (Ô.projection B) :=
  λ x ↦ ⟨ᾍ B (Æ x),rfl⟩
end
def Ἓ {d t : ℕ} (F : Q d t) : ğ K (ċ (À d) (À t) K) where
  carrier := {M | Ń M F}
  zero_mem' := by intro x y z; simp [ó]
  add_mem' := by
    intro M N e f x y z
    have c (x : V d) (w : V t) : ó (M+N) x w=ó M x w+ó N x w := by
      simp [ó,℀]
    rw [c,c,c,e x y z,f x y z]
    abel
  smul_mem' := by
    intro a M e
    rcases (show ∀b:K,b=0 ∨ b=1 by decide) a with rfl|rfl
    · rw [ἧ]; intro x y z; simp [ó]
    · rwa [℄]
section
variable {d s : ℕ}
def ļ (F : Q d s) : ℕ := univ.sup (λ M : Ἓ F ↦ M.1.rank)
lemma Ń.rank_le_peak {M : ċ (À d) (À s) K} {F : Q d s} (h : Ń M F) :
    M.rank ≤ ļ F := by
  let x : Ἓ F := ⟨M,h⟩
  let f (N : Ἓ F) := N.1.rank
  exact Ῥ (s:=univ) (b:=x) (f:=f) (ϩ x)
lemma ⅊ (F : Q d s) :
    ∃M : ċ (À d) (À s) K,Ń M F ∧ M.rank=ļ F := by
  obtain ⟨M,_,h⟩ := Ύ univ (𝒹 (α:=Ἓ F))
    (λ M : Ἓ F↦M.1.rank)
  exact ⟨M.1,M.2,h.symm⟩
lemma Ì1 (M : ċ (À d) (À s) K) (a : L d) (b : L s) :
    (ᾌ M a b).rank=M.rank := by
  have Č {k : ℕ} (e : L k) : IsUnit (toMatrix' (Ù e)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective))
  have c := Č a.symm
  rw [←Matrix.det_transpose] at c
  rw [ᾌ,Matrix.rank_mul_eq_right_of_isUnit_det _ _ c,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Č b.symm)]
lemma 𝔙 (g : ą d s) (F : Q d s) : ļ (g•F)=ļ F := by
  have a (v : ą d s) (G : Q d s) : ļ G ≤ ļ (v•G) := by
    obtain ⟨M,b,c⟩ := ⅊ G
    rw [←c,←Ì1 M v.1 v.2]
    exact (b.change v.1 v.2).rank_le_peak
  exact ϧ (by simpa using a g⁻¹ (g•F)) (a g F)
end
lemma Ì2 {N M L : ℕ} (h : N*2^L ≤ 2^M) :
    (N:ℝ)≤(2:ℝ)^((M:ℝ)-L) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Ρ,Ρ,le_div_iff₀ (by positivity)]
  exact_mod_cast h
abbrev ό (k : ℕ) := (k+1)*1000
abbrev ᾎ (k : ℕ) := max 10000 (max (἗ (2*ό k) 1 (ό k)) (32*(2*ό k)))
lemma Ì3 {d s k : ℕ} [Ě (Q d s)] [Ě (ą d s)]
    [Ě (ŉ d s)] (a : ᾎ k ≤ d) (b : 192*ό k ≤ s) (e : s ≤ d) :
    ∑q : Q d s,Nat.card (Ἃ (ą d s) q)^(ό k) ≤ 2^(s*þ d+d^2) := by
  let h := ό k
  have f : h-1+1=h := ἡ (by dsimp [h,ό];omega)
  have g : max (἗ (2*(h-1+1)) 1 (h-1+1)) (32*(2*(h-1+1))) ≤ d := by
    rw [f];exact (ὰ ..).trans a
  have h' := Ë7 (l:=h-1) ((show 64 ≤ 10000 by decide).trans ((Ἂ ..).trans a))
    (by rwa [f]) e g (univ : Ć (ŉ d s))
  have j := 𝔖 (ą d s) (Q d s) (h-1)
  rw [f] at j
  have m : Fintype.card (ą d s) ≤ 2^(d^2+s^2) := by
    rw [←ĕ,ü,sq,sq,Œ]
    exact Ī (ᾀ d) (ᾀ s)
  apply ϣ (c:=2^(s*s)) _ (Ť _)
  rw [←j,Nat.mul_right_comm]
  apply (Ī h' m).trans_eq
  rw [←ü,←ü,sq s]
  congr 1; unfold þ; omega
lemma Ì4 {d s : ℕ} (q : Q d s) :
    ļ ((ϒ q : ŉ d s).out)=ļ q := by
  have h : (ϒ ((ϒ q : ŉ d s).out) : ŉ d s)=ϒ q :=
    𝒸 _
  obtain ⟨g,a⟩ := 𝒼.mp (𝒽 h)
  rw [←a,𝔙]
abbrev Ş {d s : ℕ} (q : Q d s) := Nat.card (Ἃ (ą d s) q)
lemma Ì5 {d s t k r : ℕ} [Ě (Q d s)] [Ě (ą d s)] [Ě (ŉ d s)]
    (S : Ć (ŉ d s)) (b : ∀o∈S, ļ o.out=r) (c : 1 ≤ r) (f : r ≤ s)
    (g : ᾎ k ≤ d) (j : 192*ό k ≤ s) (l : (s:ℝ)+t ≤ 51*(d:ℝ)/100) :
    (∑o∈S,(Ş o.out:ℝ)^k) *
        2^((t:ℝ)*(þ d-s+(s+1)*r)) ≤
      2^(((s:ℝ)+t)*þ d-d^2-((s:ℝ)+t)^2-21*(d:ℝ)^2/400) := by
  classical
  let T := â (λ q : Q d s↦(ϒ q : ŉ d s)∈S)
  let C := r*((d-r)*(d-r-1)/2)
  let A : ℝ := (s:ℝ)*þ d+r*(d+s)-(C:ℝ)
  let U : ℝ := (s:ℝ)*þ d+(d:ℝ)^2
  let W := ∑o∈S,(Ş o.out:ℝ)^k
  let Z : ℝ := 2^((t:ℝ)*(þ d-s+(s+1)*r))
  let L : ℝ := (d:ℝ)^2+(s:ℝ)^2-d-s
  let F : ℝ := ((s:ℝ)+t)*þ d-d^2-((s:ℝ)+t)^2-21*(d:ℝ)^2/400
  have m : (T.card:ℝ) ≤ 2^A := by
    have w (q : T) : ∃M : Ἒ d s,M.rank=r ∧ Ń M q.1 := by
      obtain ⟨M,h,α⟩ := ⅊ q.1
      exact ⟨M,α.trans ((Ì4 q.1).symm.trans (b _ (mem_filter.mp q.2).2)),h⟩
    have le := Đ
      (λ q : T↦(⟨q.1,w q⟩ : {F : Q d s // ∃M : Ἒ d s,M.rank=r ∧ Ń M F}))
      (λ _ _ β↦Ë (Ç (λ z : {F : Q d s // ∃M : Ἒ d s,M.rank=r ∧ Ń M F}=>z.1) β))
    rw [Ἶ] at le
    simpa [A,C,ὅ,ὲ] using (Ì2 ((ö (2^C) le).trans (Ë1 d s r)))
  have p : s ≤ d := by exact_mod_cast (show (s:ℝ) ≤ d by linarith [show (0:ℝ) ≤ t by positivity,show (0:ℝ) ≤ d by positivity])
  have u : ∑q∈T,(Ş q:ℝ)^((k+1)*1000) ≤ 2^U := by
    have h := ((𝓆 (𝕒 T) (λ x _ _↦Ÿ _)).trans
      (Ì3 (k:=k) g j p))
    dsimp [U]
    rw [←ὲ,←𝒾,←ὅ,Ρ]
    exact_mod_cast h
  have v : W*(Û (ą d s):ℝ)=∑q∈T,(Ş q:ℝ)^(k+1) := by
    have h := 𝔕 (ą d s) (Q d s) S k
    rw [←𝒷] at h
    dsimp [W,T,Ş]
    exact_mod_cast h
  have y : (2:ℝ)^L≤(Û (ą d s):ℝ) := by
    have h := Ī (Ά d) (Ά s)
    rw [←ϑ,←Œ] at h
    rw [ĕ] at h
    have pred (n:ℕ) : ((n*(n-1):ℕ):ℝ)=(n:ℝ)^2-n := by cases n with | zero => simp | succ n => simp; ring
    have eq : L=((d*(d-1)+s*(s-1):ℕ):ℝ) := by dsimp [L];rw [ὅ,pred,pred];ring
    rw [eq,Ρ]
    exact_mod_cast h
  have e : W*2^L ≤ 2^(A+(U-A)/1000) :=
    ((Ἤ y (sum_nonneg λ _ _↦by positivity)).trans_eq v).trans (Ê3 T Ş (k+1) m u)
  apply le_of_mul_le_mul_right (a:=(2:ℝ)^L) _ (by positivity)
  rw [mul_right_comm]
  apply (ņ e (show 0 ≤ Z by dsimp [Z];positivity)).trans
  dsimp [Z]
  rw [←Ἣ (by norm_num : (0:ℝ) < 2),←Ἣ (by norm_num : (0:ℝ) < 2)]
  exact ` one_le_two (by linarith [(Ë2 d s t r (þ d) ((Ἂ ..).trans g) c f l)])
lemma Ì6 {d s t k : ℕ} (S : Ć (ŉ d s))
    (a : ∀o∈S,0 < ļ o.out)
    (b : ᾎ k ≤ d) (c : 192*ό k ≤ s) (e : (s:ℝ)+t ≤ 51*(d:ℝ)/100) :
    ∑o∈S,(Ş o.out:ℝ)^k*2^((t:ℝ)*(þ d-s+(s+1)*ļ o.out)) ≤
      2^(((s:ℝ)+t)*þ d-d^2-((s:ℝ)+t)^2-(d:ℝ)^2/25) := by
  let := ę (Q d s)
  let := ę (ą d s)
  let := ę (ŉ d s)
  let f := Icc 1 s
  let g (o : ŉ d s) := ļ o.out
  have j (o) (x:o∈S) : g o∈f := by
    obtain ⟨M,h,eq⟩ := ⅊ o.out
    exact mem_Icc.mpr ⟨a o x,eq.ge.trans M.rank_le_width⟩
  let Ϭ (o : ŉ d s) := (Ş o.out:ℝ)^k*2^((t:ℝ)*(þ d-s+(s+1)*g o))
  let F : ℝ := ((s:ℝ)+t)*þ d-d^2-((s:ℝ)+t)^2
  have l (r) (hr:r∈f) :
      ∑o∈S.filter (λ o↦g o=r),Ϭ o ≤ 2^(F-21*(d:ℝ)^2/400) := by
    let T := S.filter (λ o↦g o=r)
    let Z : ℝ := 2^((t:ℝ)*(þ d-s+(s+1)*r))
    have eq (o) (x:o∈T) : Ϭ o=(Ş o.out:ℝ)^k*Z := by
      dsimp [Ϭ,Z];rw [(mem_filter.mp x).2]
    have m := Ì5 T (λ o x↦(mem_filter.mp x).2) (mem_Icc.mp hr).1
      (mem_Icc.mp hr).2 b c e
    exact ((ᾪ rfl eq).trans (Ἠ ..).symm).le.trans m
  have p := Β l
  rw [𝓋 j,ᾫ,Ἡ] at p
  have q : (10000:ℝ) ≤ d := by exact_mod_cast (show 10000 ≤ d from (Ἂ ..).trans b)
  have u : (f.card:ℝ) ≤(2:ℝ)^((d:ℝ)^2/80) := by
    have v : f.card=s := by simp [f]
    rw [v]
    have w : (s:ℝ) ≤ d := by linarith [show (0:ℝ) ≤ t by positivity]
    have h : (d:ℝ) ≤ 2^(d:ℝ) := by rw [Ρ];exact_mod_cast (΅ (n:=d)).le
    exact (w.trans h).trans (` one_le_two (by
      nlinarith [ņ q (show (0:ℝ) ≤ d by positivity)]))
  apply (p.trans (ņ u (by positivity))).trans_eq
  rw [←Ἣ (by norm_num : (0:ℝ) < 2)]
  congr 1
  dsimp [F];ring
abbrev Ì7 (d s : ℕ) := V d →+ V d →+ V s
structure 𝔚 {m d s : ℕ} (x : ŕ m d s) where
  Ŀ : ἵ d s
  ď : Ì7 d s
  ᾱ : Ô ď ≃* Ŀ.ë
  ℅ : Ā x.1 →* Ŀ.ë
  Ħ : ã ℅
  ϔ : ℅.ker ≤ Ì (Ā x.1)
  Ϭ : ∀ k, Nat.card (ī (Ā x.1))^k ≤
    2^(k*d*(m-d)) * Ş (ė ď)^k
lemma Ì8 {m d s : ℕ} (x : ŕ m d s) : Nonempty (𝔚 x) := by
  let P := Ā x.1
  let K := Ì P
  let Y := P ⧸ K
  let p := ă K
  have a := đ K
  have b := Ὗ x.1
  obtain ⟨_,_,_,_,n,B,rfl,⟨e⟩⟩ := 𝔎 b x.2.1 x.2.2
  have c : Nat.card Y=2^(d+s) := by
    rw [←Ĥ e.toEquiv,Ô.card,ü,Α,ŋ,
      Α,ŋ,ō]
  have ϫ : Nat.card (È Y)=2^s := by
    rw [←ϕ c]
    exact x.2.2
  have g : Nat.card (Y ⧸ È Y)=2^d := by
    have h := (È Y).card_eq_card_quotient_mul_card_subgroup
    rw [c,ϫ,ü] at h
    exact 𝔧 (Ť _) h.symm
  have k (z : Y ⧸ È Y) : z*z=1 := by
    obtain ⟨y,rfl⟩ := đ (È Y) z
    rw [←ì]
    exact (ľ _).mpr (ĉ ⟨y,rfl⟩)
  obtain ⟨j⟩ := Ἇ k g
  let f := j.toMonoidHom.comp (ă (È Y))
  have ker : f.ker=È Y := by
    rw [←ţ (È Y)]
    ext y
    exact j.map_eq_one_iff
  have l : Ì Y=⊥ :=
    (὚ p a).symm.trans ((Ῡ _).mpr (ţ K).ge)
  let R : ἵ d s := ⟨ἅ Y,c,f,j.surjective.comp (đ (È Y)),ker,l,ϫ⟩
  exact ⟨⟨R,B,e,p,a,(ţ K).le,n⟩⟩
def ş {m d s : ℕ} (x : ŕ m d s) : 𝔚 x :=
  (Ì8 x).some
def ń {m d s : ℕ} (x : ŕ m d s) : ŉ d s :=
  ϒ (ė (ş x).ď)
lemma ⅋ {m d s : ℕ} (x : ŕ m d s) :
    Ş (ń x).out=Ş (ė (ş x).ď) ∧
    ļ (ń x).out=ļ (ė (ş x).ď) := by
  have h : (ϒ (ń x).out : ŉ d s)=ϒ (ė (ş x).ď) :=
    𝒸 (ń x)
  obtain ⟨g,a⟩ := 𝒼.mp (𝒽 h)
  exact ⟨(Ĥ (MulAction.stabilizerEquivStabilizer a.symm).toEquiv).symm,
    by rw [←a,𝔙]⟩
lemma 𝔛 {m d s t : ℕ} (b : d+s+t=m) (x y : ŕ m d s)
    (h : ń y=ń x) :
    y.1.1 ∈ ũ (ş x).Ŀ.ë (d+s) t := by
  obtain ⟨g,e⟩ := 𝒼.mp (𝒽 h)
  let j := ((È0 g _).trans (È2 (λ v ↦ Ç (λ q : Q d s ↦ q v) e))).symm
  let a := (ş y).ᾱ.symm.trans (j.trans (ş x).ᾱ)
  let f := (Õ a).comp (ş y).℅
  have ϔ : f.ker ≤ Ì (Ā y.1) := by
    intro z c
    exact (ş y).ϔ (a.map_eq_one_iff.mp c)
  exact ⟨Ā y.1,b ▸ Ὗ y.1,⟨f,a.surjective.comp (ş y).Ħ,ϔ⟩,y.1.2.choose_spec.2⟩
lemma Ì9 {m d s t : ℕ} (c : d+s+t=m) (x : ŕ m d s) :
    (â (λ y : ŕ m d s↦ń y=ń x)).card ≤
       (ũ (ş x).Ŀ.ë (d+s) t).ncard := by
  let U := ũ (ş x).Ŀ.ë (d+s) t
  let := (È9 _ (ş x).Ŀ.İ t).fintype
  let f : ↑(â (λ y : ŕ m d s↦ń y=ń x)) → U := λ y↦⟨y.1.1.1,𝔛 c x y.1 (mem_filter.mp y.2).2⟩
  have e : õ f := by
    intro a b eq
    apply Ë
    apply Ë
    exact Ë (Ç (λ z : U↦z.1) eq)
  have := Đ f e
  rwa [Nat.card_coe_set_eq,ĕ,῝] at this
lemma Í0 {a b : ℕ} (S : ğ K (ċ (À a) (À b) K))
    (R : ℕ) (d : ∀ A:S,A.1.rank ≤ R) : finrank K S ≤ max a b*R := by
  have l : ∀ {a b : ℕ} (h : b ≤ a) (S : ğ K (ċ (À a) (À b) K)) (R : ℕ)
      (d : ∀ A:S,A.1.rank ≤ R), finrank K S ≤ a*R := by
    intro a b h S R d
    let e : ċ (À a) (À b) K ≃ₗ[K] (V b →ₗ[K] V a) := Matrix.toLin'
    let P := S.map e.toLinearMap
    have m (f : P) : finrank K (LinearMap.range f.1) ≤ R := by obtain ⟨z,ν,eq⟩ := f.2; rw [←eq]; exact d ⟨z,ν⟩
    suffices bound : finrank K P ≤ a*R by rwa [←(e.submoduleMap S).finrank_eq] at bound
    have o : finrank K (V b →ₗ[K] V a) = b*a := by simpa [Ξ] using ῜ K K (V b) (V a)
    by_cases large : b ≤ R
    · exact (Ὥ P).trans (o.le.trans (by simpa [Ĩ] using ö a large))
    have p : a ≠ 0 := by omega
    let E := GaloisField 2 a
    have r : finrank K E = a := GaloisField.finrank 2 p
    obtain ⟨f,hf⟩ : ∃ f : V b →ₗ[K] E, õ f := finrank_le_iff_exists_linearMap.mp (by rw [r,Ξ]; exact h)
    let q : E ≃ₗ[K] V a := ῞ (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (r.trans (Ξ K).symm))
    let n := b - R
    let s (c : À n → E) : E[X] := ∑ i : À n, monomial (2^i.1) (c i)
    let t : (À n → E) →ₗ[K] E →ₗ[K] E :=
      ⟨⟨λ c ↦ (⟨⟨λ x ↦ ∑ i, c i * iterateFrobenius E 2 i.1 x, by simp⟩, λ x y ↦ by simp [ἆ,Ϥ]⟩ : E →+ E).toZModLinearMap 2,
        λ c w ↦ by ext x; change (∑ i, (c i + w i)*_) = _; simp [Ὤ,Ϥ]⟩,
       λ k c ↦ by
         rcases Ő k with rfl|rfl
         · simp only [Ἥ,ἧ]; ext x; change (∑ i, (0:À n→E) i*_) = (0:E); simp
         · simp⟩
    let C : (À n → E) →ₗ[K] (V b →ₗ[K] V a) :=
      ⟨⟨λ c ↦ q.toLinearMap.comp ((t c).comp f), λ c z ↦ Ņ λ x ↦ by change q (t (c+z) (f x))=_; rw [Ĺ]; simp⟩,
       λ c z ↦ Ņ λ x ↦ by change q (t (c • z) (f x))=_; rw [ή]; simp⟩
    have u (c : À n → E) (ρ : c ≠ 0) (hP : C c ∈ P) : False := by
      have v : s c ≠ 0 := λ eq ↦ ρ (funext λ i ↦ by
        have α : (s c).coeff (2^i.1) = c i := by
          simp only [s,finsetSum_coeff,coeff_monomial]; rw [𝔥 i]
          · simp
          · intro j κ; exact Ὧ (λ e ↦ κ (Fin.ext (ᾖ î e)))
        exact α.symm.trans (by rw [eq,coeff_zero]; rfl))
      let g (x : LinearMap.ker ((t c).comp f)) : (s c).roots.toFinset := ⟨f x.1, by
        rw [Multiset.mem_toFinset,Polynomial.mem_roots v]
        have β : t c (f x.1) = (s c).eval (f x.1) := by simp [t,s,eval_finsetSum,eval_monomial]; rfl
        exact β.symm.trans x.2⟩
      have γ := Đ g (λ x y ξ ↦ Ë (hf (Ç Ę ξ)))
      rw [natCard_eq_pow_finrank (K:=K),ō,Ἶ] at γ
      have δ : (s c).natDegree ≤ 2^(n-1) := natDegree_sum_le_of_forall_le _ _ λ i _ ↦ (natDegree_monomial_le _).trans (à (by omega))
      have ε : finrank K (LinearMap.ker ((t c).comp f)) ≤ n - 1 := (Ὢ î).mp (γ.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans δ)))
      have ζ := Ŷ (C c)
      rw [show LinearMap.ker (C c) = LinearMap.ker ((t c).comp f) by change LinearMap.ker (q.toLinearMap.comp _) = _; rw [𝔫,q.ker,𝔬]] at ζ
      have hr' : finrank K (LinearMap.range (C c)) ≤ R := m ⟨_,hP⟩; rw [show finrank K (V b) = b from Ξ K] at ζ; dsimp [n] at ε; omega
    have η : õ (P.mkQ.comp C) := Ϗ.mp (le_bot_iff.mp λ c ρ ↦ by
      by_contra nc; exact u c nc ((Ž P).mp (show P.mkQ (C c) = 0 from ρ)))
    have γ := finrank_le_finrank_of_injective η
    rw [show finrank K (À n → E) = n*a by rw [Module.finrank_pi_fintype]; simp [r]] at γ
    have θ := Ὺ P; rw [o] at θ
    have ι : n*a + R*a = b*a := by rw [←ᾠ,ἡ (by omega)]
    rw [Ĩ a R]; omega
  rcases le_total b a with h|h
  · rw [max_eq_left h]; exact l h S R d
  · rw [max_eq_right h]
    let e := Matrix.transposeLinearEquiv (À a) (À b) K K
    exact (e.submoduleMap S).finrank_eq.le.trans (l h (S.map e.toLinearMap) R λ A ↦ by obtain ⟨z,ν,eq⟩ := A.2; rw [←eq]; exact (Matrix.rank_transpose z).le.trans (d ⟨z,ν⟩))
section
variable {U W : Ñ} [Ŗ U] [Ţ K U] [Ŗ W] [Ţ K W]
lemma Í1 (A : U→ₗ[K] U→ₗ[K] K) (d : ∀u,A u u=0) (u v : U) (e : A u v=1) :
    Nat.card {l : U→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→A x y=0}≤3 := by
  have f (x y : U) : A y x=A x y := by
    have eq := d (x+y); simp [Ĺ,LinearMap.add_apply,d] at eq
    exact (show ∀a b:K,a+b=0→a=b by decide) _ _ eq
  have g (l : U→ₗ[K] K) (hl : l≠0) (null : ∀x y,l x=0→l y=0→A x y=0) (x : U) : l x=l u*A x v+l v*A u x := by
    obtain ⟨w,hw⟩ : ∃w,l w≠0 := by simpa [ne_eq,LinearMap.ext_iff,not_forall] using hl
    have j : l w=1 := by rcases Ő (l w) with h|h <;> tauto
    have k (y : U) : l (y+l y • w)=0 := by simp [Ĺ,j,ý]
    have m (x y : U) : A x y=l x*A w y+l y*A x w := by
      have h := null _ _ (k x) (k y)
      simp [Ĺ,d w] at h
      exact (show ∀a b c:K,a+b+c=0→a=b+c by decide) _ _ _ h
    calc l x = l x * A u v := (mul_one _).symm.trans (Ç (l x * ·) e.symm)
         _ = l u*A x v+l v*A u x := by rw [m u v,m x v,m u x,f w x]; ring_nf; simp [show (2:K)=0 by decide]
  let P := {p : K×K // p≠0}
  let c (l : {l : U→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→A x y=0}) : P := ⟨(l.1 u,l.1 v),λ z↦one_ne_zero (e.symm.trans (l.2.2 _ _ (Ç Ἕ z) (Ç ἞ z)))⟩
  have n : õ c := λ a b eq ↦ Ë (Ņ λ x ↦ by
    rw [g _ a.2.1 a.2.2 x,g _ b.2.1 b.2.2 x,show a.1 u=b.1 u from Ç (λ p:P↦p.1.1) eq,show a.1 v=b.1 v from Ç (λ p:P↦p.1.2) eq])
  exact (Đ c n).trans (by rw [ĕ]; decide)
end
section
variable {U W : Ñ} [Ŗ U] [Ø U] [Ŗ W] [Ø W]
def ἁ (β : U→ₗ[K] U→ₗ[K] W) (S : ğ K U) : ğ K W :=
  span K (Set.range (λ z : S×S↦β z.1.1 z.2.1))
def ῑ (β : U→ₗ[K] U→ₗ[K] W) (S : ğ K U) (z : W→ₗ[K] K) : S→ₗ[K] S→ₗ[K] K := ⟨⟨λ x ↦ z.comp ((β x.1).comp S.subtype), λ a b  ↦ by ext y;change z (β (a.1+b.1) y.1)=_;simp⟩, λ a b  ↦ by ext y;change z (β (a • b.1) y.1)=_;simp⟩
lemma 𝔜 (W : Ñ) [Ŗ W] [Ţ K W] [Î W] :
    Nat.card {z : W→ₗ[K] K // z≠0}=2^finrank K W-1 := by
  let : Î (W→ₗ[K] K) := ŵ ῦ Ἀ
  let := ę (W→ₗ[K] K)
  rw [ĕ,Fintype.card_subtype_compl,
    ←ĕ,natCard_eq_pow_finrank (K:=K),ō,ᾥ]
  simp
lemma Í2 [Î U] [Î W] (β : U→ₗ[K] U→ₗ[K] W)
    (c : ∀u,β u u=0) (d : ἁ β ⊤=⊤) :
    ∃S : ğ K U,ἁ β S=⊤ ∧ finrank K S ≤ finrank K W+1 := by
  let P (n : ℕ) := ∃ S : ğ K U, ἁ β S=⊤ ∧ finrank K S=n
  have f : ∃n,P n := ⟨_,⊤,d,rfl⟩
  obtain ⟨S,γ,δ⟩ := Nat.find_spec f
  refine ⟨S,γ,?_⟩
  let : Î (S→ₗ[K] K) := ŵ ῦ Ἀ
  let : Î (W→ₗ[K] K) := ŵ ῦ Ἀ
  let A := {a : S→ₗ[K] K // a≠0}
  let B := {b : W→ₗ[K] K // b≠0}
  have j (l : A) : ∃z:B, ∀x y:S,l.1 x=0→l.1 y=0→ῑ β S z.1 x y=0 := by
    let H := l.1.ker
    let D := H.map S.subtype
    have k : finrank K D < finrank K S := by
      rw [←(𝔰 S.subtype S.subtype_injective H).finrank_eq]
      have o : H<⊤ := lt_top_iff_ne_top.mpr (λ h↦l.2 (𝕓.mp h))
      exact (Submodule.finrank_lt_finrank_of_lt o).trans_eq (finrank_top K S)
    have p : ἁ β D ≠ ⊤ := λ e↦by
      have Ŋ := Nat.find_min' f (show P (finrank K D) from ⟨D,e,rfl⟩)
      omega
    obtain ⟨z,t,ε⟩ := (ἁ β D).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr p)
    refine ⟨⟨z,t⟩,λ x y η θ↦?_⟩
    exact ε (℃ ⟨(⟨x.1,⟨x,η,rfl⟩⟩,⟨y.1,⟨y,θ,rfl⟩⟩),rfl⟩)
  choose q hselect using j
  have r (z : B) : ∃u v:S,ῑ β S z.1 u v=1 := by
    by_contra! hn
    have s : ∀u v:S,z.1 (β u.1 v.1)=0 := λ u v↦by
      rcases (show ∀a:K,a=0 ∨ a=1 by decide) (z.1 (β u.1 v.1)) with h|h
      · exact h
      · exact False.elim (hn u v h)
    have t : ἁ β S ≤ z.1.ker := ὀ.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩;exact s x y)
    rw [γ] at t
    exact z.2 (𝕓.mp (top_le_iff.mp t))
  have w := Á7 q 3 (by
    intro z
    obtain ⟨u,v,ζ⟩ := r z
    let T := {l : S→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→ῑ β S z.1 x y=0}
    let m (x : {l : A // q l=z}) : T := ⟨x.1.1,x.1.2,by have h := hselect x.1;rw [x.2] at h;exact h⟩
    have Ŋ := Đ m (λ x y eq↦Ë (Ë (Ç (λ a:T↦a.1) eq)))
    exact Ŋ.trans (Í1 (ῑ β S z.1) (λ x↦by change z.1 (β x.1 x.1)=0;rw [c,Ἥ]) u v ζ))
  rw [𝔜,𝔜] at w
  by_contra! g
  have α := Ċ (n:=2) (by decide) (show finrank K W+2 ≤ finrank K S by omega)
  rw [ü] at α
  have := Ť (finrank K W)
  omega
end
def Ἰ {d s : ℕ} (F : Q d s) :
    ğ K ((ċ (À d) (À s) K) × ἄ K (V s)) where
  carrier := {p | Ń p.1 F ∧
    ∀ x y, ó p.1 x (F y)=p.2 (polar F x y)+ó p.1 y (polar F x y)}
  zero_mem' := ⟨(Ἓ F).zero_mem,by intro x y; simp [ó]⟩
  add_mem' := by
    rintro u v ⟨b,h⟩ ⟨c,k⟩
    refine ⟨(Ἓ F).add_mem b c,?_⟩
    intro x y
    have a (x : V d) (w : V s) : ó (u.1+v.1) x w=ó u.1 x w+ó v.1 x w := by
      simp [ó,℀]
    change ó (u.1+v.1) _ _=(u.2 _+v.2 _)+ó (u.1+v.1) _ _
    rw [a,a,h,k];abel
  smul_mem' := by
    rintro k ⟨u,v⟩ h
    rcases (show ∀x:K,x=0 ∨ x=1 by decide) k with rfl|rfl
    · rw [ἧ]; exact ⟨(Ἓ F).zero_mem,by intro x y; simp [ó]⟩
    · rwa [℄]
section
variable {d s : ℕ} (F : Q d s)
def ῒ (M : ċ (À d) (À s) K) (x : V d) : ἄ K (V s) :=
  (dotProductBilin K K x).comp M.mulVecLin
lemma ΐ (x y : V d) : polar F x y∈ŝ F :=
  ℃ ⟨(x,y),rfl⟩
def ὡ : Ἰ F →ₗ[K] (V d → ŝ F → K) where
  toFun p x y := ó p.1.1 x y.1
  map_add' a b := by ext x y;change ó (a.1.1+b.1.1) x y.1=_; simp only [ó,℀,℁];rfl
  map_smul' c a := by
    rcases (show ∀ c:K,c=0 ∨ c=1 by decide) c with rfl|rfl
    · simp only [ἧ,RingHom.id_apply];ext x y;simp [ó]
    · simp
def ῔ : V d →ₗ[K] (V s ⧸ ŝ F) where
  toFun x := (ŝ F).mkQ (F x)
  map_add' x y := by
    rw [←Ĺ]
    apply (Ϡ _).mpr
    have h : F (x+y)-(F x+F y)=polar F x y := by dsimp [polar];abel
    rw [h];exact ΐ F x y
  map_smul' c x := by
    rcases (show ∀ c:K,c=0 ∨ c=1 by decide) c with rfl|rfl <;> simp
lemma 𝔝 (a : Þ K (Ò (F : V d → V s))=⊤) :
    ã (῔ F) := by
  apply ᾒ.mp
  apply ἥ
  intro v _
  obtain ⟨w,rfl⟩ := (ŝ F).mkQ_surjective v
  have le : Þ K (Ò (F : V d → V s)) ≤ (῔ F).range.comap (ŝ F).mkQ := by
    apply ὀ.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  exact le (a.symm ▸ (show w∈(⊤ : Ï (V s)) from trivial))
lemma Í3 (f : span K (Set.range (F : V d → V s))=⊤) :
    let k := finrank K (V s ⧸ ŝ F)
    finrank K (LinearMap.ker (ὡ F)) ≤ k*(k+1)/2 := by
  let B := ŝ F; let k := finrank K (V s ⧸ B); let b := ὃ K (V s ⧸ B)
  choose x hx using λ i : À k ↦ 𝔝 F f (b i)
  let q (i : À k) := F (x i)
  have g (h : V s →ₗ[K] K) (hB : B ≤ h.ker) (hb : ∀ i, h (q i) = 0) : h = 0 :=
    Ņ λ y ↦ Š (b.ext λ i ↦ by rw [←hx i]; exact hb i : B.liftQ h hB = 0) (B.mkQ y)
  let m : LinearMap.ker (ὡ F) →ₗ[K] (((i : À k) × À i.1) ⊕ À k → K) :=
    ⟨⟨λ a ↦ ἃ (λ z ↦ ó a.1.1.1 (x z.1) (F (x ⟨z.2.1,lt_trans z.2.2 z.1.2⟩))) (λ i ↦ a.1.1.2 (F (x i))),
      λ u v ↦ by ext z; cases z with | inl i => change ó (u.1.1.1+v.1.1.1) _ _=_; simp [ó,℀] | inr i => rfl⟩,
     λ c a ↦ by
       rcases Ő c with rfl|rfl
       · simp only [ἧ,RingHom.id_apply]; ext z; cases z with | inl i => simp [ó] | inr i => rfl
       · simp⟩
  have n : õ m := (𝕛 _).mpr λ u ζ ↦ by
    let M := u.1.1.1; let δ := u.1.1.2
    have o (y : V d) (w : V s) (η : w ∈ B) : ó M y w = 0 := é (é u.2 y) ⟨w,η⟩
    have p (y z : V d) : ó M y (F z) = δ (polar F y z) := by have h := u.1.2.2 y z; rw [o z _ (ΐ F y z),ĸ] at h; exact h
    have r (y z : V d) : ó M y (F z) = ó M z (F y) := by rw [p,p,ᾦ F y z]
    have Ζ (y : V d) : ó M y (F y) = 0 := by
      rw [p,F.polar_self,show 2 • F y = 0 from funext λ i ↦ by change 2 • F y i = 0; rw [ῴ]; exact ý _,Ἥ]
    have t (i j : À k) : ó M (x i) (q j) = 0 := by
      rcases ᾤ j i with l|rfl|l
      · exact é ζ (.inl ⟨i,⟨j.1,l⟩⟩)
      · exact Ζ (x j)
      · exact (r (x i) (x j)).trans (é ζ (.inl ⟨j,⟨i.1,l⟩⟩))
    have α (i : À k) : ῒ M (x i) = 0 := g _ (λ w η ↦ o _ w η) (t i)
    have β (y : V d) : ῒ M y = 0 := g _ (λ w η ↦ o y w η) λ i ↦ (r y (x i)).trans (Š (α i) (F y))
    have γ : M = 0 := by
      ext i j; have h := Š (β (ù i)) (ù j); change ó M (ù i) (ù j) = 0 at h
      rw [ᾊ] at h; simpa [Matrix.mulVec,dotProduct,ù,ϥ,mul_ite] using h
    have le : B ≤ δ.ker := ὀ.mpr (by rintro _ ⟨⟨y,z⟩,rfl⟩; exact (p y z).symm.trans (Š (β y) (F z)))
    exact Ë (Ë (Ġ γ (g δ le λ i ↦ é ζ (.inr i))))
  have ε := finrank_le_finrank_of_injective n
  rw [Ῑ,←ĕ,ᾘ,ύ,ŋ] at ε
  have e := Ϲ k; dsimp [þ] at e; change _ ≤ k*(k+1)/2; rw [show k*(k+1) = 2*(k+k*(k-1)/2) by nlinarith only [e], Nat.mul_div_right _ ê]; omega
end
section
variable {d s : ℕ} (F : Q d s)
lemma Í4 (a : span K (Set.range (F : V d → V s))=⊤) :
    ∃ M : ċ (À d) (À s) K,Ń M F ∧ M.rank=finrank K (V s ⧸ ŝ F) := by
  let B := ŝ F
  obtain ⟨g,f⟩ := (῔ F).exists_rightInverse_of_surjective (ᾒ.mpr (𝔝 F a))
  have b : õ g := (show 𝔩 (῔ F) g from λ x↦Š f x).injective
  let h := g.comp B.mkQ; let M := toMatrix' h
  have c : M.mulVecLin=h := Ņ (λ w↦𝒻 h w)
  refine ⟨M,λ x y z ↦ by
    have e (u v : V d) : M.mulVec (polar F u v) = 0 := by
      change M.mulVecLin _ = 0; rw [c]; change g (B.mkQ _) = 0; rw [show B.mkQ (polar F u v) = 0 from (Ž B).mpr (ΐ F u v),Ἥ]
    simp [ó,e,dotProduct_zero],?_⟩
  change finrank K M.mulVecLin.range=_
  rw [c,LinearMap.range_comp_of_range_eq_top g (ᾒ.mpr B.mkQ_surjective),⅏ b]
end
section
variable {d s : ℕ} (F : Q d s)
def Ἱ : V d→ₗ[K] V d→ₗ[K] ŝ F := ⟨⟨λ x ↦ (F.polarBilin x).codRestrict _ (λ y↦ΐ F x y), λ x y  ↦ Ņ (λ w↦Ë (Š (F.polarBilin.map_add x y) w))⟩, λ c x  ↦ Ņ (λ w↦Ë (Š (F.polarBilin.map_smul c x) w))⟩
lemma Í5 (R : ℕ) (c : ∀M : ċ (À d) (À s) K,Ń M F→M.rank ≤ R) :
    finrank K (LinearMap.range (ὡ F))≤(finrank K (ŝ F)+1)*R := by
  let B := ŝ F
  have g : ἁ (Ἱ F) ⊤ = ⊤ := ἥ λ w _ ↦ by
    have h : B ≤ (ἁ (Ἱ F) ⊤).map B.subtype := ὀ.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩; exact ⟨Ἱ F x y,℃ ⟨(⟨x,ᾞ⟩,⟨y,ᾞ⟩),rfl⟩,rfl⟩)
    obtain ⟨v,γ,e⟩ := h w.2; exact Ë e ▸ γ
  obtain ⟨D,δ,İ⟩ := Í2 (Ἱ F) (λ x↦Ë (by
    change polar F x x=0
    simp [polar,Χ,F.map_zero,zero_sub]
    ext i; change -(F x i)-F x i=0; exact (show ∀t:K,-t-t=0 by decide) _)) g
  let a := finrank K D; let b := finrank K B
  let A := ὃ K D; let Z := ὃ K B
  let k : LinearMap.range (ὡ F) →ₗ[K] ċ (À a) (À b) K := ⟨⟨λ f i j↦f.1 (A i).1 (Z j), λ _ _ ↦ rfl⟩, λ _ _ ↦ rfl⟩
  have l : õ k := Ϗ.mp (le_bot_iff.mp (by
    rintro ⟨_,p,rfl⟩ β; apply Ë; ext x w
    have n (i : À a) : (ῒ p.1.1 (A i).1).comp B.subtype = 0 := Z.ext λ j ↦ Ç (λ m:ċ (À a) (À b) K↦m i j) β
    have o (u : D) (v : B) : ó p.1.1 u.1 v.1 = 0 := Š (A.ext λ i ↦ Š (n i) v : (((dotProductBilin K K).flip (p.1.1.mulVec v.1)).comp D.subtype) = 0) u
    have q : ἁ (Ἱ F) D ≤ ((ῒ p.1.1 x).comp B.subtype).ker := ὀ.mpr (by
      rintro _ ⟨⟨y,z⟩,rfl⟩; change ó p.1.1 x (polar F y.1 z.1) = 0
      have r : ó p.1.1 y.1 (polar F x z.1) = 0 := o y (Ἱ F x z.1)
      have hz' : ó p.1.1 z.1 (polar F x y.1) = 0 := o z (Ἱ F x y.1)
      rw [p.2.1 x y.1 z.1,r,hz',sub_zero])
    rw [δ] at q; exact q ᾞ))
  let X : ċ (À a) (À d) K := λ i↦(A i).1; let Z' : ċ (À s) (À b) K := λ i j↦(Z j).1 i
  have α := Í0 (LinearMap.range k) R (λ T ↦ by
    obtain ⟨⟨_,p,rfl⟩,e⟩ := T.2; rw [←e,show k ⟨ὡ F p,⟨p,rfl⟩⟩ = X*(p.1.1*Z') by ext i j; rfl]
    exact ((Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)).trans (c _ p.2.1))
  rw [⅏ l] at α
  exact α.trans (ö R (max_le İ (ᾝ _)))
end
lemma Í6 {d s : ℕ} (F : Q d s)
    (a : span K (Set.range (F : V d→V s))=⊤)
    (R : ℕ) (c : ∀M : ċ (À d) (À s) K,Ń M F→M.rank ≤ R) :
    finrank K (Ἰ F)≤(s+1)*R := by
  let b := finrank K (ŝ F)
  let k := finrank K (V s ⧸ ŝ F)
  have e := (Ὺ (ŝ F)).trans (Ξ K)
  have ker := Í3 F a
  obtain ⟨M,g,h⟩ := Í4 F a
  have f := h.ge.trans (c M g)
  have eq := Ŷ (ὡ F)
  have Ἦ : k*(k+1)/2 ≤ k*R := by
    by_cases z : k=0
    · simp [z]
    apply (Nat.div_le_iff_le_mul_add_pred ê).mpr
    nlinarith [(ð k (show k+1 ≤ 2*R by omega))]
  calc _ = _ := eq.symm
       _ ≤ (b+1)*R+k*R := Nat.add_le_add (Í5 F R c) (ker.trans Ἦ)
       _ = (s+1)*R := by rw [←ᾠ];congr 1;omega
section
variable {E : Type*} [É E]
def ῕ (x : E) : È E := ⟨x*x, ĉ ⟨x,rfl⟩⟩
def ἂ (x y : E) : È E := ⟨⁅x,y⁆,ᾅ E (ῃ x y).2⟩
def Ἔ (w : È E) : Ì E := ⟨w.1*w.1,ĉ (.inl ⟨w,rfl⟩)⟩
def Ĕ (w : È E) (x : E) : Ì E := ⟨⁅w.1,x⁆,ĉ (.inr ⟨(w,x),rfl⟩)⟩
variable (hc : Ì E ≤ center E) (hb : ∀ z : Ì E, z*z=1)
include hc in
lemma 𝔞 (w : È E) (x y : E) : Ĕ w (x*y)=Ĕ w x*Ĕ w y := by
  apply Ë
  change ⁅w.1,x*y⁆=⁅w.1,x⁆*⁅w.1,y⁆
  have a := mem_center_iff.mp (hc (Ĕ w y).2) x
  rw [𝓁]
  change x*⁅w.1,y⁆=⁅w.1,y⁆*x at a
  calc ⁅w.1,x⁆*x*⁅w.1,y⁆*x⁻¹ = ⁅w.1,x⁆*(x*⁅w.1,y⁆)*x⁻¹ := by group
       _ = _ := by rw [a];group
include hc in
lemma Í7 (w v : È E) (x : E) : Ĕ (w*v) x=Ĕ w x*Ĕ v x := by
  apply Ë
  change ⁅w.1*v.1,x⁆=⁅w.1,x⁆*⁅v.1,x⁆
  have a := mem_center_iff.mp (hc (Ĕ v x).2) w.1
  have hz' := mem_center_iff.mp (hc (Ĕ v x).2) ⁅w.1,x⁆
  change w.1*⁅v.1,x⁆=⁅v.1,x⁆*w.1 at a
  rw [𝕙,a,Ϧ]
  exact hz'.symm
include hc hb in
lemma 𝔟 (w v : È E) : ŷ w.1 v.1 := by
  have h : È E ≤ Subgroup.centralizer {w.1} := by
    apply (Į _).mpr
    rintro _ ⟨g,rfl⟩
    apply 𝕔.mpr
    rintro z a
    obtain rfl := Set.mem_singleton_iff.mp a
    apply commutatorElement_eq_one_iff_mul_comm.mp
    exact Ç Ę ((𝔞 hc w g g).trans (hb _))
  exact 𝕔.mp (h v.2) w.1 (Set.mem_singleton _)
def Í8 (μ : Ì E →* Ă) : È E →* Ă where
  toFun w := μ (Ἔ w)
  map_one' := by rw [show Ἔ (1:È E)=1 from Ë (one_mul _),ŏ]
  map_mul' w v := by
    rw [←ì]
    apply Ç μ
    apply Ë
    exact (Ů _).symm.trans (((𝔟 hc hb w v).mul_pow 2).trans (by rw [Ů,Ů];rfl))
def Í9 (μ : Ì E →* Ă) : È E →* (E →* Ă) where
  toFun w := {
    toFun x := μ (Ĕ w x)
    map_one' := by rw [show Ĕ w 1=1 from Ë (by simp [Ĕ]),ŏ]
    map_mul' x y := by rw [𝔞 hc,ì] }
  map_one' := by ext x;change μ (Ĕ 1 x)=1;rw [show Ĕ (1:È E) x=1 from Ë (by simp [Ĕ]),ŏ]
  map_mul' w v := by ext x;change μ (Ĕ (w*v) x)=_;rw [Í7 hc,ì];rfl
include hc hb in
lemma Î0 (μ : Ì E →* Ă) (x y : E) :
    μ (Ĕ (῕ y) x)=μ (Ἔ (ἂ x y))*μ (Ĕ (ἂ x y) y) := by
  let c := ⁅x,y⁆
  let h := ⁅c,y⁆
  have a : h∈Ü E := hc (Ĕ (ἂ x y) y).2
  have b : h⁻¹=h := ῲ (Ç Ę (hb (Ĕ (ἂ x y) y)))
  have d : y*c*y⁻¹=h*c := by
    rw [←b,ᾭ,ἣ];group
  have e : ⁅x,y*y⁆=(c*c)*h := by
    rw [𝓁]
    calc c*y*c*y⁻¹=c*(y*c*y⁻¹) := by group
         _ = _ := by rw [d,←mem_center_iff.mp a c];group
  have f : ⁅y*y,x⁆=⁅x,y*y⁆ := by
    exact ((ῲ (Ç Ę (hb (Ĕ (῕ y) x)))).symm).trans (ᾭ ..)
  rw [←ì]
  exact Ç μ (Ë (f.trans e))
end
section
variable {E : Type*} [É E] {d s : ℕ}
structure ᾏ (E : Type*) [É E] {d s : ℕ} (F : Q d s) where
  Ã : E →* Ď (V d)
  ï : È E →* Ď (V s)
  Ἄ : ã Ã
  ℆ : ã ï
  Ŧ : Ì E ≤ center E
  Ὂ : ∀ z : Ì E,z*z=1
  𝓌 : ∀ w : È E,w ∈ ï.ker → w.1∈center E ∧ w.1*w.1=1
  𝕝 : ∀ (w : È E) (x : E), x∈Ã.ker → ŷ w.1 x
  Ζ : ∀ y,(ï (῕ y)).toAdd=F (Ã y).toAdd
  polar : ∀ x y,(ï (ἂ x y)).toAdd=polar F (Ã x).toAdd (Ã y).toAdd
structure 𝔠 {F : Q d s} (A : ᾏ E F) (μ : Ì E →* Ă)
    (p : ċ (À d) (À s) K × ἄ K (V s)) : Prop where
  𝓍 : ∀ w x, ó p.1 (A.Ã x).toAdd (A.ï w).toAdd=(μ (Ĕ w x)).toAdd
  Ἦ : ∀ w, p.2 (A.ï w).toAdd=(μ (Ἔ w)).toAdd
lemma ⅌ {F : Q d s} (A : ᾏ E F) (μ : Ì E →* Ă) :
    ∃ p : Ἰ F,𝔠 A μ p.1 := by
  let T := Í9 A.Ŧ μ
  let S := Í8 A.Ŧ A.Ὂ μ
  have e (w : È E) (q : w∈A.ï.ker) : Ἔ w=1 := Ë (A.𝓌 w q).2
  have f : A.ï.ker ≤ S.ker := by
    intro w q
    change μ (Ἔ w)=1
    rw [e w q,ŏ]
  let δ := A.ï.liftOfSurjective A.℆ (⟨S,f⟩ : {h : È E→*Ă // A.ï.ker ≤ h.ker})
  let l : V s →ₗ[K] K := (show V s →+ K from {
    toFun x := (δ (.ofAdd x)).toAdd
    map_zero' := Ç Ľ δ.map_one
    map_add' x y := Ç Ľ (δ.map_mul (.ofAdd x) (.ofAdd y)) }).toZModLinearMap 2
  have g (w : È E) : l (A.ï w).toAdd=(μ (Ἔ w)).toAdd :=
    Ç (λ h : {h : È E→*Ă // A.ï.ker ≤ h.ker} ↦ (h.1 w).toAdd)
       ((A.ï.liftOfSurjective A.℆).left_inv ⟨S,f⟩)
  have j : A.ï.ker ≤ T.ker := by
    intro w q
    apply ώ
    intro x
    change μ (Ĕ w x)=1
    rw [show Ĕ w x=1 from Ë (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_center_iff.mp (A.𝓌 w q).1 x).symm),ŏ]
  have k (w : È E) : A.Ã.ker≤(T w).ker := by
    intro x r
    change μ (Ĕ w x)=1
    rw [show Ĕ w x=1 from Ë (commutatorElement_eq_one_iff_mul_comm.mpr (A.𝕝 w x r).eq),ŏ]
  obtain ⟨t,α⟩ := Á6 A.ï A.℆ A.Ã A.Ἄ T j k
  let M := ⅃ t
  have m (w : È E) (x : E) : ó M (A.Ã x).toAdd (A.ï w).toAdd=(μ (Ĕ w x)).toAdd :=
    (Ë8 t ..).trans (Ç Ľ (α w x))
  have n : Ń M F := by
    intro x y z
    obtain ⟨u,β⟩ := A.Ἄ (.ofAdd x)
    obtain ⟨v,γ⟩ := A.Ἄ (.ofAdd y)
    obtain ⟨w,q⟩ := A.Ἄ (.ofAdd z)
    change (A.Ã u).toAdd=x at β;change (A.Ã v).toAdd=y at γ;change (A.Ã w).toAdd=z at q
    rw [←β,←γ,←q,←A.polar,←A.polar,←A.polar,m,m,m]
    have o (a b c : E) : ⁅⁅a,b⁆,c⁆∈center E := A.Ŧ (Ĕ (ἂ a b) c).2
    have h : Ĕ (ἂ v w) u=Ĕ (ἂ u w) v*(Ĕ (ἂ u v) w)⁻¹ :=
      Ë (Á5 o u v w)
    rw [h,ì,Ŏ,𝓇];rfl
  refine ⟨⟨(M,l),n,?_⟩,⟨m,g⟩⟩
  intro x y
  obtain ⟨u,β⟩ := A.Ἄ (.ofAdd x)
  obtain ⟨v,γ⟩ := A.Ἄ (.ofAdd y)
  change (A.Ã u).toAdd=x at β;change (A.Ã v).toAdd=y at γ
  change ó M x (F y)=l (polar F x y)+ó M y (polar F x y)
  rw [←β,←γ,←A.polar,←A.Ζ,m,m,g]
  exact Ç Ľ (Î0 A.Ŧ A.Ὂ μ u v)
def ⅍ {F : Q d s} (A : ᾏ E F) (μ : Ì E →* Ă) : Ἰ F := (⅌ A μ).choose
lemma Î1 {F : Q d s} (A : ᾏ E F) : õ (⅍ A) := λ μ η he ↦ by
  have hr := (⅌ A μ).choose_spec; have hs : 𝔠 A η (⅍ A μ).1 := he ▸ (⅌ A η).choose_spec
  have sub : Ì E ≤ (μ.eqLocus η).map (Ì E).subtype := (Į _).mpr (by
    rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
    · exact ⟨Ἔ w,Multiplicative.toAdd.injective ((hr.Ἦ w).symm.trans (hs.Ἦ w)),rfl⟩
    · exact ⟨Ĕ w x,Multiplicative.toAdd.injective ((hr.𝓍 w x).symm.trans (hs.𝓍 w x)),rfl⟩)
  exact ώ λ z ↦ by obtain ⟨w,hw,eq⟩ := sub z.2; exact (Ë eq : w=z) ▸ hw
end
section
variable {d s : ℕ} (B : V d →+ V d →+ V s)
lemma ῖ (x : Ô B) :
    x*x=Ŵ B (ė B x.Ã) := by
  apply Ô.ext
  · exact Χ _
  · change x.ï+x.ï+B x.Ã x.Ã=B x.Ã x.Ã
    rw [Χ,į]
lemma Î2 (x y : Ô B) :
    ⁅x,y⁆=Ŵ B (polar (ė B) x.Ã y.Ã) := by
  rw [←Ì0,Ô.№,Ô.№]
  rfl
lemma ῗ (a : span K (Set.range (ė B : V d → V s))=⊤) :
    È (Ô B)=(Ô.projection B).ker := by
  apply ϧ
  · apply (Į _).mpr
    rintro _ ⟨v,rfl⟩
    exact Χ _
  have h : span K (Set.range (ė B : V d → V s)) ≤ Ë9 B (È (Ô B)) := by
    apply ὀ.mpr
    rintro _ ⟨x,rfl⟩
    change Ŵ B (ė B x)∈È (Ô B)
    exact (ῖ B (ᾍ B x)) ▸ (῕ (ᾍ B x)).2
  rw [a] at h
  rintro ⟨x,w⟩ (b:x=0)
  subst x
  exact h (ᾞ : w ∈ (⊤ : ğ K (V s)))
variable {E : Type*} [É E] (f : E →* Ô B) (hf : ã f)
variable (hs : span K (Set.range (ė B : V d → V s))=⊤)
include hf hs in
lemma Ῐ (w : È E) : (f w.1).Ã=0 :=
  (ῗ B hs ▸ (ĵ f hf).le ⟨w.1,w.2,rfl⟩ :
    f w.1 ∈ (Ô.projection B).ker)
def 𝔡 : È E →* Ď (V s) where
  toFun w := .ofAdd (f w.1).ï
  map_one' := by change (f 1).ï=0; rw [f.map_one];rfl
  map_mul' u v := by
    change (f (u.1*v.1)).ï= (f u.1).ï+(f v.1).ï
    rw [f.map_mul,Ô.𝕬,Ῐ B f hf hs u,B.map_zero]
    simp
lemma Î3 : ã (𝔡 B f hf hs) := by
  intro w
  have h : Ŵ B (Æ w)∈(È E).map f := by
    rw [ĵ f hf,ῗ B hs]
    rfl
  obtain ⟨u,a,eq⟩ := h
  exact ⟨⟨u,a⟩,Ç Ô.ï eq⟩
def Î4 (a : f.ker ≤ center E)
    (b : ∀ z : f.ker,z*z=1) : ᾏ E (ė B) := by
  have g : Ì E ≤ f.ker := by
    apply (Į _).mpr
    rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
    · change f (w.1*w.1)=1
      rw [f.map_mul,ῖ,Ῐ B f hf hs w]
      have h := (ė B).map_zero
      rw [h];rfl
    · change f ⁅w.1,x⁆=1
      rw [ſ]
      have c : f w.1∈Ü (Ô B) := by
        have e : f w.1=Ŵ B (f w.1).ï :=
          Ô.ext (Ῐ B f hf hs w) rfl
        rw [e];exact Ô.𝕭 _
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp c _).symm
  have Ὂ (z : Ì E) : z*z=1 := Ë (Ç (λ v : f.ker ↦ (v : E)) (b ⟨z.1,g z.2⟩))
  refine ⟨((Ô.projection B).comp f),(𝔡 B f hf hs),(⅄ B).comp hf,Î3 B f hf hs,g.trans a,Ὂ,?_,?_,?_,?_⟩
  · intro w n
    have eq : f w.1=1 := Ô.ext (Ῐ B f hf hs w) (show (f w.1).ï=0 from n)
    exact ⟨a eq,Ç Ę (b ⟨w.1,eq⟩)⟩
  · intro w x o
    have j : Ŵ B (f x).ï∈(È E).map f := by
      rw [ĵ f hf,ῗ B hs];rfl
    obtain ⟨v,p,eq⟩ := j
    have eq' : f v=f x := eq.trans (Ô.ext (show 0=(f x).Ã from Eq.symm o) rfl)
    have k : v⁻¹*x∈Ü E := a (show f (v⁻¹*x)=1 by rw [f.map_mul,f.map_inv,eq',ᾯ])
    have l := 𝔟 (g.trans a) Ὂ w ⟨v,p⟩
    have m : ŷ w.1 (v⁻¹*x) := mem_center_iff.mp k _
    simpa using l.mul_right m
  · intro x
    change (f (x*x)).ï=ė B (f x).Ã
    rw [f.map_mul,ῖ];rfl
  · intro x y
    change (f ⁅x,y⁆).ï=Ó (ė B) (f x).Ã (f y).Ã
    rw [ſ,Î2];rfl
end
lemma Î5 {S : Type*} [É S] [Î S] {k : ℕ}
    (a : ∀x:S,x*x=1) (b : Á S=2^k) : 2^k ≤ Á (S→*Ă) := by
  obtain ⟨i⟩ := Ἇ a b
  let c (v : À k → Ē 2) : Ď (À k → Ē 2) →* Ă := {
    toFun := λ x ↦ Ğ (∑j,v j*x.toAdd j)
    map_one' := by change (∑j,v j*0)=0; simp
    map_mul' := λ x y↦by
      simp [ἆ,Ϥ] }
  let d (v : À k → Ē 2) : S →* Ă := (c v).comp i.toMonoidHom
  have e (v : À k→Ē 2) (j : À k) : d v (i.symm (Ğ (἟ j 1))) =
      Ğ (v j) := by
    change (∑l : À k,v l * ((i (i.symm (Ğ (἟ j 1)))).toAdd l)) = _
    rw [i.apply_symm_apply]
    simp [ϥ, mul_ite]
    rfl
  have f : õ d := by
    intro v w h
    ext j
    have h' := Ç (λ g : S →* Ă ↦ g (i.symm (Ğ (἟ j 1)))) h
    exact (e v j).symm.trans (h'.trans (e w j))
  let _ : Î (S→*Ă) := ŵ (λ g : S→*Ă ↦ (g : S→Ă)) Ἀ
  simpa [Α,ō,ŋ] using Đ _ f
lemma Î6 {d s t : ℕ} (B : V d →+ V d →+ V s)
    (a : span K (Set.range (ė B : V d → V s))=⊤)
    (π : Ė (À t) →* Ô B) (b : ã π) :
    ϴ π ≤ finrank K (Ἰ (ė B)) := by
  let _ : Î (Ô B) := ὥ _ (Ô.ὐ B).symm
  have c : Nat.card (Ô B)=2^(d+s) := by simp [Ô.card,V,←ϑ]
  have e := ῅ π b
  rw [c,←ü] at e
  let _ : Î (Ũ π) := ῤ (e ▸ ῡ (Ť _))
  let A := Î4 B (ᾄ π) (Â1 π b) a (Â2 π) (Â3 π)
  let _ : Î (ἄ K (V s)) := ŵ (λ l : ἄ K (V s) ↦ (l : V s→K)) Ἀ
  have h := (Î5 A.Ὂ (ℵ π b c)).trans
    (Đ (⅍ A) (Î1 A))
  let _ : Ě (Ἰ (ė B)) := ę _
  have f := ἤ (K := K) (V := Ἰ (ė B))
  rw [←ĕ,ϡ] at f
  apply (Ὢ î).mp
  exact h.trans_eq f
section
variable {d s : ℕ} (R : ἵ d s) (B : V d →+ V d →+ V s)
lemma Î7 (a : Nat.card (È (Ô B))=2^s) :
    span K (Set.range (ė B : V d→V s))=⊤ := by
  let _ : Î (Ô B) := ὥ _ (Ô.ὐ B).symm
  let W := span K (Set.range (ė B : V d→V s))
  let ň : Ď (V s) →* Ô B :=
    { toFun := λ u↦Ŵ B u.toAdd, map_one' := rfl, map_mul' := λ u v↦𝔘 B _ _ }
  let H := W.toAddSubgroup.toSubgroup.map ň
  have b : È (Ô B) ≤ H := by
    apply (Į _).mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨Ğ (ė B x.Ã),
      (℃ ⟨x.Ã,rfl⟩ : ė B x.Ã∈W), (ῖ B x).symm⟩
  let p := Ô.projection B
  have c : H ≤ p.ker := by rintro _ ⟨w,a,rfl⟩;rfl
  have f : Nat.card (Ô B)=2^(d+s) := by simp [Ô.card,V,←ϑ]
  have hc' := ὕ Ἁ f (ὖ d) p (⅄ B)
  have eq := Subgroup.eq_of_le_of_card_ge (b.trans c) (by omega)
  apply eq_top_iff.mpr
  intro w _
  have g : Ŵ B w∈H := b (eq.ge (rfl))
  obtain ⟨u,h,j⟩ := g
  have e : u.toAdd=w := Ç Ô.ï j
  exact e ▸ h
lemma Î8 {P Q : Ñ} [É P] [É Q] (e : P≃*Q) (m t : ℕ) :
    ũ P m t=ũ Q m t := by
  have sub {A C : Ñ} [É A] [É C] (e : A≃*C) :
      ũ A m t⊆ũ C m t := by
    rintro v ⟨G,h,⟨f,a,b⟩,c⟩
    refine ⟨G,h,⟨(Õ e).comp f,e.surjective.comp a,?_⟩,c⟩
    exact λ x g↦b (e.injective ((show e (f x)=1 from g).trans e.map_one.symm))
  exact Set.Subset.antisymm (sub e) (sub e.symm)
lemma Î9 (R : ἵ d s) : ∃π : Ė (À d)→*R.ë, ã π := by
  obtain ⟨g,a⟩ := 𝔍 R.Ň R.Ħ (R.Ὀ ▸ ὑ R.İ)
  refine ⟨ᾟ g, ὧ.mp ?_⟩
  rw [range_eq_map,←𝒯,Ἢ,←ᾡ]
  simpa [𝕊,lift_apply_of] using a
lemma 𝔢 (e : Ô B≃*R.ë) :
    (∀t,0 < t→(ũ R.ë (d+s) t).Nonempty→0 < ļ (ė B)) ∧
    ∀ {t Δ : ℕ}, 10000 ≤ d → s ≤ d → 1000*Δ ≤ d+1000 → 2*(s+t) ≤ d+2*Δ+1 →
      let w := t-(d/2-1000)
      let U := 2*Δ+12
      (ũ R.ë (d+s) t).ncard ≤
        (d+3)^t*2^(t*(Ļ d s+(s+1)*ļ (ė B))+(2*s+1)*w*(s+w)+50*U*(U+1)) := by
  let _ : Î (Ô B) := ὥ R.ë e.symm.toEquiv
  have a := Ĥ (e.subgroupMap (È _)).toEquiv
  change Nat.card (È (Ô B))=Nat.card ((È _).map e.toMonoidHom) at a
  rw [ĵ e.toMonoidHom e.surjective,R.ϫ] at a
  have span := Î7 B a
  have b : Ì (Ô B)=⊥ := by
    apply eq_bot_iff.mpr
    intro x l
    have h := ἔ e.toMonoidHom e.surjective ⟨x,l,rfl⟩
    rw [R.ᾰ] at h
    exact ὦ.mpr (e.injective ((ὦ.mp h).trans e.map_one.symm))
  let M : ἵ d s := ⟨ἅ (Ô B),((Ĥ e.toEquiv).trans R.İ),Ô.projection B,⅄ B,
    (ῗ B span).symm,b,a⟩
  obtain ⟨π,r⟩ := Î9 M
  have c := (Î6 B span π r).trans (Í6 (ė B) span (ļ (ė B)) (λ _ h↦h.rank_le_peak))
  have g (t : ℕ) : ũ M.ë (d+s) t=ũ R.ë (d+s) t := Î8 e _ _
  constructor
  · rintro (_|j) m n
    · omega
    · by_contra! h
      have k : ϴ π=0 := by rw [𝕕 h,Nat.mul_zero] at c;exact 𝕕 c
      rw [←g] at n; rcases n with ⟨_,G,hG,⟨f,hf,hk⟩,_⟩; exact Â5 π r M.İ k j hG f hf hk
  · intro t Δ o p q m
    rw [←g]
    apply (È8 M π r o p q m).trans
    gcongr <;> first | exact c | decide
end
lemma 𝔣 {d s t : ℕ} (h : ἶ (d+s+t) d) :
    1000*Λ d s t ≤ d+1000 ∧ 2*(s+t) ≤ d+2*Λ d s t+1 ∧ s ≤ d := by
  unfold ἶ at h
  rcases h with ⟨a,b⟩
  unfold Λ
  omega
lemma 𝔤 {d s t : ℕ} (h : ἶ (d+s+t) d) :
    -(d:ℝ)/1000≤(s:ℝ)+t-d/2 ∧ (s:ℝ)+t-d/2 ≤ d/1000 := by
  unfold ἶ at h
  have a : 1000*(3*d) ≤ 1000*(2*(d+s+t))+2*d := by omega
  have b : 1000*(2*(d+s+t)) ≤ 1000*(3*d)+2*d := by omega
  have l : 1000*(3*(d:ℝ)) ≤ 1000*(2*(d+s+t))+2*d := by exact_mod_cast a
  have u : 1000*(2*((d:ℝ)+s+t)) ≤ 1000*(3*d)+2*d := by exact_mod_cast b
  constructor <;> linarith
lemma Ï0 {d s t k : ℕ} (a : ᾎ k ≤ d) (c : 192*ό k ≤ s)
    (e : 0 < t) (f : ἶ (d+s+t) d) :
    (ἀ (d+s+t) d s k:ℝ) ≤ (2:ℝ)^(k*d*(s+t))*(d+3)^t*2^(Μ d s t)*
      2^(((s:ℝ)+t)*þ d-d^2-((s:ℝ)+t)^2-(d:ℝ)^2/25) := by
  classical
  let T := (univ : Ć (ŕ (d+s+t) d s)).image ń
  let g (o : ŉ d s) := Ş o.out^k * 2^(t*(Ļ d s+(s+1)*ļ o.out))
  let A := 2^(k*d*(s+t))*(d+3)^t*2^(Μ d s t)
  have h := (Ἂ ..).trans a
  have j (o : ŉ d s) (ho : o∈T) :
      ∑y∈â (λ y : ŕ (d+s+t) d s↦ń y=o),
        Á (ī (Ā y.1))^k ≤ A*g o := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ho
    obtain ⟨w,α,β⟩ := 𝔣 f
    let M := ş x
    have l : (â (λ y : ŕ (d+s+t) d s↦ń y=ń x)).card ≤
        (d+3)^t*(2^(t*(Ļ d s+(s+1)*ļ (ń x).out))*2^(Μ d s t)) := by
      rw [(⅋ x).2,←ü]
      exact (Ì9 (t:=t) rfl x).trans (by simpa [Μ,ᾗ,M] using (𝔢 M.Ŀ M.ď M.ᾱ).2 h β w α)
    have m := 𝕖 (â (λ y : ŕ (d+s+t) d s↦ń y=ń x))
      (λ y↦Á (ī (Ā y.1))^k) (2^(k*d*(s+t))*Ş (ń x).out^k)
      (λ y γ↦by simpa [(mem_filter.mp γ).2,show d+s+t-d=s+t by omega] using ((⅋ y).1 ▸ (ş y).Ϭ k : Á (ī (Ā y.1))^k ≤ 2^(k*d*(d+s+t-d)) * Ş (ń y).out^k))
    rw [Ἡ] at m
    exact m.trans ((ö _ l).trans_eq (by dsimp [A,g]; ring))
  have n := Β j
  rw [𝓋 (λ x δ↦Finset.mem_image_of_mem ń δ),←ᾨ] at n
  have p (o) (ho:o∈T) : 0 < ļ o.out := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ho
    rw [(⅋ x).2]
    let M := ş x
    exact (𝔢 M.Ŀ M.ď M.ᾱ).1 t e ⟨x.1.1,𝔛 rfl x x rfl⟩
  have z : (s:ℝ)+t ≤ 51*(d:ℝ)/100 := by linarith [(𝔤 f).2,show (0:ℝ) ≤ d by positivity]
  have q := (𝔣 f).2.2
  have b : (Ļ d s:ℝ)=(þ d:ℝ)-s := by
    have ge : s ≤ d*(d+1)/2 := q.trans (by rw [←℻];omega)
    rw [Ļ,𝒰 ge,←℻]
    unfold þ
    push_cast
    ring
  have r (o : ŉ d s) : (g o:ℝ) =
      (Ş o.out:ℝ)^k*2^((t:ℝ)*(þ d-s+(s+1)*ļ o.out)) := by
    dsimp [g]
    rw [ὲ,𝒾,𝒾,Nat.cast_ofNat,
      ←Ρ (2:ℝ) (t*_),ὲ,ὅ,ὲ,ὅ,Nat.cast_one,b]
  have u : (A:ℝ)=(2:ℝ)^(k*d*(s+t))*(d+3)^t*2^(Μ d s t) := by
    dsimp [A]
    push_cast
    rfl
  have v : (ἀ (d+s+t) d s k:ℝ) ≤ (A:ℝ)*(∑o∈T,(g o:ℝ)) := by exact_mod_cast n
  rw [u] at v
  apply v.trans
  apply Ἤ _ (by positivity)
  simpa [r] using (Ì6 T p a c z)
lemma Ï1 {m : ℕ} (c : Ŝ (2^m)) (a : Ì (Ā c)≠⊥) :
    ∃d s t, d=⅁ c ∧ 0 < t ∧ d+s+t=m ∧
    (frattini (Ā c)).index=2^d ∧
    Nat.card (frattini (Ā c ⧸ Ì (Ā c)))=2^s := by
  let P := Ā c
  let K := Ì P
  let Y := P ⧸ K
  have b := ύ (Ὗ c)
  obtain ⟨d,j⟩ := (b.to_quotient (frattini P)).exists_card_eq
  change (frattini P).index=2^d at j
  obtain ⟨s,k⟩ := ((b.to_quotient K).to_subgroup (frattini Y)).exists_card_eq
  obtain ⟨t,l⟩ := (b.to_subgroup K).exists_card_eq
  obtain ⟨_,_,_,_,_,B,rfl,⟨e⟩⟩ := 𝔎 (Ὗ c) j k
  have f : Nat.card Y=2^(d+s) := by
    rw [←Ĥ e.toEquiv,Ô.card,ü,Α,ŋ,
      Α,ŋ,ō]
  have g := K.one_lt_card_iff_ne_bot.mpr a
  have h := K.card_eq_card_quotient_mul_card_subgroup
  change Nat.card P=Nat.card Y*Nat.card K at h
  rw [Ὗ c,f,l,←ü] at h
  exact ⟨d,s,t,by unfold ⅁;rw [j,Nat.log_pow î],
    Nat.pos_of_ne_zero (by rintro rfl;rw [l] at g;norm_num at g),
    (ᾖ î h).symm,j,k⟩
def Ἲ {m : ℕ} (d s : ℕ) (c : Ŝ (2^m)) : Prop :=
  (frattini (Ā c)).index=2^d ∧ Nat.card (frattini (Ā c ⧸ Ì (Ā c)))=2^s
lemma Ï2 (m d s k : ℕ) :
    ἀ m d s k = ∑ c : Ŝ (2^m),if Ἲ d s c then Nat.card (ī (Ā c))^k else 0 := by
  let w (c : Ŝ (2^m)) := Á (ī (Ā c))^k
  let e : ŕ m d s ≃ ↑(â (Ἲ d s)) :=
    ά (λ c↦by simp [Ἲ])
  have eq := 𝒵 e (λ z : ↑(â (Ἲ d s))↦w z.1)
  change ἀ m d s k=_ at eq
  rw [eq,Finset.sum_coe_sort,𝒷]
def ὢ (m d s S : ℕ) : Prop := S ≤ s ∧ d+s < m ∧ ἶ m d
def ὣ (m d s S k : ℕ) : ℕ :=
  if ὢ m d s S then ἀ m d s k else 0
def ᾐ (m S k : ℕ) : ℕ :=
  ∑i : À (m+1)×À (m+1), ὣ m i.1.1 i.2.1 S k
lemma Ï3 (m d s S k : ℕ) :
    ὣ m d s S k = ∑c : Ŝ (2^m),
    if ὢ m d s S ∧ Ἲ d s c then Nat.card (ī (Ā c))^k else 0 := by
  by_cases h : ὢ m d s S
  · simp [ὣ,h,Ï2]
  · simp [ὣ,h]
lemma Ï4 {m S k : ℕ} (a : ∀d s, ὢ m d s S →
    (ἀ m d s k)^27*2^(12*m^2) ≤ 2^(2*m^3+6*k*m^2)) :
    (ᾐ m S k)^27*2^(12*m^2) ≤ 2^(2*m^3+6*k*m^2+54*m) := by
  let f (i : À (m+1) × À (m+1)) := ὣ m i.1.1 i.2.1 S k
  obtain ⟨i,_,e⟩ := Finset.exists_max_image univ f (𝒹)
  have b : (f i)^27*2^(12*m^2) ≤ 2^(2*m^3+6*k*m^2) := by
    unfold f ὣ
    split_ifs with h
    · exact a _ _ h
    · simp
  have s := 𝕖 univ f (f i) e
  rw [Ὦ,Fintype.card_prod,Ἴ,Ἡ] at s
  have n : m+1 ≤ 2^m := ΅
  have c : ᾐ m S k ≤ 2^(m+m)*f i :=
    s.trans (ö _ (by rw [ü];exact Ī n n))
  apply (ö _ (Γ c 27)).trans
  rw [mul_pow,←Ο,ϐ]
  apply (ð _ b).trans_eq
  rw [←ü]
  congr 1
  ring
lemma Ï5 (k : ℕ) : Ê2 k (λ m↦ᾐ m (192*ό k) k) := by
  have a : ∀ {n : ℕ}, 4 ≤ n → n^2 ≤ 2^n := λ {n} h ↦ by
    induction n,h using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [ϓ 2]; nlinarith only [ih, hn]
  let H := max (1000000000000+100*(k+2)^2+1000000000000) (max (2^404) (ᾎ k))
  refine ⟨54,eventually_atTop.mpr ⟨2*H,λ m ν↦Ï4 (λ d s ⟨hs,hpos,hstrip⟩↦?_ )⟩⟩
  let t := m-(d+s)
  have eq : d+s+t=m := by omega
  have b : H ≤ d := by have := hstrip.1; omega
  have c := eq ▸ hstrip
  have ⟨hl,hu⟩ := 𝔤 c
  have f := Ï0 ((ὰ ..).trans ((ὰ ..).trans b)) hs (by omega) c
  have g := (Ἂ ..).trans b
  have j := (Ἂ ..).trans ((ὰ ..).trans b)
  let L := Nat.log 2 (d+3)+1
  have l : (100:ℝ)*(L:ℕ) ≤ d := by
    exact_mod_cast (by
      have o : 404 ≤ Nat.log 2 (d+3) := Nat.le_log_of_pow_le (by decide) (j.trans (𝒬 ..))
      have p : 2^Nat.log 2 (d+3) ≤ d+3 := Nat.pow_log_le_self _ (by omega)
      have q := a (show 4 ≤ Nat.log 2 (d+3) by omega)
      have r : 4 ≤ d := (by decide : 4 ≤ 2^404).trans j
      dsimp only [L]; nlinarith only [p,q,ö (Nat.log 2 (d+3)) o,o,r] : 100*L ≤ d)
  have u : (100:ℝ)*(k+2)^2 ≤ d := by exact_mod_cast (show 100*(k+2)^2 ≤ d by omega)
  have v : (100:ℝ)*10000000000 ≤ d := by exact_mod_cast (show 100*10000000000 ≤ d by omega)
  have w : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have x : (t:ℝ) ≤ d := by linarith [show (0:ℝ) ≤ s by positivity]
  have y : (1+(k:ℝ)/3)^2*d+10000000000+(t:ℝ)*(L:ℕ) ≤ (d:ℝ)^2/25 := by
    have β : (1+(k:ℝ)/3)^2 ≤ (k+2)^2 := by nlinarith only [Nat.cast_nonneg (α:=ℝ) k, Ŕ (k:ℝ)]
    have γ : (0:ℝ) ≤ d := by positivity
    nlinarith only [ņ u γ, ņ β γ,
      ņ l (show (0:ℝ) ≤ t by positivity),
      Ἤ x γ, Ἤ w γ, v, Ŕ (d:ℝ)]
  have δ : ὜ d ((s:ℝ)+t)+(Μ d s t:ℝ)+k*d*((s:ℝ)+t)+(t:ℝ)*(L:ℕ) ≤
      Ὕ ((d:ℝ)+s+t)+(2*(k:ℝ)/9)*((d:ℝ)+s+t)^2+(d:ℝ)^2/25 := by
    have ε : ὜ d ((s:ℝ)+t)+(Μ d s t:ℝ)+k*d*((s:ℝ)+t) ≤ Ὕ ((d:ℝ)+s+t)+(2*(k:ℝ)/9)*((d:ℝ)+s+t)^2+(1+(k:ℝ)/3)^2*d+10000000000 := by simpa [έ] using È7 (d:=(d:ℝ)) (z:=(s:ℝ)+t) (e:=(s:ℝ)+t-d/2) (k:=(k:ℝ)) (by exact_mod_cast (show 1000000000000 ≤ d by omega)) (by positivity) (by ring) hl hu (È6 (by omega : 2000 ≤ d))
    linarith only [ε, y]
  have ζ : (þ d : ℝ)=(d:ℝ)*(d+1)/2 := by
    have h : 2*(þ d:ℝ)=(d:ℝ)^2+d := by exact_mod_cast Ϲ d
    linarith
  let A : ℝ := (2*((d:ℝ)+s+t)^3+6*k*((d:ℝ)+s+t)^2-12*((d:ℝ)+s+t)^2)/27
  have η : (k:ℝ)*d*(s+t)+(L:ℝ)*t+(Μ d s t:ℝ)+(((s:ℝ)+t)*þ d-d^2-((s:ℝ)+t)^2-(d:ℝ)^2/25) ≤ A := by
    rw [ζ]; unfold ὜ Ὕ at δ; dsimp only [A] at *
    linear_combination (norm := (ring_nf; norm_num)) δ
  have θ : (d+3:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_pow_succ_log_self î (d+3)).le
  have ι : (ἀ (d+s+t) d s k:ℝ) ≤ (2:ℝ)^A := by
    apply (f.trans (ņ (ņ
      (Ἤ (pow_le_pow_left₀ (by positivity) θ t) (by positivity)) (by positivity)) (by positivity))).trans
    rw [←Ο,←Ρ,←Ρ,←Ρ,
      ←Ἣ (by norm_num : (0:ℝ)<2),←Ἣ (by norm_num : (0:ℝ)<2),←Ἣ (by norm_num : (0:ℝ)<2)]
    exact ` (by norm_num) (by push_cast; simpa only [þ,ὅ] using η)
  have κ : (ἀ (d+s+t) d s k:ℝ)^27*(2:ℝ)^(12*(d+s+t)^2) ≤ (2:ℝ)^(2*(d+s+t)^3+6*k*(d+s+t)^2) := by
    apply (ņ (pow_le_pow_left₀ (by positivity) ι 27) (by positivity)).trans
    rw [←Ρ (2^A),←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ←Ρ,←Ἣ (by norm_num : (0:ℝ)<2),←Ρ]
    exact ` (by norm_num) (by push_cast; dsimp [A]; linarith)
  simpa only [eq] using (show ἀ (d+s+t) d s k^27*2^(12*(d+s+t)^2) ≤ 2^(2*(d+s+t)^3+6*k*(d+s+t)^2) by exact_mod_cast κ)
lemma moment_large_leaf : ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  Nat.card {u : ((x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) //
    let G := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K≠⊥ ∧ 2^(192*((t+1)*1000)) * Nat.card K ≤ Nat.card F}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1)) := by
  intro t
  obtain ⟨B,n⟩ := Ï5 t
  obtain ⟨M,o⟩ := eventually_atTop.mp n
  let S := 192*((t+1)*1000)
  let W (b : ℕ) := ᾐ b S t
  let C := B+∑b ∈ range M,(27*W b+9*b^2)
  refine ⟨C,λ b↦?_⟩
  have _ (c : Ŝ (2^b)) : Î (ī (Ā c)) :=
    ŵ (λ f : ī (Ā c)↦(f : Ā c → Ā c)) Ἀ
  let P (c : Ŝ (2^b)) : Prop := ἶ b (⅁ c) ∧ Ì (Ā c)≠⊥ ∧
    2^S*Nat.card (Ì (Ā c)) ≤ Nat.card (È (Ā c))
  have a : Nat.card {u : (c : Ŝ (2^b)) × (À t → ī (Ā c)) // P u.1} ≤ W b := by
    rw [Ĥ (Equiv.subtypeSigmaEquiv (λ c : Ŝ (2^b) ↦ À t → ī (Ā c)) P),ὂ]
    simp only [Α,ŋ]
    have e : ∑ c : {c : Ŝ (2^b) // P c}, Nat.card (ī (Ā c.1))^t = ∑ c : Ŝ (2^b), if P c then Nat.card (ī (Ā c))^t else 0 := by rw [sum_ite,sum_const_zero,ĸ]; exact (sum_subtype (â P) (λ _↦by simp) (λ c↦Nat.card (ī (Ā c))^t)).symm
    rw [e]
    simp_rw [W,ᾐ,Ï3]; rw [sum_comm]
    refine Β (λ c _↦?_)
    split_ifs with h
    · obtain ⟨p,Ŀ,ϫ⟩ := h
      obtain ⟨r,q⟩ := ((ύ (Ὗ c)).to_quotient (Ì (Ā c))).exists_card_eq
      rw [É0] at ϫ
      obtain ⟨d,s,_,v,_,eq,y,w⟩ := Ï1 c Ŀ
      have g : ὢ b d s S ∧ Ἲ d s c := ⟨⟨(Ὢ (by decide : 1<(2:ℕ))).mp
        ((ϕ q ▸ ϣ ϫ ῠ).trans_eq w),by omega,v ▸ p⟩,y,w⟩
      have k := single_le_sum (s:=univ) (f:=λ j : À (b+1)×À (b+1)↦
        if ὢ b j.1.1 j.2.1 S ∧ Ἲ j.1.1 j.2.1 c then Nat.card (ī (Ā c))^t else 0)
        (λ _ _↦Ÿ _) (ϩ (⟨d,by omega⟩,⟨s,by omega⟩))
      simpa only [g,and_self,if_true] using k
    · exact Ÿ _
  by_cases hb : M ≤ b
  · exact ((Ī (Γ a 27) (à (by omega))).trans (o b hb)).trans
      (à (Ὡ (Ī (𝒬 B _) (ᾝ b)) _))
  · have l : (W b)^27 ≤ 2^(27*W b) := by rw [pow_mul']; exact Γ ΅.le 27
    have m := (single_le_sum (f:=λ b↦27*W b+9*b^2) (λ _ _↦Ÿ _) (mem_range.mpr (Nat.lt_of_not_ge hb))).trans (῭ _ B)
    exact ((ö _ ((Γ a 27).trans l)).trans_eq (ü ..).symm).trans
      (à (m.trans ((ῧ C (𝒺 b)).trans (῭ _ _))))
end OMA_E1160
theorem OMA_E1160_A.sol :
∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K≠⊥ ∧ 2^(192*((t+1)*1000)) * Nat.card K ≤ Nat.card F}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))
:= OMA_E1160.moment_large_leaf

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA_E1160_A.sol
