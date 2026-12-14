import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
open Filter
open CategoryTheory (isIsomorphicSetoid InducedCategory inducedFunctor)
open scoped commutatorElement BigOperators Matrix Classical
noncomputable section
namespace OMA_E1160_C
open Nat (card)
open Module (finrank)
open QuotientGroup (mk')
open Multiplicative (ofAdd toAdd)
open Submodule (span)
abbrev È := Group
abbrev Í := Finite
abbrev Ù := Fin
abbrev î := Subgroup
abbrev ù := Multiplicative
abbrev ă := Submodule
abbrev Ď := AddCommGroup
abbrev Ĕ := Nonempty
abbrev Ģ := (by decide : (1 : ℕ) < 2)
abbrev Ĭ := Finset
abbrev Į := Additive
abbrev Ĵ := (by decide : (0 : ℕ) < 2)
abbrev Ő := Module
abbrev Ś := CommGroup
abbrev Ş := Semiring
abbrev Š := DivisionRing
abbrev š := AddCommMonoid
abbrev Ἑ := Fintype
abbrev ἟ := zero_smul
abbrev ὄ := DecidableEq
abbrev Ά := IsPGroup
abbrev ℌ := one_smul
abbrev ℷ := finrank_top
abbrev ℺ := LinearOrder
abbrev 𝒵 := isEmpty_or_nonempty
abbrev 𝒶 := IsEmpty
abbrev 𝓭 := FreeGroup
abbrev 𝔆 := MulAut
abbrev 𝕋 := Matrix
abbrev 𝕞 := Multiset
abbrev 𝕲 {α β} := @Function.Surjective α β
abbrev 𝕳 {R M N} [Ş R] [š M] [š N] [Ő R M] [Ő R N] := @LinearMap.range R R M N _ _ _ _ _ _ (RingHom.id R) _
abbrev 𝕴 {R M N} [Ş R] [š M] [š N] [Ő R M] [Ő R N] := @LinearMap.ker R R M N _ _ _ _ _ _ (RingHom.id R)
abbrev 𝕵 {G} [È G] := @Subgroup.closure G _
abbrev 𝕶 {α β} := @Set.range α β
abbrev 𝕷 {R M} [Ring R] [Ď M] [Ő R M] {p : ă R M} := @Submodule.Quotient.mk R M _ _ _ p
abbrev 𝕸 (G) [È G] := frattini G
abbrev 𝕹 (G) [È G] := Subgroup.center G
abbrev 𝕺 {G} [È G] := @Subgroup.zpowers G _
abbrev 𝕻 {G} [È G] (H : î G) := H.subtype
abbrev 𝕼 {G H} [È G] [È H] (e : G ≃* H) := e.toMonoidHom
abbrev 𝕽 {α} {p : α → Prop} (h : ∃ x, p x) := h.choose
abbrev 𝕾 {α} {p : α → Prop} (h : ∃ x, p x) := h.choose_spec
abbrev Á {α p a1 a2} := @Subtype.ext α p a1 a2
lemma Â {G} [È G] {s : Set G} : s ⊆ 𝕵 s := Subgroup.subset_closure
lemma Ã {G} [È G] (K : î G) {s : Set G} : 𝕵 s ≤ K ↔ s ⊆ K := Subgroup.closure_le K
abbrev Ä {n m} := @Nat.mul_le_mul_right n m
abbrev Å {α β : Sort*} (f : α → β) {x y : α} := @congrArg α β x y f
lemma Ç {R M} [Ring R] [Ď M] [Ő R M] (p : ă R M) : 𝕲 (𝕷 (p := p)) := Submodule.Quotient.mk_surjective p
abbrev É {α β} [Í β] := @Nat.card_le_card_of_injective α β _
lemma Ê {G H} [È G] [È H] (f : G →* H) (s : Set G) : (𝕵 s).map f = 𝕵 (f '' s) := MonoidHom.map_closure f s
abbrev Ë {G} [È G] := @QuotientGroup.mk'_surjective G _
lemma Ì {α β γ} (g : β → γ) (f : α → β) : 𝕶 (g ∘ f) = g '' 𝕶 f := Set.range_comp g f
lemma Î {R M} [Ring R] [Ď M] [Ő R M] (p : ă R M) {x : M} : 𝕷 (p := p) x = 0 ↔ x ∈ p := Submodule.Quotient.mk_eq_zero p
lemma Ï {R M N} [Š R] [Ď M] [Ď N] [Ő R M] [Ő R N] [Module.Finite R M] (f : M →ₗ[R] N) : finrank R (𝕳 f) + finrank R (𝕴 f) = finrank R M := LinearMap.finrank_range_add_finrank_ker f
abbrev Ð {a b : ℕ} (h : a ≤ b) := Nat.pow_le_pow_right (by decide : 0 < 2) h
abbrev Ñ {G} [È G] {z} (h : z ∈ 𝕹 G) := Subgroup.mem_center_iff.mp h
abbrev Ò {n} := @Nat.pow_le_pow_right n
abbrev Ó {n m} := @Nat.mul_le_mul_left n m
lemma Ô {G H} [È G] [È H] {f : G →* H} : f.range = ⊤ ↔ 𝕲 f := MonoidHom.range_eq_top
lemma Õ {α β} [Í α] (f : α → β) (h : 𝕲 f) : card β ≤ card α := Nat.card_le_card_of_surjective f h
lemma Ö {G H} [È G] [È H] (f : G →* H) (h : 𝕲 f) : f.range = ⊤ := MonoidHom.range_eq_top_of_surjective f h
lemma Ø {R M N} [Š R] [Ď M] [Ď N] [Ő R M] [Ő R N] {f : M →ₗ[R] N} (h : Function.Injective f) : finrank R (𝕳 f) = finrank R M := LinearMap.finrank_range_of_inj h
lemma Û {R M N} [Ring R] [Ď M] [Ď N] [Ő R M] [Ő R N] {f : M →ₗ[R] N} (h : Function.Injective f) : 𝕴 f = ⊥ := LinearMap.ker_eq_bot.mpr h
lemma Ý {α β} [Í α] (f : α → β) : (𝕶 f).Finite := Set.finite_range f
lemma Þ {R M N} [Ş R] [š M] [š N] [Ő R M] [Ő R N] {f : M →ₗ[R] N} {x : M} : x ∈ 𝕴 f ↔ f x = 0 := LinearMap.mem_ker
lemma ß {G} [È G] {a : G} {H : î G} : 𝕺 a ≤ H ↔ a ∈ H := Subgroup.zpowers_le
lemma à {α β} {f : α → β} (h : 𝕲 f) : 𝕶 f = Set.univ := Set.range_eq_univ.mpr h
lemma á {α β} {f : α → β} (x : α) : f x ∈ 𝕶 f := Set.mem_range_self x
lemma ã {R M N} [Ş R] [š M] [š N] [Ő R M] [Ő R N] {f : M →ₗ[R] N} (h : 𝕲 f) : 𝕳 f = ⊤ := LinearMap.range_eq_top.mpr h
lemma ä {R M N} [Ş R] [š M] [š N] [Ő R M] [Ő R N] {f : M →ₗ[R] N} : 𝕳 f = ⊤ ↔ 𝕲 f := LinearMap.range_eq_top
lemma å {R M N P} [Ş R] [š M] [š N] [š P] [Ő R M] [Ő R N] [Ő R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P) : 𝕴 (g.comp f) = (𝕴 g).comap f := LinearMap.ker_comp f g
abbrev ç {α β} := @Function.Injective α β
abbrev é {G : Type*} [È G] {N : î G} [N.Normal] := @QuotientGroup.eq_one_iff G _ N _
abbrev ê := FiniteGrp.{0}
abbrev ì := Module.finrank_fin_fun
lemma í {α : Type*} [Ἑ α] : card α = Fintype.card α := Nat.card_eq_fintype_card
abbrev ð {α} {β : α → Sort*} {f g : (x : α) → β x} := @congrFun α β f g
abbrev ñ {n₁ m₁ n₂ m₂} := @Nat.mul_le_mul n₁ m₁ n₂ m₂
abbrev ò {K V} [Š K] [Ď V] [Ő K V] [Module.Finite K V] := @Module.natCard_eq_pow_finrank K V _ _ _ _
abbrev ô {G} [È G] := @QuotientGroup.ker_mk' G _
abbrev ø := Nat.card_zmod
abbrev ú {α p} := @Subtype.val α p
abbrev þ {α β} [Í α] := @Finite.of_surjective α β _
abbrev Ā {M} [Monoid M] := @pow_add M _
abbrev ā := Nat.card_fin
abbrev Ą {α β} := @Nat.card_congr α β
abbrev ą {α β} [Í β] := @Finite.of_injective α β _
abbrev Ć := Fintype.ofFinite
abbrev Ĉ {G G' F} [È G] [È G'] [FunLike F G G'] [MonoidHomClass F G G'] := @map_commutatorElement G G' F _ _ _ _
abbrev ď {M N F} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] := @map_mul M N F _ _ _ _
abbrev Đ {F α β} [DFunLike F α β] := @DFunLike.coe_injective F α β _
abbrev đ {R M} [Ring R] [Ď M] [Ő R M] := @Submodule.Quotient.induction_on R M _ _ _
abbrev ē {G} [È G] {N} [È N] := @MonoidHom.range_eq_map G _ N _
abbrev Ė := Module.Dual
abbrev Ę {n m} := @Nat.pow_le_pow_left n m
abbrev ę {G} [È G] {a b : G} (h : ⁅a, b⁆ = 1) := commutatorElement_eq_one_iff_mul_comm.mp h
abbrev Ğ {α β x y} := @Prod.ext α β x y
abbrev ğ {M} [AddZeroClass M] := @add_zero M _
abbrev ġ {α β} [Í α] := @Nat.card_fun α β _
abbrev ģ := Nat.card_prod
abbrev ĥ {G} [È G] := @mul_inv_cancel_right G _
abbrev Ħ := Nat.mul_comm
abbrev Ĩ {α} := (@Multiplicative.toAdd α).injective
abbrev Ī {M N} [MulOne M] [MulOne N] {f g} := @MonoidHom.ext M N _ _ f g
abbrev İ {G} [È G] {z} (h : ∀ g, g * z = z * g) : z ∈ 𝕹 G := Subgroup.mem_center_iff.mpr h
abbrev ı {G G'} [È G] [È G'] := @Subgroup.map_commutator G G' _ _
abbrev ĳ {α} := @Quotient.mk α
abbrev Ķ {K V} [Field K] [Ď V] [Ő K V] := @Subspace.dual_finrank_eq K V _ _ _
abbrev ķ {F α β} [DFunLike F α β] {f g} := @DFunLike.congr_fun F α β _ f g
abbrev ļ {G} [È G] {a} {H : î G} (h : a ∈ H) : 𝕺 a ≤ H := Subgroup.zpowers_le.mpr h
abbrev Ľ {M} [AddZeroClass M] := @zero_add M _
abbrev ľ {G} [È G] {g₁ g₂ H₁ H₂} := @Subgroup.commutator_mem_commutator G _ g₁ g₂ H₁ H₂
abbrev Ŀ {ι N} [š N] [Preorder N] {f g s} [AddLeftMono N] := @Finset.sum_le_sum ι N _ _ f g s _
abbrev ŀ := Nat.prime_two
abbrev Ł := Module.finrank_fintype_fun_eq_card
abbrev ł := FiniteGrp.of
abbrev Ň {G} [È G] {a b : G} (h : a * b = b * a) := commutatorElement_eq_one_iff_mul_comm.mpr h
abbrev ň {p G} [È G] {n} := @IsPGroup.of_card p G _ n
abbrev ŉ {G} [È G] {H₁ H₂ K₁ K₂} := @Subgroup.commutator_mono G _ H₁ H₂ K₁ K₂
abbrev Ŋ {a n m} := @Nat.pow_le_pow_iff_right a n m
abbrev œ {R M} [Ring R] [Ď M] [Ő R M] := @Submodule.Quotient.eq R M _ _ _
abbrev Ŗ := Nat.choose_two_right
abbrev ř {α} [PartialOrder α] {a b} := @le_antisymm α _ a b
abbrev ŝ {M} [Monoid M] := @pow_mul M _
abbrev ş {R M} [Ş R] [š M] [Ő R M] [StrongRankCondition R] {M'} [š M'] [Ő R M'] [Module.Finite R M'] {f} := @LinearMap.finrank_le_finrank_of_injective R M _ _ _ _ M' _ _ _ f
abbrev Ţ {α} [Ἑ α] := @Finset.mem_univ α _
abbrev ū {G} [È G] := @commutatorElement_def G _
abbrev Ŭ {G} [È G] {N} [È N] := @Subgroup.map_eq_bot_iff G _ N _
abbrev Ů {G} [È G] := @mul_inv_cancel G _
abbrev Ź {α} [MulZeroClass α] {a b} [Preorder α] [PosMulMono α] := @mul_nonneg α _ a b _ _
abbrev ż := FiniteGrp.toGrp
abbrev Ζ := Nat.choose_one_right
abbrev Κ {α} [È α] := @Nat.card_zpowers α _
abbrev Λ := Fintype.card_fin
lemma Μ {α : Type*} [Ἑ α] : (Finset.univ : Ĭ α).card = Fintype.card α := Finset.card_univ
abbrev ΢ {G} [È G] {N} [È N] := @Subgroup.map_top_of_surjective G _ N _
abbrev Ω {G} [È G] {H K} := @Subgroup.inclusion_injective G _ H K
abbrev ζ {M} [Monoid M] := @pow_two M _
abbrev ϓ {G} [È G] {H} [È H] {K f} := @Subgroup.card_map_of_injective G _ H _ K f
abbrev ϔ {a} := @Nat.pow_right_injective a
abbrev ϟ {α} [Mul α] := @smul_eq_mul α _
abbrev ϧ {G} [È G] := @Subgroup.mem_top G _
abbrev Ϩ {G} [È G] := @Subgroup.map_subtype_commutator G _
abbrev ϩ {α s t} := @Set.ncard_le_ncard α s t
abbrev Ϫ := Nat.choose_succ_succ
abbrev ϻ {G G'} [È G] [È G'] := @Subgroup.index_ker G G' _ _
abbrev ἀ {M N F} [One M] [One N] [FunLike F M N] [OneHomClass F M N] := @map_one M N F _ _ _ _
abbrev ἁ {α p} := @Subtype.val_injective α p
abbrev ἂ := Module.finrank_self
abbrev Ἆ := Nat.two_pow_pos
abbrev Ἇ {n m} := @Nat.add_le_add_right n m
abbrev ἕ {α s a b} := @Quotient.sound α s a b
abbrev Ἐ {G} [È G] := @commutatorElement_inv G _
abbrev Ἠ {α : Type*} {β : α → Type*} [Ἑ α] [∀ (a : α), Í (β a)] := @Nat.card_sigma α β _ _
abbrev ἵ := Subgroup.Normal.of_commutator_le
abbrev ἶ {α} := (@Additive.toMul α).injective
abbrev Ἶ {G} [È G] {H K} := @Subgroup.subgroupOfEquivOfLe G _ H K
abbrev ὁ {G} [È G] := @commutatorElement_mul_left_eq_conj_mul G _
abbrev ὂ := Nat.zero_le
abbrev ὃ := Nat.mul_assoc
abbrev ὘ {G} [È G] {N P} [È N] [È P] := @MonoidHom.range_comp G _ N P _ _
abbrev Ὑ {α s a} [ὄ α] := @Finset.card_insert_of_notMem α s a _
abbrev ά {α β} [Í α] := @Nat.bijective_iff_surjective_and_card α β _
abbrev ὲ {α} {p : α → Prop} [DecidablePred p] {s : Ĭ α} {a} (h : a ∈ s.filter p) := Finset.mem_filter.mp h
abbrev έ := Nat.sub_le
abbrev ᾂ {G} [È G] {H K L : î G} (h : ∀ a ∈ H, ∀ b ∈ K, ⁅a, b⁆ ∈ L) := Subgroup.commutator_le.mpr h
abbrev ᾃ {ι} [ὄ ι] {M} [Zero M] := @Pi.single_apply ι _ M _
abbrev ᾞ {α} [SemilatticeSup α] {a b} := @le_sup_left α _ a b
abbrev ᾧ {G} [È G] := @Subgroup.card_top G _
abbrev ᾶ {G H} [È G] [È H] {φ} := @frattini_le_comap_frattini_of_surjective G H _ _ φ
abbrev ᾷ {R M} [Ş R] [š M] [Ő R M] {s} := @Submodule.subset_span R M _ _ _ s
abbrev Ᾰ {G} [È G] := @Subgroup.range_subtype G _
abbrev Ᾱ {n} := @Nat.lt_two_pow_self n
abbrev Ὰ {α} := @Nat.card_coe_set_eq α
abbrev ᾼ {ι M s} [š M] := @Finset.sum_const ι M s _
abbrev ᾽ {G} [È G] {g₁ g₂} := @commutatorElement_eq_one_iff_mul_comm G _ g₁ g₂
abbrev ι := Nat.add_assoc
abbrev ᾿ {α} [ὄ α] {s t : Ĭ α} {a} (h : a ∈ s ∩ t) := Finset.mem_inter.mp h
abbrev ῖ {α} [CommMonoid α] := @powMonoidHom α _
abbrev ῗ {α β γ} := @Sum.elim α β γ
abbrev Ὶ {α} {p : α → Prop} [DecidablePred p] {s : Ĭ α} {a} (h : a ∈ s ∧ p a) := Finset.mem_filter.mpr h
abbrev Ῠ := Nat.succ_ne_zero
abbrev Ῡ := Nat.le_add_right
abbrev ℉ {G} [È G] := @inv_mul_cancel_right G _
abbrev ℊ {G} [DivisionMonoid G] {a b} := @inv_eq_of_mul_eq_one_left G _ a b
abbrev ℋ {G} [È G] {M} [Monoid M] {s} := @MonoidHom.eq_of_eqOn_dense G _ M _ s
abbrev ℎ := Nat.div_le_self
abbrev ℏ {M N F} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N] := @MulEquiv.ofBijective M N F _ _ _ _
abbrev ℐ := Module.finBasis
abbrev ℳ {α} [NonAssocSemiring α] := @nsmul_eq_mul α _
abbrev ℴ {a b c} := @Nat.le_of_mul_le_mul_right a b c
abbrev ℵ {X Y} := @MulEquiv.toGrpIso X Y
abbrev ℶ {R S M M₃} [Ş R] [Ş S] [š M] [š M₃] [Ő R M] [Ő S M₃] {σ f g} := @LinearMap.ext R S M M₃ _ _ _ _ _ _ σ f g
abbrev ℸ {α} [Monoid α] := @dvd_pow_self α _
abbrev ℹ {α ι} [Ἑ ι] := @Set.ncard_iUnion_le_of_fintype α ι _
abbrev ⅋ {α} [Ĕ α] [Í α] := @Nat.card_pos α _ _
abbrev ⅌ {α} := @FreeGroup.of α
abbrev 𝒰 {α} [SemilatticeSup α] {a b} := @le_sup_right α _ a b
abbrev 𝒱 {α} := @Nat.card_eq_finsetCard α
abbrev 𝒷 := Finset.sum_range_id
abbrev 𝒸 {α β} [ὄ β] {f : α → β} {s : Ĭ α} {b} (h : b ∈ s.image f) := Finset.mem_image.mp h
abbrev 𝒹 {S} [Mul S] := @Commute S _
abbrev 𝓑 {M} [Monoid M] := @pow_succ M _
abbrev 𝓒 := Nat.add_sub_cancel
abbrev 𝓠 {G} [È G] {N} [È N] := @Subgroup.comap_map_eq G _ N _
abbrev 𝓪 := ZMod.card
abbrev 𝓫 {G} [È G] {N} [È N] {f} := @Subgroup.map_injective G _ N _ f
abbrev 𝓬 {α β} [Ἑ α] := @Nat.card_pi α β _
abbrev 𝔁 {G} [È G] := @Subgroup.mul_mem G _
abbrev 𝔂 {G} [È G] := @Subgroup.map_map G _
abbrev 𝔃 {a b} := @Nat.choose_le_choose a b
abbrev 𝔄 {α} := @Quotient α
abbrev 𝔅 := Nat.add_mul
abbrev 𝔇 := Module.evalEquiv
abbrev 𝔈 := Module.Dual.eval
abbrev 𝔉 := Fintype.equivFin
abbrev 𝔡 {R M} [Ş R] [š M] [Ő R M] {x} := @Submodule.mem_top R M _ _ _ x
abbrev 𝔢 {m n} := @Nat.le_of_dvd m n
abbrev 𝔣 {ι M} [CommMonoid M] := @Finset.prod_pow_eq_pow_sum ι M _
abbrev 𝔤 {α n} := @Sym.cons α n
abbrev 𝔥 {a b c d} := @Nat.add_le_add a b c d
abbrev 𝔦 {R M N} [Ring R] [Ď M] [Ď N] [Ő R M] [Ő R N] {f : M →ₗ[R] N} (h : 𝕴 f = ⊥) := LinearMap.ker_eq_bot.mp h
abbrev 𝔸 {α} [PartialOrder α] [OrderTop α] {a} := @top_unique α _ _ a
abbrev 𝔹 {α} [š α] := @Fin.sum_univ_eq_sum_range α _
abbrev 𝕊 {G M} [È G] [Monoid M] := @QuotientGroup.lift G M _ _
abbrev 𝕌 {α} := @Fintype.card_coe α
abbrev 𝕍 {G} [È G] := @Subgroup.mem_zpowers G _
abbrev 𝕓 {M} [CommMonoid M] := @mul_pow M _
abbrev 𝕔 {G} [È G] := @Subgroup.normalizer G _
abbrev 𝕕 := Nat.succ_pos
abbrev 𝕖 := Nat.mul_div_cancel_left
abbrev 𝕗 := Nat.add_comm
abbrev 𝕘 := MonoidHom.id
abbrev 𝕙 := Module.Basis
abbrev 𝕚 {α β} [℺ α] := @Finset.exists_max_image α β _
abbrev 𝕝 {n m} := @finCongr n m
abbrev 𝕟 {α} := @Function.iterate_zero_apply α
abbrev 𝕠 {n α} := @Fin.insertNth_apply_succAbove n α
abbrev 𝕡 {α} := @Additive.ofMul α
abbrev 𝕢 {n G} [Ď G] := @AddCommGroup.zmodModule n G _
abbrev 𝕣 := Pi.basisFun
abbrev 𝕩 {R M} [Š R] [Ď M] [Ő R M] [Module.Finite R M] (s : ă R M) := Submodule.finrank_le s
abbrev 𝕪 {G} [È G] {x : G} (h : x ∈ (⊥ : î G)) := Subgroup.mem_bot.mp h
abbrev 𝕫 {G} [È G] {N} [È N] := @Subgroup.map_sup G _ N _
abbrev 𝕬 := Nat.div_mul_le_self
abbrev 𝕭 {G} [DivisionMonoid G] := @mul_inv_rev G _
abbrev 𝕮 {G} [È G] {x : G} (h : x = 1) : x ∈ (⊥ : î G) := Subgroup.mem_bot.mpr h
abbrev 𝕯 {α β} [Í α] [Í β] := @Nat.card_sum α β _ _
abbrev 𝕰 {G} [È G] := @Subgroup.pow_mem G _
abbrev 𝕱 {G} [È G] := @Subgroup.map_lowerCentralSeries G _
abbrev À0 := Pi.basisFun_apply
abbrev À1 {α} := @Pairwise α
abbrev À2 {n} := @Nat.le_mul_of_pos_left n
abbrev À3 {α} := @Function.surjective_id α
abbrev À4 {n α} := @Fin.insertNth_apply_same n α
lemma ŷ : (2 : ZMod 2) = 0 := by decide
def Ὡ (n : ℕ) : Set (𝔄 (isIsomorphicSetoid ê)) :=
  ĳ _ '' {G : ê | card G = n}
def ἞ (n : ℕ) :=
  { t : Ù n → Ù n → Ù n // ∃ s : È (Ù n), s.mul = t }
instance {n : ℕ} : Í (἞ n) := by
  unfold ἞
  infer_instance
abbrev model {n : ℕ} (t : ἞ n) : ê :=
  @ł (Ù n) t.2.choose inferInstance
def product (G : FiniteGrp) (a b : G) : G := a * b
def 𝔔 {n : ℕ} (t : ἞ n) :
    𝔄 (isIsomorphicSetoid ê) :=
  ĳ _ (model t)
lemma ℭ {G H : FiniteGrp} (e : G ≃ H)
    (h : ∀ a b, e (product G a b) = product H (e a) (e b)) : Ĕ (G ≅ H) := by
  let f : G ≃* H := { e with map_mul' := h }
  exact ⟨InducedCategory.isoMk (F := ż) f.toGrpIso⟩
lemma ℣ (n : ℕ) : 𝕶 (@𝔔 n) = Ὡ n := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨model t, ā n, rfl⟩
  · rintro ⟨G, f, rfl⟩
    let e := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (𝕝 f)).symm
    let d := e.group
    let t : ἞ n := ⟨d.mul, d, rfl⟩
    refine ⟨t, ἕ ?_⟩
    apply ℭ e
    intro a b
    exact (Å (λ z => e z) ((ð (ð t.2.choose_spec a) b))).trans (e.apply_symm_apply (e a * e b))
lemma ħ (n : ℕ) : (Ὡ n).Finite := by
  rw [← ℣]
  exact Ý _
section
variable {I J : Type} {p : ℕ}
lemma ń {G : Type} [È G] (u : G) (a : u ∈ 𝕹 G) :
    (𝕺 u).Normal where
  conj_mem n hn g := by
    rwa [(Ñ ((ļ a) hn) g),ĥ]
lemma Ŷ {G : Type} [È G] {u : G}
    [_n : (𝕺 u).Normal] {p k : ℕ} (a : 0 < p)
    (b : orderOf u = p) (h : card G = p^(k+1)) :
    card (G ⧸ 𝕺 u) = p^k := by
  apply Nat.mul_left_cancel a
  calc
    p * card (G ⧸ 𝕺 u) = card (𝕺 u) * (𝕺 u).index := by
      rw [Κ, b, Subgroup.index_eq_card]
    _ = card G := Subgroup.card_mul_index _
    _ = p*p^k := by rw [h, 𝓑, mul_comm]
end
section
variable {p m : ℕ} {G Q : Type} [È G] [È Q] [Í G] [Í Q]
lemma ŏ (d : p.Prime) (c : Ά p G)
    (N : î G) [N.Normal] (f : p ∣ card N) :
    ∃ u : G, u ∈ N ∧ u ∈ 𝕹 G ∧ orderOf u = p := by
  let _ : Fact p.Prime := ⟨d⟩
  let a : (1 : N) ∈ MulAction.fixedPoints (ConjAct G) N := λ _ => smul_one _
  let ⟨b,hb,hb1⟩ := (c.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N f a
  let C := N ⊓ 𝕹 G
  let i : (b : G) ∈ 𝕹 G := by
    apply İ
    intro g
    let h := Å ((↑) : N → G) (hb (ConjAct.toConjAct g))
    exact mul_inv_eq_iff_eq_mul.mp h
  let ⟨k,hk,hC⟩ := (c.to_subgroup C).nontrivial_iff_card.mp ((Subgroup.nontrivial_iff_exists_ne_one C).mpr ⟨b,⟨b.2,i⟩,λ e => hb1 (Á e.symm)⟩)
  let ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := C) p (hC ▸ ℸ _ (Nat.ne_of_gt hk))
  exact ⟨u,u.2.1,u.2.2,(Subgroup.orderOf_coe u).trans hu⟩
omit [Í G] [Í Q] in
lemma ţ (a : p.Prime) {e : ℕ} (d : card G = p^(m+e))
    (c : card Q = p^m) (f : G →* Q) (b : 𝕲 f) :
    card f.ker = p^e := by
  apply Nat.mul_left_cancel (n := p^m) (pow_pos a.pos _)
  calc
    p^m * card f.ker = f.ker.index * card f.ker := by
      rw [ϻ,Ö f b]
      simp [c]
    _ = card G := f.ker.index_mul_card
    _ = p^m * p^e := d.trans (Ā _ _ _)
end
section
variable {d r m : ℕ} {Q G : Type} [È Q] [È G] [Í Q] [Í G]
def ĩ (m j : ℕ) (Q : Type) [È Q] : Set (𝔄 (isIsomorphicSetoid ê)) :=
  {x | ∃ G : ê, card G=2^(m+j) ∧
    (∃ f : G →* Q, 𝕲 f ∧ f.ker ≤ 𝕸 G) ∧ ĳ _ G=x}
end
lemma ϖ (d : ℕ) :
    card ((i : Ù d) × Ù i.1) = d * (d - 1) / 2 := by
  rw [Ἠ]
  simp
  exact (𝔹 (λ i => i) d).trans (𝒷 d)
section
abbrev Ú := ZMod 2
variable {q n s : ℕ}
end
section
variable {G : Type*} [È G]
def ὔ (G : Type*) [È G] : Prop :=
  ∀ a b c : G, ⁅⁅a,b⁆,c⁆ ∈ 𝕹 G
lemma Ἳ (a : G) {v : G} (b : v ∈ 𝕹 G) : a*v*a⁻¹=v := by
  rw [Ñ b a, ĥ]
lemma ᾖ {v : G} (a : v ∈ 𝕹 G) (b c : G) :
    ⁅v*b,c⁆ = ⁅b,c⁆ := by
  let d : 𝒹 v c := (Ñ a c).symm
  rw [ὁ, ((Ñ a ⁅b,c⁆).symm), ĥ, d.commutator_eq, mul_one]
lemma ἒ (H : ὔ G) (a b c : G) :
    ⁅⁅a⁻¹,b⁆,c⁆ = ⁅⁅b,a⁆,c⁆ := by
  let h : ⁅a⁻¹,⁅b,a⁆⁆ ∈ 𝕹 G := by
    rw [← Ἐ]
    exact (𝕹 G).inv_mem (H b a a⁻¹)
  let d : a⁻¹*⁅b,a⁆*a = ⁅a⁻¹,⁅b,a⁆⁆ * ⁅b,a⁆ := by
    rw [ū (a⁻¹) ⁅b,a⁆]
    group
  rw [commutatorElement_inv_left,d,ᾖ h]
lemma 𝓺 (H : ὔ G) (a b c : G) :
    ⁅⁅b,a⁆,c⁆ = ⁅⁅a,b⁆,c⁆⁻¹ := by
  rw [← Ἐ a b, commutatorElement_inv_left]
  rw [← Ἐ ⁅a,b⁆ c]
  simpa using Ἳ (⁅a,b⁆⁻¹) ((𝕹 G).inv_mem (H a b c))
end
section
variable {q n s : ℕ} {G : Type*} [È G]
abbrev ῔ (G : Type*) [È G] := (⊤ : î G).lowerCentralSeries 2
end
section
variable {G : Type*} [È G]
lemma Α {K : Type*} [È K] (f : G →* K) (a : 𝕲 f) (n : ℕ) :
    ((⊤ : î G).lowerCentralSeries n).map f = (⊤ : î K).lowerCentralSeries n := by
  rw [𝕱,← ē,Ö f a]
end
section
variable {G : Type*} [È G]
abbrev ö (G : Type*) [È G] := (⊤ : î G).lowerCentralSeries 1
def æ (x y : G) : ö G :=
  ⟨⁅x,y⁆,ľ (ϧ x) (ϧ y)⟩
end
lemma ὿ {G : Type*} [È G] [Í G] {p m : ℕ} [Fact p.Prime]
    (e : card G = p^m) (H : î G) (g : IsCoatom H) : H.index = p := by
  let c := (Fact.out : p.Prime)
  let ⟨h,hh⟩ := ((ň e).to_subgroup H).exists_card_eq
  let i : h < m := by
    let f := lt_of_le_of_ne (H.card_le_card_group) (λ d => g.1 (H.eq_top_of_card_eq d))
    rw [hh,e] at f
    exact lt_of_not_ge (λ j => f.not_ge (Ò c.pos j))
  let ⟨J,hJ,hle⟩ := Sylow.exists_subgroup_card_pow_succ (G := G)
    (e ▸ pow_dvd_pow p (show h+1 ≤ m by omega)) hh
  let a := g.2 J (lt_of_le_of_ne hle (by
    intro d
    rw [← d,hh] at hJ
    exact (Nat.pow_lt_pow_right c.one_lt (Nat.lt_succ_self h)).ne hJ))
  let b := H.index_mul_card
  rw [a,ᾧ] at hJ
  rw [hJ,hh,𝓑,Ħ (p^h) p] at b
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos c.pos) b
lemma ς {G : Type*} [È G] [Í G] {m : ℕ}
    (a : card G = 2^m) :
    𝕵 (𝕶 (λ z => z*z)) ≤ 𝕸 G := by
  simp only [𝕸,frattini,Order.radical,le_iInf_iff]
  intro H b
  apply (Ã _).mpr
  rintro _ ⟨z,rfl⟩
  exact H.mul_self_mem_of_index_two (὿ a H b) z
section
abbrev Ἵ := ù Ú
def 𝓃 {X Y Z : Type*} [È X] [È Y] [È Z]
    (f : X →* Y) (b : 𝕲 f) (g : X →* Z) (a : f.ker ≤ g.ker) : Y →* Z :=
  f.liftOfSurjective b ⟨g,a⟩
lemma ῏ {X Y Z : Type*} [È X] [È Y] [È Z]
    (f : X →* Y) (b : 𝕲 f) (g : X →* Z) (a : f.ker ≤ g.ker) (x : X) :
    𝓃 f b g a (f x)= g x := by
  exact Å (λ u : {g : X →* Z // f.ker ≤ g.ker} => u.1 x) ((f.liftOfSurjective b).left_inv (⟨g,a⟩ : {g : X →* Z // f.ker ≤ g.ker}))
lemma 𝓙 {U V Q R B : Type*} [È U] [È V] [È Q] [È R] [Ś B]
    (f : U →* Q) (j : 𝕲 f) (g : V →* R) (c : 𝕲 g)
    (a : U →* (V →* B)) (e : f.ker ≤ a.ker) (d : ∀u,g.ker ≤ (a u).ker) :
    ∃ t : Q →* (R →* B), ∀u v, t (f u) (g v) = a u v := by
  let row (u : U) := 𝓃 g c (a u) (d u)
  let b (u : U) (v : V) : row u (g v)=a u v := ῏ ..
  let t : U →* (R →* B) := {
    toFun := row
    map_one' := by
      apply Ī
      intro r
      obtain ⟨v,rfl⟩ := c r
      rw [b,a.map_one]; rfl
    map_mul' u w := by
      apply Ī
      intro r
      obtain ⟨v,rfl⟩ := c r
      change row (u*w) (g v) = row u (g v) * row w (g v)
      rw [b,b,b,a.map_mul]; rfl }
  let i : f.ker ≤ t.ker := by
    intro u h
    apply Ī
    intro r
    obtain ⟨v,rfl⟩ := c r
    change row u (g v)=1
    rw [b,show a u=1 from e h]; rfl
  refine ⟨𝓃 f j t i,λ u v => ?_⟩
  rw [῏]; exact b u v
variable {E Q : Type*} [È E] [È Q]
def 𝔩 (f : E →* Q) (a : 𝕲 f) : ö E →* ö Q :=
  (f.comp (ö E).subtype).codRestrict _ (λ w => (Α f a 1).le (show f w.1 ∈ (ö E).map f from ⟨w.1,w.2,rfl⟩))
end
lemma Ὃ {G : Type*} [È G] (K : î G) [hn : K.Normal]
    (g : card K = 2) : K ≤ 𝕹 G := by
  intro x c
  apply İ
  intro y
  by_cases h : x=1
  · simp [h]
  let a : K := ⟨x,c⟩
  let b : K := ⟨y*x*y⁻¹,hn.conj_mem _ c y⟩
  let i : a ≠ 1 := λ e => h (Å ú e)
  let eq : b=a := ((Nat.card_eq_two_iff' (1 : K)).mp g).unique (by
    intro h'
    let f : y*x*y⁻¹=1 := Å ú h'
    let he' : (y*x*y⁻¹)*y = y := by rw [f, one_mul]
    exact h (by simpa using he')) i
  let d : y*x*y⁻¹=x := Å ú eq
  simpa using Å (· * y) d
def adjoin {G : Type*} [È G] {d : ℕ} (N : î G) (x : Ù d → G) : î G :=
  N ⊔ 𝕵 (𝕶 x)
lemma ῥ {G : Type*} [È G] [Í G] {d : ℕ} (N : î G) [N.Normal]
    (x : Ù d → G) (n : Ù d → ℕ) (r : ∀ i, 0 < n i) (l : ∀ i, x i ^ n i ∈ N) (hcomm : ∀ i j, ⁅x i,x j⁆ ∈ N) :
    card (adjoin N x) ≤ (∏ i, n i) * card N := by
  let π := mk' N
  let S := adjoin N x
  let f := π.comp (𝕻 S)
  let H (i : Ù d) := 𝕺 (π (x i))
  let c {g : G} (h : g ∈ N) : π g = 1 := (é _).mpr h
  let a : À1 λ i j => ∀ z w : G ⧸ N, z ∈ H i → w ∈ H j → 𝒹 z w := by
    intro i j _ z w e k
    obtain ⟨m,rfl⟩ := e
    obtain ⟨n,rfl⟩ := k
    let t : 𝒹 (π (x i)) (π (x j)) :=
      ę <| (Ĉ π _ _).symm.trans (c (hcomm i j))
    exact t.zpow_zpow _ _
  let p := Subgroup.noncommPiCoprod a
  let o : S ≤ p.range.comap π := by
    apply sup_le
    · intro z e
      change π z ∈ p.range
      rw [c e]
      exact p.range.one_mem
    · rw [Ã]
      rintro _ ⟨i,rfl⟩
      rw [show p.range = ⨆ i, H i from Subgroup.noncommPiCoprod_range]
      exact (le_iSup H i) (𝕍 _)
  let b : f.range ≤ p.range := by
    rintro z ⟨w,rfl⟩
    exact o w.2
  let s : card f.ker ≤ card N := by
    let m (z : f.ker) : N := ⟨z.1.1,(é _).mp z.2⟩
    apply É m
    intro z w k
    apply Á
    exact Á (Å (λ q => q.1) k)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Ą (QuotientGroup.quotientKerEquivRange f).toEquiv]
  apply ñ _ s
  exact (É _ (Ω b)).trans (by
    apply (Õ _ p.rangeRestrict_surjective).trans
    rw [𝓬]
    apply Finset.prod_le_prod'
    intro i _
    rw [Κ]
    exact (𝔢 (r i)) (orderOf_dvd_of_pow_eq_one <| (map_pow π _ _).symm.trans (c (l i))))
lemma Έ {G J : Type*} [È G] [È J] {d : ℕ}
    (N : î G) (x : Ù d → G) (f : G →* J) :
    (adjoin N x).map f = adjoin (N.map f) (λ i => f (x i)) := by
  rw [adjoin,adjoin,𝕫,Ê,← Ì]
  rfl
abbrev Ϝ (d : ℕ) := (i : Ù d) × Ù i.1
def ἷ {d : ℕ} (p : Ϝ d) : Ù d := ⟨p.2.1,p.2.isLt.trans p.1.isLt⟩
def 𝒺 {G : Type*} [È G] {t : ℕ} (y : Ù t → G) (w : List (Ù t)) := (w.map y).prod
abbrev Ῑ (d : ℕ) := ù (Ù d → ZMod 2)
def gbit {d : ℕ} (i : Ù d) : Ῑ d := ofAdd (Pi.single i 1)
lemma 𝔺 {G : Type*} [È G] {t : ℕ}
    (S : î G) (y : Ù t → G) (a : ∀ i, y i ∈ S) (l : List (Ù t)) : 𝒺 y l ∈ S := by
  induction l with
  | nil => exact S.one_mem
  | cons i l h => exact S.mul_mem (a i) h
lemma 𝓆 (d : ℕ) (w : Ῑ d) : ∃ l, 𝒺 gbit l = w := by
  change ∃ l, 𝒺 gbit l = ofAdd w.toAdd
  induction w.toAdd using Pi.single_induction with
  | zero => exact ⟨[],rfl⟩
  | add x y hx hy =>
    let ⟨l,hl⟩ := hx
    let ⟨r,hr⟩ := hy
    use l++r
    simpa [𝒺,List.map_append,List.prod_append,ofAdd_add] using congrArg₂ (·*·) hl hr
  | single i c =>
    rcases (show ∀ c : ZMod 2, c=0 ∨ c=1 by decide) c with rfl|rfl
    · exact ⟨[],by simp [𝒺]⟩
    · exact ⟨[i],by simp [𝒺,gbit]⟩
section
abbrev V (d : ℕ) := Ù d → ZMod 2
variable {d s : ℕ}
end
lemma ė {G : Type*} [È G] [Í G] {d : ℕ}
    (h : ∀ x : G, x*x=1) (b : card G = 2^d) :
    Ĕ (G ≃* ù (V d)) := by
  let a (x : G) : x⁻¹=x := ℊ (h x)
  let _ : Ś G := { ‹È G› with
    mul_comm := λ x y => by
      calc x*y = (x*y)⁻¹ := (a _).symm
           _ = y*x := by rw [𝕭,a,a] }
  let _ : Ő (ZMod 2) (Į G) := 𝕢 (λ x => by
    rw [two_nsmul]
    exact h x.toMul)
  let _ : Ἑ (Į G) := Ć _
  let c := Module.card_eq_pow_finrank (K := ZMod 2) (V := Į G)
  rw [← í, 𝓪] at c
  change card G = 2^finrank (ZMod 2) (Į G) at c
  rw [b] at c
  let e : finrank (ZMod 2) (Į G) = d :=
    ϔ (by decide : 2 ≤ 2) c.symm
  exact ⟨((Module.finBasisOfFinrankEq (ZMod 2) (Į G) e).equivFun).toAddEquiv.toMultiplicativeRight⟩
def À (E : Type*) [È E] : î E :=
  𝕵 (𝕶 λ x : E => x*x)
lemma 𝓸 : 𝕸 (ù (ZMod 2)) = ⊥ := by
  let _ : Fact (card (ù (ZMod 2))).Prime := ⟨by
    change (card (ZMod 2)).Prime
    rw [ø]
    decide⟩
  apply ř _ bot_le
  apply frattini_le_coatom
  refine ⟨bot_ne_top, ?_⟩
  intro H h
  exact H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt h)
instance squareCore_normal {E : Type*} [È E] : (À E).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply 𝔸
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro h _ _ ⟨g,rfl⟩
  exact (Â) (⟨h*g*h⁻¹, by group⟩)
lemma ϵ {E : Type*} [È E] [Í E] : 𝕸 E ≤ À E := by
  let K := À E
  let π := mk' K
  let g (x : E ⧸ K) : x*x=1 := by
    obtain ⟨y,rfl⟩ := Ë K x
    rw [← ď]
    exact (é _).mpr (Â ⟨y,rfl⟩)
  let d : Ά 2 (E ⧸ K) := λ x => ⟨1, by rw [pow_one,ζ]; exact g x⟩
  let ⟨n,hn⟩ := d.exists_card_eq
  let ⟨e⟩ := ė g hn
  intro x j
  apply (é x).mp
  apply e.injective
  rw [ἀ]
  let c (i : Ù n) :
      ((e (π x)).toAdd i) = 0 := by
    let f : ù (V n) →* ù (ZMod 2) :=
      { toFun := λ v => ofAdd (v.toAdd i)
        map_mul' := λ _ _ => rfl
        map_one' := rfl }
    let a : 𝕲 f := λ v => ⟨ofAdd (λ _ => v.toAdd),rfl⟩
    let ψ := f.comp (e.toMonoidHom.comp π)
    have hφ : 𝕲 ψ := a.comp (e.surjective.comp (Ë K))
    let b := (ᾶ hφ) j
    rw [show frattini (ù (ZMod 2)) = ⊥ from 𝓸] at b
    exact Å toAdd (𝕪 b)
  exact Å ofAdd (funext c)
lemma Ě {G : Type*} [È G] [Í G] {m : ℕ}
    (h : card G = 2^m) : 𝕸 G = À G :=
  ř ϵ (ς h)
lemma Ŕ {A B : Type*} [Í A] [Í B] (f : A → B)
    (M : ℕ) (h : ∀ b : B, card {a : A // f a = b} ≤ M) :
    card A ≤ card B * M := by
  let : Ἑ B := Ć B
  calc
    card A = ∑ b : B, card {a : A // f a = b} := by
      rw [← Ἠ]
      exact (Ą (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ _b : B, M := Ŀ (λ b _ => h b)
    _ = card B * M := by simp
lemma Ă {G H : Type*} [È G] [È H] (f : G →* H) (a : 𝕲 f) :
    (À G).map f = À H := by
  rw [À,À,Ê]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨f g,(f.map_mul ..).symm⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨x,rfl⟩ := a g
    exact ⟨x*x,⟨x,rfl⟩,f.map_mul ..⟩
section
def Æ (G : Type*) [È G] : î G :=
  𝕵 (𝕶 (λ x : À G => x.1*x.1) ∪
    𝕶 (λ z : À G × G => ⁅z.1.1,z.2⁆))
variable {G Q : Type} [È G] [È Q] [Í G] [Í Q] {m : ℕ}
omit [Í Q] in
lemma ℿ (c : card Q=2^m) (j : ℕ) (a : card G=2^(m+(j+1)))
    (f : G →* Q) (b : 𝕲 f) :
    ∃ (Y : ê) (q : G →* Y) (k : Y →* Q), 𝕲 q ∧
      𝕲 k ∧ k.comp q=f ∧ card Y=2^(m+1) := by
  induction j generalizing G with
  | zero => exact ⟨ł G,𝕘 G,f,À3,b,rfl,a⟩
  | succ j ih =>
    let ⟨u,hu,hz,ho⟩ := ŏ ŀ (ň a) f.ker
      ((ţ ŀ a c f b) ▸ ℸ 2 (Ῠ _))
    let N := 𝕺 u
    let _ := ń u hz
    let π := mk' N
    let F := 𝕊 N f (ļ hu)
    let ⟨Y,q,k,hq,hk,he,hY⟩ := ih (Ŷ Ĵ ho (k := m+(j+1)) a) F (λ y => by
      obtain ⟨x,rfl⟩ := b y
      exact ⟨π x,rfl⟩)
    exact ⟨Y,q.comp π,k,hq.comp (Ë N),hk,
      by rw [←MonoidHom.comp_assoc,he];rfl,hY⟩
end
section
variable {F Q : Type} [È F] [È Q]
def Ŧ (π : F →* Q) (g : F) (r : π.ker) : π.ker :=
  ⟨g*r.1*g⁻¹,(inferInstance : π.ker.Normal).conj_mem _ r.2 _⟩
def Ē (π : F →* Q) : î (π.ker →* Ἵ) where
  carrier := {chi | ∀g r,chi (Ŧ π g r)=chi r}
  one_mem' := λ _ _ => rfl
  mul_mem' := by intro a b d j g r; change a _ * b _ = a r * b r; rw [d g r,j g r]
  inv_mem' := by intro a d g r; change (a _)⁻¹ = (a r)⁻¹; rw [d g r]
instance {π : F →* Q} [Group.FG F] [Í Q] : Í (Ē π) := by
  let c : Group.FG π.ker := inferInstance
  let ⟨ι,_,f,c⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp c
  let C (a : Ē π) (i : ι) : Ἵ := a.1 (f (⅌ i))
  apply ą C
  intro a b e
  apply Á
  let h : a.1.comp f=b.1.comp f := FreeGroup.ext_hom _ _ (λ i => ð e i)
  apply Ī
  intro r
  obtain ⟨v,rfl⟩ := c r
  exact ķ h v
instance (π : F →* Q) : Ő (ZMod 2) (Į (Ē π)) :=
  𝕢 (λ x => by
    rw [two_nsmul]
    apply Á
    apply Ī
    intro r
    exact (show ∀v : Ἵ,v*v=1 by decide) _)
end
section
def Ĳ (Q : Type*) [È Q] : î (ö Q →* (Q →* Ἵ)) where
  carrier := {t | ∀ x y z : Q, t (æ y z) x =
    t (æ x z) y * (t (æ x y) z)⁻¹}
  one_mem' := by intros _ _ _; change (1:Ἵ)=1*1⁻¹; simp
  mul_mem' := by
    intro a b c d x y z
    change a _ _*b _ _ = (a _ _*b _ _)*(a _ _*b _ _)⁻¹
    rw [c x y z,d x y z]
    simp
    ac_rfl
  inv_mem' := by
    intro a c x y z
    change (a _ _)⁻¹ = (a _ _)⁻¹*((a _ _)⁻¹)⁻¹
    rw [c x y z]
    simp [inv_inv]
    ac_rfl
instance jacobiDualFinite (Q : Type*) [È Q] [Í Q] : Í (Ĳ Q) :=
  ą (λ t => λ (w : ö Q) (x : Q) => t.1 w x)
    (λ _ _ h => Á (Ī λ w=>Ī λ x=>ð (ð h w) x))
variable {E Q : Type*} [È E] [È Q]
end
section
lemma 𝓝 (x : Ἵ) : x*x=1 := (show ∀x : ZMod 2,x+x=0 by decide) _
instance jacobiDualModule (Q : Type*) [È Q] : Ő (ZMod 2) (Į (Ĳ Q)) :=
  𝕢 (λ u => by
    rw [two_nsmul]
    apply Á
    apply Ī
    intro w
    apply Ī
    intro x
    apply 𝓝)
variable {E Q : Type*} [È E] [È Q]
end
section
variable {d : ℕ} {Q : Type} [È Q]
lemma ŗ (U : Type*) [È U] : ö U ≤ À U := by
  apply ᾂ
  intro x _ y _
  let sq (z : U) : z*z∈À U := Â ⟨z,rfl⟩
  let a : ⁅x,y⁆=((x*x)*((x⁻¹*y)*(x⁻¹*y)))*(y⁻¹*y⁻¹) := by rw [ū];group
  rw [a]
  exact 𝔁 _ (𝔁 _ (sq x) (sq (x⁻¹*y))) (sq y⁻¹)
end
section
variable {G Q : Type*} [È G] [È Q]
def sq (D : î G) : î G :=
  𝕵 (𝕶 (λ x : D=>x.1*x.1))
lemma 𝕛 (D : î G) (f : G→*Q) : (sq D).map f=sq (D.map f) := by
  rw [sq,Ê,sq]
  apply Å 𝕵
  ext x
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨⟨f v.1,⟨v.1,v.2,rfl⟩⟩,(f.map_mul ..).symm⟩
  · rintro ⟨v,rfl⟩
    let ⟨y,hy,he⟩ := v.2
    exact ⟨y*y,⟨⟨y,hy⟩,rfl⟩,by rw [ď,he]⟩
lemma 𝕤 (D : î G) : (À D).map (𝕻 D)=sq D := by
  rw [À,Ê,sq,←Ì]
  rfl
lemma 𝒝 {x z y : G} (a : z∈𝕹 G) : ⁅x*z,y⁆=⁅x,y⁆ := by
  rw [ὁ,Ň (Ñ a _).symm]
  simp
lemma 𝔛 {x z y : G} (a : z∈𝕹 G) : ⁅x,y*z⁆=⁅x,y⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj,Ň (Ñ a _)]
  simp
lemma 𝓚 (H N : î G) [N.Normal] (h : N ≤ 𝕹 G)
    (f : ∀v∈N,v*v=1) (j : commutator G≤ ⁅H,H⁆⊔N)
    (g : commutator G ≤ ⁅H,H⁆⊔ (⁅commutator G,⊤⁆ ⊔ sq (commutator G))) :
    commutator G≤⁅H,H⁆ := by
  let L := H⊔N
  let : L.Normal := ἵ G
    (j.trans (sup_le_sup_right H.commutator_le_self N))
  let : (⁅H,H⁆ : î G).Normal := ((show ⁅H⊔N,H⊔N⁆=⁅H,H⁆ by
      refine ř (ᾂ ?_) (ŉ ᾞ ᾞ)
      intro x i y k
      obtain ⟨u,e,v,d,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp i
      obtain ⟨c,l,b,m,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp k
      rw [𝒝 (h d),𝔛 (h m)]
      exact ľ e l)) ▸ (inferInstance : (⁅L,L⁆ : î G).Normal)
  let a : ⁅commutator G,(⊤ : î G)⁆ ≤ ⁅H,H⁆ := by
    apply ᾂ
    intro x i y _
    obtain ⟨u,e,v,d,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (j i)
    rw [𝒝 (h d)]
    exact Subgroup.commutator_top_right_le_iff.mpr inferInstance
      (ľ e (ϧ y))
  exact g.trans (sup_le le_rfl (sup_le a (by
    apply (Ã _).mpr
    rintro _ ⟨x,rfl⟩
    let ⟨u,e,v,d,he⟩ := Subgroup.mem_sup_of_normal_right.mp (j x.2)
    change x.1*x.1∈⁅H,H⁆
    rw [←he,←ζ, (show 𝒹 u v from Ñ (h d) _).mul_pow,
      ζ v,f v d,mul_one]
    exact 𝕰 _ e _)))
lemma 𝓼 {G : Type*} [È G] [Í G] {m : ℕ}
    (l : card G=2^m) (H : î G)
    (c : commutator G ≤ ⁅H,H⁆⊔(⁅commutator G,⊤⁆⊔sq (commutator G))) :
    ⁅H,H⁆=commutator G := by
  induction m generalizing G with
  | zero =>
    let _ := (Nat.card_eq_one_iff_unique.mp (show card G=1 from l)).1
    exact Subsingleton.elim _ _
  | succ m ih =>
    let ⟨j,hj,hcZ⟩ := IsPGroup.card_center_eq_prime_pow l (𝕕 m)
    let ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G:=𝕹 G) 2
      (hcZ ▸ ℸ _ (Nat.ne_of_gt hj))
    let u : G := t.1
    let o := t.2
    let p := (Subgroup.orderOf_coe t).trans ht
    let N := 𝕺 u
    let _ : N.Normal := ⟨λ n z g => by
      let h := Ñ ((ļ o) z) g
      rwa [h,ĥ]⟩
    let q := mk' N
    let i : (⊤ : î G).map q=⊤ := by
      rw [←ē,Ô];exact Ë _
    let k : (commutator G).map q=commutator (G⧸N) := by
      rw [commutator_def,ı,i];rfl
    let b := Subgroup.map_mono (f:=q) c
    simp [𝕫,ı,𝕛,k,i] at b
    let d : card (G ⧸ N)=2^m := by
      let h := N.card_mul_index
      rw [Subgroup.index_eq_card,show card N=2 from (Κ u).trans p,
        l,pow_succ'] at h
      omega
    let le : (commutator G).map q ≤ (⁅H,H⁆ : î G).map q := by rw [k,ı,(ih d (H.map q) b)]
    let s := Subgroup.map_le_iff_le_comap.mp le
    rw [𝓠,ô] at s
    apply ř (ŉ le_top le_top)
    refine 𝓚 H N (ļ o) ?_ s c
    intro v y
    let a : N := ⟨v,y⟩
    let e := (Κ u).trans p
    let r := pow_card_eq_one' (x:=a)
    rw [e,ζ] at r
    exact Å (λ w =>w.1) r
lemma Ί {G : Type*} [È G] [Í G] (b : Ά 2 G)
    (H : î G) (a : commutator G ≤ (commutator H).map (𝕻 H) ⊔
      (῔ G ⊔ (À (commutator G)).map (commutator G).subtype)) :
    (commutator H).map (𝕻 H)=commutator G := by
  let ⟨m,hm⟩ := b.exists_card_eq
  rw [Ϩ,𝕤] at *
  exact 𝓼 hm H a
end
abbrev K := ZMod 2
def 𝕒 {d : ℕ} (i : Ù d) : V d := Pi.single i 1
lemma ὐ (d t r : ℕ) :
    card {A : 𝕋 (Ù d) (Ù t) K // A.rank ≤ r} ≤ 2^(r*(d+t)) := by
  let _ (p q : ℕ) : Í (V p →ₗ[K] V q) :=
    Finite.of_equiv (𝕋 (Ù q) (Ù p) K) LinearMap.toMatrix'.symm.toEquiv
  let c (p q : ℕ) : card (V p →ₗ[K] V q) = 2^(p*q) := by
    rw [Ą (LinearMap.toMatrix' : (V p →ₗ[K] V q) ≃ₗ[K] 𝕋 (Ù q) (Ù p) K).toEquiv]
    change card (Ù q → Ù p → ZMod 2) = _
    simp [ŝ]
  let S := {A : 𝕋 (Ù d) (Ù t) K // A.rank ≤ r}
  let f (A : S) := A.1.mulVecLin
  let a (A : S) : ∃ z : (V t →ₗ[K] V r) × (V r →ₗ[K] V d), z.2.comp z.1 = f A := by
    let b : finrank K (𝕳 (f A)) ≤ finrank K (V r) := by
      rw [ì]; exact A.2
    let ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp b
    let ⟨p, hp⟩ := i.exists_leftInverse_of_injective (Û hi)
    refine ⟨⟨i.comp (f A).rangeRestrict, (f A).range.subtype.comp p⟩, ?_⟩
    apply ℶ
    intro x
    exact Å ú (ķ hp ((f A).rangeRestrict x))
  let e (A : S) := (a A).choose
  calc
    _ ≤ card ((V t →ₗ[K] V r) × (V r →ₗ[K] V d)) := É e (by
      intro A B h
      let g := (a A).choose_spec.symm.trans
        ((Å (λ z : (V t →ₗ[K] V r) × (V r →ₗ[K] V d) => z.2.comp z.1) h).trans (a B).choose_spec)
      exact (Á) (Matrix.toLin'.injective (by simpa [Matrix.toLin'_apply'] using g)))
    _ = _ := by rw [ģ,c,c,←Ā]; congr 1; ring
section
variable {U W : Type} [Ď U] [Ő K U] [Ď W] [Ő K W]
lemma 𝔟 (x : K) : x+x=0 := (show ∀x:K,x+x=0 by decide) x
lemma 𝔌 (A : U→ₗ[K] U→ₗ[K] K) (b : ∀u,A u u=0) (x y : U) : A y x=A x y := by
  let eq := b (x+y)
  simp [map_add,LinearMap.add_apply,b] at eq
  let a : ∀u v:K,u+v=0→u=v := by decide
  exact a _ _ eq
lemma ἰ (A : U→ₗ[K] U→ₗ[K] K) (i : ∀u,A u u=0) (l : U→ₗ[K] K) (m : l≠0)
    (g : ∀x y : U,l x=0→l y=0→A x y=0) (u v : U) (j : A u v=1) (x : U) :
    l x=l u*A x v+l v*A u x := by
  let n : ∃w,l w≠0 := by simpa [ne_eq,LinearMap.ext_iff,LinearMap.zero_apply,not_forall] using m
  let ⟨w,hw⟩ := n
  let k : l w=1 := by rcases (show ∀a:K,a=0 ∨ a=1 by decide) (l w) with h|h <;> tauto
  let d (y : U) : l (y+l y • w)=0 := by simp [map_add,map_smul,k,𝔟]
  let f (x y : U) : A x y=l x*A w y+l y*A x w := by
    let h := g _ _ (d x) (d y)
    simp [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,i w,mul_zero] at h
    let e : ∀a b c:K,a+b+c=0→a=b+c := by decide
    exact e _ _ _ h
  calc l x = l x * A u v := (mul_one _).symm.trans (Å (l x * ·) j.symm)
       _ = l u*A x v+l v*A u x := by
         rw [f u v,f x v,f u x,𝔌 A i w x]
         ring_nf ; simp [show (2:K)=0 by decide]
lemma Ὧ (A : U→ₗ[K] U→ₗ[K] K) (e : ∀u,A u u=0)
    (u v : U) (d : A u v=1) :
    card {l : U→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→A x y=0}≤3 := by
  let T := {l : U→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→A x y=0}
  let P := {p : K×K // p≠0}
  let c (l:T) : P := ⟨(l.1 u,l.1 v),λ zero=>by
    exact one_ne_zero (d.symm.trans (l.2.2 _ _ (Å Prod.fst zero) (Å Prod.snd zero)))⟩
  exact (É c (by
    intro a b eq
    apply Á;apply ℶ;intro x
    rw [ἰ A e _ a.2.1 a.2.2 u v d x,
        ἰ A e _ b.2.1 b.2.2 u v d x]
    rw [show a.1 u=b.1 u from Å (λ p =>p.1.1) eq,
        show a.1 v=b.1 v from Å (λ p =>p.1.2) eq])).trans (by rw [í]; decide)
end
section
variable {U W : Type} [Ď U] [Ő K U] [Ď W] [Ő K W]
def Ĝ (β : U→ₗ[K] U→ₗ[K] W) (S : ă K U) : ă K W :=
  span K (𝕶 (λ z : S×S=>β z.1.1 z.2.1))
def 𝒲 (β : U→ₗ[K] U→ₗ[K] W) (S : ă K U) (z : W→ₗ[K] K) : S→ₗ[K] S→ₗ[K] K where
  toFun x := z.comp ((β x.1).comp S.subtype)
  map_add' a b := by ext y;change z (β (a.1+b.1) y.1)=_;simp
  map_smul' a b := by ext y;change z (β (a • b.1) y.1)=_;simp
lemma ῭ (W : Type) [Ď W] [Ő K W] [Í W] :
    card {z : W→ₗ[K] K // z≠0}=2^finrank K W-1 := by
  let : Í (W→ₗ[K] K) := ą DFunLike.coe Đ
  let := Ć (W→ₗ[K] K)
  rw [í,Fintype.card_subtype_compl,
    ←í,ò (K:=K),ø,Ķ]
  simp
lemma Ϣ [Í U] [Í W] (β : U→ₗ[K] U→ₗ[K] W)
    (o : ∀u,β u u=0) (c : Ĝ β ⊤=⊤) :
    ∃S : ă K U,Ĝ β S=⊤ ∧ finrank K S ≤ finrank K W+1 := by
  let P (n : ℕ) := ∃ S : ă K U, Ĝ β S=⊤ ∧ finrank K S=n
  let p : ∃n,P n := ⟨_,⊤,c,rfl⟩
  let ⟨S,hS,rank⟩ := Nat.find_spec p
  refine ⟨S,hS,?_⟩
  let : Í (S→ₗ[K] K) := ą DFunLike.coe Đ
  let : Í (W→ₗ[K] K) := ą DFunLike.coe Đ
  let A := {a : S→ₗ[K] K // a≠0}
  let B := {b : W→ₗ[K] K // b≠0}
  let i (l : A) : ∃z:B, ∀x y:S,l.1 x=0→l.1 y=0→𝒲 β S z.1 x y=0 := by
    let H := l.1.ker
    let D := H.map S.subtype
    let w : finrank K D < finrank K S := by
      rw [←(Submodule.equivMapOfInjective S.subtype S.subtype_injective H).finrank_eq]
      exact (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (λ h=>l.2 (LinearMap.ker_eq_top.mp h)))).trans_eq (ℷ K S)
    let ⟨z,j,hker⟩ := (Ĝ β D).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (λ e=>by
      let q := Nat.find_min' p (show P (finrank K D) from ⟨D,e,rfl⟩)
      omega))
    exact ⟨⟨z,j⟩,λ x y s r=>(hker (ᾷ ⟨(⟨x.1,⟨x,s,rfl⟩⟩,⟨y.1,⟨y,r,rfl⟩⟩),rfl⟩))⟩
  choose select hselect using i
  let d (z : B) : ∃u v:S,𝒲 β S z.1 u v=1 := by
    by_contra! hn
    let t : ∀u v:S,z.1 (β u.1 v.1)=0 := λ u v=>by
      rcases (show ∀a:K,a=0 ∨ a=1 by decide) (z.1 (β u.1 v.1)) with h|h
      · exact h
      · exact False.elim (hn u v h)
    let j : Ĝ β S ≤ z.1.ker := Submodule.span_le.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩;exact t x y)
    rw [hS] at j
    exact z.2 (LinearMap.ker_eq_top.mp (top_le_iff.mp j))
  let f := Ŕ select 3 (by
    intro z
    let ⟨u,v,huv⟩ := d z
    let T := {l : S→ₗ[K] K // l≠0 ∧ ∀x y,l x=0→l y=0→𝒲 β S z.1 x y=0}
    let m (x : {l : A // select l=z}) : T := ⟨x.1.1,x.1.2,by have h := hselect x.1;rw [x.2] at h;exact h⟩
    exact (É m (λ x y eq=>Á (Á (Å (λ a:T=>a.1) eq)))).trans (Ὧ (𝒲 β S z.1) (λ x=>by change z.1 (β x.1 x.1)=0;rw [o,map_zero]) u v huv))
  rw [῭,῭] at f
  by_contra! g
  let k := Ò (n:=2) (by decide) (show finrank K W+2 ≤ finrank K S by omega)
  rw [Ā] at k
  have := Ἆ (finrank K W)
  omega
end
section
variable {d h k : ℕ}
abbrev ž (d h : ℕ) := Ù h→V d
def τ (A : V d→ₗ[K] Ė K (V d)) (x : ž d h) : ă K (Ė K (V d)) :=
  span K (𝕶 (λ i=>A (x i)))
lemma Ἰ (d h : ℕ) : card (ž d h)=2^(d*h) := by
  simp [ž,V,ŝ]
lemma 𝔓 (A : V d→ₗ[K] Ė K (V d)) (x : ž d h) (b : k ≤ finrank K (τ A x)) :
    card {y:ž d h // ∀i j,A (x i) (y j)=0}≤2^((d-k)*h) := by
  let T := τ A x
  let C := T.dualCoannihilator
  let X := {y:ž d h // ∀i j,A (x i) (y j)=0}
  let a (y:X) (j : Ù h) : C := ⟨y.1 j,by
    rw [Submodule.mem_dualCoannihilator]
    intro l g
    let le : T ≤ (𝔈 K (V d) (y.1 j)).ker := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact y.2 i j)
    exact le g⟩
  let c := Subspace.finrank_add_finrank_dualCoannihilator_eq T
  rw [ì] at c
  change finrank K T+finrank K C=d at c
  change k ≤ finrank K T at b
  let f := É a (λ x y e=>Á (funext (λ j=>Å ú (ð e j))))
  rw [ġ,ā,ò (K:=K) (V:=C),ø,←ŝ] at f
  exact f.trans (Ð (Ä h (by omega)))
end
abbrev ϒ (d k : ℕ) := ž d (2*k) × ž d (2*k)
def Ἷ {d k : ℕ} (A : V d→ₗ[K] Ė K (V d)) (z : ϒ d k) : Prop := ∀i j,A (z.1 i) (z.2 j)=0
lemma 𝓻 {X I : Type} [Í X] [Ἑ I] (p : I→X→Prop) :
    card {x:X // ∃i,p i x}≤∑i : I,card {x:X // p i x} := by
  choose f hf using λ x:{x:X // ∃i,p i x}=>x.2
  let g (x : {x:X // ∃i,p i x}) : (i : I) × {x:X // p i x} := ⟨f x,x.1,hf x⟩
  exact (É g (λ x y e=>Á (Å (λ z : (i : I) × {x:X // p i x}=>z.2.1) e))).trans_eq Ἠ
lemma Ὼ {d k : ℕ} (A : V d→ₗ[K] Ė K (V d))
    (E : 4*k ≤ finrank K A.range) :
    card {z:ϒ d k // Ἷ A z}*2^(2*k*k) ≤ 2*card (ϒ d k) := by
  let h := 2*k
  let r := finrank K A.range
  let n := finrank K A.ker
  let size : r+n=d := (Ï A).trans (ì K)
  let b (x : ž d h) := finrank K (τ A x) ≤ k
  let L := {x : ž d h // b x}
  let H := {x : ž d h // ¬b x}
  let Z := {z : ϒ d k // Ἷ A z}
  let Y (x : H) := {y : ž d h // ∀i j,A (x.1 i) (y j)=0}
  let C := (L × ž d h) ⊕ ((x : H) × Y x)
  let o (z:Z) : C := if m:b z.1.1 then .inl (⟨z.1.1,m⟩,z.1.2)
    else .inr ⟨⟨z.1.1,m⟩,⟨z.1.2,z.2⟩⟩
  let q : C→ϒ d k := ῗ (λ x=>(x.1.1,x.2)) (λ x=>(x.1.1,x.2.1))
  let left (z : Z) : q (o z)=z.1 := by by_cases m:b z.1.1 <;> simp [o,q,m]
  let := Ć H
  let I : card ((x : H) × Y x) ≤ 2^(d*h)*2^((d-k)*h) := by
    rw [Ἠ]
    calc _ ≤ ∑_x : H,2^((d-k)*h) := Ŀ (λ x _=>𝔓 A x.1 (by have := x.2;unfold b at this;omega))
         _ = card H*2^((d-k)*h) := by simp [←Nat.card_eq_fintype_card]
         _ ≤ _ := Ä _ ((É (λ x =>x.1) ἁ).trans_eq (Ἰ d h))
  apply (Ä _ (É o (λ x y e=>Á ((left x).symm.trans ((Å q e).trans (left y)))))).trans
  rw [𝕯,ģ,Ἰ,𝔅]
  rw [ģ,Ἰ]
  conv_rhs => rw [two_mul]
  apply 𝔥
  · grw [((show card {x : ž d h // finrank K (τ A x) ≤ k} ≤
    2^(k*((finrank K A.range)+h)+(finrank K A.ker)*h) by
    let R := A.range
    let X := {x : ž d h // finrank K (τ A x) ≤ k}
    let C := (V k→ₗ[K] R) × ž k h × (Ù h→A.ker)
    let a := Function.surjInv A.surjective_rangeRestrict
    let l (w : R) : A (a w)=w.val := Å ú (Function.rightInverse_surjInv A.surjective_rangeRestrict w)
    let B (x : X) : ∃p:C,∀i,x.val i=a (p.1 (p.2.1 i))+(p.2.2 i).val := by
      let T := span K (𝕶 (λ i=>A.rangeRestrict (x.val i)))
      let D : finrank K T ≤ finrank K (V k) := by
        rw [ì];exact ((let x := x.val; show finrank K (span K (𝕶 (λ i=>A.rangeRestrict (x i))))=finrank K (τ A x) by
            let T := span K (𝕶 (λ i=>A.rangeRestrict (x i)))
            let eq : T.map A.range.subtype=τ A x := by
              simp [T,Submodule.map_span,←Ì]
              rfl
            exact (Submodule.equivMapOfInjective A.range.subtype A.range.subtype_injective T).finrank_eq.trans (Å (λ S : ă K (Ė K (V d))=>finrank K S) eq))).le.trans x.2
      let ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp D
      let ⟨g,hg⟩ := f.exists_leftInverse_of_injective (Û hf)
      let t (i : Ù h) : T := ⟨A.rangeRestrict (x.val i),ᾷ ⟨i,rfl⟩⟩
      let G (i) : T.subtype (g (f (t i))) = A.rangeRestrict (x.val i) := Å ú (ķ hg (t i))
      let z (i) : A.ker := ⟨x.val i-a (A.rangeRestrict (x.val i)),by rw [Þ,map_sub,l,sub_eq_zero];rfl⟩
      exact ⟨(T.subtype.comp g,λ i=>f (t i),z),λ i=>by simp only [LinearMap.comp_apply,G,z];abel⟩
    choose c hc using B
    let v : ç c := λ x y e => Á (funext λ i=>(hc x i).trans ((Å (λ p =>a (p.1 (p.2.1 i))+(p.2.2 i).val) e).trans (hc y i).symm))
    let : Í (Ė K (V d)) := ą DFunLike.coe Đ
    let : Í (V k→ₗ[K] R) := ą DFunLike.coe Đ
    let s : card C=2^(k*(finrank K R+h)+finrank K A.ker*h) := by
      simp only [C,ģ,ġ,ā,ò (K:=K) (V:=A.ker),ò (K:=K) (V:=V k→ₗ[K] R),ø,
        Module.finrank_linearMap,ì,←ŝ,←Ā]
      congr 1;ring
    exact (É c v).trans s.le))]
    rw [←Ā,←Ā,←Ā]
    apply Ð
    dsimp [h];nlinarith
  · grw [I]
    rw [←Ā,←Ā,←Ā]
    apply Ð
    let u : k ≤ d := by change 4*k ≤ r at E;omega
    let e := Nat.sub_add_cancel u
    dsimp [h];nlinarith
lemma ή {d k b : ℕ} {I : Type} [Ἑ I]
    (A : I→V d→ₗ[K] Ė K (V d)) (m : card I ≤ 2^b) (a : b+1 < 2*k*k) :
    ∃z : ϒ d k,∀i,4*k ≤ finrank K (A i).range→¬Ἷ (A i) z := by
  let H := {i : I // 4*k ≤ finrank K (A i).range}
  let X := ϒ d k
  let c := Ŀ (s:=Finset.univ) (λ i _=>Ὼ (A (i:H).val) i.2)
  rw [←Finset.sum_mul] at c
  simp only [ᾼ,Μ,←Nat.card_eq_fintype_card,ϟ] at c
  by_contra! fail
  let g (x:X) : ∃i:H,Ἷ (A i.val) x := by obtain ⟨i,l,h⟩ := fail x;exact ⟨⟨i,l⟩,h⟩
  let j : card X ≤ card {x:X // ∃i:H,Ἷ (A i.val) x} :=
    É (λ x:X=>⟨x,g x⟩) (λ _ _ e=>Å ú e)
  let f := (Ä _ (j.trans (𝓻 (X:=X) (λ i:H=>Ἷ (k:=k) (A i.val))))).trans c
  have := Nat.mul_lt_mul_of_pos_right ((Ä _ ((É (λ x:H=>x.val) ἁ).trans m)).trans_lt (by rw [←𝓑];exact Nat.pow_lt_pow_right (by decide) a)) (⅋ (α:=X))
  nlinarith only [f,this]
abbrev ξ (d b : ℕ) := V d→ₗ[K] V d→ₗ[K] V b
def Ċ (d b σ : ℕ) := {β : ξ d b //
    (∀x,β x x=0) ∧ Ĝ β ⊤=⊤ ∧ (∃S,Ĝ β S=⊤ ∧ finrank K S=σ) ∧
    ∀S,Ĝ β S=⊤→σ ≤ finrank K S}
def ᾢ {U W Z : Type} [Ď U] [Ő K U] [Ď W] [Ő K W]
    [Ď Z] [Ő K Z] (f : W→ₗ[K] Z) (β : U→ₗ[K] U→ₗ[K] W) : U→ₗ[K] U→ₗ[K] Z where
  toFun x := f.comp (β x)
  map_add' x y := ℶ (λ z=>by change f (β (x+y) z)=_;rw [map_add,LinearMap.add_apply,map_add];rfl)
  map_smul' c x := ℶ (λ z=>by change f (β (c • x) z)=_;rw [map_smul,LinearMap.smul_apply,map_smul];rfl)
lemma Ω {U W Z : Type} [Ď U] [Ő K U] [Ď W] [Ő K W]
    [Ď Z] [Ő K Z] (f : W→ₗ[K] Z) (β : U→ₗ[K] U→ₗ[K] W) (S : ă K U) :
    Ĝ (ᾢ f β) S=(Ĝ β S).map f := by
  simp [Ĝ,Submodule.map_span,←Ì];rfl
lemma ℑ {U W : Type} [Ď U] [Ő K U] [Ď W] [Ő K W]
    (β : U→ₗ[K] U→ₗ[K] W) {S T : ă K U} (h : S ≤ T) : Ĝ β S ≤ Ĝ β T := by
  apply Submodule.span_mono
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact ⟨(⟨x.1,h x.2⟩,⟨y.1,h y.2⟩),rfl⟩
lemma ⅆ {d b σ : ℕ} (β : Ċ d b σ) (S : ă K (V d)) :
    σ ≤ finrank K S+finrank K (Ĝ β.1 S).dualAnnihilator+1 := by
  let T := Ĝ β.1 S
  let q := T.mkQ
  let A := ᾢ q β.1
  let j (x) : A x x=0 := by change q (β.1 x x)=0;rw [β.2.1,map_zero]
  let c : Ĝ A ⊤=⊤ := by
    rw [Ω,β.2.2.1,Submodule.map_top,ä]
    exact T.mkQ_surjective
  let : Í (V b ⧸ T) := þ _ T.mkQ_surjective
  let ⟨U,hu,dim⟩ := Ϣ A j c
  let P := Ĝ β.1 (S⊔U)
  let a : P=⊤ := by
    let g : (Ĝ β.1 U).map q=⊤ := (Ω q β.1 U).symm.trans hu
    let i : P.map q=⊤ := 𝔸 (g.ge.trans (Submodule.map_mono (ℑ _ 𝒰)))
    let e := Å (Submodule.comap q) i
    rwa [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr (ℑ _ ᾞ),Submodule.comap_top] at e
  let h := β.2.2.2.2 _ a
  let f := Submodule.finrank_sup_add_finrank_inf_eq S U
  change finrank K U ≤ finrank K (V b ⧸ T)+1 at dim
  rw [((Subspace.quotEquivAnnihilator T).finrank_eq)] at dim
  change σ ≤ finrank K S+finrank K T.dualAnnihilator+1
  omega
lemma ŭ {d b σ k : ℕ} (β : Ċ d b σ)
    (c : b+1 < 2*k*k) :
    ∃ T : ă K (Ė K (V b)),
      σ ≤ 4*k+finrank K T+1 ∧ ∀f∈T,finrank K (ᾢ f β.1).range < 4*k := by
  let : Í (Ė K (V b)) := ą DFunLike.coe Đ
  let := Ć (Ė K (V b))
  let l : card (Ė K (V b))=2^b := by rw [ò (K:=K),Ķ,ì,ø]
  let ⟨z,hz⟩ := ή (d:=d) (λ f:Ė K (V b)=>ᾢ f β.1) l.le c
  let g := span K (𝕶 z.1)
  let e := span K (𝕶 z.2)
  let S := g⊔e
  let T := Ĝ β.1 S
  let o : finrank K g ≤ 2*k := (finrank_range_le_card _).trans_eq (Λ _)
  let n : finrank K e ≤ 2*k := (finrank_range_le_card _).trans_eq (Λ _)
  let p : finrank K S ≤ 4*k := by have h := Submodule.finrank_sup_add_finrank_inf_eq g e;change finrank K (g⊔e : ă K (V d)) ≤ 4*k;omega
  let a := ⅆ β S
  change σ ≤ finrank K S+finrank K T.dualAnnihilator+1 at a
  refine ⟨T.dualAnnihilator,by change σ ≤ 4*k+finrank K T.dualAnnihilator+1;omega,λ f m=>?_⟩
  by_contra! big
  apply hz f big
  intro i j
  apply (T.mem_dualAnnihilator f).mp m
  exact ᾷ ⟨(⟨z.1 i,(show g ≤ S from ᾞ) (ᾷ ⟨i,rfl⟩)⟩,
    ⟨z.2 j,(show e ≤ S from 𝒰) (ᾷ ⟨j,rfl⟩)⟩),rfl⟩
section
def è (G : Type*) [È G] : î G :=
  ῔ G ⊔ (À (commutator G)).map (commutator G).subtype
variable {G J : Type*} [È G] [È J]
lemma ŧ (G : Type*) [È G] : è G ≤ commutator G := by
  refine sup_le ?_ ?_
  · exact Subgroup.commutator_le_left (commutator G) ⊤
  · rintro _ ⟨w,_,rfl⟩;exact w.2
lemma Ξ (f : G→*J) (c : (commutator G).map f=commutator J)
    (d : (῔ G).map f=῔ J) : (è G).map f=è J := by
  let a := (f.comp (commutator G).subtype).codRestrict (commutator J) (λ w=>c ▸
    (show f w.1∈(commutator G).map f from ⟨w.1,w.2,rfl⟩))
  let b : 𝕲 a := by
    intro w
    let ⟨v,hv,he⟩ := c.ge w.2
    exact ⟨⟨v,hv⟩,Á he⟩
  rw [è,è,𝕫,d,𝔂,←Ă a b,𝔂]
  rfl
lemma ἳ (f : G→*J) (a : 𝕲 f) :
    (è G).map f=è J :=
  Ξ f (Α f a 1) (Α f a 2)
instance (G : Type*) [È G] : (è G).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr λ e=>(ἳ (𝕼 e) e.surjective).le
lemma Ὓ (H : î G) (a : (commutator H).map (𝕻 H)=commutator G) :
    (è H).map (𝕻 H)=è G :=
  Ξ _ a ((show (῔ H).map (𝕻 H)=῔ G by
      rw [Ϩ] at a
      let : H.Normal := ἵ G (a ▸ H.commutator_le_self)
      let K := ⁅⁅H,H⁆,H⁆
      rw [𝕱,←ē,H.range_subtype]
      refine ř (ŉ a.le le_top) ?_
      let q := mk' K
      let U := H.map q
      let d : (⊤ : î G).map q=⊤ := by
        rw [←ē,Ô]
        exact Ë _
      let b : ⁅⁅U,U⁆,U⁆=⊥ := by
        rw [←ı,←ı]
        exact ((Ŭ _).mpr) ((ô K).ge)
      let c : commutator (G⧸K)=⁅U,U⁆ := by
        let h := Å (Subgroup.map q) a
        rwa [commutator_def,ı,ı,d,eq_comm] at h
      let left := (ŉ le_top le_rfl :
        ⁅U,⊤⁆ ≤ commutator (G⧸K)).trans c.le
      let z := Subgroup.commutator_commutator_eq_bot_of_rotate
        (eq_bot_iff.mpr ((ŉ left le_rfl).trans b.le))
        (eq_bot_iff.mpr ((ŉ ((Subgroup.commutator_comm ..).le.trans left) le_rfl).trans b.le))
      apply (show ⁅commutator G,⊤⁆≤q.ker → ⁅commutator G,⊤⁆≤K from λ h=>h.trans (ô K).le)
      apply (Ŭ _).mp
      rw [←a,ı,ı,d]
      exact z))
lemma ϙ (G : Type*) [È G] :
    let Q := G ⧸ è G
    ö Q ≤ 𝕹 Q ∧ ∀w:ö Q,w*w=1 := by
  let q := mk' (è G)
  let a : (è G).map q=⊥ := (Ŭ _).mpr (ô _).ge
  rw [ἳ q (Ë (è G))] at a
  refine ⟨?_,?_⟩
  · intro w b
    apply İ
    intro x
    exact (ę (𝕪 (a ▸
      ((show ῔ _ ≤ è (G⧸è G) from ᾞ) (show ⁅w,x⁆∈῔ (G⧸è G) from ľ b (ϧ x)) :
        ⁅w,x⁆∈è (G⧸è G))))).symm
  · intro w
    apply Á
    apply 𝕪
    rw [←a]
    exact ((show (À (ö (G⧸è G))).map (ö _).subtype ≤ è _ from 𝒰)) (⟨w*w,Â ⟨w,rfl⟩,rfl⟩)
end
lemma ℾ {E F : Type*} [È E] [È F] [Í E] [Í F] {d : ℕ}
    (T : î (E×F)) (x : Ù d → E×F)
    (e : adjoin (T.map (MonoidHom.fst E F)) (λ i => (x i).1)=⊤)
    (c : adjoin (T.map (MonoidHom.snd E F)) (λ i => (x i).2)=⊤)
    (j : card (adjoin T x) ≤ card E) (h : card (adjoin T x) ≤ card F) :
    Ĕ (E ≃* F) := by
  let S := adjoin T x
  let a := (MonoidHom.fst E F).comp (𝕻 S)
  let b := (MonoidHom.snd E F).comp (𝕻 S)
  let g : 𝕲 a := by
    intro y
    change y∈a.range
    rw [὘,Ᾰ,Έ]
    exact e ▸ (show y∈(⊤ : î E) from trivial)
  let f : 𝕲 b := by
    intro y
    change y∈b.range
    rw [὘,Ᾰ,Έ]
    exact c ▸ (show y∈(⊤ : î F) from trivial)
  exact ⟨(ℏ a (g.bijective_of_nat_card_le j)).symm.trans
    (ℏ b (f.bijective_of_nat_card_le h))⟩
lemma ἓ {G : Type*} [È G] [Í G] {d : ℕ} (T : î G)
    (x : Ù d → G) (a : Ù d→ℕ) (f : ∀ i,0 < a i) (g : ∀ i,x i ∈ 𝕔 T)
    (e : ∀ i,x i ^ a i ∈ T) (h : ∀ i j, ⁅x i,x j⁆ ∈ T) :
    card (adjoin T x) ≤ (∏ i,a i) * card T := by
  let N := 𝕔 (T : Set G)
  let U := T.subgroupOf N
  let y (i : Ù d) : N := ⟨x i,g i⟩
  let c (i : Ù d) : y i ^ a i ∈ U := e i
  let k (i j : Ù d) : ⁅y i,y j⁆ ∈ U := h i j
  let b : (adjoin U y).map (𝕻 N) = adjoin T x := (Έ ..).trans (by rw [(Subgroup.map_subgroupOf_eq_of_le T.le_normalizer)];rfl)
  calc
    _ = card (adjoin U y) := b ▸ ϓ N.subtype_injective
    _ ≤ (∏ i,a i) * card U := (ῥ U y a f c k)
    _ = _ := Å ((∏ i,a i) * ·) (Ą (Ἶ T.le_normalizer).toEquiv)
abbrev Ņ (n t : ℕ) := (Ù n × Ù t) ⊕ Ϝ n
structure ņ (H E : Type*) [È H] [È E] (n : ℕ) where
  𝖉 : H →* E
  x : Ù n→E
  𝖈 : adjoin 𝖉.range x=⊤
def Ἄ {H E : Type*} [È H] [È E] {n t : ℕ} (m : ņ H E n)
    (base : Ù t→H) (c : Ù n→ℕ) (b : Ù n→H) (a : Ņ n t→H) : Prop :=
  (∀i,m.x i^c i=m.𝖉 (b i)) ∧
  (∀i j,⁅m.x i,m.𝖉 (base j)⁆=m.𝖉 (a (.inl (i,j)))) ∧
  (∀z : Ϝ n,⁅m.x z.1,m.x (ἷ z)⁆=m.𝖉 (a (.inr z)))
lemma 𝒥 (n t : ℕ) : card (Ņ n t)=n*t+n*(n-1)/2 := by
  rw [Ņ,𝕯,ģ,ā,ā]
  congr 1
  rw [Ϝ,Ἠ]
  simp
  exact (𝔹 (λ i =>i) n).trans (𝒷 n)
lemma η {I H V : Type} [È H] [Í H] [È V] {n t : ℕ}
    (E : I→Type) [∀i,È (E i)] [∀i,Í (E i)] (l : ∀i,ņ H (E i) n)
    (base : Ù t→H) (y : 𝕵 (𝕶 base)=⊤)
    (g : Ù n→ℕ) (N : ∀i,0 < g i) (π : H→*V) (d : Ņ n t→V)
    (w : I→Ù n→H) (c : I→Ņ n t→H) (Q : ∀i z,π (c i z)=d z)
    (r : ∀i,Ἄ (l i) base g (w i) (c i))
    (size : ∀i,(∏j,g j)*card H ≤ card (E i))
    (D : ∀i j,Ĕ (E i≃*E j)→i=j) :
    card I ≤ card H^n*card π.ker^(n*t+n*(n-1)/2) := by
  let C (z : Ņ n t) := {v : H // π v=d z}
  let L (i : I) : (Ù n→H) × ((z : Ņ n t)→C z) :=
    (w i,λ z=>⟨c i z,Q i z⟩)
  let O : ç L := by
    intro i j h
    let S : w i=w j := Å Prod.fst h
    let R : c i=c j := funext (λ z=>Å (λ a : (Ù n→H) × ((z : Ņ n t)→C z)=>(a.2 z).val) h)
    apply D i j
    let m := (l i)
    let m' := (l j)
    let u := (w i)
    let s := (c i)
    let J := (r i)
    let G := (S ▸ R ▸ r j)
    let X := (size i)
    let U := (size j)
    let f := m.𝖉.prod m'.𝖉
    let T := f.range
    let x (i : Ù n) := (m.x i,m'.x i)
    let B : 𝕵 (𝕶 (f ∘ base))=T := by
      rw [Ì,←Ê,y,←f.range_eq_map]
    let p (i : Ù n) : x i∈𝕔 T := by
      let c := (MulAut.conj (x i)).toMonoidHom
      let le : T.map c ≤ T := by
        calc
          T.map c = 𝕵 (c '' 𝕶 (f ∘ base)) := by rw [←Ê,B]
          _ ≤ T := ?_
        apply (Ã _).mpr
        rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
        change x i*f (base j)*(x i)⁻¹∈T
        let eq : x i*f (base j)*(x i)⁻¹=⁅x i,f (base j)⁆*f (base j) := by rw [ū];group
        rw [eq]
        exact T.mul_mem ⟨s (.inl (i,j)),Ğ (J.2.1 i j).symm (G.2.1 i j).symm⟩ ⟨base j,rfl⟩
      exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr (Subgroup.eq_of_le_of_card_ge le
        (ϓ (MulAut.conj (x i)).injective).ge)
    let M (i : Ù n) : x i^g i∈T := ⟨u i,Ğ (J.1 i).symm (G.1 i).symm⟩
    let q (z : Ϝ n) : ⁅x z.1,x (ἷ z)⁆∈T :=
      ⟨s (.inr z),Ğ (J.2.2 z).symm (G.2.2 z).symm⟩
    let A (i j : Ù n) : ⁅x i,x j⁆∈T := by
      rcases lt_trichotomy i j with h|rfl|h
      · rw [←Ἐ];exact T.inv_mem (q ⟨j,⟨i.1,h⟩⟩)
      · simp
      · exact q ⟨i,⟨j.1,h⟩⟩
    let o := (ἓ T x g N p M A).trans
      (Ó _ (Õ _ f.rangeRestrict_surjective))
    apply ℾ T x _ _ (o.trans X) (o.trans U)
    · change adjoin (f.range.map _) m.x=⊤
      rw [←὘];exact m.𝖈
    · change adjoin (f.range.map _) m'.x=⊤
      rw [←὘];exact m'.𝖈
  calc
    _ ≤ card ((Ù n→H) × ((z : Ņ n t)→C z)) := É _ O
    _ = card H^n*∏ z,card (C z) := by rw [ģ,ġ,ā,𝓬]
    _ ≤ card H^n*∏ _z : Ņ n t,card π.ker :=
      Ó _ (Finset.prod_le_prod' (λ z _=>(let v := (d z); show card {w : H // π w=v}≤card π.ker by
          by_cases h : Ĕ {w : H // π w=v}
          · let z := h.some
            let T (w : {w : H // π w=v}) : π.ker := ⟨w.1*z.1⁻¹,by
              change π (_*_)=1;rw [ď,map_inv,w.2,z.2,Ů]⟩
            exact É T (λ a b e=>Á (mul_right_cancel (Å (λ k =>k.1) e)))
          · let _ : 𝒶 {w : H // π w=v} := not_nonempty_iff.mp h
            simp)))
    _ = _ := by simp only [Finset.prod_const,Μ,←Nat.card_eq_fintype_card,𝒥]
section
variable {G : Type} [È G] [Í G] (H : î G)
abbrev Ϛ (G : Type) [È G] := G ⧸ è G
abbrev ϣ (G : Type) [È G] : G→*Ϛ G := mk' (è G)
abbrev Ļ := (H.map (ϣ G))
def ρ : H→*Ļ H := ((ϣ G).comp (𝕻 H)).codRestrict _ (λ x=>⟨x.1,x.2,rfl⟩)
omit [Í G] in
lemma ᾠ : 𝕲 (ρ H) := by
  rintro ⟨_,x,a,rfl⟩
  exact ⟨⟨x,a⟩,rfl⟩
omit [Í G] in
lemma ὚ (b : (commutator H).map (𝕻 H)=commutator G) :
    (ρ H).ker=è H := by
  apply 𝓫 H.subtype_injective
  rw [Ὓ H b]
  ext x
  constructor
  · rintro ⟨y,c,rfl⟩
    exact (é _).mp (Å (λ v =>v.1) c)
  · intro a
    refine ⟨⟨x,((ŧ G).trans (b ▸ (Subgroup.map_subtype_le _))) a⟩,?_,rfl⟩
    exact Á ((é _).mpr a)
def ὡ (b : (commutator H).map (𝕻 H)=commutator G) :
    ö (Ļ H)≃*ö (Ϛ G) :=
  ((ö (Ļ H)).equivMapOfInjective (Ļ H).subtype (Ļ H).subtype_injective).trans
    (MulEquiv.subgroupCongr ((show (ö (Ļ H)).map (Ļ H).subtype=ö (Ϛ G) by
        let a : (ö H).map (ρ H)=ö (Ļ H) := Α _ (ᾠ H) 1
        rw [←a,𝔂,
          show (Ļ H).subtype.comp (ρ H)=(ϣ G).comp (𝕻 H) from rfl,←𝔂]
        change ((commutator H).map (𝕻 H)).map _=_
        rw [b];exact Α _ (Ë _) 1)))
omit [Í G] in
lemma Ὅ : ö (Ļ H) ≤ 𝕹 (Ļ H) := by
  intro x a
  let le : (commutator (Ļ H)).map (Ļ H).subtype ≤ commutator (Ϛ G) := by
    rw [Ϩ];exact ŉ le_top le_top
  apply İ
  intro y
  exact Á (Ñ ((ϙ G).1 (le ⟨x,a,rfl⟩)) y.1)
omit [Í G] in
lemma ύ (a : (commutator H).map (𝕻 H)=commutator G) :
    ∀w:ö (Ļ H),w*w=1 := by
  intro w
  apply (ὡ H a).injective
  rw [ď,ἀ]
  exact (ϙ G).2 _
lemma Ὣ {m : ℕ} (b : card H=2^m)
    (a : (commutator H).map (𝕻 H)=commutator G) : (ρ H).ker ≤ 𝕸 H := by
  rw [὚ H a,Ě b]
  exact (ŧ H).trans (ŗ H)
end
section
variable {G J W : Type*} [È G] [È J] [Ś W]
lemma ᾴ (c : ö J ≤ 𝕹 J) (x y z : J) :
    æ (x*y) z=æ x z*æ y z := by
  apply Á
  change ⁅x*y,z⁆=⁅x,z⁆*⁅y,z⁆
  let a := Ñ (c (æ y z).2) x
  let b := Ñ (c (æ x z).2) ⁅y,z⁆
  change x*⁅y,z⁆=⁅y,z⁆*x at a
  change ⁅y,z⁆*⁅x,z⁆=⁅x,z⁆*⁅y,z⁆ at b
  rw [ὁ,a,ĥ,b]
lemma ᾙ (b : ö J ≤ 𝕹 J) (x y z : J) :
    æ x (y*z)=æ x y*æ x z := by
  apply Á
  change ⁅x,y*z⁆=⁅x,y⁆*⁅x,z⁆
  let a := Ñ (b (æ x z).2) y
  change y*⁅x,z⁆=⁅x,z⁆*y at a
  rw [commutatorElement_mul_right_eq_mul_conj,mul_assoc ⁅x,y⁆ y,mul_assoc ⁅x,y⁆,a,ĥ]
def 𝔰 (q : G→*J) (b : ö J ≤ 𝕹 J) (a : ö J→*W) :
    G→*(G→*W) where
  toFun x := {
    toFun y := a (æ (q x) (q y))
    map_one' := by rw [q.map_one,show æ (q x) 1=1 from Á (commutatorElement_one_right _),a.map_one]
    map_mul' y z := by rw [q.map_mul,ᾙ b,a.map_mul] }
  map_one' := by
    apply Ī;intro y
    change a (æ (q 1) (q y))=1
    rw [q.map_one,show æ 1 (q y)=1 from Á (commutatorElement_one_left _),a.map_one]
  map_mul' x y := by
    apply Ī;intro z
    change a (æ (q (x*y)) (q z))=a (æ (q x) (q z))*a (æ (q y) (q z))
    rw [q.map_mul,ᾴ b,a.map_mul]
lemma ὇ {E K : Type*} [È E] [È K] (v : E→*K) (a : ∀x:K,x*x=1) :
    À E ≤ v.ker := by
  apply (Ã _).mpr
  rintro _ ⟨x,rfl⟩
  change v (x*x)=1
  rw [v.map_mul,a]
lemma ΰ {d b : ℕ} (p : G→*ù (V d)) (g : 𝕲 p)
    (l : p.ker=À G) (q : G→*J) (sq : 𝕲 q) (n : ö J ≤ 𝕹 J)
    (a : ö J≃*ù (V b)) :
    ∃ β : ξ d b, (∀x,β x x=0) ∧ Ĝ β ⊤=⊤ ∧
      ∀x y,β (p x).toAdd (p y).toAdd=(a (æ (q x) (q y))).toAdd := by
  let A := 𝔰 q n (𝕼 a)
  let f (w : ù (V b)) : w*w=1 := by
    apply Ĩ
    funext i
    exact (show ∀z:K,z+z=0 by decide) _
  let ⟨B,hB⟩ := 𝓙 p g p g A (l ▸ ὇ A (λ v=>Ī λ _=>f _))
    (λ x=>l ▸ ὇ (A x) f)
  let B' : V d→+V d→+V b := {
    toFun x := (B (.ofAdd x)).toAdditive
    map_zero' := by rw [show ofAdd (0:V d)=1 from rfl,B.map_one];rfl
    map_add' x y := by rw [show ofAdd (x+y)=ofAdd x*ofAdd y from rfl,B.map_mul];rfl }
  let β : ξ d b := (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B').toZModLinearMap 2)
  let c (x y : G) : β (p x).toAdd (p y).toAdd=(a (æ (q x) (q y))).toAdd :=
    Å toAdd (hB x y)
  refine ⟨β,?_,?_,c⟩
  · intro x
    let ⟨u,hu⟩ := g (.ofAdd x)
    let e : (p u).toAdd=x := Å toAdd hu
    rw [←e,c,show æ (q u) (q u)=1 from Á (commutatorElement_self _),a.map_one]
    rfl
  · let L := Ĝ β ⊤
    let T : î (ö J) := {
      carrier := {w | (a w).toAdd∈L}
      one_mem' := by change (a 1).toAdd∈L; rw [a.map_one]; exact L.zero_mem
      mul_mem' := λ {x y} j m=>by change (a (x*y)).toAdd∈L;rw [ď];exact L.add_mem j m
      inv_mem' := λ {x} j=>by change (a x⁻¹).toAdd∈L;rw [map_inv];exact L.neg_mem j }
    let k : commutator J ≤ T.map (ö J).subtype := by
      rw [commutator_eq_closure,Ã]
      rintro _ ⟨u,v,rfl⟩
      obtain ⟨x,rfl⟩ := sq u
      obtain ⟨y,rfl⟩ := sq v
      refine ⟨æ _ _,?_,rfl⟩
      change (a (æ (q x) (q y))).toAdd∈L
      rw [←c]
      exact ᾷ ⟨(⟨_,𝔡⟩,⟨_,𝔡⟩),rfl⟩
    apply 𝔸
    intro u _
    let w := a.symm (.ofAdd u)
    let ⟨v,hv,e⟩ := k w.2
    let h : v=w := Á e
    change (a v).toAdd∈L at hv
    rw [h,show a w=.ofAdd u from a.apply_symm_apply _] at hv
    exact hv
end
section
variable {G : Type} [È G] [Í G] {d b : ℕ}
def ο {d : ℕ} (H : î (ù (V d))) : ă K (V d) where
  carrier := {x | ofAdd x∈H}
  zero_mem' := H.one_mem
  add_mem' := H.mul_mem
  smul_mem' k x hx := by
    rcases (show ∀k:K,k=0 ∨ k=1 by decide) k with rfl|rfl
    · rw [἟];exact H.one_mem
    · rwa [ℌ]
lemma ᾨ (k : Ά 2 G) (p : G→*ù (V d))
    (a : ö (G⧸è G)≃*ù (V b)) (β : ξ d b)
    (f : ∀x y,β (p x).toAdd (p y).toAdd=(a (æ
      ((mk' (è G)) x) ((mk' (è G)) y))).toAdd)
    (H : î G) (S : ă K (V d)) (j : Ĝ β S=⊤)
    (c : ∀u:S,∃x:H,(p x.1).toAdd=u.1) :
    (commutator H).map (𝕻 H)=commutator G := by
  let q := mk' (è G)
  let D := (commutator H).map (𝕻 H)
  let l : D ≤ commutator G := by
    rw [show D=⁅H,H⁆ from Ϩ H]
    exact ŉ le_top le_top
  let W := ο (((D.map q).comap (ö (G⧸è G)).subtype).map (𝕼 a))
  let e : Ĝ β S ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    let ⟨x,ex⟩ := c u
    let ⟨y,ey⟩ := c v
    change β u.1 v.1∈W
    rw [←ex,←ey,f]
    exact ⟨æ (q x.1) (q y.1),(⟨⁅x.1,y.1⁆,⟨(æ x y).1,(æ x y).2,rfl⟩,Ĉ q _ _⟩),rfl⟩
  rw [j] at e
  let g : (commutator G).map q ≤ D.map q := by
    rintro _ ⟨u,i,rfl⟩
    let ⟨v,hv,ev⟩ := (e (𝔡 : (a (𝔩 q (Ë (è G)) ⟨u,i⟩)).toAdd∈⊤))
    rw [a.injective ev] at hv
    exact hv
  apply Ί k H
  let h := Subgroup.map_le_iff_le_comap.mp g
  rw [𝓠,ô] at h
  exact h
omit [Í G] in
lemma 𝒿 (p : G→*ù (V d)) (a : 𝕲 p)
    (S : ă K (V d)) :
    ∃ (H : î G) (x : Ù (finrank K S)→H),
      𝕵 (𝕶 x)=⊤ ∧ ο (H.map p)=S := by
  let B := ℐ K S
  choose y hy using λ i=>a (ofAdd (B i).1)
  let H := 𝕵 (𝕶 y)
  let x (i) : H := ⟨y i,Â ⟨i,rfl⟩⟩
  let c : 𝕵 (𝕶 x)=⊤ := by
    apply 𝓫 H.subtype_injective
    rw [Ê,←Ì,←ē,H.range_subtype]
    rfl
  refine ⟨H,x,c,ř ?_ ?_⟩
  · let T := S.toAddSubgroup.toSubgroup
    let le : H.map p ≤ T := by
      rw [show H=𝕵 (𝕶 y) from rfl,Ê,Ã]
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      rw [hy]
      exact (B i).2
    exact le
  · have e : span K (𝕶 (λ i=>(B i).1))=S := by
      rw [show (λ i=>(B i).1)=S.subtype ∘ B from rfl,Ì,←Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]
    rw [←e]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨y i,(x i).2,hy i⟩
end
section
variable {G : Type} [È G] [Í G] {m d b : ℕ}
lemma Ὗ (l : card G=2^m) (p : G→*ù (V d)) (h : 𝕲 p)
    (j : p.ker=À G) (g : card (ö (Ϛ G))=2^b) {t : ℕ}
    (e : card (è G)=2^t) : d+b+t ≤ m := by
  let f := 𝕊 (è G) p (j ▸ (ŧ G).trans (ŗ G))
  let i : 𝕲 f := by
    intro w
    obtain ⟨u,rfl⟩ := h w
    exact ⟨(ϣ G) u,rfl⟩
  let c := Abelianization.commutator_subset_ker f
  let k : f.ker.index=2^d := by
    rw [ϻ,Ö f i,ᾧ]
    change card (Ù d→ZMod 2)=_
    rw [ġ,ā,ø]
  let a := f.ker.index_mul_card
  rw [k] at a
  let eq := (è G).card_eq_card_quotient_mul_card_subgroup
  rw [l,e] at eq
  apply (Ŋ Ģ).mp
  rw [Ā,Ā]
  exact (Ä _ ((Ó _ (g ▸ É (Subgroup.inclusion c) (Ω c))).trans_eq a)).trans_eq eq.symm
omit [Í G] in
lemma Ὕ (H : î G) (a : (commutator H).map (𝕻 H)=commutator G) :
    card (ρ H).ker=card (è G) := by
  rw [὚ H a,←Ὓ H a,ϓ H.subtype_injective]
lemma 𝓛 {A B : Type*} [È A] [È B] (f : A→*B) (a : 𝕲 f) :
    card A=card B*card f.ker := by
  rw [←f.ker.index_mul_card,ϻ,Ö f a,ᾧ]
end
section
variable {d m : ℕ} {Q : Type} [È Q] [Í Q]
def ω (Q : Type) [È Q] := finrank (ZMod 2) (Į (Ĳ Q))
end
lemma ὎ {G J ι : Type} [È G] [È J] (v : ι → G)
    (a : 𝕵 (𝕶 v)=⊤) (π : G →* J) (hπ : 𝕲 π) :
    𝕵 (𝕶 (π ∘ v))=⊤ := by
  rw [Ì,←Ê,a,΢ π hπ]
lemma Ϻ {A ι : Type} [Ś A] [Í A] [Ἑ ι]
    (v : ι → A) (b : 𝕵 (𝕶 v)=⊤) :
    card (ῖ (α := A) 2).ker ≤ 2^(Fintype.card ι) := by
  let s := ῖ (α := A) 2
  let R := s.range
  let π := mk' R
  let c : card s.ker=card (A ⧸ R) := by
    let f := s.ker.index_mul_card
    rw [ϻ] at f
    exact Nat.eq_of_mul_eq_mul_left (by exact ⅋ : 0 < card R) (f.trans R.card_mul_index.symm)
  let T := Finset.univ.image (π ∘ v)
  let g : 𝕵 (T:Set (A ⧸ R))=⊤ := by
    let e : (T : Set (A ⧸ R)) = 𝕶 (π ∘ v) := by ext x; simp [T,Function.comp_def]
    rw [e]; exact ὎ v b π (Ë R)
  let a : Group.rank (A ⧸ R) ≤ Fintype.card ι :=
    (Group.rank_le g).trans (Finset.card_image_le.trans_eq (Μ : (Finset.univ : Ĭ ι).card=_))
  let d (x : A ⧸ R) : x^2=1 := by
    obtain ⟨q,rfl⟩ := Ë R x
    rw [←map_pow]
    exact (é _).mpr ⟨q,rfl⟩
  exact c.le.trans ((𝔢 (Ἆ _) (card_dvd_exponent_pow_rank' _ d)).trans
    (Ð a))
lemma ῟ {I W : Type} [È W] [Í W] {r b : ℕ}
    (E : I→Type) [∀i,È (E i)] [∀i,Í (E i)] (a : ∀i,ņ W (E i) r)
    (base : Ù b→W) (g : 𝕵 (𝕶 base)=⊤)
    (f : ∀i,(a i).𝖉.range ≤ 𝕹 (E i))
    (e : Ù r→ℕ) (p : ∀i,0 < e i) (d : Ϝ r→W)
    (l : ∀i j,∃v,(a i).x j^e j=(a i).𝖉 v)
    (n : ∀i (z : Ϝ r),⁅(a i).x z.1,(a i).x (ἷ z)⁆=(a i).𝖉 (d z))
    (size : ∀i,(∏j,e j)*card W ≤ card (E i))
    (o : ∀i j,Ĕ (E i≃*E j)→i=j) : card I ≤ card W^r := by
  choose w hw using l
  let c : Ņ r b→W := ῗ (λ _=>1) d
  let m (i : I) : Ἄ (a i) base e (w i) c := by
    refine ⟨hw i,?_,n i⟩
    intro j k
    let h := (Ñ (f i (show (a i).𝖉 (base k)∈(a i).𝖉.range from ⟨_,rfl⟩))) ((a i).x j)
    change ⁅_,_⁆=(a i).𝖉 1
    rwa [ἀ,᾽]
  simpa using (η E a base g e p (𝕘 W) c w (λ _=>c) (λ _ _=>rfl) m size o)
section
variable {d b : ℕ}
abbrev 𝓏 (d : ℕ) := V d→ₗ[K] Ė K (V d)
abbrev 𝔷 (d : ℕ) := (i : Ù d) × Ù i.1
def coord (d : ℕ) := (𝕣 K (Ù d)).dualBasis.equivFun
def ź (A : 𝓏 d) : 𝕋 (Ù d) (Ù d) K :=
  LinearMap.toMatrix' ((coord d).toLinearMap.comp A)
lemma ῶ (A : 𝓏 d) : (ź A).rank=finrank K A.range := by
  let e : (ź A).mulVecLin=(coord d).toLinearMap.comp A := by
    apply ℶ;intro x;exact LinearMap.toMatrix'_mulVec ((coord d).toLinearMap.comp A) x
  rw [Matrix.rank,e,LinearMap.range_comp]
  exact ((coord d).submoduleMap A.range).finrank_eq.symm
lemma ℜ : ç (@ź d) := λ _ _ e => ℶ (λ i=>(coord d).injective (ķ (LinearMap.toMatrix'.injective e) i))
def 𝔗 (A : 𝓏 d) (i : 𝔷 d) := A (𝕒 i.1) (𝕒 ⟨i.2.1,lt_trans i.2.isLt i.1.isLt⟩)
lemma 𝔠 (A : 𝓏 d) (a : ∀x,A x x=0) (u v : V d) : A u v=A v u := by
  let e := a (u+v)
  simp [map_add,LinearMap.add_apply,a] at e
  exact (show ∀x y:K,x+y=0→y=x by decide) _ _ e
lemma 𝕂 (A B : 𝓏 d) (c : ∀x,A x x=0) (a : ∀x,B x x=0) (eq : 𝔗 A=𝔗 B) : A=B := by
  apply (𝕣 K (Ù d)).ext;intro i;rw [À0]
  apply (𝕣 K (Ù d)).ext;intro j;rw [À0]
  rcases lt_trichotomy j i with h|rfl|h
  · exact ð eq ⟨i,⟨j.1,h⟩⟩
  · rw [c,a]
  · rw [𝔠 A c,𝔠 B a];exact ð eq ⟨j,⟨i.1,h⟩⟩
structure 𝓋 (b p : ℕ) where
  𝖈 : Ù p→Ė K (V b)
  𝖉 : Ù (b-p)→Ė K (V b)
  𝖊 : ∀x y:V b,(∀i,𝖈 i x=𝖈 i y)→(∀i,𝖉 i x=𝖉 i y)→x=y
lemma 𝓰 {p : ℕ} (T : ă K (Ė K (V b))) (r : p ≤ finrank K T) :
    ∃a : 𝓋 b p,∀i,a.𝖈 i∈T := by
  let ⟨i,l⟩ := finrank_le_iff_exists_linearMap.mp (show finrank K (V p) ≤ finrank K T from (ì _).le.trans r)
  let f := T.subtype.comp i
  let m : ç f := T.subtype_injective.comp l
  let L := f.range
  let rank : finrank K L=p := (Ø m).trans (ì K)
  let ⟨H,hH⟩ := Submodule.exists_isCompl L
  let e := Submodule.finrank_add_eq_of_isCompl hH
  rw [Ķ,ì,rank] at e
  let A := (ℐ K L).reindex (𝕝 rank)
  let B := (ℐ K H).reindex (𝕝 (show finrank K H=b-p by omega))
  refine ⟨⟨λ j=>(A j).1,λ j=>(B j).1,?_⟩,λ j=>?_⟩
  · intro x y q l
    let g := 𝔈 K (V b) x - 𝔈 K (V b) y
    let c {U : ă K (Ė K (V b))} {ι : Type} (C : 𝕙 ι K U)
        (hz : ∀j,(C j).1 x=(C j).1 y) : U ≤ g.ker := by
      let o : g.comp U.subtype=0 := C.ext (λ j=>sub_eq_zero.mpr (hz j))
      intro n h
      exact (show g n=0 from ķ o (⟨n,h⟩ : U))
    let k := sup_le (c A q) (c B l)
    rw [hH.sup_eq_top] at k
    funext j
    exact sub_eq_zero.mp (k (x:=LinearMap.proj j) 𝔡)
  · obtain ⟨x,h⟩ := (A j).2
    change (A j).1∈T
    rw [←h]
    exact (i x).2
end
lemma ⅀ {d b σ k : ℕ} (f : b+1 < 2*k*k) :
    let p := σ-1-4*k
    card (Ċ d b σ) ≤
      2^(b*b + 8*k*d*p + (b-p)*d.choose 2) := by
  let p := σ-1-4*k
  let X := Ċ d b σ
  let L := {M : 𝕋 (Ù d) (Ù d) K // M.rank ≤ 4*k}
  let D := Ė K (V b)
  let : Í D := ą DFunLike.coe Đ
  by_cases e : Ĕ X
  swap
  · have : 𝒶 X := not_nonempty_iff.mp e
    simp
  let i (x:X) : ∃ a : 𝓋 b p,
      ∀j,(ź (ᾢ (a.𝖈 j) x.val)).rank ≤ 4*k := by
    let ⟨T,hσ,low⟩ := ŭ x f
    let ⟨a,good⟩ := 𝓰 T (show p ≤ finrank K T by dsimp [p];omega)
    exact ⟨a,λ j=>by rw [ῶ];exact (low _ (good j)).le⟩
  choose a hlow using i
  let C := (Ù p→D) × (Ù (b-p)→D) × (Ù p→L) × (Ù (b-p)→𝔷 d→K)
  let m (x:X) : C :=
    ((a x).𝖈,(a x).𝖉,λ j=>⟨ź (ᾢ ((a x).𝖈 j) x.val),hlow x j⟩,
      λ j=>𝔗 (ᾢ ((a x).𝖉 j) x.val))
  let g : ç m := by
    intro x y h
    let l := Å (λ c =>c.1) h
    let h' := Å (λ c =>c.2.1) h
    change (a x).𝖈=(a y).𝖈 at l
    change (a x).𝖉=(a y).𝖉 at h'
    apply Á
    apply ℶ; intro u
    apply ℶ; intro v
    apply (a x).𝖊
    · intro j
      let E := Å ú (ð (Å (λ c =>c.2.2.1) h) j)
      change ź (ᾢ ((a x).𝖈 j) x.val)=ź (ᾢ ((a y).𝖈 j) y.val) at E
      rw [←l] at E
      exact ķ (ķ (ℜ E) u) v
    · intro j
      let E := ð (Å (λ c =>c.2.2.2) h) j
      change 𝔗 (ᾢ ((a x).𝖉 j) x.val)=𝔗 (ᾢ ((a y).𝖉 j) y.val) at E
      rw [←h'] at E
      let q (z:X) (w:V d) : ᾢ ((a x).𝖉 j) z.val w w=0 := by
        change (a x).𝖉 j (z.val w w)=0
        rw [z.2.1 w,map_zero]
      exact ķ (ķ (𝕂 _ _ (q x) (q y) E) u) v
  let o : card D=2^b := by
    rw [ò (K:=K),Ķ,ì,ø]
  let n : card (𝔷 d)=d.choose 2 := by
    rw [Ŗ];exact ϖ d
  let r : p ≤ b := by
    let ⟨x⟩ := e
    let ⟨T,h,_⟩ := ŭ x f
    let s := 𝕩 T
    rw [Ķ,ì] at s
    dsimp [p];omega
  change card X ≤ _
  refine (É m g).trans ?_
  change card ((Ù p→D) × (Ù (b-p)→D) × (Ù p→L) × (Ù (b-p)→𝔷 d→K))≤_
  simp only [ģ,ġ,ā,o,n,ø]
  refine (Ó _ (Ó _ (Ä _ (Ę (by
    convert ὐ d d (4*k) using 2) p)))).trans ?_
  simp only [←ŝ,←Ā]
  apply Ò Ĵ
  let t : b*p + b*(b-p)=b*b := by rw [←Nat.mul_add,Nat.add_sub_of_le r]
  nlinarith only [t]
lemma ⅁ {d b σ m : ℕ} (f : d ≤ m) (g : b ≤ m) :
    card (Ċ d b σ) ≤
      2^((b-(σ-1))*d.choose 2 + 13*(m.sqrt+1)*m^2) := by
  by_cases j : Ĕ (Ċ d b σ)
  swap
  · have : 𝒶 (Ċ d b σ) := not_nonempty_iff.mp j
    simp
  let k := m.sqrt+1
  let p := σ-1-4*k
  let e : 1 ≤ k := by dsimp [k];omega
  let a : b+1 < 2*k*k := by
    let H : m < k*k := Nat.lt_succ_sqrt m
    let h : 0 < k*k := Nat.mul_pos e e
    nlinarith
  let l : p ≤ b := by
    let ⟨β⟩ := j
    let ⟨T,h,_⟩ := ŭ β a
    let o := 𝕩 T
    rw [Ķ,ì] at o
    dsimp [p];omega
  let base := ⅀ (d:=d) (σ:=σ) a
  refine base.trans (Ð ?_)
  let D : d.choose 2 ≤ m*m := by
    rw [Ŗ]
    exact (ℎ ..).trans (ñ f ((έ ..).trans f))
  let sub : b-p≤(b-(σ-1))+4*k := by dsimp [p];omega
  let c := (Ä (d.choose 2) sub).trans_eq (𝔅 ..)
  let B := (ñ g g).trans (À2 _ e)
  let n : 8*k*d*p ≤ 8*k*(m*m) := by
    rw [ὃ];exact Ó _ (ñ f (l.trans g))
  let i := Ó (4*k) D
  change b*b+8*k*d*p+(b-p)*d.choose 2 ≤ (b-(σ-1))*d.choose 2+13*k*m^2
  nlinarith
def 𝓔 {t : ℕ} (v : Ῑ t) : List (Ù t) :=
  (𝓆 t v).choose
lemma ᾫ {t : ℕ} (v : Ῑ t) : 𝒺 gbit (𝓔 v)=v :=
  (𝓆 t v).choose_spec
abbrev Œ (J : Type) (p : ℕ) := {s : Ĭ J // s.card=p}
def ĭ {J : Type} [ὄ J] (i : J) : (Œ J 2→K) →ₗ[K] (Œ J 3→K) where
  toFun v s := if hi:i∈s.1 then v ⟨s.1.erase i,by rw [Finset.card_erase_of_mem hi,s.2]⟩ else 0
  map_add' x y := by funext s;by_cases h : i∈s.1 <;> simp [h]
  map_smul' c x := by funext s;by_cases h : i∈s.1 <;> simp [h]
lemma ὠ {J : Type} [ὄ J] (i : J) (w : Œ J 2→K) (s : Œ J 3) (h : i∉s.1) :
    ĭ i w s=0 := by simp [ĭ,h]
lemma ό {J : Type} [ὄ J] (i : J) (w : Œ J 2→K) (s : Œ J 2) (h : i∉s.1) :
    ĭ i w ⟨insert i s.1,by rw [Ὑ h,s.2]⟩=w s := by
  simp [ĭ,h]
section
universe u
variable {J : Type u} [Ἑ J] [℺ J]
def 𝓍 (w : J→K) (i : J) : Prop := w i≠0 ∧ ∀j,i < j→w j=0
def ῵ (F : ă K (J→K)) : Ĭ J := by
  classical exact Finset.univ.filter (λ i=>∃w:F,𝓍 w.1 i)
lemma ᾐ (F : ă K (J→K)) (i : J) : i∈῵ F ↔ ∃w:F,𝓍 w.1 i := by
  classical simp [῵]
lemma ℱ (F : ă K (J→K)) : (῵ F).card=finrank K F := by
  let L := ↥(῵ F)
  let d (i : L) : ∃v:F,𝓍 v.1 i.1 := (ᾐ F i.1).mp i.2
  choose w hw using d
  let m : LinearIndependent K w := by
    rw [linearIndependent_iff']
    intro s c zero i e
    by_contra g
    let p := s.filter (λ j=>c j≠0)
    let f : p.Nonempty := ⟨i,Ὶ ⟨e,g⟩⟩
    let k := p.max' f
    let q := ὲ (show k∈p from p.max'_mem f)
    let z : (∑j∈s,c j*(w j).1 k.1)=0 := by
      let h := Å (λ v =>v.1 k.1) zero
      simpa [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,ϟ,ZeroMemClass.coe_zero,Pi.zero_apply] using h
    rw [Finset.sum_eq_single k] at z
    · exact (mul_ne_zero q.2 (hw k).1) z
    · intro j o ne
      by_cases r : c j=0
      · simp [r]
      let lt := lt_of_le_of_ne (p.le_max' j (Ὶ ⟨o,r⟩)) ne
      rw [(hw j).2 k.1 lt,mul_zero]
    · exact λ h=>False.elim (h q.1)
  simpa [L,𝕌] using ř m.fintype_card_le_finrank (by
    let b : F→ₗ[K] (L→K) := {toFun := λ w i=>w.1 i.1,map_add' _ _ := rfl,map_smul' _ _ := rfl}
    let l : ç b := by
      apply 𝔦
      apply le_bot_iff.mp
      intro w u
      by_contra nz
      let n : ∃i,w.1 i≠0 := by
        by_contra! h
        exact nz (Á (funext h))
      let a := Finset.univ.filter (λ i=>w.1 i≠0)
      let g := n.imp (λ i e=>Ὶ ⟨Ţ i,e⟩)
      let i := a.max' g
      let e := (ὲ (show i∈a from a.max'_mem g)).2
      let t := (ᾐ F i).mpr ⟨w,e,λ j o=>by
        by_contra hyp
        exact o.not_ge (a.le_max' j (Ὶ ⟨Ţ j,hyp⟩))⟩
      exact e (ð (show b w=0 from u) ⟨i,t⟩)
    exact (ş l).trans_eq (Ł K))
lemma 𝓓 {P Q : Type*} [ὄ Q] (f : P→Ĭ Q)
    (a : ∀i j,i≠j→((f i)∩(f j)).card ≤ 1) (s : Ĭ P) :
    (∑i∈s,(f i).card)≤(s.biUnion f).card+s.card.choose 2 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    let e := Finset.card_union_add_card_inter (f i) (s.biUnion f)
    let b : ((f i)∩s.biUnion f).card ≤ s.card := by
      rw [Finset.inter_biUnion]
      exact (Finset.card_biUnion_le_card_mul _ _ 1 (λ j c=>a i j (λ h=>hi (h ▸ c)))).trans_eq (Nat.mul_one _)
    simp [Finset.sum_insert hi,Finset.biUnion_insert,Ὑ hi,Ϫ]
    omega
end
section
variable {d n : ℕ}
def ϳ (s : 𝕞 (Ù d)) :=
  (MonomialOrder.lex (σ:=Ù d)).toSyn (Multiset.toFinsupp s)
abbrev 𝓡 (n : ℕ) : ℺ (Sym (Ù d) n) :=
  LinearOrder.lift' (λ s=>ϳ s.1) (λ _ _ eq=>Á (Multiset.toFinsupp.injective ((MonomialOrder.lex (σ:=Ù d)).toSyn.injective eq)))
local instance {n : ℕ} : ℺ (Sym (Ù d) n) := 𝓡 n
lemma 𝓖 (i : Ù d) (s t : Sym (Ù d) n) :
    𝔤 i s < 𝔤 i t ↔ s < t := by
  change ϳ (i ::ₘ s.1) < ϳ (i ::ₘ t.1) ↔ ϳ s.1 < ϳ t.1
  simp [ϳ,←Multiset.singleton_add,map_add,add_lt_add_iff_left]
def ´ (s : Sym (Ù d) n) : Ĭ (Sym (Ù d) (n+1)) :=
  Finset.univ.image (λ i=>𝔤 i s)
lemma Ώ {s t : Sym (Ù d) n} (h : s≠t) : ((´ s)∩´ t).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x o y m
  let ⟨hx₁,hx₂⟩ := ᾿ o
  obtain ⟨i,_,rfl⟩ := 𝒸 hx₁
  let ⟨j,_,e⟩ := 𝒸 hx₂
  let ⟨hy₁,hy₂⟩ := ᾿ m
  obtain ⟨u,_,rfl⟩ := 𝒸 hy₁
  let ⟨v,_,f⟩ := 𝒸 hy₂
  let g : i≠j := λ w=>h ((Sym.cons_inj_right i s t).mp (w ▸ e.symm))
  let eq (p q : Ù d) (e : 𝔤 p s=𝔤 q t) : ({p} : 𝕞 (Ù d))+s.1={q}+t.1 := by
    rw [Multiset.singleton_add,Multiset.singleton_add];exact Å (λ z : Sym (Ù d) (n+1)=>z.1) e
  let l := eq _ _ e.symm
  let k := eq _ _ f.symm
  let a : ({i}:𝕞 (Ù d))+{v}={j}+{u} := by
    apply add_right_cancel (b:=s.1)
    calc ({i}+{v})+s.1 = {v}+({i}+s.1) := by ac_rfl
         _ = {v}+({j}+t.1) := by rw [l]
         _ = {j}+({v}+t.1) := by ac_rfl
         _ = {j}+({u}+s.1) := by rw [←k]
         _ = ({j}+{u})+s.1 := by ac_rfl
  let r := a ▸ (show i∈({i}+{v}:𝕞 (Ù d)) by simp)
  let c : i=u := by simpa [g] using r
  rw [c]
end
section
variable {d n : ℕ}
def ŵ (s : Œ (Ù d) n) : Sym (Ù d) n := ⟨s.1.1,s.2⟩
lemma ἥ : ç (@ŵ d n) := λ _ _ eq=>Á (Finset.val_inj.mp (Å ú eq))
local instance {n : ℕ} : ℺ (Sym (Ù d) n) := 𝓡 n
local instance {n : ℕ} : ℺ (Œ (Ù d) n) := LinearOrder.lift' ŵ ἥ
def ϶ (s : Œ (Ù d) 2) (i : Ù d) (a : i∉s.1) : Œ (Ù d) 3 :=
  ⟨insert i s.1,by rw [Ὑ a,s.2]⟩
lemma ϋ (s : Œ (Ù d) 2) (i : Ù d) (a : i∉s.1) :
    ŵ (϶ s i a)=𝔤 i (ŵ s) := Á (Finset.insert_val_of_notMem a)
lemma 𝒦 {w : Œ (Ù d) 2→K} {s : Œ (Ù d) 2} (e : 𝓍 w s) (i : Ù d) (c : i∉s.1) :
    𝓍 (ĭ i w) (϶ s i c) := by
  refine ⟨λ eq=>e.1 ((ό i w s c).symm.trans eq),?_⟩
  intro t b
  by_cases h : i∈t.1
  · let u : Œ (Ù d) 2 := ⟨t.1.erase i,by rw [Finset.card_erase_of_mem h,t.2]⟩
    let a : i∉u.1 := by simp [u]
    let eq : ϶ u i a=t := Á (Finset.insert_erase h)
    change ŵ (϶ s i c) < ŵ t at b
    rw [←eq,ϋ,ϋ] at b
    exact ((Å ((ĭ i) w) eq.symm).trans (ό _ _ _ a)).trans (e.2 _ ((𝓖 i _ _).mp b))
  · exact ὠ i w t h
def ύ (s : Œ (Ù d) 2) : Ĭ (Œ (Ù d) 3) :=
  Finset.univ.image (λ i : {i // i∉s.1}=>϶ s i.1 i.2)
lemma ⅇ (s : Œ (Ù d) 2) : (ύ s).card=d-2 := by
  let a : ç (λ i : {i // i∉s.1} =>϶ s i.1 i.2) := by
    intro i j eq
    let b := Å ŵ eq
    rw [ϋ,ϋ] at b
    exact Á ((Sym.cons_inj_left ..).mp b)
  rw [ύ,Finset.card_image_of_injective _ a,Μ,Fintype.card_subtype_compl,Λ,𝕌,s.2]
lemma ℀ {s t : Œ (Ù d) 2} (b : s≠t) :
    ((ύ s)∩ύ t).card ≤ 1 := by
  let a (s : Œ (Ù d) 2) (x : Œ (Ù d) 3) (h : x∈ύ s) : ŵ x∈´ (ŵ s) := by
    obtain ⟨i,_,rfl⟩ := 𝒸 h
    exact Finset.mem_image.mpr ⟨i.1,Ţ _,(ϋ ..).symm⟩
  apply Finset.card_le_one.mpr
  intro x e y c
  apply ἥ
  exact (Finset.card_le_one.mp (Ώ (λ eq=>b (ἥ eq)))) _ (Finset.mem_inter.mpr ⟨a _ _ (᾿ e).1,a _ _ (᾿ e).2⟩)
    _ (Finset.mem_inter.mpr ⟨a _ _ (᾿ c).1,a _ _ (᾿ c).2⟩)
lemma ᾌ (d : ℕ) (F : ă K (Œ (Ù d) 2 → K)) (W : ă K (Œ (Ù d) 3 → K))
    (c : ∀i,F.map (ĭ i) ≤ W) :
    (d-2)*finrank K F ≤ finrank K W+(finrank K F).choose 2 := by
  let b : (῵ F).biUnion ύ⊆῵ W := by
    intro x a
    let ⟨s,h,a⟩ := Finset.mem_biUnion.mp a
    obtain ⟨i,_,rfl⟩ := 𝒸 a
    let ⟨w,hw⟩ := (ᾐ F s).mp h
    exact (ᾐ W _).mpr ⟨⟨_,c i.1 ⟨w.1,w.2,rfl⟩⟩,𝒦 hw i.1 i.2⟩
  let h := 𝓓 ύ (λ _ _ n=>℀ n) (῵ F)
  simp [ⅇ,ℱ] at h
  rw [Ħ]
  exact h.trans (Ἇ ((Finset.card_le_card b).trans_eq (ℱ W)) _)
end
def ſ {d : ℕ} (F : ă K (Œ (Ù d) 2→K)) :
    (Ù d→F)→ₗ[K] (Œ (Ù d) 3→K) :=
  ∑i : Ù d,((ĭ i).comp F.subtype).comp (LinearMap.proj i)
lemma ᾟ {d : ℕ} (F : ă K (Œ (Ù d) 2→K)) (c : Ù d→F) (s : Œ (Ù d) 3) :
    ſ F c s=∑i : Ù d,ĭ i (c i).1 s := by
  simp [ſ,LinearMap.sum_apply,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.proj_apply,Finset.sum_apply]
section
variable {G : Type*} [È G]
abbrev 𝕜 (G : Type*) := G → Ú
end
namespace ó
variable {G : Type*} [È G]
def character (a : 𝕜 G) : Prop := ∀ x y,a (x*y)=a x+a y
end ó
open ó
section
variable (G : Type*) [È G]
def ï : ă Ú (𝕜 G) where
  carrier := {u | character u}
  zero_mem' := λ _ _ => by change (0:Ú)=0+0;simp
  add_mem' := by
    intro a b c d x y
    change a (x*y)+b (x*y)=(a x+b x)+(a y+b y)
    rw [c x y,d x y];abel
  smul_mem' := by
    intro k a c x y
    change k*a (x*y)=k*a x+k*a y
    rw [c x y,mul_add]
variable {G}
end
section
variable (G : Type*) [È G]
abbrev 𝓤 := finrank Ú (ï G)
variable {G}
end
section
variable {E G H : Type*} [È E] [È G] [È H]
def Ĥ (f : E→*G) : ï G →ₗ[Ú] ï E where
  toFun a := ⟨λ x=>a.1 (f x),λ x y=>by
    change a.1 (f (x*y))=a.1 (f x)+a.1 (f y)
    rw [ď,a.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ᾤ (i : E≃*G) : ï G ≃ₗ[Ú] ï E :=
  LinearEquiv.ofLinearMap (Ĥ (𝕼 i)) (Ĥ i.symm.toMonoidHom)
    (by ext a x;change a.1 (i.symm (i x))=a.1 x;rw [i.symm_apply_apply])
    (by ext a x;change a.1 (i (i.symm x))=a.1 x;rw [i.apply_symm_apply])
end
abbrev Ü (d : ℕ) := ù (Ù d → Ú)
abbrev 𝕧 (d : ℕ) := Œ (Ù d) 2 → Ú
def ῇ {d : ℕ} (i j : Ù d) (h : i ≠ j) : Œ (Ù d) 2 := ⟨{i,j},Finset.card_pair h⟩
structure 𝓊 {d : ℕ} (s : Œ (Ù d) 3) where
  i : Ù d
  j : Ù d
  k : Ù d
  𝖈 : i≠j
  𝖋 : i≠k
  𝖉 : j≠k
  𝖊 : s.1={i,j,k}
def 𝔧 {d : ℕ} (s : Œ (Ù d) 3) : 𝓊 s :=
  Classical.choice (by obtain ⟨i,j,k,e,c,b,a⟩ := Finset.card_eq_three.mp s.2
                       exact ⟨⟨i,j,k,e,c,b,a⟩⟩)
section
variable {d b : ℕ}
lemma Ἒ (P : ă K (Œ (Ù d) 2→K)) {v : ℕ}
    (g : v ≤ finrank K P) :
    finrank K (𝕴 (ſ P))+(d-2)*v ≤ d*finrank K P+v.choose 2 := by
  let ⟨h,inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank K (V v) ≤ finrank K P from (ì _).le.trans g)
  let f := P.subtype.comp h
  let l := P.subtype_injective.comp inj
  let U := f.range
  let rank : finrank K U=v :=
    (Ø l).trans (ì K)
  let W := 𝕳 (ſ P)
  let c (i : Ù d) : U.map (ĭ i) ≤ W := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    refine ⟨Pi.single i (h x),?_⟩
    funext z
    rw [ᾟ,Fintype.sum_eq_single i]
    · simp [f]
    · intro j k;rw [Pi.single_eq_of_ne k];simp
  let e := ᾌ d U W c
  rw [rank] at e
  let a := Ï (ſ P)
  rw [Module.finrank_pi_fintype] at a
  simp at a
  change finrank K W+_=d*_ at a
  omega
lemma 𝒧 (P : ă K (Œ (Ù d) 2→K)) (c : Ù d→P) (z : Œ (Ù d) 3)
    (t : 𝓊 z) :
    ſ P c z=(c t.i).1 (ῇ t.j t.k t.𝖉)+(c t.j).1 (ῇ t.i t.k t.𝖋)+(c t.k).1 (ῇ t.i t.j t.𝖈) := by
  let a (i j k : Ù d) (ne : j≠k) (hi : i≠j) (e : i≠k) (eq : z.1=insert i (ῇ j k ne).1) :
      ĭ i (c i).1 z=(c i).1 (ῇ j k ne) := by
    exact (Å ((ĭ i) (c i).1) (show z=⟨insert i (ῇ j k ne).1,_⟩ from Á eq)).trans (ό _ _ _ (by simp [ῇ,hi,e]))
  let f := a _ _ _ t.𝖋 t.𝖈.symm t.𝖉 (t.𝖊.trans (Finset.insert_comm ..))
  let e := a _ _ _ t.𝖈 t.𝖋.symm t.𝖉.symm (by rw [t.𝖊];ext;simp [ῇ];tauto)
  rw [ᾟ,←Finset.sum_subset (Finset.subset_univ z.1) (λ i _ h=>ὠ _ _ _ h)]
  conv_lhs => arg 1;rw [t.𝖊]
  simp [(a _ _ _ t.𝖉 t.𝖈 t.𝖋 t.𝖊),f,e,t.𝖈,t.𝖋,t.𝖉,add_assoc]
end
def Ἂ (d : ℕ) : ï (Ü d) ≃ₗ[Ú] Ė Ú (V d) where
  toFun a :=
    let h : V d →+ Ú := {
      toFun := λ x => a.1 (.ofAdd x)
      map_zero' := by have h := a.2 1 1; change a.1 1=0; simpa using h
      map_add' x y := a.2 (.ofAdd x) (.ofAdd y)
    }
    h.toZModLinearMap 2
  invFun f := ⟨λ x=>f x.toAdd,λ x y=>f.map_add x.toAdd y.toAdd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma ĸ (d : ℕ) : 𝓤 (Ü d)=d := by
  change finrank Ú (ï (Ü d))=_
  rw [(Ἂ d).finrank_eq,Ķ,ì]
section
variable {Q : Type} [È Q] [Í Q] {r : ℕ}
def Ἓ (z : Œ (Ù r) 2) :
    {v : Ù r × Ù r // v.1≠v.2 ∧ z.1={v.1,v.2}} :=
  Classical.choice (by obtain ⟨i,j,a,b⟩ := Finset.card_eq_two.mp z.2
                       exact ⟨⟨(i,j),a,b⟩⟩)
def Ŝ (x : Ù r→Q) (z : Œ (Ù r) 2) : ö Q :=
  æ (x (Ἓ z).1.1) (x (Ἓ z).1.2)
omit [Í Q] in
lemma ἗ (x : Ù r→Q) (e : ∀w:ö Q,w*w=1) (i j : Ù r) (ne : i≠j) :
    Ŝ x (ῇ i j ne)=æ (x i) (x j) := by
  let z := ῇ i j ne
  let u := (Ἓ z).1.1
  let v := (Ἓ z).1.2
  let d : ({i,j}:Ĭ (Ù r))={u,v} := (Ἓ z).2.2
  let c : ({i,j}:Set (Ù r))={u,v} := by simpa using Å (λ s:Ĭ (Ù r)=>(s:Set (Ù r))) d
  change æ (x u) (x v)=æ (x i) (x j)
  obtain ⟨b,a⟩|⟨b,a⟩ := Set.pair_eq_pair_iff.mp c
  · rw [←b,←a]
  · rw [←b,←a]
    let w := æ (x i) (x j)
    exact (show æ (x j) (x i)=w⁻¹ from Á (Ἐ ..).symm).trans (ℊ (e w))
def ℞ (x : Ù r→Q) : ï (ö Q)→ₗ[K] 𝕧 r where
  toFun a z := a.1 (Ŝ x z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def 𝕎 {A : Type} [È A] (a : ï A) : A→*Ἵ where
  toFun v := .ofAdd (a.1 v)
  map_mul' u v := Å ofAdd (a.2 u v)
  map_one' := by change a.1 1=0;simpa using a.2 1 1
omit [Í Q] in
lemma 𝔍 (x : Ù r→Q) (k : 𝕵 (𝕶 x)=⊤)
    (m : ö Q ≤ 𝕹 Q) (n : ∀w:ö Q,w*w=1) :
    ç (℞ x) := by
  intro a b l
  let d : 𝕎 a=𝕎 b := ℋ ((show 𝕵 (𝕶 (Ŝ x))=⊤ by
      let C := 𝕵 (𝕶 (λ z=>(Ŝ x z).1))
      let g : C ≤ 𝕹 Q := by
        apply (Ã _).mpr
        rintro _ ⟨z,rfl⟩;exact m (Ŝ x z).2
      let : C.Normal := ⟨λ a h b=>by rw [Ñ (g h) b,ĥ];exact h⟩
      let f := mk' C
      let gen : 𝕵 (𝕶 (f ∘ x))=⊤ := by
        rw [Ì,←Ê,k,΢ f (Ë _)]
      let comm : IsMulCommutative (𝕵 (𝕶 (f ∘ x))) := by
        apply Subgroup.isMulCommutative_closure
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        rcases eq_or_ne i j with rfl|e
        · rfl
        · apply ę
          change ⁅f (x i),f (x j)⁆=1
          rw [←Ĉ]
          exact (é _).mpr
            (Â ⟨ῇ i j e,Å ú (἗ x n i j e)⟩)
      rw [gen] at comm
      let c : ö Q ≤ C := by
        apply ᾂ
        intro a _ b _
        apply (é _).mp
        change f ⁅a,b⁆=1
        rw [Ĉ,᾽]
        exact Å ú (comm.is_comm.comm (⟨f a,trivial⟩:(⊤:î (Q⧸C))) ⟨f b,trivial⟩)
      apply 𝓫 (ö Q).subtype_injective
      rw [Ê,←Ì,←ē,Ᾰ]
      exact ř (by apply (Ã _).mpr;rintro _ ⟨z,rfl⟩;exact (Ŝ x z).2) c)) (by
    rintro _ ⟨z,rfl⟩;exact Å ofAdd (ð l z))
  exact Á (funext λ y=>Å (λ f : ö Q→*Ἵ=>(f y).toAdd) d)
def 𝔪 (a : Ĳ Q) (v : Q) : ï (ö Q) :=
  ⟨λ w=>(a.1 w v).toAdd,λ w u=>Å (λ f : Q→*Ἵ=>(f v).toAdd) (a.1.map_mul w u)⟩
def 𝕏 (x : Ù r→Q) (a : Ĳ Q) : Ù r→(℞ x).range :=
  λ i=>⟨℞ x (𝔪 a (x i)),⟨_,rfl⟩⟩
omit [Í Q] in
lemma 𝓳 (x : Ù r→Q) (b : ∀w:ö Q,w*w=1) (a : Ĳ Q) :
    𝕏 x a∈(ſ (℞ x).range).ker := by
  funext z
  let t := 𝔧 z
  rw [𝒧 _ _ _ t]
  change (a.1 (Ŝ x _) (x t.i)).toAdd+(a.1 (Ŝ x _) (x t.j)).toAdd+
    (a.1 (Ŝ x _) (x t.k)).toAdd=0
  rw [἗ x b,἗ x b,἗ x b]
  exact (show ∀u v w : Ἵ,u=v*w⁻¹→u.toAdd+v.toAdd+w.toAdd=0 by decide) _ _ _ (a.2 ..)
omit [Í Q] in
lemma 𝔽 (x : Ù r→Q) (c : 𝕵 (𝕶 x)=⊤)
    (e : ö Q ≤ 𝕹 Q) (g : ∀w:ö Q,w*w=1) : ç (𝕏 x) := by
  intro a b d
  apply Á
  apply Ī
  intro w
  apply ℋ c
  rintro _ ⟨i,rfl⟩
  exact Å (λ f : ï (ö Q)=>ofAdd (f.1 w)) (𝔍 x c e g (Å ú (ð d i)))
lemma ὕ {b : ℕ} (x : Ù r→Q) (g : 𝕵 (𝕶 x)=⊤)
    (h : ö Q ≤ 𝕹 Q) (c : ∀w:ö Q,w*w=1)
    (k : card (ö Q)=2^b) (l : r-1 ≤ b) :
    ω Q+(r-1).choose 2 ≤ r*b := by
  let ⟨e⟩ := ė c k
  let P := (℞ x).range
  let i : finrank K P=b :=
    (Ø (𝔍 x g h c)).trans
      ((ᾤ e).finrank_eq.symm.trans (ĸ b))
  let f (a : Ĳ Q) : (𝕴 (ſ P)) := ⟨𝕏 x a,𝓳 x c a⟩
  let comp := É f (λ a b eq=>𝔽 x g h c (Å ú eq))
  change card (Į (Ĳ Q)) ≤ card (𝕴 (ſ P)) at comp
  rw [ò (K:=K) (V:=Į (Ĳ Q)),
    ò (K:=K) (V:=(𝕴 (ſ P))),ø] at comp
  let m : ω Q ≤ finrank K (𝕴 (ſ P)) := (Ŋ Ģ).mp comp
  let j := Ἒ P (v:=r-1) (i ▸ l)
  rw [i] at j
  let d : 2*((r-1).choose 2)=(r-2)*(r-1) := by
    rcases r with _|(_|r)
    · decide
    · decide
    · change 2*(r+1).choose 2=r*(r+1)
      simpa [Ζ,Ħ] using (Nat.add_one_mul_choose_eq r 1).symm
  omega
end
abbrev W (b : ℕ) := ù (V b)
structure Ε (m d σ : ℕ) where
  r : ℕ
  n : ℕ
  h : ℕ
  t : ℕ
  𝖊 : r≤σ
  𝖌 : n+σ ≤ d
  𝖏 : h+t ≤ m
  𝖈 : Ù r→Ù (2^m)
  𝖍 : Ù n→Ù (2^m)
  𝖎 : Ù r→V d
  𝖋 : Ù σ→V d
  𝖉 : Ù n→V d
def ℠ {m d b σ} (S : Ε m d σ) (β : ξ d b) (z : Ϝ S.r) : W b :=
  .ofAdd (β (S.𝖎 z.1) (S.𝖎 (ἷ z)))
def Ὤ {m d b σ} (S : Ε m d σ) (β : ξ d b) : Ņ S.n σ→W b :=
  ῗ (λ p=>.ofAdd (β (S.𝖉 p.1) (S.𝖋 p.2)))
    (λ z=>.ofAdd (β (S.𝖉 z.1) (S.𝖉 (ἷ z))))
structure ũ {m d b σ} (S : Ε m d σ) (β : ξ d b) (E : ê) where
  Q : ê
  H : ê
  root : ņ (W b) Q S.r
  𝖎 : root.𝖉.range ≤ 𝕹 Q
  𝖘 : ∀i,∃v,root.x i^((S.𝖈 i).1+1)=root.𝖉 v
  𝖒 : ∀z:Ϝ S.r,⁅root.x z.1,root.x (ἷ z)⁆=root.𝖉 (℠ S β z)
  𝖙 : (∏i,((S.𝖈 i).1+1))*card (W b) ≤ card Q
  𝖏 : card Q=2^S.h
  𝖓 : card H=2^(S.h+S.t)
  π : H→*Q
  𝖉 : 𝕲 π
  𝖑 : π.ker ≤ 𝕸 H
  𝖋 : card π.ker ≤ 2^S.t
  base : Ù σ→H
  gen : 𝕵 (𝕶 base)=⊤
  𝖔 : ö Q ≤ 𝕹 Q
  𝖍 : ∀w:ö Q,w*w=1
  𝖖 : card (ö Q)=2^b
  ext : ņ H E S.n
  𝖌 : Ù S.n→H
  𝖕 : Ņ S.n σ→H
  𝖗 : ∀z,π (𝖕 z)=root.𝖉 (Ὤ S β z)
  𝖊 : Ἄ ext base (λ i=>(S.𝖍 i).1+1) 𝖌 𝖕
  𝖈 : (∏i,((S.𝖍 i).1+1))*card H ≤ card E
  𝖐 : S.t ≤ m-d-b
structure ῕ (G : Type) [È G] [Í G] (d b σ : ℕ) where
  p : G→*W d
  𝖉 : 𝕲 p
  ker : p.ker=À G
  a : ö (Ϛ G)≃*W b
  β : Ċ d b σ
  𝖌 : ∀x y,β.1 (p x).toAdd (p y).toAdd=(a (æ (ϣ G x) (ϣ G y))).toAdd
  H : î G
  x : Ù σ→H
  𝖊 : 𝕵 (𝕶 x)=⊤
  𝖋 : (commutator H).map H.subtype=commutator G
  𝖈 : finrank K (ο (H.map p))=σ
lemma 𝓱 {G : Type} [È G] [Í G] {d m : ℕ} (size : card G=2^m)
    (rank : card (G⧸À G)=2^d) : ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ Ĕ (῕ G d b σ) := by
  let g := ň size
  let π := mk' (À G)
  let sq (v : G⧸À G) : v*v=1 := by
    obtain ⟨w,rfl⟩ := Ë (À G) v
    rw [←ď];exact (é _).mpr (Â ⟨w,rfl⟩)
  let ⟨i⟩ := ė sq rank
  let p := i.toMonoidHom.comp π
  let f := i.surjective.comp (Ë (À G))
  let j : p.ker=À G := by
    ext x
    change i (π x)=1 ↔ x∈_
    rw [←i.map_one,i.injective.eq_iff];exact é _
  let ⟨b,hb⟩ := ((g.to_quotient (è G)).to_subgroup (ö (Ϛ G))).exists_card_eq
  let ⟨a⟩ := ė (ϙ G).2 hb
  let ⟨β,alt,full,spec⟩ := ΰ p f j (ϣ G) (Ë _)
    (ϙ G).1 a
  let e (s : ℕ) := ∃S : ă K (V d),Ĝ β S=⊤ ∧finrank K S=s
  let k : ∃s,e s := ⟨_,⊤,full,rfl⟩
  let σ := Nat.find k
  let ⟨S,hS,hσ⟩ := Nat.find_spec k
  let c (T : ă K (V d)) (hT : Ĝ β T=⊤) : σ ≤ finrank K T :=
    Nat.find_min' k ⟨T,hT,rfl⟩
  let ⟨H,x,hx,hs⟩ := 𝒿 p f S
  let l (u : S) : ∃x:H,(p x.1).toAdd=u.1 := by
    let ⟨w,hw,eq⟩ := (show u.1∈ο (H.map p) from hs ▸ u.2)
    exact ⟨⟨w,hw⟩,Å toAdd eq⟩
  let o := c ⊤ full
  rw [ℷ,ì] at o
  let ⟨T,hT,small⟩ := Ϣ β alt full
  let q := (c T hT).trans small
  rw [ì] at q
  let ⟨t,ht⟩ := (g.to_subgroup (è G)).exists_card_eq
  let n := Ὗ size p f j hb ht
  refine ⟨b,σ,by omega,o,by omega,⟨?_,?_,?_,?_,?_,?_,H,?_,?_,(ᾨ g p a β spec H S hS l),?_⟩⟩
  · exact p
  · exact f
  · exact j
  · exact a
  · exact ⟨β,alt,full,⟨S,hS,hσ⟩,c⟩
  · exact spec
  · exact x ∘ (𝕝 hσ).symm
  · rw [Ì,à (𝕝 hσ).symm.surjective,Set.image_univ];exact hx
  · rw [hs];exact hσ
section
variable {G : Type} [È G] [Í G] {d b σ : ℕ} (C : ῕ G d b σ)
def ῕.ᾔ : ö (Ļ C.H)≃*W b :=
  (ὡ C.H C.𝖋).trans C.a
def ῕.ϴ : W b→*Ļ C.H :=
  (ö (Ļ C.H)).subtype.comp C.ᾔ.symm.toMonoidHom
lemma ῕.ἤ : C.ϴ.range=ö (Ļ C.H) := by
  rw [῕.ϴ,὘,Ö _ C.ᾔ.symm.surjective,
    ←ē,Ᾰ]
lemma ῕.𝒡 (v : W b) : (C.ϴ v).1=(C.a.symm v).1 := by
  let e := C.ᾔ.apply_symm_apply v
  exact Å (λ z:ö (Ϛ G)=>z.1) (C.a.injective (e.trans (C.a.apply_symm_apply v).symm))
lemma ῕.ἲ (x y : G) (u : C.H) (e : u.1=⁅x,y⁆) :
    ρ C.H u=C.ϴ (.ofAdd (C.β.1 (C.p x).toAdd (C.p y).toAdd)) := by
  apply Á
  rw [C.𝒡,C.𝖌]
  change _ = (C.a.symm (C.a (æ _ _))).1
  rw [C.a.symm_apply_apply]
  change ϣ G u.1=⁅ϣ G x,ϣ G y⁆
  rw [e,Ĉ]
lemma ῕.commutator_le : commutator G ≤ C.H :=
  C.𝖋 ▸ Subgroup.map_subtype_le _
lemma ῕.𝒜 : card (ö (Ļ C.H))=2^b := by
  rw [Ą C.ᾔ.toEquiv]
  change card (Ù b→ZMod 2)=_
  rw [ġ,ā,ø]
end
abbrev 𝕨 (n : ℕ) := ù (ZMod (2^n))
abbrev ᾁ {r : ℕ} (e : Ù r → ℕ) := (i : Ù r) → 𝕨 (e i)
def gen {r : ℕ} (e : Ù r → ℕ) (i : Ù r) : ᾁ e :=
  Pi.mulSingle i (ofAdd 1)
lemma 𝕐 {r : ℕ} (e : Ù r → ℕ) (i : Ù r) : gen e i ^ (2^(e i)) = 1 := by
  rw [gen,← Pi.mulSingle_pow]
  let h : (ofAdd (1 : ZMod (2^(e i)))) ^ (2^(e i)) = 1 := by
    change (2^(e i)) • (1 : ZMod (2^(e i))) = 0
    simp
  rw [h,Pi.mulSingle_one]
lemma 𝓷 {r : ℕ} (e : Ù r → ℕ) : 𝕵 (𝕶 (gen e)) = ⊤ := by
  apply 𝔸
  intro v b
  clear b
  induction v using Pi.mulSingle_induction with
  | one => exact Subgroup.one_mem _
  | mul x y a hy => exact 𝔁 _ a hy
  | mulSingle i x =>
    let j := x.toAdd.val
    let a : x = (ofAdd (1 : ZMod (2^(e i)))) ^ j := by
      change x.toAdd = j • (1 : ZMod (2^(e i)))
      simp [j]
    rw [a,Pi.mulSingle_pow]
    exact 𝕰 _ (show gen e i ∈ 𝕵 (𝕶 (gen e)) from Â ⟨i,rfl⟩) _
lemma ` {r : ℕ} (e : Ù r → ℕ) : card (ᾁ e) = 2^(∑ i, e i) := by
  rw [𝓬,←𝔣]
  exact Finset.prod_congr rfl λ i _ => ø _
abbrev 𝕦 (k : ℕ) (b : Ù s→ℕ) := {w : ᾁ b // w^(2^k) = 1}
section
variable {d s : ℕ} (e : Ù d→ℕ) (b : Ù s→ℕ)
lemma 𝕆 (k : ℕ) :
    card (𝕦 k b) = 2^(∑ i, min k (b i)) := by
  let f : 𝕦 k b ≃ ∀ i, (ῖ (2^k) : 𝕨 (b i) →* 𝕨 (b i)).ker :=
    { toFun := λ w i => ⟨w.1 i,ð w.2 i⟩
      invFun := λ w => ⟨λ i => w i, funext (λ i => (w i).2)⟩
      left_inv := λ _ => rfl
      right_inv := λ _ => rfl }
  rw [Ą f,𝓬,←𝔣]
  apply Finset.prod_congr rfl
  intro i _
  rw [IsCyclic.card_powMonoidHom_ker]
  change (card (ZMod (2^(b i)))).gcd (2^k) = _
  rw [ø]
  rcases le_total k (b i) with h|h
  · rw [min_eq_left h, Nat.gcd_eq_right (pow_dvd_pow 2 h)]
  · rw [min_eq_right h, Nat.gcd_eq_left (pow_dvd_pow 2 h)]
end
lemma ῁ (A : Type*) [Ś A] : À A = (ῖ 2 : A→*A).range := by
  apply ř
  · apply (Ã _).mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨a,_root_.sq a⟩
  · rintro _ ⟨u,rfl⟩
    exact Â ⟨u,(_root_.sq u).symm⟩
lemma ℻ {A : Type} [Ś A] {s : ℕ} {b : Ù s→ℕ}
    (f : A ≃* ᾁ b) (e : ∀ i,0 < b i) :
    card (À A)*2^s = 2^(∑ i,b i) := by
  let g := (ῖ 2 : A→*A)
  let a : g.ker ≃ 𝕦 1 b :=
    { toFun := λ w => ⟨f w.1,by change (f w.1)^2=1; rw [←map_pow,show w.1^2=1 from w.2,ἀ]⟩
      invFun := λ w => ⟨f.symm w.1,by change (f.symm w.1)^2=1; rw [←map_pow,show w.1^2=1 from w.2,ἀ]⟩
      left_inv := by intro w; exact Á (f.symm_apply_apply _)
      right_inv := by intro w; exact Á (f.apply_symm_apply _) }
  let c : card g.ker = 2^s := by
    rw [Ą a,𝕆]
    let d (i : Ù s) : min 1 (b i)=1 := min_eq_left (show 1 ≤ b i from e i)
    simp [d]
  let h := g.ker.index_mul_card
  rw [ϻ,c, Ą f.toEquiv, `] at h
  rwa [῁]
lemma ᾯ (A : Type) [Ś A] [Í A] {m : ℕ}
    (l : card A = 2^m) :
    ∃ (d : ℕ) (e : Ù d → ℕ), (∀ i, 0 < e i) ∧ (∑ i, e i)=m ∧ Ĕ (A ≃* ᾁ e) := by
  obtain ⟨ι,_,n,o,⟨f⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let k : ∏ i, n i = 2^m := by
    rw [←l, Ą f.toEquiv,𝓬]
    exact Finset.prod_congr rfl λ i _ => (ø _).symm
  let pow (i : ι) : ∃ a ≤ m, n i = 2^a := by
    apply (Nat.dvd_prime_pow ŀ).mp
    rw [←k]
    exact Finset.dvd_prod_of_mem n (Ţ i)
  let e' (i : ι) := (pow i).choose
  let hn' (i : ι) : n i = 2^(e' i) := (pow i).choose_spec.2
  let t := 𝔉 ι
  let e := e' ∘ t.symm
  let c : ((i : ι) → ù (ZMod (n i))) ≃*
      ((j : Ù (Fintype.card ι)) → ù (ZMod (n (t.symm j)))) :=
    { Equiv.piCongrLeft' _ t with map_mul' := by intros; rfl }
  let b : ((j : Ù (Fintype.card ι)) → ù (ZMod (n (t.symm j)))) ≃* ᾁ e :=
    MulEquiv.piCongrRight λ j => by change ù (ZMod (n (t.symm j))) ≃* ù (ZMod (2^(e' (t.symm j)))); rw [hn']
  let h := (f.trans c).trans b
  refine ⟨_,e,?_,?_,⟨h⟩⟩
  · intro i
    let g := o (t.symm i)
    rw [hn'] at g
    change 0 < e' _
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at g
  · apply ϔ Ģ
    change 2^(∑ i,e i) = 2^m
    rw [←l, Ą h.toEquiv,`]
section
variable {G : Type} [È G] [Í G]
structure ὰ (H : î G) [H.Normal] (n : ℕ) where
  𝖍 : Ù n→ℕ
  𝖋 : ∀i,0 < 𝖍 i
  𝖉 : ∀i,𝖍 i ≤ card G
  y : Ù n→G
  𝖌 : ∀i,y i^𝖍 i∈H
  𝖊 : adjoin H y=⊤
  𝖈 : (∏i,𝖍 i)*card H=card G
  rank : (À (G⧸H)).index=2^n
lemma ἑ (r : Ά 2 G) (H : î G) [H.Normal] (p : commutator G ≤ H) :
    ∃n,Ĕ (ὰ H n) := by
  let q := mk' H
  let sq := Ë H
  let c (a b : G⧸H) : a*b=b*a := by
    obtain ⟨u,rfl⟩ := sq a
    obtain ⟨v,rfl⟩ := sq b
    apply ę
    rw [←Ĉ]
    exact (é _).mpr (p (ľ (ϧ _) (ϧ _)))
  let : Ś (G⧸H) := { (inferInstance : È (G⧸H)) with mul_comm := c }
  let : Fact (Nat.Prime 2) := ⟨ŀ⟩
  let ⟨m,hm⟩ := IsPGroup.iff_card.mp (r.to_quotient H)
  obtain ⟨n,e,o,d,⟨f⟩⟩ := ᾯ (G⧸H) hm
  let π := f.toMonoidHom.comp q
  let hπ : 𝕲 π := f.surjective.comp sq
  choose y hy using λ i=>hπ (gen e i)
  let k : π.ker=H := by
    rw [show π.ker=(f.toMonoidHom.ker).comap q from rfl,MonoidHom.ker_eq_bot _ f.injective,
      MonoidHom.comap_bot,ô]
  let prod : (∏i,2^(e i))=H.index := by rw [𝔣,d,←hm];rfl
  let j : adjoin H y=⊤ := by
    let A := adjoin H y
    let l : A.map π=⊤ := by
      rw [←top_le_iff,←𝓷 e,Ã]
      rintro _ ⟨i,rfl⟩
      exact ⟨y i,(𝒰 (a:=H) (Â ⟨i,rfl⟩)),hy i⟩
    let h := Å (Subgroup.comap π) l
    rw [𝓠,Subgroup.comap_top,k,sup_eq_left.mpr (show H ≤ A from ᾞ)] at h
    exact h
  let g : (À (G⧸H)).index=2^n := by
    apply Nat.eq_of_mul_eq_mul_left (⅋ (α:=À (G⧸H)))
    rw [Subgroup.card_mul_index,hm,←d]
    exact (℻ f o).symm
  refine ⟨n,⟨⟨(λ i=>2^(e i)),λ i=>Ἆ _,?_,y,?_,j,prod ▸ H.index_mul_card,g⟩⟩⟩
  · intro i
    exact (Ò Ĵ (Finset.single_le_sum (f:=e) (λ _ _=>ὂ _) (Ţ i))).trans ((d ▸ hm.symm.le).trans (Õ q sq))
  · intro i
    rw [←k,MonoidHom.mem_ker,map_pow,hy,𝕐]
lemma Ὲ {d : ℕ} (g : Ά 2 G) (p : G→*ù (V d))
    (c : 𝕲 p) (e : p.ker=À G)
    (H : î G) [H.Normal] (f : commutator G ≤ H) :
    ∃ n,Ĕ (ὰ H n) ∧ n+finrank K (ο (H.map p))=d := by
  obtain ⟨n,⟨M⟩⟩ := ἑ g H f
  let b : (H.map p).index=2^n := by
    let q := mk' H
    let sq := Ë H
    rw [←M.rank,←Ă q sq,Subgroup.index_map,Subgroup.index_map,
      p.range_eq_top_of_surjective c,q.range_eq_top_of_surjective sq]
    simp [Subgroup.index_top,mul_one, q,e,sup_comm]
  let a : card (H.map p)=2^(finrank K (ο (H.map p))) := by
    change card (ο (H.map p))=_
    rw [ò (K:=K),ø]
  refine ⟨n,⟨M⟩,ϔ Ģ ?_⟩
  change 2^(n+finrank K (ο (H.map p)))=2^d
  rw [Ā,←b,←a,Subgroup.index_mul_card]
  change card (Ù d→ZMod 2)=_
  rw [ġ,ā,ø]
lemma ὼ {A : Type} [È A] [Í A] {r : ℕ} (x : Ù r→A)
    (f : 𝕵 (𝕶 x)=⊤) : (À A).index ≤ 2^r := by
  let H := À A
  let π := mk' H
  let c := Ë H
  let e (v : A⧸H) : v^2=1 := by
    obtain ⟨u,rfl⟩ := c v
    rw [←map_pow,ζ]
    exact (é _).mpr (Â ⟨u,rfl⟩)
  let inv (v : A⧸H) : v⁻¹=v := ℊ (by rw [←ζ];exact e _)
  let : Ś (A⧸H) := { (inferInstance : È (A⧸H)) with
    mul_comm := λ a b=>by rw [←inv (a*b),𝕭,inv,inv] }
  let y := π ∘ x
  let T := Finset.univ.image y
  let g : (T:Set (A⧸H))=𝕶 y := by ext;simp [T]
  let d : 𝕵 (T:Set (A⧸H))=⊤ := by
    rw [g,Ì,←Ê,f,΢ π c]
  exact (𝔢 (Ἆ _) (card_dvd_exponent_pow_rank' _ e)).trans (Ð ((Group.rank_le d).trans (Finset.card_image_le.trans_eq (by simp))))
lemma Ή {r : ℕ} (c : Ά 2 G) (x : Ù r→G)
    (a : 𝕵 (𝕶 x)=⊤) (H : î G) [H.Normal] (b : commutator G ≤ H) :
    ∃ n,Ĕ (ὰ H n) ∧ n ≤ r := by
  obtain ⟨n,⟨M⟩⟩ := ἑ c H b
  let q := mk' H
  let gen : 𝕵 (𝕶 (q ∘ x))=⊤ := by
    rw [Ì,←Ê,a,΢ q (Ë H)]
  refine ⟨n,⟨M⟩,(Ŋ Ģ).mp ?_⟩
  rw [←M.rank]
  exact ὼ _ gen
end
lemma 𝓁 {m d b σ : ℕ} (E : ê) (size : card E=2^m)
    (C : ῕ E d b σ) : ∃ S : Ε m d σ, Ĕ (ũ S C.β.1 E) := by
  let H := C.H
  let Q := Ļ H
  let π := ρ H
  let g := ᾠ H
  let : H.Normal := ἵ E C.commutator_le
  let o := ň size
  let J := o.to_subgroup H
  let w := (o.to_quotient (è E)).to_subgroup Q
  let k : 𝕵 (𝕶 (π ∘ C.x))=⊤ := by
    rw [Ì,←Ê,C.𝖊,΢ π g]
  obtain ⟨n,⟨ext⟩,A⟩ := Ὲ o C.p C.𝖉 C.ker H C.commutator_le
  rw [C.𝖈] at A
  obtain ⟨r,⟨root⟩,D⟩ := Ή w (π ∘ C.x) k (commutator Q) le_rfl
  let ⟨h,hQ⟩ := w.exists_card_eq
  let ⟨t,ht⟩ := (o.to_subgroup (è E)).exists_card_eq
  let s : card H=2^(h+t) := by
    rw [𝓛 π g,Ὕ H C.𝖋,ht,hQ,Ā]
  let u : card Q ≤ 2^m := (Õ π g).trans (size ▸ Subgroup.card_le_card_group H)
  let B : card (W b)=2^b := by change card (Ù b→ZMod 2)=_;rw [ġ,ā,ø]
  let I : card (ö (Ϛ E))=2^b := (Ą C.a.toEquiv).trans B
  let L := Ὗ size C.p C.𝖉 C.ker I ht
  choose lift hlift using λ j=>g (root.y j)
  let q (j : Ù r) : Ù (2^m) := ⟨root.𝖍 j-1,by have := (root.𝖉 j).trans u;have := root.𝖋 j;omega⟩
  let l (j : Ù n) : Ù (2^m) := ⟨ext.𝖍 j-1,by have := ext.𝖉 j;rw [size] at this;have := ext.𝖋 j;omega⟩
  let e (j : Ù r) : (q j).1+1=root.𝖍 j := by change root.𝖍 j-1+1=_;have := root.𝖋 j;omega
  let c (j : Ù n) : (l j).1+1=ext.𝖍 j := by change ext.𝖍 j-1+1=_;have := ext.𝖋 j;omega
  let S : Ε m d σ := ⟨r,n,h,t,D,A.le,((Ŋ Ģ).mp (s ▸ size ▸ Subgroup.card_le_card_group H)),q,l,λ i=>(C.p (lift i).1).toAdd,
    λ i=>(C.p (C.x i).1).toAdd,λ i=>(C.p (ext.y i)).toAdd⟩
  let R : ņ (W b) Q r := ⟨C.ϴ,root.y,by rw [C.ἤ];exact root.𝖊⟩
  let X : ņ H E n := ⟨(𝕻 H),ext.y,by rw [H.range_subtype];exact ext.𝖊⟩
  let f (x y : E) : H := ⟨⁅x,y⁆,C.commutator_le (æ x y).2⟩
  let v (j : Ù n) : H := ⟨ext.y j^ext.𝖍 j,ext.𝖌 j⟩
  refine ⟨S,⟨⟨ł Q,ł H,R,?_,?_,?_,?_,hQ,s,π,g,?_,?_,C.x,C.𝖊,
    Ὅ H,ύ H C.𝖋,C.𝒜,X,v,(ῗ (λ z=>f (ext.y z.1) (C.x z.2).1)
      (λ z=>f (ext.y z.1) (ext.y (ἷ z)))),?_,?_,?_,by change t ≤ m-d-b;omega⟩⟩⟩
  · change C.ϴ.range ≤ 𝕹 Q
    rw [C.ἤ];exact Ὅ H
  · intro i
    rw [e]
    let ⟨v,hv⟩ := (C.ἤ ▸ root.𝖌 i : root.y i^root.𝖍 i∈C.ϴ.range)
    exact ⟨v,hv.symm⟩
  · intro z
    change ⁅root.y z.1,root.y (ἷ z)⁆=C.ϴ (.ofAdd (C.β.1 _ _))
    rw [←hlift,←hlift,←Ĉ]
    exact C.ἲ _ _ ⁅lift z.1,lift (ἷ z)⁆ rfl
  · change (∏i,((q i).1+1))*card (W b) ≤ card Q
    simp [e,←C.𝒜]
    exact root.𝖈.le
  · exact Ὣ H s C.𝖋
  · exact ((Ὕ H C.𝖋).trans ht).le
  · intro z
    rcases z with z|z <;> exact C.ἲ _ _ _ rfl
  · refine ⟨λ i=>?_,λ _ _=>rfl,λ _=>rfl⟩
    change ext.y i^((l i).1+1)=ext.y i^ext.𝖍 i
    rw [c]
  · change (∏i,((l i).1+1))*card H ≤ card E
    simpa [c] using ext.𝖈.le
lemma 𝓶 {m d : ℕ} (E : ê) (size : card E=2^m)
    (rank : card (E⧸À E)=2^d) :
    ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ ∃(β : Ċ d b σ)(S : Ε m d σ),
      Ĕ (ũ S β.1 E) := by
  obtain ⟨b,σ,c,a,e,⟨C⟩⟩ := 𝓱 size rank
  let ⟨S,frame⟩ := 𝓁 E size C
  exact ⟨b,σ,c,a,e,C.β,S,frame⟩
abbrev Ἅ (n : ℕ) := Ὡ n
def Υ {n : ℕ} (c : Ἅ n) : ê := c.2.choose
lemma 𝓥 {n : ℕ} (c : Ἅ n) : card (Υ c) = n := c.2.choose_spec.1
instance classFintype (n : ℕ) : Ἑ (Ἅ n) := (ħ n).fintype
def ἣ (m d : ℕ) : Prop :=
  1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d
def Β {m : ℕ} (c : Ἅ (2^m)) :=
  Nat.log 2 (𝕸 (Υ c)).index
lemma 𝒤 {m : ℕ} (c : Ἅ (2^m)) :
    let d := Β c
    ∃ b σ,d+b ≤ m ∧ σ ≤ d ∧ σ-1 ≤ b ∧ ∃(β : Ċ d b σ)(S : Ε m d σ),
      Ĕ (ũ S β.1 (Υ c)) := by
  let G := Υ c
  let e := 𝓥 c
  let ⟨d,a⟩ := ((ň e).to_quotient (𝕸 G)).exists_card_eq
  change (𝕸 G).index=2^d at a
  let hd' : Β c=d := by
    change Nat.log 2 (𝕸 G).index=d
    rw [a,Nat.log_pow Ģ]
  rw [hd']
  exact 𝓶 G e (by rw [←Ě e];exact a)
lemma ΐ (b : ℕ) : 𝕵 (𝕶 (gbit : Ù b→W b))=⊤ := by
  apply 𝔸
  intro v _
  rw [←ᾫ v]
  exact 𝔺 (𝕵 (𝕶 (gbit : Ù b→W b))) gbit (λ i=>Â ⟨i,rfl⟩) _
lemma Ύ {H Q : Type} [È H] [È Q] [Í Q] {s : ℕ}
    (a : Ù s→H) (b : 𝕵 (𝕶 a)=⊤) : card (H→*Q) ≤ card Q^s := by
  let c (f : H→*Q) (i : Ù s) := f (a i)
  simpa [ġ,ā] using É c (by
    intro f g eq
    apply ℋ b
    rintro _ ⟨i,rfl⟩
    exact ð eq i)
structure ℈ {m d b σ} (S : Ε m d σ) (β : ξ d b)
    (H Q E : ê) where
  base : Ù σ→H
  gen : 𝕵 (𝕶 base)=⊤
  π : H→*Q
  𝖋 : card π.ker ≤ 2^S.t
  𝖉 : W b→*Q
  𝖍 : ņ H E S.n
  𝖌 : Ù S.n→H
  𝖎 : Ņ S.n σ→H
  𝖏 : ∀z,π (𝖎 z)=𝖉 (Ὤ S β z)
  𝖊 : Ἄ 𝖍 base (λ i=>(S.𝖍 i).1+1) 𝖌 𝖎
  𝖈 : (∏i,((S.𝖍 i).1+1))*card H ≤ card E
def ũ.𝔿 {m d b σ} {S : Ε m d σ} {β : ξ d b} {E H Q : ê}
    (D : ũ S β E) (e : D.H≃*H) (v : D.Q≃*Q) : ℈ S β H Q E := by
  let π := v.toMonoidHom.comp (D.π.comp e.symm.toMonoidHom)
  let a : D.π.ker.map (𝕼 e)=π.ker := by
    ext w
    constructor
    · rintro ⟨x,c,rfl⟩
      change v (D.π (e.symm (e x)))=1
      rw [e.symm_apply_apply,show D.π x=1 from c,v.map_one]
    · intro g
      refine ⟨e.symm w,?_,e.apply_symm_apply w⟩
      exact (v.injective) ((show v (D.π (e.symm w))=1 from g).trans v.map_one.symm)
  let z : ņ H E S.n := {
    𝖉 := D.ext.𝖉.comp e.symm.toMonoidHom
    x := D.ext.x
    𝖈 := by
      rw [὘,MonoidHom.range_eq_top.mpr e.symm.surjective,←ē];exact D.ext.𝖈 }
  refine ⟨e ∘ D.base,?_,π,?_,v.toMonoidHom.comp D.root.𝖉,z,e ∘ D.𝖌,e ∘ D.𝖕,?_,?_,?_⟩
  · change 𝕵 (𝕶 ((𝕼 e) ∘ D.base))=⊤
    rw [Ì,←Ê (f:=(𝕼 e)),D.gen,←ē,
      Ô];exact e.surjective
  · rw [←a,ϓ e.injective];exact D.𝖋
  · intro j;change v (D.π (e.symm (e (D.𝖕 j))))=v (D.root.𝖉 _)
    rw [e.symm_apply_apply,D.𝖗]
  · refine ⟨λ i=>?_,λ i j=>?_,λ z=>?_⟩
    · change D.ext.x i^_=D.ext.𝖉 (e.symm (e (D.𝖌 i)))
      simpa [e.symm_apply_apply] using D.𝖊.1 i
    · change ⁅D.ext.x i,D.ext.𝖉 (e.symm (e (D.base j)))⁆=D.ext.𝖉 (e.symm (e (D.𝖕 (.inl (i,j)))))
      simpa [e.symm_apply_apply] using D.𝖊.2.1 i j
    · change ⁅_,_⁆=D.ext.𝖉 (e.symm (e (D.𝖕 (.inr z))))
      simpa [e.symm_apply_apply] using D.𝖊.2.2 z
  · rw [←Ą e.toEquiv];exact D.𝖈
lemma ℯ {I : Type} [Í I] {m d b σ} {S : Ε m d σ} {β : ξ d b}
    {H Q : ê} (E : I→ê) (D : ∀i,℈ S β H Q (E i))
    (k : ∀i j,Ĕ (E i≃*E j)→i=j) :
    card I≤(card H^σ*(card Q^σ*card Q^b))*
      (card H^S.n*(2^S.t)^(S.n*σ+S.n*(S.n-1)/2)) := by
  cases 𝒵 I with
  | inl h => simp
  | inr h =>
    let l := h.some
    let A := (Ù σ→H) × (H→*Q) × (W b→*Q)
    let key (i:I) : A := ((D i).base,(D i).π,(D i).𝖉)
    have : Í (H→*Q) := ą DFunLike.coe Đ
    have : Í (W b→*Q) := ą DFunLike.coe Đ
    refine (Ŕ key _ (λ a=>?_)).trans (Ä _ (by
      rw [ģ,ģ,ġ,ā]
      exact Ó _ (ñ (Ύ (D l).base (D l).gen)
        (Ύ gbit (ΐ b)))))
    let F := {i:I // key i=a}
    by_cases o : Ĕ F
    swap
    · have : 𝒶 F := not_nonempty_iff.mp o
      simp
    let j := o.some
    let c (i:F) : (D i.1).base=(D j.1).base ∧ (D i.1).π=(D j.1).π ∧ (D i.1).𝖉=(D j.1).𝖉 := by
      let h := i.2.trans j.2.symm
      exact ⟨Å Prod.fst h,Å (λ z:A=>z.2.1) h,Å (λ z:A=>z.2.2) h⟩
    let g := (D j.1).𝖉 ∘ Ὤ S β
    let f := η (λ i:F=>(E i.1 : Type)) (λ i=>(D i.1).𝖍)
      (D j.1).base (D j.1).gen (λ i=>(S.𝖍 i).1+1) (λ _=>𝕕 _)
      (D j.1).π g (λ i=>(D i.1).𝖌) (λ i=>(D i.1).𝖎)
      (λ i z=>by dsimp [g];rw [←(c i).2.1,←(c i).2.2];exact (D i.1).𝖏 z)
      (λ i=>by rw [←(c i).1];exact (D i.1).𝖊)
      (λ i=>(D i.1).𝖈) (λ i j e=>Á (k _ _ e))
    exact f.trans (Ó _ (Ę (D j.1).𝖋 _))
abbrev ἔ := 𝔄 (isIsomorphicSetoid ê)
abbrev 𝕅 (G:ê) : ἔ := ĳ _ G
lemma 𝓲 {G H:ê} (h:Ĕ (G≃*H)) : 𝕅 G=𝕅 H :=
  ἕ ⟨InducedCategory.isoMk (F:=ż)
    (ℵ (X:=G.toGrp) (Y:=H.toGrp) h.some)⟩
def ᾑ {G H:ê} (h:𝕅 G=𝕅 H) : G≃*H :=
  ((inducedFunctor ż).mapIso (Quotient.exact h).some).groupIsoToMulEquiv
lemma ᾥ {I:Type} [Í I] (X:I→ê) {B M:ℕ}
    (e : ∀{P:Type} [Í P] (f:P→I), (∀a b,Ĕ (X (f a)≃*X (f b))→a=b)→card P ≤ B)
    (d : ∀{P:Type} [Í P] (f:P→I),ç f→∀ r:I,
      (∀a,Ĕ (X (f a)≃*X r))→card P ≤ M) : card I ≤ B*M := by
  let P := 𝔄 (Setoid.ker (λ i=>𝕅 (X i)))
  let key : I→P := ĳ _
  apply (Ŕ key M (λ p=>?_)).trans (Ä M (e (λ c =>c.out) (λ a b h=>by
    let eq : key a.out=key b.out := ἕ (𝓲 h)
    simpa [key,Quotient.out_eq] using eq)))
  apply d (λ a:{i:I // key i=p}=>a.1) ἁ p.out
  intro a
  exact ⟨ᾑ (Quotient.exact (a.2.trans (Quotient.out_eq p).symm))⟩
lemma ℟ {I:Type} [Í I] {m d b σ} {S : Ε m d σ} {β : ξ d b}
    (E : I→ê) (D : ∀i,ũ S β (E i))
    (a : ∀i j,Ĕ ((D i).Q≃*(D j).Q)→i=j) : card I ≤ 2^(b*S.r) := by
  let h := ῟ (λ i=>(D i).Q) (λ i=>(D i).root) gbit (ΐ b)
    (λ i=>(D i).𝖎) (λ i=>(S.𝖈 i).1+1) (λ _=>𝕕 _) (℠ S β)
    (λ i=>(D i).𝖘) (λ i=>(D i).𝖒) (λ i=>(D i).𝖙) a
  exact h.trans_eq (by change (card (Ù b→ZMod 2))^S.r=_;rw [ġ,ā,ø,←ŝ])
section
lemma ü (a : Ú) : a+a=0 := (show ∀ a : Ú,a+a=0 by decide) a
lemma bit_cases (a : Ú) : a=0 ∨ a=1 := (show ∀ a : Ú,a=0 ∨ a=1 by decide) a
variable {G : Type*} [È G]
abbrev 𝒴 (G : Type*) := G → G → Ú
abbrev 𝒳 (G : Type*) := G → G → G → Ú
def Ὥ (F : 𝒴 G) (x y z : G) : Ú := F y z + F (x*y) z + F x (y*z) + F x y
structure ó (G : Type*) [È G] where
  val : 𝒴 G
  𝖉 : ∀ x,val 1 x=0
  𝖈 : ∀ x,val x 1=0
  𝖊 : ∀ x y z,Ὥ val x y z=0
namespace ó
variable (c : ó G)
def prod (v w : G × Ú) : G × Ú := (v.1*w.1,v.2+w.2+c.1 v.1 w.1)
lemma ῆ (u v w : G×Ú) : c.prod (c.prod u v) w = c.prod u (c.prod v w) := by
  apply Ğ (mul_assoc ..)
  let h := c.𝖊 u.1 v.1 w.1
  dsimp [Ὥ] at h
  change u.2+v.2+c.1 u.1 v.1+w.2+c.1 (u.1*v.1) w.1 =
    u.2+(v.2+w.2+c.1 v.1 w.1)+c.1 u.1 (v.1*w.1)
  linear_combination h - (ü (c.1 v.1 w.1)) - (ü (c.1 u.1 (v.1*w.1)))
def base (x : G) : G×Ú := (x,0)
def ĉ : G×Ú := (1,1)
def Ű : G×Ú := (1,0)
def ᾲ (t : 𝕜 (G×Ú)) (x y : G×Ú) : Ú := t x + t y + t (c.prod x y)
def ὾ (F : 𝒴 (G×Ú)) (x y z : G×Ú) : Ú :=
  F y z + F (c.prod x y) z + F x (c.prod y z) + F x y
def ϑ (x y z : G) : Ú :=
  c.1 x y*c.1 (x*y) z + c.1 y z*c.1 x (y*z)
def Ō (u : 𝒴 G) (b : 𝕜 G) (a : Ú) (x y : G×Ú) : Ú :=
  u x.1 y.1 + b x.1*y.2 + a*(x.2*y.2+(x.2+y.2)*c.1 x.1 y.1)
lemma ϊ (u : 𝒴 G) (a : 𝕜 G) (b : Ú) (x y z : G×Ú) :
    c.὾ (c.Ō u a b) x y z =
      Ὥ u x.1 y.1 z.1 + a x.1*c.1 y.1 z.1 + b*c.ϑ x.1 y.1 z.1 +
      (a x.1+a y.1+a (x.1*y.1))*z.2 := by
  let h := c.𝖊 x.1 y.1 z.1
  dsimp [Ὥ] at h
  dsimp [὾,Ō,prod,Ὥ,ϑ]
  grind
def ų (F : 𝒴 (G×Ú)) : Prop :=
  (∀x,F Ű x=0) ∧ (∀x,F x Ű=0)
def relative (F : 𝒴 (G×Ú)) : Prop :=
  ∀ x y z, x.1=1 ∨ y.1=1 ∨ z.1=1 → c.὾ F x y z=0
def ϐ (F : 𝒴 (G×Ú)) (x : G×Ú) : Ú := x.2*F ĉ (base x.1)
def γ (F : 𝒴 (G×Ú)) (x y : G×Ú) : Ú := F x y + c.ᾲ (ϐ F) x y
lemma 𝒟 (v : G×Ú) : c.prod Ű v=v := by
  cases v; simp [prod,Ű,c.𝖉]
lemma ℽ (v : G×Ú) : c.prod v Ű=v := by
  cases v; simp [prod,Ű,c.𝖈]
lemma ΅ {F : 𝒴 (G×Ú)} (a : ų F) : ų (c.γ F) := by
  constructor
  · intro x
    rw [γ,ᾲ,c.𝒟,a.1]
    simp [ϐ,Ű,ü]
  · intro x
    rw [γ,ᾲ,c.ℽ,a.2]
    simp [ϐ,Ű,ü]
lemma Ο (F : 𝒴 (G×Ú)) (x y z : G×Ú) :
    c.὾ (c.γ F) x y z = c.὾ F x y z := by
  simp [὾,γ,ᾲ,c.ῆ]
  ring_nf; simp [ŷ]
lemma ὢ {F : 𝒴 (G×Ú)} (a : ų F) (x : G) : c.γ F ĉ (base x)=0 := by
  simp [γ,ϐ,ᾲ,ĉ,base,prod,c.𝖉,show F (1,1) (1,0)=0 from a.2 _,ü]
end ó
end
namespace ó
variable {G : Type*} [È G] (c : ó G)
lemma ⅈ (x : G) : c.prod ĉ (base x)=(x,1) := by simp [ĉ,base,prod,c.𝖉]
lemma 𝕈 (x : G) : c.prod (base x) ĉ=(x,1) := by simp [ĉ,base,prod,c.𝖈]
lemma 𝕑 : c.prod (ĉ (G:=G)) ĉ=Ű := by simp [ĉ,Ű,prod,c.𝖉,ü]
lemma 𝔲 (x y : G) (j : Ú) : c.prod (base x) (y,j)=(x*y,j+c.1 x y) := by simp [base,prod]
lemma 𝓈 {x y : Ú} (h : x+y=0) : x=y := by
  linear_combination h-(ü y)
lemma ἐ (F : 𝒴 (G×Ú)) (g : ų F) (f : c.relative F)
    (k : ∀x,F ĉ (base x)=0) :
    ∃ (u : 𝒴 G) (b : 𝕜 G) (a : Ú), F=c.Ō u b a ∧ (∀x,u 1 x=0) ∧ (∀x,u x 1=0) ∧ (∀x y,b (x*y)=b x+b y) := by
  let a := F ĉ ĉ
  let b (x : G) := F (base x) ĉ
  let u (x y : G) := F (base x) (base y)
  let l (x : G) (i : Ú) : F ĉ (x,i) = a*i := by
    rcases bit_cases i with rfl|rfl
    · simpa [mul_zero,base] using k x
    · rw [mul_one]
      let h := f ĉ ĉ (base x) (Or.inl rfl)
      simp [὾,c.𝕑,c.ⅈ,g.1,k] at h
      exact 𝓈 h
  let d (x y : G) (j : Ú) :
      F (x,1) (y,j) = F (base x) (y,j) + a*(j+c.1 x y) := by
    let h := f ĉ (base x) (y,j) (Or.inl rfl)
    simp [὾,c.ⅈ,c.𝔲,k,l] at h
    linear_combination h-(ü (F (base x) (y,j)))-(ü (a*(j+c.1 x y)))
  let e (x y : G) : F (base x) (y,1)=u x y + b x + a*c.1 x y := by
    let h := f (base x) ĉ (base y) (Or.inr (Or.inl rfl))
    simp [὾,c.𝕈,c.ⅈ,k] at h
    let m := d x y 0
    simp at m
    change F (x,1) (base y)=u x y + a*c.1 x y at m
    rw [m] at h
    linear_combination h-(ü (u x y))-(ü (F (base x) ĉ))-(ü (a*c.1 x y))
  let n : F=c.Ō u b a := by
    funext x y
    let ⟨x,i⟩ := x
    let ⟨y,j⟩ := y
    rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl
    · simp [Ō,zero_mul,mul_zero];rfl
    · simpa [Ō,base,add_assoc,add_comm,add_left_comm] using e x y
    · simpa [Ō,u,base] using d x y 0
    · rw [d,e]
      dsimp [Ō]
      ring_nf
  refine ⟨u,b,a,n,λ x=>g.1 _,λ x=>g.2 _,?_⟩
  intro x y
  let h := f (base x) (base y) ĉ (Or.inr (Or.inr rfl))
  rw [n,c.ϊ] at h
  let o (x : G) : u x 1=0 := g.2 _
  simp [base,ĉ,Ὥ,ϑ,o,c.𝖈,mul_one,zero_mul,mul_zero] at h
  linear_combination h-(ü (b x))-(ü (b y))-(ü (u x y))
end ó
namespace ó
variable {G : Type*} [È G] (c : ó G)
def 𝔬 (u : 𝒴 G) : Prop := (∀x,u 1 x=0) ∧ (∀x,u x 1=0)
def 𝔫 (z : 𝒳 G) : Prop := (∀x y,z 1 x y=0) ∧ (∀x y,z x 1 y=0) ∧ (∀x y,z x y 1=0)
def Ὢ (z : 𝒳 G) : Prop :=
  ∃ F : 𝒴 (G×Ú),ų F ∧ ∀ x y w,c.὾ F x y w=z x.1 y.1 w.1
lemma 𝓀 (z : 𝒳 G) (g : 𝔫 z) :
    c.Ὢ z ↔ ∃ (u : 𝒴 G) (a : 𝕜 G) (d : Ú), 𝔬 u ∧ character a ∧
      ∀ x y w,z x y w=Ὥ u x y w + a x*c.1 y w + d*c.ϑ x y w := by
  constructor
  · rintro ⟨F,j,f⟩
    let e : c.relative F := by
      intro x y w h
      rw [f]
      rcases h with h|h|h
      · rw [h,g.1]
      · rw [h,g.2.1]
      · rw [h,g.2.2]
    let hrel' : c.relative (c.γ F) := λ x y w h => (c.Ο F x y w).trans (e _ _ _ h)
    let ⟨u,a,d,eqn,h₁,h₂,b⟩ := c.ἐ (c.γ F) (c.΅ j) hrel' (c.ὢ j)
    refine ⟨u,a,d,⟨h₁,h₂⟩,b,λ x y w=>?_⟩
    let h := (f (base x) (base y) (base w)).symm
    rw [←c.Ο F,eqn,c.ϊ] at h
    simpa [base] using h
  · rintro ⟨u,a,d,i,b,f⟩
    let k : a 1=0 := by simpa using b 1 1
    refine ⟨c.Ō u a d,⟨?_,?_⟩,?_⟩
    · intro x; simp [Ō,Ű,i.1,k,c.𝖉]
    · intro x; simp [Ō,Ű,i.2,c.𝖈]
    · intro x y w
      rw [c.ϊ,f,b]
      simp [ü]
end ó
section
variable (G : Type*) [È G]
def Ĺ : ă Ú (𝕜 G) where
  carrier := {u | u 1=0}
  zero_mem' := rfl
  add_mem' := by intro x y a b; change x 1+y 1=0; rw [show x 1=0 from a,show y 1=0 from b,ğ]
  smul_mem' := by intro k x a; change k*x 1=0; rw [show x 1=0 from a,mul_zero]
def ϭ : ă Ú (𝒴 G) where
  carrier := {u | 𝔬 u}
  zero_mem' := ⟨λ _=>rfl,λ _=>rfl⟩
  add_mem' := by
    rintro x y ⟨a,hx'⟩ ⟨b,hy'⟩
    exact ⟨λ i=>(congrArg₂ (·+·) (a i) (b i)).trans (Ľ _),λ i=>(congrArg₂ (·+·) (hx' i) (hy' i)).trans (Ľ _)⟩
  smul_mem' := by
    rintro k x ⟨a,hx'⟩
    exact ⟨λ i=>(Å (k*·) (a i)).trans (mul_zero _),λ i=>(Å (k*·) (hx' i)).trans (mul_zero _)⟩
def 𝕃 : (Ĺ G) →ₗ[Ú] (ϭ G) where
  toFun g := ⟨λ x y => g.1 y+g.1 (x*y)+g.1 x,by
    let a : g.1 1=0 := g.2
    exact ⟨λ y=>by simp [one_mul,a,ü],λ x=>by simp [mul_one,a,ü]⟩⟩
  map_add' u v := by apply Á;funext x y;change (u.1 y+v.1 y)+(u.1 (x*y)+v.1 (x*y))+(u.1 x+v.1 x)=_;dsimp;abel
  map_smul' k u := by apply Á;funext x y;change k*_+k*_+k*_=k*(_+_+_);ring
def 𝓨 : (ϭ G) →ₗ[Ú] 𝒳 G where
  toFun := λ u => Ὥ u.1
  map_add' u v := by funext x y z;dsimp [Ὥ];abel
  map_smul' k u := by funext x y z;dsimp [Ὥ];simp [mul_add]
abbrev ë := 𝕳 (𝓨 G)
abbrev ċ := 𝕴 (𝓨 G)
variable {G} (c : ó G)
def ἡ : (ï G × Ú) →ₗ[Ú] 𝒳 G where
  toFun := λ a x y w => a.1.1 x*c.1 y w+a.2*c.ϑ x y w
  map_add' a b := by funext x y w;dsimp;ring
  map_smul' k a := by funext x y w;dsimp;ring
def ÿ : (ï G × Ú) →ₗ[Ú] ((𝒳 G) ⧸ ë G) :=
  (ë G).mkQ.comp (ἡ c)
lemma ⅂ {z : 𝒳 G} (g : 𝔫 z) :
    c.Ὢ z ↔ (ë G).mkQ z ∈ 𝕳 (ÿ c) := by
  rw [c.𝓀 z g]
  constructor
  · rintro ⟨u,a,e,b,i,h⟩
    refine ⟨(⟨a,i⟩,e),?_⟩
    change 𝕷 (p := ë G) (λ x y w=>a x*c.1 y w+e*c.ϑ x y w)=𝕷 z
    apply (œ (ë G)).mpr
    refine ⟨⟨u,b⟩,?_⟩
    funext x y w
    change Ὥ u x y w = (a x*c.1 y w+e*c.ϑ x y w)-z x y w
    rw [h]
    linear_combination ü (Ὥ u x y w)
  · rintro ⟨⟨a,e⟩,f⟩
    change 𝕷 (p := ë G) (λ x y w=>a.1 x*c.1 y w+e*c.ϑ x y w)=𝕷 z at f
    let ⟨u,b⟩ := (œ (ë G)).mp f
    refine ⟨u.1,a.1,e,u.2,a.2,λ x y w=>?_⟩
    let d := ð (ð (ð b x) y) w
    change Ὥ u.1 x y w=(a.1 x*c.1 y w+e*c.ϑ x y w)-z x y w at d
    linear_combination (norm := (ring_nf ; simp [ŷ])) d
end
namespace ó
variable {G : Type*} [È G] (c : ó G)
def û (_ : ó G) := G × Ú
instance : È c.û where
  one := Ű
  mul := c.prod
  mul_assoc := c.ῆ
  one_mul x := by
    let ⟨x,j⟩ := x
    change c.prod Ű (x,j)=(x,j)
    simp [prod,Ű,c.𝖉]
  mul_one x := by
    let ⟨x,j⟩ := x
    change c.prod (x,j) Ű=(x,j)
    simp [prod,Ű,c.𝖈]
  inv x := (x.1⁻¹,x.2+c.1 x.1⁻¹ x.1)
  inv_mul_cancel x := by
    let ⟨x,j⟩ := x
    change (x⁻¹*x,j+c.1 x⁻¹ x+j+c.1 x⁻¹ x)=Ű
    rw [inv_mul_cancel]
    apply Å (λ b => ((1:G),b))
    ring_nf
    simp [ŷ]
instance [Í G] : Í c.û := inferInstanceAs (Í (G×Ú))
def Č : c.û →* G where
  toFun := Prod.fst
  map_one' := rfl
  map_mul' _ _ := rfl
lemma Ν : 𝕲 c.Č := λ x => ⟨base x,rfl⟩
lemma Ϭ : c.Č.ker ≤ 𝕹 c.û := by
  rintro ⟨x,j⟩ (a : x=1)
  subst x
  apply İ
  rintro ⟨y,k⟩
  change c.prod (y,k) (1,j) = c.prod (1,j) (y,k)
  simp [prod,c.𝖉,c.𝖈,add_comm]
lemma ῒ [Í G] : card c.û=2*card G := by
  change card (G×Ú)=_
  rw [ģ,ø,Ħ]
end ó
namespace ó
variable {G : Type*} [È G] (c : ó G)
def ī (F : 𝒴 (G×Ú)) (x : G) : Ú := F (base x) ĉ+F ĉ (base x)
def ű (F : 𝒴 (G×Ú)) : Ú := F ĉ ĉ
def ϱ (F : 𝒴 (G×Ú)) (x y : G) : Ú := c.γ F (base x) (base y)
lemma Ὸ {F : 𝒴 (G×Ú)} (a : ų F) (e : c.relative F) :
    character (ī F) ∧ 𝔬 (c.ϱ F) ∧
      c.γ F=c.Ō (c.ϱ F) (ī F) (ű F) := by
  let ⟨u,chi,ep,he,h₁,h₂,hchi⟩ := c.ἐ (c.γ F)
    (c.΅ a) (λ x y z h=> (c.Ο F x y z).trans (e _ _ _ h)) (c.ὢ a)
  let b : chi 1=0 := by simpa using hchi 1 1
  let f : c.ϱ F=u := by
    funext x y
    change c.γ F (base x) (base y)=u x y
    rw [he]
    simp [Ō,base]
  let i : ī F=chi := by
    funext x
    let d : F ((1,1) : G×Ú) (1,0)=0 := a.2 _
    simpa [γ,ϐ,ᾲ,ĉ,base,prod,Ō,ī,d,c.𝖈,h₂] using (ð (ð he (base x)) ĉ)
  let g : ű F=ep := by
    let d : F ((1,1) : G×Ú) (1,0)=0 := a.2 _
    simpa [γ,ϐ,ᾲ,ĉ,base,prod,Ō,ű,d,c.𝖉,h₁,b,ü] using (ð (ð he ĉ) ĉ)
  rw [f,i,g]
  exact ⟨hchi,⟨h₁,h₂⟩,he⟩
lemma ἠ (v : ċ c.û) : c.relative v.1.1 := λ x y z _ => ð (ð (ð v.2 x) y) z
lemma ἃ (v : ċ c.û) : ų v.1.1 := v.1.2
def ὜ : (ċ c.û) →ₗ[Ú] (ï G × Ú) where
  toFun v := (⟨ī v.1.1,(c.Ὸ (c.ἃ v) (c.ἠ v)).1⟩,ű v.1.1)
  map_add' v w := by
    apply Ğ
    · apply Á
      funext x
      change (v.1.1 (base x) ĉ+w.1.1 (base x) ĉ)+(v.1.1 ĉ (base x)+w.1.1 ĉ (base x)) = _
      dsimp [ī];abel
    · rfl
  map_smul' k v := by
    apply Ğ
    · apply Á
      funext x
      change k*v.1.1 (base x) ĉ+k*v.1.1 ĉ (base x)=k*(v.1.1 (base x) ĉ+v.1.1 ĉ (base x))
      ring
    · rfl
lemma 𝔎 : 𝕳 (c.὜)=𝕴 (ÿ c) := by
  ext p
  constructor
  · rintro ⟨v,rfl⟩
    let ⟨hchi,hu,he⟩ := c.Ὸ (c.ἃ v) (c.ἠ v)
    apply (Î _).mpr
    refine ⟨⟨c.ϱ v.1.1,hu⟩,?_⟩
    funext x y z
    let h : c.὾ v.1.1 (base x) (base y) (base z)=0 :=
      ð (ð (ð v.2 (base x)) (base y)) (base z)
    rw [←c.Ο v.1.1,he,c.ϊ] at h
    simp [base,mul_zero] at h
    change Ὥ _ x y z=ī v.1.1 x*c.1 y z+ű v.1.1*c.ϑ x y z
    linear_combination h-(ü (ī v.1.1 x*c.1 y z))-(ü (ű v.1.1*c.ϑ x y z))
  · intro d
    let ⟨u,hu⟩ := (Î (ë G)).mp (show (𝕷 (p:=ë G) (ἡ c p))=0 from d)
    let b : p.1.1 1=0 := by simpa using p.1.2 1 1
    let e : ų (c.Ō u.1 p.1.1 p.2) := by
      exact ⟨λ x=>by simp [Ō,Ű,u.2.1,b,c.𝖉],
             λ x=>by simp [Ō,Ű,u.2.2,c.𝖈]⟩
    let a : ċ c.û := ⟨⟨c.Ō u.1 p.1.1 p.2,e⟩,by
      funext x y z
      change G×Ú at x y z
      change c.὾ (c.Ō u.1 p.1.1 p.2) x y z=0
      rw [c.ϊ,p.1.2]
      let h := ð (ð (ð hu x.1) y.1) z.1
      change Ὥ u.1 x.1 y.1 z.1=p.1.1 x.1*c.1 y.1 z.1+p.2*c.ϑ x.1 y.1 z.1 at h
      rw [h]
      ring_nf ; simp [ŷ]⟩
    refine ⟨a,?_⟩
    apply Ğ
    · apply Á
      funext x
      change ī (c.Ō u.1 p.1.1 p.2) x=p.1.1 x
      simp [ī,Ō,base,ĉ,u.2.1,u.2.2,c.𝖉,c.𝖈,b]
    · change ű (c.Ō u.1 p.1.1 p.2)=p.2
      simp [ű,Ō,ĉ,u.2.1,c.𝖉,b,ü]
end ó
namespace ó
variable {G : Type*} [È G] (c : ó G)
def Ŵ (g : Ĺ G) (x : G×Ú) := x.2*g.1 x.1
def ĝ (u : ċ G) (g : Ĺ G) (x y : G×Ú) : Ú :=
  u.1.1 x.1 y.1+c.ᾲ (Ŵ g) x y
lemma 𝓉 (u : ċ G) (g : Ĺ G) : ų (c.ĝ u g) := by
  let a := g.2
  exact ⟨λ x=>by simp [ĝ,ᾲ,Ű,prod,Ŵ,c.𝖉,u.1.2.1,ü],
    λ x=>by simp [ĝ,ᾲ,Ű,prod,Ŵ,c.𝖈,u.1.2.2,ü]⟩
lemma ⅉ (u : ċ G) (g : Ĺ G) :
    ∀ x y z,c.὾ (c.ĝ u g) x y z=0 := by
  intro x y z
  let h := ð (ð (ð u.2 x.1) y.1) z.1
  change Ὥ u.1.1 x.1 y.1 z.1=0 at h
  simp [὾,ĝ,ᾲ,c.ῆ]
  dsimp [prod] at *
  dsimp [Ὥ] at h
  grind
def ᾦ : (ċ G × Ĺ G) →ₗ[Ú] ċ c.û where
  toFun a := ⟨⟨c.ĝ a.1 a.2,c.𝓉 ..⟩,by
    funext x y z;exact c.ⅉ a.1 a.2 x y z⟩
  map_add' a b := by
    apply Á;apply Á
    funext x y
    change c.ĝ (a.1+b.1) (a.2+b.2) x y=c.ĝ a.1 a.2 x y+c.ĝ b.1 b.2 x y
    dsimp [ĝ,ᾲ,Ŵ];ring
  map_smul' k a := by
    apply Á;apply Á
    funext x y
    change c.ĝ (k•a.1) (k•a.2) x y=k*c.ĝ a.1 a.2 x y
    dsimp [ĝ,ᾲ,Ŵ];ring
lemma ϯ (u : ċ G) (g : Ĺ G) (x : G) :
    c.ĝ u g ĉ (base x)=g.1 x := by
  simp [ĝ,ᾲ,ĉ,base,prod,Ŵ,u.1.2.1,show g.1 1=0 from g.2,c.𝖉]
lemma ℆ (u : ċ G) (g : Ĺ G) (x : G) :
    c.ĝ u g (base x) ĉ=g.1 x := by
  simp [ĝ,ᾲ,ĉ,base,prod,Ŵ,u.1.2.2,show g.1 1=0 from g.2,c.𝖈]
lemma ἴ (u : ċ G) (g : Ĺ G) (x y : G) :
    c.ĝ u g (base x) (base y)=u.1.1 x y+c.1 x y*g.1 (x*y) := by
  simp [ĝ,ᾲ,base,prod,Ŵ]
lemma ῧ : ç (c.ᾦ) := by
  rintro ⟨u,g⟩ ⟨v,h⟩ d
  have b (x y : G×Ú) : c.ĝ u g x y=c.ĝ v h x y :=
    Å (λ a => a.1.1 x y) d
  have f : g=h := by
    apply Á
    funext x
    exact (c.ϯ u g x).symm.trans ((b ĉ (base x)).trans (c.ϯ v h x))
  subst h
  apply Å (λ a =>(a,g))
  apply Á;apply Á
  funext x y
  let e := b (base x) (base y)
  rwa [c.ἴ,c.ἴ,add_left_inj] at e
lemma 𝒯 : 𝕳 (c.ᾦ)=𝕴 (c.὜) := by
  ext v
  constructor
  · rintro ⟨⟨u,g⟩,rfl⟩
    apply Ğ
    · apply Á;funext x
      change c.ĝ u g (base x) ĉ+c.ĝ u g ĉ (base x)=0
      rw [c.℆,c.ϯ,ü]
    · change c.ĝ u g ĉ ĉ=0
      simp [ĝ,ᾲ,ĉ,prod,Ŵ,c.𝖉,show g.1 1=0 from g.2,u.1.2.1]
  · intro h
    let e : ī v.1.1=0 := Å (λ a =>a.1.1) h
    let d : ű v.1.1=0 := Å Prod.snd (show c.὜ v=0 from h)
    let ⟨_,hu,he⟩ := c.Ὸ (c.ἃ v) (c.ἠ v)
    rw [e,d] at he
    let b (x y : G×Ú) : c.γ v.1.1 x y=c.ϱ v.1.1 x.1 y.1 := by
      simpa [Ō] using ð (ð he x) y
    let u : ċ G := ⟨⟨c.ϱ v.1.1,hu⟩,by
      funext x y z
      let h := (c.Ο v.1.1 (base x) (base y) (base z)).trans (ð (ð (ð v.2 (base x)) (base y)) (base z))
      change c.὾ (c.γ v.1.1) (base x) (base y) (base z)=0 at h
      change Ὥ (c.ϱ v.1.1) x y z=0
      simpa [὾,b,base,prod,Ὥ] using h⟩
    refine ⟨(u,(⟨λ x=>v.1.1 ĉ (base x),v.1.2.2 _⟩)),?_⟩
    apply Á;apply Á;funext x y
    change c.ϱ v.1.1 x.1 y.1 + c.ᾲ (ϐ v.1.1) x y = v.1.1 x y
    let f := b x y
    dsimp [γ] at f
    grind
lemma ᾳ [Í G] :
    finrank Ú (ċ c.û) = finrank Ú (ċ G) +
      finrank Ú (Ĺ G) + finrank Ú (𝕴 (ÿ c)) := by
  let h := Ï (c.὜)
  rw [c.𝔎,←c.𝒯,Ø c.ῧ,Module.finrank_prod] at h
  omega
end ó
section
variable (G : Type*) [È G]
def ý : Ĺ G →ₗ[Ú] ċ G :=
  (𝕃 G).codRestrict _ (λ g=>by
    funext x y z
    change (g.1 z+g.1 (y*z)+g.1 y)+(g.1 z+g.1 ((x*y)*z)+g.1 (x*y))+
      (g.1 (y*z)+g.1 (x*(y*z))+g.1 x)+(g.1 y+g.1 (x*y)+g.1 x)=0
    rw [mul_assoc]
    ring_nf ; simp [ŷ])
abbrev ϕ := (ċ G) ⧸ 𝕳 (ý G)
abbrev Ἥ := finrank Ú (ϕ G)
def ℅ : (𝕴 (ý G)) ≃ₗ[Ú] (ï G) where
  toFun g := ⟨g.1.1,λ x y=>by
    let h := Å (λ a =>a.1.1 x y) g.2
    change g.1.1 y+g.1.1 (x*y)+g.1.1 x=0 at h
    linear_combination h-(ü (g.1.1 y))-(ü (g.1.1 x))⟩
  invFun a := ⟨⟨a.1,by change a.1 1=0; simpa using a.2 1 1⟩,by
    apply Á;apply Á;funext x y
    change a.1 y+a.1 (x*y)+a.1 x=0
    rw [a.2];ring_nf ; simp [ŷ]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma Ἃ [Í G] :
    Ἥ G + finrank Ú (Ĺ G) = finrank Ú (ċ G)+𝓤 G := by
  let a := (𝕳 (ý G)).finrank_quotient_add_finrank
  let b := Ï (ý G)
  rw [(℅ G).finrank_eq] at b
  change finrank Ú (ϕ G) + finrank Ú (𝕳 (ý G)) = finrank Ú (ċ G) at a
  change finrank Ú (ϕ G)+_=_+finrank Ú (ï G)
  omega
lemma Θ [Í G] : finrank Ú (Ĺ G)+1=card G := by
  let _ := Ć G
  let f : (G→Ú) →ₗ[Ú] Ú := LinearMap.proj (1:G)
  let b : 𝕲 f := λ x=>⟨λ _=>x,rfl⟩
  let a : 𝕴 f=Ĺ G := rfl
  let h := Ï f
  rw [a,ã b,ℷ,ἂ,Ł] at h
  rw [í]
  exact (𝕗 ..).trans h
variable {G} (c : ó G)
def ἢ : ï G →ₗ[Ú] ï c.û where
  toFun a := ⟨λ x=>a.1 x.1,λ x y=>a.2 x.1 y.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ᾓ : Prop := ∀a : ï c.û,a.1 ĉ=0
lemma 𝓣 (i : ᾓ c) : 𝓤 c.û=𝓤 G :=
  (LinearEquiv.ofBijective (ἢ c) ⟨(show ç (ἢ c) by
      intro a b h;apply Á;funext x
      exact Å (λ f =>f.1 (base x)) h),(show 𝕲 (ἢ c) by
      intro a
      let e (x : G) (j : Ú) : a.1 ((x,j) : G×Ú)=a.1 (base x) := by
        rcases bit_cases j with rfl|rfl
        · rfl
        · have h := a.2 (ĉ : c.û) (base x)
          let g : c.prod ĉ (base x)=(x,1) := by simp [prod,ĉ,base,c.𝖉]
          change a.1 (c.prod ĉ (base x))=_ at h
          rwa [g,i,Ľ] at h
      let d (x y : G) : a.1 (base (x*y))=a.1 (base x)+a.1 (base y) := by
        let h := a.2 (base x) (base y)
        change a.1 (c.prod (base x) (base y))=_ at h
        simpa [base,prod,Ľ,e] using h
      refine ⟨⟨λ x=>a.1 (base x),d⟩,?_⟩
      apply Á;funext x
      exact (e x.1 x.2).symm)⟩).finrank_eq.symm
end
section
abbrev ᾀ (d : ℕ) := (Σ i : Ù d, Ù i.1) ⊕ Ù d
abbrev P (d s : ℕ) := ᾀ d → V s
variable {d s : ℕ}
def row : ᾀ d → Ù d := ῗ Sigma.fst id
def col : ᾀ d → Ù d :=
  ῗ (λ h => ⟨h.2.1, h.2.isLt.trans h.1.isLt⟩) id
def Ō (a : P d s) : V d →+ V d →+ V s where
  toFun x :=
    { toFun := λ y => ∑ l, (x (row l) * y (col l)) • a l
      map_zero' := by simp
      map_add' := by
        intro y z
        simp [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib] }
  map_zero' := by ext y; simp
  map_add' := by
    intro x y
    ext z
    simp [add_mul, add_smul, Finset.sum_add_distrib]
end
section
variable {d s : ℕ}
lemma 𝕁 (a b : P d s) : Ō (a+b) = Ō a + Ō b := by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  change (∑ l, (x (row l) * y (col l)) • (a l+b l)) =
    (∑ l, (x (row l) * y (col l)) • a l) + ∑ l, (x (row l) * y (col l)) • b l
  simp [smul_add,Finset.sum_add_distrib]
lemma ō (v : V s) : v+v = 0 := by
  ext i
  exact (show ∀ z : ZMod 2, z+z = 0 by decide) (v i)
end
section
variable {d s : ℕ}
def bit (i : Ù d) : V d := Pi.single i 1
lemma Χ (a : P d s) (l : ᾀ d) :
    Ō a (bit (row l)) (bit (col l)) = a l := by
  change (∑ k, (bit (row l) (row k) * bit (col l) (col k)) • a k) = a l
  rw [Fintype.sum_eq_single l]
  · simp [bit]
  · intro k f
    by_cases e : row k = row l
    · have b : col k ≠ col l := λ b => f ((show ç (λ l => (row l,col l)) by
        rintro (⟨i,j⟩|i) (⟨k,n⟩|k) h
        · obtain rfl : i = k := Å Prod.fst h
          obtain rfl : j = n := Fin.ext (Å (λ p => (p.2 : Ù d).1) h)
          rfl
        · have m : i = k := Å Prod.fst h
          let g : j.1 = k.1 := Å (λ p => (p.2 : Ù d).1) h
          let q := j.isLt
          subst k
          omega
        · have m : i = k := Å Prod.fst h
          let g : i.1 = n.1 := Å (λ p => (p.2 : Ù d).1) h
          let o := n.isLt
          subst i
          omega
        · obtain rfl : i = k := Å Prod.fst h
          rfl) <| Ğ e b)
      simp [bit,ᾃ,b]
    · simp [bit,ᾃ,e]
lemma ῍ (a : P d s) (i j : Ù d) (h : i < j) :
    Ō a (bit i) (bit j) = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  by_cases f : row l = i
  · have e : col l ≠ j := by
      intro e
      let b := (show col l ≤ row l by
          rcases l with ⟨i,j⟩|i
          · exact j.isLt.le
          · exact le_rfl)
      rw [f,e] at b
      exact h.not_ge b
    simp [bit,ᾃ,e]
  · simp [bit,ᾃ,f]
end
section
variable {G : Type*} [È G] (c : ó G)
def ů : (ï G) →ₗ[Ú] (𝒳 G ⧸ ë G) :=
  (ÿ c).comp (LinearMap.inl Ú _ _)
abbrev ᾘ := 𝕴 (ů c)
def ώ : 𝕴 (ÿ c) →ₗ[Ú] Ú :=
  (LinearMap.snd Ú _ _).comp (𝕴 (ÿ c)).subtype
def epsilon := finrank Ú (𝕳 (ώ c))
lemma 𝒨 : epsilon c ≤ 1 :=
  (𝕩 (𝕳 (ώ c))).trans_eq (ἂ ..)
def 𝕉 : ᾘ c ≃ₗ[Ú] (𝕴 (ώ c)) where
  toFun a := ⟨⟨(a.1,0),a.2⟩,rfl⟩
  invFun p := ⟨p.1.1.1,by
    let b := p.2
    change ÿ c (p.1.1.1,0)=0
    rw [←b];exact p.1.2⟩
  left_inv _ := rfl
  right_inv p := by
    apply Á;apply Á
    exact Ğ rfl (show p.1.1.2=0 from p.2).symm
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
lemma Ὴ [Í G] :
    finrank Ú (𝕴 (ÿ c)) =
      finrank Ú (ᾘ c)+epsilon c := by
  let h := Ï (ώ c)
  rw [←(𝕉 c).finrank_eq] at h
  exact h.symm.trans (𝕗 ..)
lemma Ἤ [Í G] (d : ᾓ c) :
    Ἥ c.û+1=Ἥ G+finrank Ú (ᾘ c)+epsilon c ∧
      finrank Ú (𝕳 (ÿ c))+Ἥ c.û=𝓤 G+Ἥ G := by
  let h := (show Ἥ c.û+1 = Ἥ G + finrank Ú (𝕴 (ÿ c)) by
      let b := Ἃ c.û
      let g := Ἃ G
      let f := c.ᾳ
      let a := Θ c.û
      let e := Θ G
      rw [c.ῒ] at a
      rw [𝓣 c d] at b
      omega)
  let h' := (show finrank Ú (𝕳 (ÿ c)) +
      finrank Ú (𝕴 (ÿ c)) =
      finrank Ú (ï G)+1 by
      let H := Ï (ÿ c)
      rw [Module.finrank_prod,ἂ] at H
      exact H)
  refine ⟨by rw [h,Ὴ,ι],?_⟩
  change _=finrank Ú (ï G)+Ἥ G
  omega
end
section
variable {G H J : Type*} [È G] [È H] [È J]
def 𝓦 (f : H→*G) : 𝒳 G →ₗ[Ú] 𝒳 H where
  toFun θ x y z := θ (f x) (f y) (f z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ℧ (f : H→*G) : ϭ G →ₗ[Ú] ϭ H where
  toFun u := ⟨λ x y=>u.1 (f x) (f y),⟨λ x=>by change u.1 (f 1) (f x)=0;rw [ἀ]; exact u.2.1 _, λ y=>by change u.1 (f y) (f 1)=0;rw [ἀ];exact u.2.2 _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ĕ (f : H→*G) : (𝒳 G ⧸ ë G) →ₗ[Ú] (𝒳 H ⧸ ë H) :=
  (ë G).mapQ (ë H) (𝓦 f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨℧ f u,?_⟩
    funext x y z
    change u.1 (f y) (f z) + u.1 (f (x*y)) (f z)+u.1 (f x) (f (y*z))+u.1 (f x) (f y)=_
    simp [ď];rfl)
lemma ῌ (f : H→*G) (g : J→*H) : ĕ (f.comp g)=(ĕ g).comp (ĕ f) := by
  apply ℶ
  intro θ
  induction θ using đ with
  | _ θ => rfl
lemma Ϡ (c : ó G) :
    𝕳 (ÿ c) = 𝕴 (ĕ c.Č) := by
  ext v
  induction v using đ with
  | _ θ =>
    let b : 𝕷 (p:=ë G) θ ∈ 𝕴 (ĕ c.Č) ↔ c.Ὢ θ := by
      change 𝕷 (p:=ë c.û) (𝓦 c.Č θ)=0 ↔ _
      rw [Î]
      constructor
      · rintro ⟨F,h⟩
        exact ⟨F.1,F.2,λ x y z => ð (ð (ð h x) y) z⟩
      · rintro ⟨F,f,h⟩
        exact ⟨⟨F,f⟩,funext (λ x=>funext (λ y=>funext (λ z=>h x y z)))⟩
    rw [b]
    apply Iff.symm
    by_cases i : 𝔫 θ
    · exact ⅂ c i
    · apply iff_of_false
      · rintro ⟨F,f,j⟩
        let e (g:G×Ú) : F (1,0) g=0 := f.1 _
        let d (g:G×Ú) : F g (1,0)=0 := f.2 _
        apply i
        refine ⟨λ x y=>?_,λ x y=>?_,λ x y=>?_⟩
        · have h := (j Ű (base x) (base y)).symm
          simpa [὾,prod,Ű,base,c.𝖉,e,ü] using h
        · have h := (j (base x) Ű (base y)).symm
          simpa [὾,prod,Ű,base,c.𝖉,c.𝖈,e,d,ü] using h
        · have h := (j (base x) (base y) Ű).symm
          change θ x y 1=c.὾ F (base x) (base y) Ű at h
          simpa [὾,prod,Ű,base,c.𝖈,d,ü] using h
      · rintro ⟨p,k⟩
        change 𝕷 (p:=ë G) (ἡ c p)=𝕷 θ at k
        let ⟨u,hu⟩ := (œ (ë G)).mp k
        let a (x y z : G) : θ x y z = Ὥ u.1 x y z+p.1.1 x*c.1 y z+p.2*c.ϑ x y z := by
          let h := ð (ð (ð hu x) y) z
          change Ὥ u.1 x y z=p.1.1 x*c.1 y z+p.2*c.ϑ x y z-θ x y z at h
          grind
        let l : p.1.1 1=0 := by simpa using p.1.2 1 1
        apply i
        refine ⟨λ x y=>?_,λ x y=>?_,λ x y=>?_⟩ <;>
          rw [a] <;> simp [Ὥ,ϑ,c.𝖈,c.𝖉,l,u.2.1,u.2.2,ü]
end
section
variable {A : Type*} [Ś A]
def ⅊ (θ : 𝒳 A) (x y z : A) : Ú :=
  θ x y z+θ x z y+θ y x z+θ y z x+θ z x y+θ z y x
lemma ℇ (u : 𝒴 A) (x y z : A) : ⅊ (Ὥ u) x y z=0 := by
  simp [⅊,Ὥ,mul_comm y x,mul_comm z x,mul_comm z y]
  ring_nf ; simp [ŷ]
def ᾗ {X : Type*} (a : 𝕜 X) (u : 𝒴 X) (x y z : X) : Ú := a x*u y z
variable {Y : Type*} [È Y]
end
section
variable {E G : Type*} [È E] [È G]
lemma Ϯ (F : E →* G) (l : 𝕲 F)
    (j : F.ker ≤ 𝕹 E) (o : card F.ker=2) :
    ∃ c : ó G, ∃ e : E ≃* c.û, ∀ x, c.Č (e x)=F x := by
  let i : ù Ú ≃* F.ker := mulEquivOfPrimeCardEq
    (by change card (ZMod 2) = 2; simp) o
  let k (b : Ú) : E := i (.ofAdd b)
  let D : k 0=1 := Å ú i.map_one
  let m (b d : Ú) : k (b+d)=k b*k d := Å ú (i.map_mul (.ofAdd b) (.ofAdd d))
  let B : ç k := λ _ _ e => Å toAdd (i.injective (Á e))
  let C (x : E) (b : Ú) : x*k b=k b*x := Ñ (j (i (.ofAdd b)).2) x
  let s (x : G) : E := if x=1 then 1 else (l x).choose
  let r : s 1=1 := if_pos rfl
  let q (x : G) : F (s x)=x := by
    by_cases H : x=1
    · subst x; rw [r,F.map_one]
    · simpa [s,H] using (l x).choose_spec
  let X (x : G) (b : Ú) := k b * s x
  let t (x : G) (b : Ú) : F (X x b)=x := by
    rw [F.map_mul,(show F (k b)=1 from (i (.ofAdd b)).2),q,one_mul]
  let p (x : G) : ç (X x) := λ _ _ e => B (mul_right_cancel e)
  let w (u : E) : ∃ b, X (F u) b=u := by
    let n : F.ker := ⟨u*(s (F u))⁻¹,by change F (_*_)=1; rw [F.map_mul,F.map_inv,q,Ů]⟩
    refine ⟨(i.symm n).toAdd,?_⟩
    change (i (i.symm n) : E)*s (F u)=u
    rw [i.apply_symm_apply]
    exact ℉ u _
  let prod (x y : G) : ∃ b, X (x*y) b=s x*s y := by
    let ⟨b,hb⟩ := w (s x*s y)
    rw [F.map_mul,q,q] at hb
    exact ⟨b,hb⟩
  let f (x y : G) := (prod x y).choose
  let g (x y : G) : X (x*y) (f x y)=s x*s y := (prod x y).choose_spec
  let A (x y : G) (b d : Ú) : X x b * X y d=X (x*y) (b+d+f x y) := by
    change (k b*s x)*(k d*s y)=k (b+d+f x y)*s (x*y)
    rw [m,m,mul_assoc (k b*k d) (k (f x y)),← show X (x*y) (f x y)=k (f x y)*s (x*y) from rfl,g,mul_assoc (k b) (s x),←mul_assoc (s x),C,mul_assoc,mul_assoc]
  let a (x : G) : X x 0=s x := by change k 0*s x=_;rw [D,one_mul]
  let c : ó G := {
    val := f
    𝖉 := λ x => p x (by simpa [one_mul,r,a] using (g 1 x))
    𝖈 := λ x => p x (by simpa [mul_one,r,a] using (g x 1))
    𝖊 := λ x y z => by
      let eq := mul_assoc (X x 0) (X y 0) (X z 0)
      simp [A,mul_assoc] at eq
      dsimp [Ὥ]
      linear_combination (norm := (ring_nf ; simp [ŷ])) (p _ eq)
  }
  let v : c.û →* E := {
    toFun := λ z => X z.1 z.2
    map_one' := (a 1).trans r
    map_mul' := λ x y => (A _ _ _ _).symm
  }
  let e := ℏ v (by
    constructor
    · rintro ⟨x,b⟩ ⟨y,d⟩ h
      have I := (t x b).symm.trans ((Å F h).trans (t y d))
      subst y
      exact Ğ rfl (p x h)
    · intro u
      let ⟨b,hb⟩ := w u
      exact ⟨((F u,b) : G×Ú),hb⟩)
  refine ⟨c,e.symm,λ x => ?_⟩
  obtain ⟨u,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact (t u.1 u.2).symm
end
section
variable {E G H : Type*} [È E] [È G] [È H]
def Ϗ (f : E→*G) : ċ G →ₗ[Ú] ċ E where
  toFun u := ⟨℧ f u.1,by
    funext x y z
    let h := ð (ð (ð u.2 (f x)) (f y)) (f z)
    change Ὥ u.1.1 (f x) (f y) (f z)=0 at h
    change u.1.1 (f y) (f z)+u.1.1 (f (x*y)) (f z)+u.1.1 (f x) (f (y*z))+u.1.1 (f x) (f y)=0
    simpa [ď,Ὥ] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def 𝔘 (i : E≃*G) : ċ G ≃ₗ[Ú] ċ E :=
  LinearEquiv.ofLinearMap (Ϗ (𝕼 i)) (Ϗ i.symm.toMonoidHom)
    (by apply ℶ; intro a;apply Á;apply Á;funext x y
        change a.1.1 (i.symm (i x)) (i.symm (i y))=a.1.1 x y
        rw [i.symm_apply_apply,i.symm_apply_apply])
    (by apply ℶ; intro a;apply Á;apply Á;funext x y
        change a.1.1 (i (i.symm x)) (i (i.symm y))=a.1.1 x y
        rw [i.apply_symm_apply,i.apply_symm_apply])
lemma ℼ (i : E≃*G) : 𝓤 E=𝓤 G := (ᾤ i).finrank_eq.symm
lemma 𝓢 [Í E] [Í G] (i : E≃*G) : Ἥ E=Ἥ G := by
  let b := Ἃ E
  let e := Ἃ G
  let a := Θ E
  let d := Θ G
  rw [Ą i.toEquiv] at a
  rw [ℼ i,←(𝔘 i).finrank_eq] at b
  omega
lemma ὞ (i : E≃*G) : ç (ĕ (𝕼 i)) := by
  let inv : Function.LeftInverse (ĕ i.symm.toMonoidHom) (ĕ (𝕼 i)) := by
    intro x
    induction x using đ with
    | _ x =>
      apply Å (𝕷 (p:=ë G))
      funext a b c
      change x (i (i.symm a)) (i (i.symm b)) (i (i.symm c))=x a b c
      rw [i.apply_symm_apply,i.apply_symm_apply,i.apply_symm_apply]
  exact inv.injective
lemma ℛ [Í E] [Í G] (f : E→*G) (hf : 𝕲 f)
    (central : f.ker ≤ 𝕹 E) (hc : card f.ker=2) (hΦ : f.ker ≤ 𝕸 E) :
    finrank Ú (𝕴 (ĕ f)) + Ἥ E = 𝓤 G+Ἥ G ∧ 𝓤 E=𝓤 G := by
  obtain ⟨c,⟨i,hi⟩⟩ := Ϯ f hf central hc
  let heq : c.Č.comp i.toMonoidHom=f := Ī hi
  let hbit : (ĉ:c.û) ∈ 𝕸 c.û := by
    let ⟨u,hu⟩ := i.surjective (ĉ:c.û)
    let hmem : i u∈𝕸 c.û := ᾶ (φ:=i.toMonoidHom) i.surjective (hΦ (by
      rw [MonoidHom.mem_ker,←hi u,hu];rfl))
    rwa [hu] at hmem
  let hz := (let h := hbit; show ᾓ c by
      intro a
      let f : c.û →* ù Ú := {
        toFun := λ x=>ofAdd (a.1 x)
        map_one' := by change a.1 1=0; simpa using a.2 1 1
        map_mul' := λ x y=>a.2 x y }
      let hle : À c.û ≤ f.ker := by
        apply (Ã _).mpr
        rintro _ ⟨x,rfl⟩
        change a.1 (x*x)=0
        rw [a.2,ü]
      exact hle (ϵ h))
  refine ⟨?_,(ℼ i).trans (𝓣 c hz)⟩
  rw [𝓢 i,←heq,ῌ,å,Û (὞ i),Submodule.comap_bot]
  rw [show (ĕ c.Č).ker = 𝕴 (ĕ c.Č) from rfl, ←Ϡ c]
  exact (Ἤ c hz).2
end
section
variable {E G : Type*} [È E] [È G]
def õ (f : E→*G) : ϕ G →ₗ[Ú] ϕ E :=
  (𝕳 (ý G)).mapQ (𝕳 (ý E)) (Ϗ f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨⟨λ x=>u.1 (f x),by change u.1 (f 1)=0;rw [ἀ];exact u.2⟩,?_⟩
    apply Á;apply Á
    funext x y
    change u.1 (f y)+u.1 (f (x*y))+u.1 (f x)=u.1 (f y)+u.1 (f x*f y)+u.1 (f x)
    rw [ď])
def 𝕄 (a : ï G) : ċ G →ₗ[Ú] 𝒳 G where
  toFun u := ᾗ a.1 u.1.1
  map_add' u v := by funext x y z;change a.1 x*(u.1.1 y z+v.1.1 y z)=_;rw [mul_add];rfl
  map_smul' k u := by funext x y z;change a.1 x*(k*u.1.1 y z)=k*(a.1 x*u.1.1 y z);ring
def č (a : ï G) : ϕ G →ₗ[Ú] (𝒳 G ⧸ ë G) :=
  (𝕳 (ý G)).mapQ (ë G) (𝕄 a) (by
    rintro _ ⟨t,rfl⟩
    let d : a.1 1=0 := by simpa using a.2 1 1
    let b : t.1 1=0 := t.2
    let u (x y : G) : Ú := a.1 x*t.1 y
    refine ⟨⟨u,⟨λ x=>by simp [u,d],λ x=>by simp [u,b]⟩⟩,?_⟩
    funext x y z
    change Ὥ u x y z=a.1 x*(t.1 z+t.1 (y*z)+t.1 y)
    dsimp [Ὥ,u]
    rw [a.2]
    ring_nf ; simp [ŷ])
lemma Ἲ (f : E→*G) (a : ï G) (v : ϕ G) :
    ĕ f (č a v) = č (Ĥ f a) (õ f v) := by
  induction v using đ with
  | _ u => rfl
lemma Ż (c : ó G) (a : ï G) :
    č a (𝕷 (⟨⟨c.1,⟨c.𝖉,c.𝖈⟩⟩,
      funext λ x=>funext λ y=>funext λ z=>c.𝖊 x y z⟩ : ċ G)) = ů c a := by
  apply Å (𝕷 (p:=ë G))
  funext x y z
  change a.1 x*c.1 y z = a.1 x*c.1 y z+0*_
  simp
end
section
variable {G : Type*} [È G] (c : ó G)
def ě : ϕ G := 𝕷 (⟨⟨c.1,⟨c.𝖉,c.𝖈⟩⟩,
      funext λ x=>funext λ y=>funext λ z=>c.𝖊 x y z⟩ : ċ G)
lemma ᾒ (h : ě c≠0) : ᾓ c := by
  intro a
  by_contra hn
  let b (x : G) (i : Ú) : a.1 ((x,i) : G×Ú)=a.1 (base x)+i := by
    rcases bit_cases i with rfl|rfl
    · simp [base]
    · have e : c.prod (base x) ĉ=(x,1) := by simp [prod,ĉ,base,c.𝖈]
      let b := a.2 (base x) ĉ
      change a.1 (c.prod (base x) ĉ)=_ at b
      rwa [e,((bit_cases _).resolve_left hn)] at b
  apply h
  apply (Î _).mpr
  refine ⟨(⟨λ x=>a.1 (base x),by
    change a.1 (1:c.û)=0
    simpa using a.2 1 1⟩),?_⟩
  apply Á;apply Á;funext x y
  let d := a.2 (base x) (base y)
  change a.1 (c.prod (base x) (base y))=a.1 (base x)+a.1 (base y) at d
  change a.1 ((x*y,0+0+c.1 x y) : G×Ú)=a.1 (base x)+a.1 (base y) at d
  rw [Ľ,Ľ,b] at d
  change a.1 (base y)+a.1 (base (x*y))+a.1 (base x)=c.1 x y
  grind
def ŕ : 𝒳 G ⧸ ë G := (ë G).mkQ c.ϑ
lemma Ἧ (a : ï G) (e : Ú) :
    ÿ c (a,e)=ů c a+e • ŕ c := by
  change (ë G).mkQ _ = (ë G).mkQ _+e • (ë G).mkQ _
  rw [←map_smul,←map_add]
  congr 1
  funext x y z
  change a.1 x*c.1 y z+e*c.ϑ x y z=(a.1 x*c.1 y z+0*c.ϑ x y z)+e*c.ϑ x y z
  simp
lemma ℰ :
    epsilon c=1 ↔ ŕ c ∈ 𝕳 (ů c) := by
  let b : 𝕳 (ώ c)=⊤ ↔ (1:Ú) ∈ 𝕳 (ώ c) := by
    constructor
    · intro h;rw [h];trivial
    · intro h;apply 𝔸;intro x _
      rcases bit_cases x with rfl|rfl
      · exact Submodule.zero_mem _
      · exact h
  let d : epsilon c=1 ↔ 𝕳 (ώ c)=⊤ := by
    constructor
    · intro h;exact Submodule.eq_top_of_finrank_eq (h.trans (ἂ ..).symm)
    · intro h;rw [epsilon,h,ℷ,ἂ]
  rw [d,b]
  constructor
  · rintro ⟨p,g⟩
    let i : p.1.2=1 := g
    refine ⟨p.1.1,?_⟩
    let e : ÿ c (p.1.1,p.1.2)=0 := p.2
    rw [Ἧ,i,ℌ] at e
    let f : ŕ c+ŕ c=0 := by rw [←two_smul Ú,ŷ,἟]
    exact add_right_cancel (e.trans f.symm)
  · rintro ⟨a,j⟩
    refine ⟨⟨(a,1),?_⟩,rfl⟩
    change ÿ c (a,1)=0
    rw [Ἧ,ℌ,j,←two_smul Ú,ŷ,἟]
end
section
variable {G : Type*} [È G]
def ó.ϥ (c : ó G) : ċ G :=
  ⟨⟨c.1,c.𝖉,c.𝖈⟩,by funext x y z; exact c.𝖊 x y z⟩
def Ų (z : ċ G) : ó G :=
  ⟨z.1.1,z.1.2.1,z.1.2.2,
    λ x y w => ð (ð (ð z.2 x) y) w⟩
def 𝔕 (c h : ó G) (t : G → Ú)
    (eq : ∀ x y, t y + t (x*y) + t x = c.1 x y - h.1 x y) : c.û ≃* h.û where
  toFun x := (x.1,x.2+t x.1)
  invFun x := (x.1,x.2+t x.1)
  left_inv x := Ğ rfl (by change x.2+t x.1+t x.1=x.2; rw [add_assoc,ü,ğ])
  right_inv x := Ğ rfl (by change x.2+t x.1+t x.1=x.2; rw [add_assoc,ü,ğ])
  map_mul' x y := by
    change ((x.1*y.1,x.2+y.2+c.1 x.1 y.1+t (x.1*y.1)) : G × Ú) =
      (x.1*y.1,(x.2+t x.1)+(y.2+t y.1)+h.1 x.1 y.1)
    congr 1
    linear_combination (norm := (ring_nf ; simp [ŷ])) -(eq x.1 y.1)
def Ġ (x : ϕ G) : ó G :=
  Ų ((Ç (𝕳 (ý G))) x).choose
lemma ἱ (c : ó G) :
    ∃ x : ϕ G, ∃ e : c.û ≃* (Ġ x).û,
      ∀ g : c.û, (Ġ x).Č (e g)=c.Č g := by
  let x : ϕ G := 𝕷 c.ϥ
  let h : (𝕷 c.ϥ : ϕ G) = 𝕷 (((Ç (𝕳 (ý G))) x).choose) :=
    ((Ç (𝕳 (ý G))) x).choose_spec.symm
  let ⟨t,ht⟩ := (œ _).mp h
  let eq (y z : G) : t.1 z + t.1 (y*z) + t.1 y = c.1 y z - (Ġ x).1 y z :=
    Å (λ j => j.1.1 y z) ht
  exact ⟨x,𝔕 c (Ġ x) t.1 eq,λ _ => rfl⟩
end
section
variable {G E : Type*} [È G] [È E]
def Ť (u v w : Ú) := w+u*v+u*w+v*w
lemma 𝒢 :
    ∀ x y z xy yz xyz : Ú,
      Ť y z yz + Ť xy z xyz + Ť x yz xyz + Ť x y xy =
      (y+xy+x)*(z+xyz+xy)+(z+yz+y)*(yz+xyz+x) := by decide
lemma ℘ (u : Ú) : Ť 0 u u=0 ∧ Ť u 0 u=0 :=
  (show ∀u : Ú,Ť 0 u u=0 ∧ Ť u 0 u=0 by decide) u
def 𝔞 (G : Type*) [È G] : ċ G →ₗ[Ú] (𝒳 G ⧸ ë G) where
  toFun u := ŕ (Ų u)
  map_add' u v := by
    change 𝕷 _ = 𝕷 _ + 𝕷 _
    rw [←Submodule.Quotient.mk_add]
    apply (œ _).mpr
    let F (x y : G) := u.1.1 x y * v.1.1 x y
    refine ⟨⟨F,⟨λ y => by simp [F,u.1.2.1],λ x => by simp [F,u.1.2.2]⟩⟩,?_⟩
    funext x y z
    exact (show ∀ a b c d A B C D : Ú, a+b+c+d=0 → A+B+C+D=0 →
    a*A+b*B+c*C+d*D =
      (d+D)*(b+B)+(a+A)*(c+C)-(d*b+a*c + (D*B+A*C)) by
        decide) _ _ _ _ _ _ _ _ ((Ų u).𝖊 x y z) ((Ų v).𝖊 x y z)
  map_smul' k u := by
    change ŕ (Ų (k • u)) = k • ŕ (Ų u)
    rcases bit_cases k with rfl|rfl
    · rw [἟,἟]
      exact ((Î _).mpr) (⟨0,by funext x y z; change (0:Ú)=0*0+0*0;simp⟩)
    · rw [ℌ,ℌ]
def Ι (G : Type*) [È G] : ϕ G →ₗ[Ú] (𝒳 G ⧸ ë G) :=
  (𝕳 (ý G)).liftQ (𝔞 G) (by
    rintro _ ⟨t,rfl⟩
    apply (Î _).mpr
    let F (x y : G) := Ť (t.1 x) (t.1 y) (t.1 (x*y))
    let a : t.1 1=0 := t.2
    refine ⟨⟨F,⟨λ y => by simpa [F,a,one_mul] using (℘ (t.1 y)).1,
      λ x=>by simpa [F,a,mul_one] using (℘ (t.1 x)).2⟩⟩,?_⟩
    funext x y z
    change Ť _ _ _ + Ť _ _ (t.1 ((x*y)*z)) +
      Ť _ _ _ +Ť _ _ _ =
      (t.1 y+t.1 (x*y)+t.1 x)*(t.1 z+t.1 ((x*y)*z)+t.1 (x*y))+
      (t.1 z+t.1 (y*z)+t.1 y)*(t.1 (y*z)+t.1 (x*(y*z))+t.1 x)
    rw [mul_assoc]
    exact 𝒢 ..)
lemma ὣ (c : ó G) : Ι G (ě c)=ŕ c := rfl
lemma 𝓜 (f : E →* G) (u : ϕ G) :
    ĕ f (Ι G u)=Ι E (õ f u) := by
  induction u using đ with
  | _ v =>
    apply Å (𝕷 (p:=ë E))
    funext x y z
    change v.1.1 (f x) (f y)*v.1.1 (f x*f y) (f z)+
      v.1.1 (f y) (f z)*v.1.1 (f x) (f y*f z)=
      v.1.1 (f x) (f y)*v.1.1 (f (x*y)) (f z)+
      v.1.1 (f y) (f z)*v.1.1 (f x) (f (y*z))
    rw [ď,ď]
end
abbrev ᾝ (d : ℕ) := ᾀ d → Ú
def μ {d : ℕ} (u : ᾝ d) : P d 1 := λ l _ => u l
def 𝕇 {d : ℕ} (B : V d →+ V d →+ V 1) : ċ (Ü d) :=
  ⟨⟨λ x y => B x.toAdd y.toAdd 0,
    λ y => by change B 0 y.toAdd 0=0; simp,
    λ x => by change B x.toAdd 0 0=0; simp⟩,by
    funext x y z
    change B y.toAdd z.toAdd 0+B (x.toAdd+y.toAdd) z.toAdd 0+
      B x.toAdd (y.toAdd+z.toAdd) 0+B x.toAdd y.toAdd 0=0
    simp [map_add,AddMonoidHom.add_apply,Pi.add_apply]
    ring_nf ; simp [ŷ]⟩
def Ἴ (d : ℕ) : ᾝ d →ₗ[Ú] ċ (Ü d) where
  toFun u := 𝕇 (Ō (μ u))
  map_add' u v := by
    apply Á;apply Á;funext x y
    change Ō (μ u+μ v) x.toAdd y.toAdd 0=_
    rw [𝕁];rfl
  map_smul' a u := by
    rcases bit_cases a with rfl|rfl
    · simp [map_zero]
      apply Á; apply Á; funext x y
      change Ō (0: P d 1) x.toAdd y.toAdd 0=0
      simp [Ō]
    · simp
def Ϸ (d : ℕ) : ᾝ d →ₗ[Ú] ϕ (Ü d) :=
  (𝕳 (ý (Ü d))).mkQ.comp (Ἴ d)
lemma Ὦ (d : ℕ) : ç (Ϸ d) := by
  apply 𝔦
  apply le_bot_iff.mp
  intro u e
  let ⟨g,hg⟩ := (Î _).mp (show Ϸ d u=0 from e)
  let C (x y : V d) : Ú := Ō (μ u) x y 0
  let eq (x y : V d) : g.1 (.ofAdd y) + g.1 (.ofAdd (x+y)) + g.1 (.ofAdd x)=C x y :=
    Å (λ z : ċ (Ü d) => z.1.1 (.ofAdd x) (.ofAdd y)) hg
  let b (x y : V d) : C x y=C y x := by
    rw [←eq,←eq y x,add_comm y x]
    abel
  let a (x : V d) : C x x=0 := by
    rw [←eq,ō,show g.1 (.ofAdd 0)=0 from g.2,ğ,ü]
  funext l
  rcases l with p | i
  · let k := (Sum.inl p : ᾀ d)
    calc
      u (.inl p) = C (bit (row k)) (bit (col k)) := (ð (Χ (μ u) k) 0).symm
      _ = C (bit (col k)) (bit (row k)) := b _ _
      _ = 0 := ð (῍ (μ u) _ _ p.2.isLt) 0
  · exact (ð (Χ (μ u) (.inr i)) 0).symm.trans (a (bit i))
lemma 𝓇 (a : Ú) : -a = a := by rcases bit_cases a with rfl | rfl <;> decide
def 𝓿 {Q : Type*} [È Q] {k : ℕ} (_ : Ù k → ó Q) := Q × (Ù k → Ú)
instance {Q : Type*} [È Q] {k : ℕ} (c : Ù k → ó Q) : È (𝓿 c) where
  mul x y := (x.1 * y.1, x.2 + y.2 + λ i => (c i).1 x.1 y.1)
  one := (1, 0)
  inv x := (x.1⁻¹, x.2 + λ i => (c i).1 x.1 x.1⁻¹)
  mul_assoc x y z := Ğ (mul_assoc x.1 y.1 z.1) <| funext λ i => by
    let a := (c i).𝖊 x.1 y.1 z.1; dsimp [Ὥ] at a
    change x.2 i + y.2 i + (c i).1 x.1 y.1 + z.2 i + (c i).1 (x.1 * y.1) z.1 =
      x.2 i + (y.2 i + z.2 i + (c i).1 y.1 z.1) + (c i).1 x.1 (y.1 * z.1)
    grind
  one_mul x := Ğ (one_mul x.1) <| funext λ i => by
    change 0 + x.2 i + (c i).1 1 x.1 = x.2 i; rw [(c i).𝖉, Ľ, ğ]
  mul_one x := Ğ (mul_one x.1) <| funext λ i => by
    change x.2 i + 0 + (c i).1 x.1 1 = x.2 i; rw [(c i).𝖈, ğ, ğ]
  inv_mul_cancel x := Ğ (inv_mul_cancel x.1) <| funext λ i => by
    let a := (c i).𝖊 x.1 x.1⁻¹ x.1; dsimp [Ὥ] at a
    rw [Ů, inv_mul_cancel, (c i).𝖉, (c i).𝖈] at a
    change x.2 i + (c i).1 x.1 x.1⁻¹ + x.2 i + (c i).1 x.1⁻¹ x.1 = 0
    grind
instance {Q : Type*} [È Q] [Í Q] {k : ℕ} (c : Ù k → ó Q) : Í (𝓿 c) :=
  inferInstanceAs (Í (Q × (Ù k → Ú)))
lemma Ἡ {Q : Type*} [È Q] (c : ó Q) {a b : c.û}
    (e : a.1 ∈ 𝕹 Q) :
    ⁅a, b⁆ = (((1 : Q), c.1 a.1 b.1 + c.1 b.1 a.1) : c.û) := by
  let w : c.û := (1, c.1 a.1 b.1 + c.1 b.1 a.1)
  let d : a * b = w * (b * a) := Ğ
    (by change a.1 * b.1 = 1 * (b.1 * a.1); rw [one_mul, (Ñ e b.1).symm])
    (by change a.2 + b.2 + c.1 a.1 b.1 = (c.1 a.1 b.1 + c.1 b.1 a.1) + (b.2 + a.2 + c.1 b.1 a.1) + c.1 1 (b.1 * a.1)
        rw [c.𝖉]; linear_combination (norm := (ring_nf ; simp [ŷ])))
  rw [ū, d, ← mul_assoc w b a, mul_assoc (w * b), Ů, mul_one, ĥ]
lemma ϲ {d : ℕ} {Q : Type} [È Q] [Í Q]
    (π : 𝓭 (Ù d) →* Q) (hπ : 𝕲 π)
    (l : ö Q ≤ 𝕹 Q) :
    Ἥ Q ≤ d * (d + 1) / 2 + ω Q := by
  let hJac (z : ċ Q) : Ĳ Q := by
    let c := Ų z
    let B (q : Q) : c.û := base q
    let mkT (q : Q) (b : Ú) : c.û := (q, b)
    let f : ö Q →* (Q →* Ἵ) := {
      toFun u := {
        toFun v := ofAdd (c.1 u.1 v + c.1 v u.1)
        map_one' := by change ofAdd (c.1 u.1 1 + c.1 1 u.1) = ofAdd 0; rw [c.𝖈, c.𝖉, ğ]
        map_mul' x y := by
          let hu := Ñ (l u.2)
          let h1 := c.𝖊 u.1 x y; have h2 := c.𝖊 x u.1 y; have h3 := c.𝖊 x y u.1
          dsimp [Ὥ] at h1 h2 h3; rw [hu x] at h2; rw [hu y] at h3
          change ofAdd _ = ofAdd (_ + _); congr 1
          linear_combination (norm := (ring_nf; simp [ŷ]; ring_nf; simp [ŷ])) h1 + h2 + h3 }
      map_one' := by ext v; change ofAdd (c.1 1 v + c.1 v 1) = ofAdd 0; rw [c.𝖉, c.𝖈, ğ]
      map_mul' u w := by
        ext v
        let hu := Ñ (l u.2)
        let hw := Ñ (l w.2)
        let h1 := c.𝖊 u.1 w.1 v; have h2 := c.𝖊 u.1 v w.1; have h3 := c.𝖊 v u.1 w.1
        dsimp [Ὥ] at h1 h2 h3; rw [hw v] at h2; rw [hu v] at h3
        apply Ĩ
        change c.1 (u.1 * w.1) v + c.1 v (u.1 * w.1) = (c.1 u.1 v + c.1 v u.1) + (c.1 w.1 v + c.1 v w.1)
        linear_combination (norm := (ring_nf; simp [ŷ])) h1 + h2 + h3 }
    refine ⟨f, λ x y w => ?_⟩
    let htc : ὔ c.û := λ a b e => by
      rw [Ἡ c (l (by change c.Č ⁅a, b⁆ ∈ ö Q; rw [Ĉ]; exact ľ trivial trivial))]
      exact c.Ϭ rfl
    let hp (a b : Q) : ⁅B a, B b⁆.1 = ⁅a, b⁆ := by
      change c.Č ⁅B a, B b⁆ = _; rw [Ĉ]; rfl
    let I (a b e : Q) : ⁅⁅B a, B b⁆, B e⁆ = mkT 1 (c.1 ⁅a, b⁆ e + c.1 e ⁅a, b⁆) := by
      let h := Ἡ c (b := B e) (by rw [hp]; exact l (æ a b).2)
      rwa [hp] at h
    let htr := (let H := htc; let x := (B x); let y := (B y); let z := (B w); show ⁅⁅y,z⁆,x⁆ = ⁅⁅x,z⁆,y⁆ * ⁅⁅x,y⁆,z⁆⁻¹ by
        let hc := (show ⁅⁅x,y⁆,z⁆ * ⁅⁅z,x⁆,y⁆ * ⁅⁅y,z⁆,x⁆ = 1 by
            let h := conj_commutatorElement_left_commutatorElement_mul y x z
            rw [ἒ H y x z, ἒ H z y x, ἒ H x z y] at h
            let hg : y*⁅⁅x,y⁆,z⁆*y⁻¹ * (z*⁅⁅y,z⁆,x⁆*z⁻¹) * (x*⁅⁅z,x⁆,y⁆*x⁻¹) = 1 := by
              simpa [mul_assoc] using h
            rw [Ἳ y (H x y z),Ἳ z (H y z x),Ἳ x (H z x y)] at hg
            simpa [mul_assoc, (Ñ (H y z x) ⁅⁅z,x⁆,y⁆)] using hg)
        rw [𝓺 H x z y] at hc
        exact (eq_inv_of_mul_eq_one_right hc).trans (by simp))
    rw [I, I, I] at htr
    let hinv (b : Ú) : (mkT 1 b)⁻¹ = mkT 1 b :=
      inv_eq_of_mul_eq_one_right (Ğ (mul_one 1) (by change b + b + c.1 1 1 = 0; rw [c.𝖉, ğ, ü]))
    rw [hinv] at htr
    let J := Å Prod.snd htr
    change c.1 ⁅y, w⁆ x + c.1 x ⁅y, w⁆ = (c.1 ⁅x, w⁆ y + c.1 y ⁅x, w⁆) + (c.1 ⁅x, y⁆ w + c.1 w ⁅x, y⁆) + c.1 1 1 at J
    rw [c.𝖉, ğ] at J
    apply Ĩ
    change c.1 ⁅y, w⁆ x + c.1 x ⁅y, w⁆ = (c.1 ⁅x, w⁆ y + c.1 y ⁅x, w⁆) + -(c.1 ⁅x, y⁆ w + c.1 w ⁅x, y⁆)
    rw [𝓇, J]
  let Φ0 : ċ Q →ₗ[Ú] Į (Ĳ Q) := {
    toFun z := 𝕡 (hJac z)
    map_add' z1 z2 := ἶ <| Á <| by
      ext u v; apply Ĩ
      change (z1.1.1 u.1 v + z2.1.1 u.1 v) + (z1.1.1 v u.1 + z2.1.1 v u.1) =
        (z1.1.1 u.1 v + z1.1.1 v u.1) + (z2.1.1 u.1 v + z2.1.1 v u.1); ring
    map_smul' k z := by
      rcases bit_cases k with rfl | rfl
      · exact ἶ <| Á <| by
          ext u v; rw [἟, RingHom.id_apply, ἟]
          change ofAdd ((0 : Ú) + 0) = 1; simp
      · rw [ℌ, RingHom.id_apply, ℌ] }
  let hvan : 𝕳 (ý Q) ≤ 𝕴 Φ0 := by
    rintro _ ⟨t, rfl⟩
    apply ἶ; apply Á; ext u v
    change ofAdd ((t.1 v + t.1 (u.1 * v) + t.1 u.1) + (t.1 u.1 + t.1 (v * u.1) + t.1 v)) = ofAdd 0
    rw [(Ñ (l u.2) v).symm]; congr 1
    linear_combination (norm := (ring_nf ; simp [ŷ]))
  let Φ : ϕ Q →ₗ[Ú] Į (Ĳ Q) := Submodule.liftQ _ Φ0 hvan
  let hrn := Ï Φ
  let hrng : finrank Ú (𝕳 Φ) ≤ ω Q := 𝕩 _
  suffices hker : finrank Ú (𝕴 Φ) ≤ d * (d + 1) / 2 by
    change finrank Ú (ϕ Q) ≤ _; omega
  let k := finrank Ú (𝕴 Φ)
  let B := ℐ Ú (𝕴 Φ)
  let c (i : Ù k) : ó Q := Ġ (B i).1
  let I (i : Ù k) : (𝕷 (c i).ϥ : ϕ Q) = (B i).1 :=
    (Ç _ (B i).1).choose_spec
  let U (i : Ù k) (u : ö Q) (v : Q) : (c i).1 u.1 v + (c i).1 v u.1 = 0 := by
    let hBi : Φ (B i).1 = 0 := (B i).2
    rw [← I i] at hBi
    let h0 : Φ0 (c i).ϥ = 0 := hBi
    exact Multiplicative.ofAdd.injective (Å (λ x : Į (Ĳ Q) => (Additive.toMul x).1 u v) h0)
  let Y := 𝓿 c
  let n (q : Q) (a : Ù k → Ú) : Y := (q, a)
  let p : Y →* Q := { toFun := Prod.fst, map_one' := rfl, map_mul' _ _ := rfl }
  let hp : 𝕲 p := λ q => ⟨n q 0, rfl⟩
  let E : ∀ v : p.ker, v * v = 1 := λ v => Á <| by
    let hv1 : v.1.1 = 1 := v.2
    exact Ğ (by change v.1.1 * v.1.1 = 1; rw [hv1, mul_one])
      (funext λ i => by change v.1.2 i + v.1.2 i + (c i).1 v.1.1 v.1.1 = 0; rw [hv1, (c i).𝖉, ğ, ü])
  let R : ö Y ≤ 𝕹 Y := λ w hw => İ λ z => by
    let hwQ : w.1 ∈ ö Q := by
      have : p w ∈ (ö Y).map p := ⟨w, hw, rfl⟩; rwa [Α p hp 1] at this
    exact Ğ (Ñ (l hwQ) z.1) <| funext λ i => by
      change z.2 i + w.2 i + (c i).1 z.1 w.1 = w.2 i + z.2 i + (c i).1 w.1 z.1
      linear_combination (norm := (ring_nf ; simp [ŷ])) (U i ⟨w.1, hwQ⟩ z.1)
  let g : 𝓭 (Ù d) →* Y := FreeGroup.lift (λ j => n (π (⅌ j)) 0)
  let hpg : p.comp g = π := FreeGroup.ext_hom _ _ (λ j => by change p (g (⅌ j)) = _; rw [FreeGroup.lift_apply_of]; rfl)
  let N : 𝕲 g := by
    rw [← Ô]; by_contra hne
    let M : ă Ú (Ù k → Ú) := {
      carrier := {a | n 1 a ∈ g.range}
      zero_mem' := ⟨1, ἀ g⟩
      add_mem' := λ {a b} ha hb => by
        let hm := g.range.mul_mem ha hb
        rwa [show n 1 a * n 1 b = n 1 (a + b) from Ğ (mul_one 1) <| funext λ i => by
          change a i + b i + (c i).1 1 1 = a i + b i; rw [(c i).𝖉, ğ]] at hm
      smul_mem' := λ r _ ha => by
        rcases bit_cases r with rfl | rfl
        · exact ⟨1, (ἀ g).trans (by rw [἟]; rfl)⟩
        · simpa using ha }
    let hMne : M ≠ ⊤ := λ hM => hne <| eq_top_iff.mpr λ y _ => by
      let ⟨w, hw⟩ := hπ y.1
      let hw1 : (g w).1 = y.1 := (Å (λ f : 𝓭 (Ù d) →* Q => f w) hpg).trans hw
      let hprod : n 1 (y.2 + (g w).2) * g w = y := Ğ (by change 1 * (g w).1 = y.1; rw [one_mul, hw1]) <|
        funext λ i => by change (y.2 i + (g w).2 i) + (g w).2 i + (c i).1 1 (g w).1 = y.2 i; rw [(c i).𝖉, ğ, add_assoc, ü, ğ]
      let ha : y.2 + (g w).2 ∈ M := hM ▸ 𝔡
      exact hprod ▸ g.range.mul_mem ha ⟨w, rfl⟩
    let S : 0 < finrank Ú M.dualAnnihilator := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq M
      let hlt : finrank Ú M < k := by
        simpa [ì] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hMne)
      rw [ì] at this; omega
    have : Nontrivial M.dualAnnihilator := Module.nontrivial_of_finrank_pos S
    obtain ⟨⟨ℓ, hℓ⟩, hne0⟩ := exists_ne (0 : M.dualAnnihilator)
    let v (i : Ù k) : Ú := ℓ (Pi.single i 1)
    have hℓa (a : Ù k → Ú) : ℓ a = ∑ i, v i * a i := by
      let hd : a = ∑ i, a i • Pi.single i (1 : Ú) := funext λ j => by simp [Finset.sum_apply, ᾃ]
      conv_lhs => rw [hd]
      rw [map_sum]; exact Finset.sum_congr rfl λ i _ => by rw [map_smul, ϟ, mul_comm]
    let s (q : Q) : Y := if q = 1 then 1 else g (hπ q).choose
    let o (q : Q) : s q ∈ g.range := by dsimp [s]; split_ifs; exact g.range.one_mem; exact ⟨_, rfl⟩
    let m (q : Q) : (s q).1 = q := by
      dsimp [s]; split_ifs with h; exact h.symm
      exact (Å (λ f : 𝓭 (Ù d) →* Q => f _) hpg).trans (hπ q).choose_spec
    let t : Ĺ Q := ⟨λ q => ℓ (s q).2, by change ℓ (s 1).2 = 0; rw [show s 1 = 1 from if_pos rfl]; exact map_zero ℓ⟩
    let heq : (∑ i, v i • (c i).ϥ) = ý Q t := Á <| Á <| funext λ x => funext λ y => by
      let u : Y := s x * s y * (s (x * y))⁻¹
      let hfst : u.1 = 1 := by change (s x).1 * (s y).1 * (s (x * y)).1⁻¹ = 1; rw [m, m, m, Ů]
      have hℓ0 : ℓ u.2 = 0 := (M.mem_dualAnnihilator ℓ).mp hℓ u.2 <| by
        change n 1 u.2 ∈ g.range
        rw [show n 1 u.2 = u from Ğ hfst.symm rfl]
        exact g.range.mul_mem (g.range.mul_mem (o x) (o y)) (g.range.inv_mem (o (x * y)))
      let hu2 : u.2 = (s x).2 + (s y).2 + (s (x * y)).2 + λ i => (c i).1 x y := funext λ i => by
        change (s x).2 i + (s y).2 i + (c i).1 (s x).1 (s y).1 + ((s (x * y)).2 i + (c i).1 (s (x * y)).1 (s (x * y)).1⁻¹) +
          (c i).1 ((s x).1 * (s y).1) (s (x * y)).1⁻¹ = _
        rw [m, m, m]; linear_combination (norm := (ring_nf ; simp [ŷ])); ring
      rw [hu2, map_add, map_add, map_add, hℓa (λ i => (c i).1 x y)] at hℓ0
      let hval : (∑ i, v i • (c i).ϥ).1.1 x y = ∑ i, v i * (c i).1 x y := by
        simp [Finset.sum_apply]; rfl
      rw [hval]
      change (∑ i, v i * (c i).1 x y) = ℓ (s y).2 + ℓ (s (x * y)).2 + ℓ (s x).2
      linear_combination (norm := (ring_nf ; simp [ŷ])) hℓ0
    let hv0 : (∑ i, v i • B i : 𝕴 Φ) = 0 := Á <| by
      simp only [ZeroMemClass.coe_zero, Submodule.coe_sum, SetLike.val_smul, ← I]
      let hq : (∑ i, v i • (𝕷 (c i).ϥ : ϕ Q)) =
          𝕷 (∑ i, v i • (c i).ϥ) :=
        (map_sum (Submodule.mkQ (𝕳 (ý Q))) _ _).symm
      rw [hq]
      exact (Î _).mpr ⟨t, heq.symm⟩
    exact hne0 <| Á <| ℶ λ a => by
      rw [hℓa]; exact Finset.sum_eq_zero λ i _ => by
        rw [linearIndependent_iff'.mp B.linearIndependent Finset.univ v hv0 i (Ţ i), zero_mul]
  let hbd := (let f := p; let hf := hp; let L := E; let hY := R; let hg := N; show card Y ≤ card Q*2^(d*(d+1)/2) by
      let u (i : Ù d) := g (⅌ i)
      let hgen : 𝕵 (𝕶 u)=⊤ := ὎ _ (FreeGroup.closure_range_of _) g hg
      let T := (i : Ù d) × Ù i.1
      let A (i : T) := ⁅u i.1,u (⟨i.2.1,i.2.isLt.trans i.1.isLt⟩ : Ù d)⁆
      let C := 𝕵 (𝕶 A)
      let hc : C ≤ 𝕹 Y := by
        apply (Ã _).mpr
        rintro _ ⟨i,rfl⟩
        exact hY (æ (u i.1) (u (⟨i.2.1,i.2.isLt.trans i.1.isLt⟩ : Ù d))).2
      let : C.Normal := ⟨λ x hx y => by
        rw [Ñ (hc hx) y,ĥ]; exact hx⟩
      let Z : È C := inferInstance
      let : Ś C := { Z with
        mul_comm := λ a b => Á (Ñ (hc b.2) a) }
      let w (i : T) : C := ⟨A i,Â ⟨i,rfl⟩⟩
      let hCgen : 𝕵 (𝕶 w)=⊤ := by
        apply 𝓫 C.subtype_injective
        rw [Ê,←Ì,←ē,C.range_subtype]
        rfl
      let π := mk' C
      let q := π ∘ u
      let hq := ὎ u hgen π (Ë C)
      let D (i j : Ù d) (h : j < i) : q i*q j=q j*q i := by
        apply ę
        change ⁅π (u i),π (u j)⁆=1
        rw [←Ĉ]
        exact (é _).mpr (Â ⟨⟨i,⟨j.1,h⟩⟩,rfl⟩)
      let O : IsMulCommutative (𝕵 (𝕶 q)) := by
        apply Subgroup.isMulCommutative_closure
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        rcases lt_trichotomy i j with h|h|h
        · exact (D _ _ h).symm
        · rw [h]
        · exact D _ _ h
      change 𝕵 (𝕶 q)=⊤ at hq
      rw [hq] at O
      let X : È (Y ⧸ C) := inferInstance
      let : Ś (Y ⧸ C) := { X with
        mul_comm := λ a b => Å ú (O.is_comm.comm (⟨a,trivial⟩ : (⊤ : î (Y ⧸ C))) ⟨b,trivial⟩) }
      let ψ := π.comp f.ker.subtype
      let qsq := ῖ (α := Y ⧸ C) 2
      let csq := ῖ (α := C) 2
      let him : ψ.range ≤ qsq.ker := by
        rintro _ ⟨x,rfl⟩
        change (ψ x)^2=1
        rw [←map_pow,ζ,L,ἀ]
      let lift (x : ψ.ker) : C := ⟨x.1.1,(é _).mp x.2⟩
      let κ (x : ψ.ker) : csq.ker := ⟨lift x,by
        apply Á
        change x.1.1^2=1
        rw [ζ]
        exact Å ú (L x.1)⟩
      let inj : ç κ := λ x y h => Á (Á (Å (λ z => z.1.1) h))
      let hi := (É (Subgroup.inclusion him) (Ω him)).trans
        (Ϻ q hq)
      let he : card f.ker = card ψ.range * card ψ.ker := by
        rw [←ϻ,Subgroup.index_mul_card]
      let hcT : d+Fintype.card T=d*(d+1)/2 := by
        rw [Fintype.card_sigma]
        simp
        rw [𝔹 (λ i => i),𝕗,←Finset.sum_range_succ,𝒷]
        simp [Ħ]
      calc
        _ = card Q * card f.ker := by
          rw [←f.ker.index_mul_card,ϻ,Ö f hf,ᾧ]
        _ ≤ card Q*(2^Fintype.card (Ù d)*2^Fintype.card T) := Ó _ (he.le.trans (ñ hi ((É κ inj).trans (Ϻ w hCgen))))
        _ = _ := by rw [←Ā,Λ,hcT])
  rw [show card Y = card Q * 2 ^ k by
    change card (Q × (Ù k → Ú)) = _; rw [ģ, ġ, ā, ø]] at hbd
  exact (Ŋ Ģ).mp (Nat.le_of_mul_le_mul_left hbd ⅋)
lemma ἦ (d : ℕ) : finrank Ú (ᾝ d) = d * (d + 1) / 2 := by
  rw [Ł, Fintype.card_sum, ← í, ϖ, Λ]
  have : d * (d + 1) = d * (d - 1) + 2 * d := by cases d with | zero => simp | succ n => simp; ring
  omega
lemma ῑ (d : ℕ) : 𝕲 (Ϸ d) := by
  let g : 𝕲 (FreeGroup.lift (λ i => (ofAdd (bit i) : Ü d))) := by
    rw [← Ô, FreeGroup.range_lift_eq_closure, eq_top_iff]; intro x _
    let f : x = ∏ i : Ù d, (ofAdd (bit i) : Ü d) ^ (x.toAdd i).val :=
      Ĩ <| funext λ j => by
        rw [toAdd_prod]; simp [toAdd_pow, toAdd_ofAdd, Finset.sum_apply, bit, ᾃ]
        rcases bit_cases (x.toAdd j) with h | h <;> rw [h] <;> rfl
    rw [f]; exact Subgroup.prod_mem _ (λ i _ => 𝕰 _ (Â (á i)) _)
  let k : ö (Ü d) = ⊥ := eq_bot_iff.mpr <| ᾂ λ a _ b _ =>
    𝕮 (Ň (mul_comm a b))
  have : Subsingleton (Į (Ĳ (Ü d))) := ⟨λ a b => ἶ <| Á <|
    Ī λ u => by have l : u = 1 := Á (𝕪 (k ▸ u.2)); rw [l, ἀ, ἀ]⟩
  let e := ϲ _ g (k ▸ bot_le)
  rw [show ω (Ü d) = 0 from Module.finrank_zero_of_subsingleton, ğ] at e
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((ἦ d).trans
    (ř (ἦ d ▸ ş (Ὦ d)) e))).mp (Ὦ d)
def ϛ (d : ℕ) : ᾝ d ≃ₗ[Ú] ϕ (Ü d) :=
  LinearEquiv.ofBijective (Ϸ d) ⟨Ὦ d,ῑ d⟩
lemma Γ (d : ℕ) : Ἥ (Ü d)=d*(d-1)/2+d := by
  change finrank Ú (ϕ (Ü d))=_
  rw [←(ϛ d).finrank_eq]
  change finrank Ú (ᾀ d → Ú)=_
  rw [Ł,←í]
  simp only [ᾀ,𝕯,ϖ,ā]
lemma ŋ {d : ℕ} (u : ᾝ d) (z : ċ (Ü d))
    (a : 𝕷 z = ϛ d u) :
    (∀ i, z.1.1 (.ofAdd (bit i)) (.ofAdd (bit i))=u (.inr i)) ∧
    (∀ p : (i : Ù d) × Ù i.1, let l : ᾀ d := .inl p
      let x := .ofAdd (bit (row l))
      let y := .ofAdd (bit (col l))
      z.1.1 x y + z.1.1 y x=u l) := by
  let ⟨g,hg⟩ := (œ _).mp (show 𝕷 z = Ϸ d u from a)
  let C (x y : V d) := Ō (μ u) x y 0
  let eq (x y : V d) : g.1 (.ofAdd y) + g.1 (.ofAdd (x+y)) + g.1 (.ofAdd x)=
      z.1.1 (.ofAdd x) (.ofAdd y) - C x y :=
    Å (λ t : ċ (Ü d) => t.1.1 (.ofAdd x) (.ofAdd y)) hg
  constructor
  · intro i
    let h := eq (bit i) (bit i)
    rw [ō,show g.1 (.ofAdd 0)=0 from g.2,ğ,ü] at h
    exact (sub_eq_zero.mp h.symm).trans (ð (Χ (μ u) (.inr i)) 0)
  · intro p
    let l : ᾀ d := .inl p
    let x := bit (row l)
    let y := bit (col l)
    let h' := eq y x
    rw [add_comm y x] at h'
    let b : C x y=u l := ð (Χ (μ u) l) 0
    let hl' : C y x=0 := ð (῍ (μ u) _ _ p.2.isLt) 0
    change z.1.1 (.ofAdd x) (.ofAdd y)+z.1.1 (.ofAdd y) (.ofAdd x)=u l
    rw [←b]
    rw [hl'] at h'
    grind
lemma Ϲ {d r : ℕ} (a : Ù r → ï (Ü d))
    (h : LinearIndependent Ú a) :
    ∃ (φ : Ü d ≃* Ü d) (b : Ù r ↪ Ù d),
      ∀ i (x : Ü d), (a i).1 (φ x)=x.toAdd (b i) := by
  let ⟨χ,_,b,ha,_⟩ := (show ∃ (χ : 𝕙 (Ù d) Ú (ï (Ü d))) (e : Ù d → Ü d)
      (b : Ù r ↪ Ù d), (∀ i, χ (b i) = a i) ∧
        ∀ i j, (χ i).1 (e j)=if i=j then 1 else 0 by
      let J := h.linearIndepOn_id.extend (Set.subset_univ (𝕶 a))
      let B : 𝕙 J Ú (ï (Ü d)) := Module.Basis.extend h.linearIndepOn_id
      let _ : Ἑ J := Ć _
      let H := Ἂ d
      let g : Fintype.card J=d := by
        rw [← Module.finrank_eq_card_basis B,H.finrank_eq,Ķ,ì]
      let j := Fintype.equivFinOfCardEq g
      let χ := B.reindex j
      let D := χ.map H
      let e (i : Ù d) : Ü d := .ofAdd ((𝔇 Ú (V d)).symm (D.dualBasis i))
      let f (i : Ù r) : J := ⟨a i,h.linearIndepOn_id.subset_extend _ ⟨i,rfl⟩⟩
      refine ⟨χ,e,(⟨j ∘ f,j.injective.comp (λ _ _ h' => h.injective (Å ú h'))⟩),λ i=>?_,λ i k=>?_⟩
      · change B.reindex j (j (f i))=a i
        rw [Module.Basis.reindex_apply,j.symm_apply_apply]
        exact Module.Basis.extend_apply_self h.linearIndepOn_id _
      · change D i ((𝔇 Ú (V d)).symm (D.dualBasis k))=_
        rw [Module.apply_evalEquiv_symm_apply,D.dualBasis_apply_self])
  let D := χ.map (Ἂ d)
  let L := (𝔇 Ú (V d)).trans D.dualBasis.equivFun
  let φ := L.symm.toAddEquiv.toMultiplicative
  refine ⟨φ,b,λ i x=>?_⟩
  rw [←ha i]
  change D (b i) (L.symm x.toAdd)=_
  simpa [L,LinearEquiv.trans_apply,Module.Basis.dualBasis_equivFun,
    Module.evalEquiv_apply,Module.Dual.eval_apply] using (ð (L.apply_symm_apply x.toAdd) (b i))
def shuffle {G : Type*} (v : 𝒳 G) (x y : G) := v x x y+v x y x+v y x x
lemma ℗ {G : Type*} [Ś G] (u : ϭ G) (x y : G)
    (a : x*x=1) : shuffle (Ὥ u.1) x y=0 := by
  simp [shuffle,Ὥ,a,mul_comm y x,u.2.1,u.2.2]
  ring_nf ; simp [ŷ]
lemma Ὺ {G : Type*} [Ś G] (c : ó G) (x y : G)
    (b : x*x=1) : shuffle c.ϑ x y=c.1 x y+c.1 y x := by
  let a := c.𝖊 x y x
  simp [Ὥ,mul_comm y x] at a
  simp [shuffle,ϑ,b,mul_comm y x,c.𝖉,c.𝖈,mul_zero]
  let h : ∀ p q r s : Ú, q+s+r+p=0 → p*r+(p*s+q*r)+q*s=p+q := by decide
  exact h _ _ _ _ a
def ⅍ {d : ℕ} (x y : Ü d) :
    (𝒳 (Ü d) ⧸ ë (Ü d)) →ₗ[Ú] Ú :=
  (ë (Ü d)).liftQ ({
    toFun := λ v=>shuffle v x y
    map_add' := by intro a b;dsimp [shuffle];abel
    map_smul' := by intro r v; change r*_+r*_+r*_ = r*(_+_+_);ring
  } : 𝒳 (Ü d) →ₗ[Ú] Ú) (by
    rintro _ ⟨u,rfl⟩
    exact ℗ u x y (Å ofAdd (ō x.toAdd)))
lemma Ἣ {d : ℕ} (x y : Ü d) (c : ó (Ü d))
    (a : ï (Ü d)) (e : a.1 x=0) (b : a.1 y=0) :
    ⅍ x y (ŕ c - č a (ě c)) = c.1 x y+c.1 y x := by
  rw [map_sub]
  change shuffle c.ϑ x y-shuffle (ᾗ a.1 c.1) x y=_
  rw [Ὺ c x y (Å ofAdd (ō x.toAdd))]
  simp [shuffle,ᾗ,e,b]
def Ἁ {n : ℕ} (p : Ù (n+1)) : Ü (n+1) →* Ü n where
  toFun x := .ofAdd (λ i=>x.toAdd (p.succAbove i))
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev À5 (n : ℕ) := (i : Ù n) × Ù i.1
def ῼ (n : ℕ) : (À5 n → Ú) →ₗ[Ú] ᾝ n where
  toFun u := ῗ u (λ _=>0)
  map_add' a b := by funext i;cases i <;> simp
  map_smul' a b := by funext i;cases i <;> simp
lemma 𝒣 (d : ℕ) :
    d*(d-1)/2 ≤ finrank Ú (𝕳 (Ι (Ü d)-č 0)) := by
  let T := (Ϸ d).comp (ῼ d)
  let F := (Ι (Ü d)-č 0).comp T
  let f : ç F := by
    apply 𝔦
    apply le_bot_iff.mp
    intro u e
    funext p
    let l : ᾀ d := .inl p
    let z := Ἴ d (ῼ d u)
    let c := Ų z
    let y : Ü d := .ofAdd (bit (col l))
    let zero : ŕ c-č 0 (ě c)=0 := e
    let a := Ἣ (.ofAdd (bit (row l))) y c 0 rfl rfl
    rw [zero,map_zero] at a
    exact ((ŋ (ῼ d u) z rfl).2 p).symm.trans a.symm
  let b := Submodule.finrank_mono (LinearMap.range_comp_le_range T (Ι (Ü d)-č 0))
  rw [Ø f,
    Ł,←í,
    ϖ] at b
  exact b
lemma ῾ {n : ℕ} (a : ï (Ü (n+1))) (h : a ≠ 0) :
    Ἥ (Ü n) ≤ finrank Ú (𝕳 (Ι (Ü (n+1))-č a)) := by
  let ⟨R,x,e,hR,hx,hRe,he⟩ := (show ∃ (R : Ü (n+1) →* Ü n) (x : Ù n → Ü (n+1)) (e : Ü (n+1)),
      (∀i,R (x i)=.ofAdd (bit i)) ∧ (∀i,a.1 (x i)=0) ∧ R e=1 ∧ a.1 e=1 by
      let ⟨φ,idx,he⟩ := Ϲ (λ _ : Ù 1=>a) (linearIndependent_unique_iff.mpr h)
      let p := idx 0
      let y (i : Ù n) : Ü (n+1) := .ofAdd (p.insertNth 0 (bit i))
      let R := (Ἁ p).comp φ.symm.toMonoidHom
      let d (w : Ü (n+1)) : R (φ w)=Ἁ p w :=
        Å (Ἁ p) (φ.symm_apply_apply w)
      refine ⟨R,λ i=>φ (y i),φ (.ofAdd (p.insertNth 1 (λ _=>0))),?_,?_,?_,?_⟩
      · intro i; rw [d]
        apply Ĩ
        funext j
        exact 𝕠 (α:=λ _=>Ú) p 0 (bit i) j
      · intro i; rw [he 0]
        exact À4 (α:=λ _=>Ú) p 0 (bit i)
      · rw [d]
        apply Ĩ
        funext j
        exact 𝕠 (α:=λ _=>Ú) p 1 (λ _=>0) j
      · rw [he 0]
        exact À4 (α:=λ _=>Ú) p 1 (λ _=>0))
  let T := (õ R).comp (Ϸ n)
  let F := (Ι (Ü (n+1))-č a).comp T
  let k : ç F := by
    apply 𝔦
    apply le_bot_iff.mp
    intro u g
    let z := Ἴ n u
    let c := Ų (Ϗ R z)
    let zero : ŕ c-č a (ě c)=0 := g
    funext l
    rcases l with p | i
    · let l : ᾀ n := .inl p
      let r := row l
      let s := col l
      let b := Ἣ (x r) (x s) c a (hx r) (hx s)
      rw [zero,map_zero] at b
      change 0=z.1.1 (R (x r)) (R (x s))+z.1.1 (R (x s)) (R (x r)) at b
      rw [hR,hR] at b
      exact ((ŋ u z rfl).2 p).symm.trans b.symm
    · have b := Å (⅍ (x i) e) zero
      rw [map_sub,map_zero] at b
      change shuffle c.ϑ (x i) e-shuffle (ᾗ a.1 c.1) (x i) e=0 at b
      rw [Ὺ c (x i) e (Å ofAdd (ō (x i).toAdd))] at b
      simp [shuffle,ᾗ,hx,he,zero_mul,one_mul] at b
      change z.1.1 (R (x i)) (R e)+z.1.1 (R e) (R (x i))-z.1.1 (R (x i)) (R (x i))=0 at b
      rw [hR,hRe,z.1.2.1,z.1.2.2,Ľ,zero_sub,neg_eq_zero] at b
      exact ((ŋ u z rfl).1 i).symm.trans b
  let f := Submodule.finrank_mono (LinearMap.range_comp_le_range T (Ι (Ü (n+1))-č a))
  rw [show ((Ι (Ü (n+1))-č a).comp T)=F from rfl,Ø k,
    (ϛ n).finrank_eq] at f
  exact f
def į {d : ℕ} (i : Ù d) : Ü d := ofAdd (bit i)
def Ὁ {G : Type*} (θ : 𝒳 G) (x y : G) : Ú := θ x x y+θ x y x+θ y x x
lemma ὸ {G : Type*} [Ś G] (g : ϭ G) (x y : G) (a : x*x=1) :
    Ὁ (Ὥ g.1) x y=0 := by
  dsimp [Ὁ,Ὥ]
  rw [a,g.2.1,g.2.2,mul_comm y x]
  ring_nf ; simp [ŷ]
lemma ℁ {G : Type*} [È G] (g : ϭ G) (x : G) (a : x*x=1) :
    Ὥ g.1 x x x=0 := by simp [Ὥ,a,g.2.1,g.2.2,ü]
lemma 𝔳 {d : ℕ} (i : Ù d) : į i*į i=1 :=
  Å ofAdd (ō (bit i))
lemma ὗ {d : ℕ} (a : ï (Ü d)) (k : Ù d)
    (q : ∀i,(a.1 (į i))=if i=k then 1 else 0) : ç (č a) := by
  apply 𝔦
  apply le_bot_iff.mp
  intro v x
  obtain ⟨w,rfl⟩ := ῑ d v
  let z := Ἴ d w
  let u (i j : Ù d) := z.1.1 (į i) (į j)
  let θ := ᾗ a.1 z.1.1
  let ⟨g,hg⟩ := (Î (ë (Ü d))).mp
    (show (ë (Ü d)).mkQ θ=0 from x)
  let eq : Ὥ g.1=θ := hg
  let m (i j : Ù d) : a.1 (į i)*u i j + a.1 (į i)*u j i + a.1 (į j)*u i i=0 := by
    change Ὁ θ (į i) (į j)=0
    rw [←eq]
    exact ὸ _ _ _ (𝔳 i)
  let o (i j l : Ù d) : a.1 (į i)*(u j l+u l j)+a.1 (į j)*(u i l+u l i)+
      a.1 (į l)*(u i j+u j i)=0 := by
    let h := ℇ g.1 (į i) (į j) (į l)
    rw [eq] at h
    dsimp [⅊,θ,ᾗ] at h
    simpa [u,mul_add,add_assoc] using h
  let r : a.1 (į k)=1 := by simp [q]
  let e (i : Ù d) : u i i=0 := by
    by_cases h : i=k
    · subst i
      let h := ℁ g (į k) (𝔳 k)
      rw [eq] at h
      change a.1 (į k)*u k k=0 at h
      simpa [r,one_mul] using h
    · simpa [q,h] using m i k
  let b (i j : Ù d) (ne : i≠j) : u i j+u j i=0 := by
    by_cases A : i=k
    · subst i
      simpa [r,e] using m k j
    by_cases y : j=k
    · subst j
      simpa [r,e,add_comm] using m k i
    simpa [q,A,y] using o k i j
  let f : w=0 := by
    funext slot
    rcases slot with p|i
    · let l : ᾀ d := .inl p
      let n : col l < row l := p.2.isLt
      let t : u (row l) (col l)=w l := ð (Χ (μ w) l) 0
      let s : u (col l) (row l)=0 := ð (῍ (μ w) _ _ n) 0
      simpa [t,s,l] using (b (row l) (col l) n.ne')
    · exact (ð (Χ (μ w) (.inr i)) 0).symm.trans (e i)
  change Ϸ d w=0
  rw [f,map_zero]
lemma Ἕ {S : Type*} [Ď S] [Ő Ú S] [Í S]
    (L : ă Ú S) (P : S→Prop) (m n : ℕ)
    (b : ∀s : S,card {x : L // P (s+x.1)}*m ≤ card L*n) :
    card {x : S // x∉L ∧ P x}*m ≤ card {x : S // x∉L}*n := by
  let X := {s : S // s∉L}
  let G := {s : S // s∉L ∧ P s}
  let := Ć X
  let := Ć L
  let e : ((s : X) × {x : L // P (s.1+x.1)}) ≃ G×L := {
    toFun z := (⟨z.1.1+z.2.1.1,λ h=>z.1.2 ((L.add_mem_iff_left z.2.1.2).mp h),z.2.2⟩,z.2.1)
    invFun z := ⟨⟨z.1.1-z.2.1,λ h=>z.1.2.1 (by simpa [sub_add_cancel] using L.add_mem h z.2.2)⟩,
      ⟨z.2,by simpa [sub_add_cancel] using z.1.2.2⟩⟩
    left_inv := by
      rintro ⟨⟨x,h⟩,⟨l,d⟩⟩
      apply Sigma.ext (Á (add_sub_cancel_right x l.1))
      apply (Subtype.heq_iff_coe_eq (by intro u;change P (x+l.1-l.1+u.1) ↔ _;rw [add_sub_cancel_right])).2
      rfl
    right_inv := by rintro ⟨⟨x,h⟩,⟨l,d⟩⟩;simp [sub_add_cancel] }
  let h := Ŀ (s:=Finset.univ) (λ x (_ : x∈Finset.univ) => b (x : X).1)
  rw [←Finset.sum_mul] at h
  let f : (∑x:X,card {l : L // P (x.1+l.1)})=card G*card L := by
    rw [←ģ,←Ą e]
    rw [Ἠ]
  rw [f,ᾼ,Μ,←í,ϟ] at h
  let a : (card G*m)*card L≤(card X*n)*card L := by
    convert h using 1 <;> ac_rfl
  exact ℴ a ⅋
lemma ὓ {S T : Type*} [Ď S] [Ő Ú S] [Í S]
    [Ď T] [Ő Ú T] (f : S→ₗ[Ú] T) (c : T) :
    card {x : S // c+f x=0}≤card (𝕴 f) := by
  let P := {x : S // c+f x=0}
  by_cases h : Ĕ P
  · let b := Classical.choice h
    let m (x : P) : 𝕴 f := ⟨x.1-b.1,by
      rw [Þ,map_sub,sub_eq_zero]
      exact add_left_cancel (x.2.trans b.2.symm)⟩
    exact É m (λ x y h=>Á (sub_left_inj.mp (Å ú h)))
  · have : 𝒶 P := not_nonempty_iff.mp h
    simp
lemma ῝ {Y : Type} [È Y] [Í Y] {d : ℕ} (f : Y→*Ü d)
    (a : ï (Ü d)) (l : a≠0) (e : ϕ Y) (K₀ : ℕ)
    (m : finrank Ú (𝕴 (ĕ f)) ≤ K₀) :
    card {x : 𝕳 (õ f) // č (Ĥ f a) (e+x.val)=0} *
      2^(Ἥ (Ü d)) ≤ card (𝕳 (õ f))*2^K₀ := by
  let : Í (ϕ Y) := þ _ (Ç _)
  let : Í (ϕ (Ü d)) := þ _ (Ç _)
  let S := 𝕳 (õ f)
  let T := (č (Ĥ f a)).comp S.subtype
  let W := T.comp (õ f).rangeRestrict
  let n : 𝕴 W →ₗ[Ú] 𝕴 (ĕ f) :=
    ((č a).comp (𝕴 W).subtype).codRestrict _ (λ x=>by
      change ĕ f (č a x.val)=0
      rw [Ἲ]
      exact x.2)
  let h : finrank Ú (𝕴 W) ≤ K₀ :=
    (ş (f:=n) (λ x y eq=>Á ((show ç (č a) by
        let ⟨φ,i,hi⟩ := Ϲ (λ _ : Ù 1=>a) (linearIndependent_unique_iff.mpr l)
        let b := Ĥ φ.toMonoidHom a
        let k (j : Ù d) : b.1 (į j)=if j=i 0 then 1 else 0 := by
          change a.1 (φ (į j))=_
          rw [hi (0:Ù 1)]
          simp [į,bit,ᾃ,eq_comm]
        intro x y h
        let eq := Å (ĕ φ.toMonoidHom) h
        rw [Ἲ,Ἲ] at eq
        let g (z : ϕ (Ü d)) : õ φ.symm.toMonoidHom (õ φ.toMonoidHom z)=z := by
          induction z using đ with
          | _ u =>
            apply Å (𝕷 (p:=𝕳 (ý (Ü d))))
            apply Á;apply Á;funext x y
            change u.1.1 (φ (φ.symm x)) (φ (φ.symm y))=_
            rw [φ.apply_symm_apply,φ.apply_symm_apply]
        exact (g x).symm.trans ((Å (õ φ.symm.toMonoidHom) ((ὗ b (i 0) k) eq)).trans (g y))) (Å (λ t:𝕴 (ĕ f)=>t.val) eq)))).trans m
  let r := Ï W
  let q := Ï T
  let o : finrank Ú (𝕳 W) ≤ finrank Ú (𝕳 T) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  simp only [map_add]
  apply (Ä _ (ὓ T (č (Ĥ f a) e))).trans
  rw [ò (K:=Ú) (V:=S),ò (K:=Ú) (V:=𝕴 T),ø,←Ā,←Ā]
  exact Ð (by
    unfold Ἥ;omega)
lemma 𝒠 {U V W : Type*} [Ď U] [Ď V] [Ď W]
    [Ő Ú U] [Ő Ú V] [Ő Ú W] [Í U] [Í V]
    (f : U →ₗ[Ú] V) (g : V →ₗ[Ú] W) :
    finrank Ú (𝕴 (g.comp f)) ≤
      finrank Ú (𝕴 g)+finrank Ú (𝕴 f) := by
  let h : (𝕴 (g.comp f)) →ₗ[Ú] (𝕴 g) :=
    (f.comp (𝕴 (g.comp f)).subtype).codRestrict _ (λ u=>u.2)
  let k : (𝕴 h) →ₗ[Ú] (𝕴 f) := {
    toFun := λ x=>⟨x.1.1,Å ú x.2⟩
    map_add' := λ _ _=>rfl
    map_smul' := λ _ _=>rfl }
  let d := Ï h
  let b := 𝕩 (𝕳 h)
  let a := ş (f := k)
    (show ç k from λ _ _ h=>Á (Á (Å (λ z =>z.1) h)))
  omega
lemma Ϙ {Q Y : Type} [È Q] [Í Q] [È Y] [Í Y] {m : ℕ}
    (o : card Q=2^m) (j : ℕ) (e : card Y=2^(m+j))
    (f : Y→*Q) (n : 𝕲 f) (hΦ : f.ker ≤ 𝕸 Y) :
    finrank Ú (𝕴 (ĕ f)) + Ἥ Y ≤ j*𝓤 Q+Ἥ Q ∧ 𝓤 Y=𝓤 Q := by
  induction j generalizing Y with
  | zero =>
    let i := ℏ f ((ά f).2 ⟨n,e.trans o.symm⟩)
    change finrank Ú (𝕴 (ĕ (𝕼 i)))+_≤_ ∧ _
    let s : finrank Ú (𝕴 (ĕ (𝕼 i)))=0 := by rw [(Û (὞ i))];exact finrank_bot ..
    exact ⟨by rw [s,Ľ,zero_mul,Ľ];exact (𝓢 i).le,ℼ i⟩
  | succ j ih =>
    let ⟨u,hu,hz,ho⟩ := ŏ ŀ (ň e) f.ker
      ((ţ ŀ e o f n) ▸ ℸ 2 (Ῠ j))
    let N := 𝕺 u
    let _ := ń u hz
    let q := mk' N
    let g := Ë N
    let p := ļ hu
    let F := 𝕊 N f p
    let v : 𝕲 F := λ x=>by obtain ⟨a,rfl⟩ := n x;exact ⟨q a,rfl⟩
    let ⟨upper,rank⟩ := ih (Ŷ Ĵ ho (k:=m+j) e) F v (by
      intro w r
      obtain ⟨a,rfl⟩ := g w
      exact ᾶ g (hΦ (show a∈f.ker from r)))
    let l : q.ker=N := ô _
    let t : card q.ker=2 := by rw [l];exact (Κ u).trans ho
    let ⟨one,rank'⟩ := ℛ q g (l.le.trans (ļ hz)) t (l.le.trans (p.trans hΦ))
    let d : F.comp q=f := rfl
    let _ : Í (𝒳 Q ⧸ ë Q) := þ _ (Ç (ë Q))
    let _ := þ _ (Ç (ë (Y ⧸ N)))
    let b := 𝒠 (ĕ F) (ĕ q)
    rw [←ῌ,d] at b
    change finrank Ú (𝕴 (ĕ F))+Ἥ (Y ⧸ N) ≤ j*𝓤 Q+Ἥ Q at upper
    change 𝓤 (Y ⧸ N)=𝓤 Q at rank
    rw [rank] at one
    rw [Nat.succ_mul]
    exact ⟨by omega,rank'.trans rank⟩
lemma ὥ (d : ℕ) : card (Ü d)=2^d := by
  change card (Ù d→Ú)=_
  rw [ġ,ø,ā]
section
open Finset
abbrev Ὄ (k r : ℕ) := ∏i : Ù r,(2^k-2^i.1)
lemma ⅃ {X T : Type*} [Í X] [Ď T] [Ő Ú T] [Í T]
    (S : X→ă Ú T) {r a M B : ℕ} (q : r ≤ a) (p : a ≤ finrank Ú T)
    (o : ∀v : Ù r→T,LinearIndependent Ú v →
      card {x : X // ∀i,v i ∈ S x} * M ≤ B) :
    card {x : X // a ≤ finrank Ú (S x)} * Ὄ a r * M ≤
      Ὄ (finrank Ú T) r * B := by
  let e := {x : X // a ≤ finrank Ú (S x)}
  let b := {v : Ù r→T // LinearIndependent Ú v}
  let _ := Ć e
  let _ := Ć b
  let R (x : e) (v : b) := ∀i,v.val i∈S x.val
  let left (x : e) := (univ : Ĭ b).bipartiteAbove R x
  let right (v : b) := (univ : Ĭ e).bipartiteBelow R v
  let m (x : e) : Ὄ a r ≤ (left x).card := by
    let U := S x.val
    let f (v : {u : Ù r→U // LinearIndependent Ú u}) : left x :=
      ⟨⟨λ i=>(v.val i).val,v.2.map' _ U.ker_subtype⟩,mem_filter.mpr ⟨mem_univ _,λ i=>(v.val i).2⟩⟩
    let s : ç f := by
      intro u v h
      apply Á
      funext i
      exact Á (Å (λ z =>z.val.val i) h)
    let le := É f s
    rw [card_linearIndependent (q.trans x.2),𝓪,𝒱] at le
    exact (prod_le_prod' (λ (i : Ù r) _=> Nat.sub_le_sub_right (Ò (n:=2) (by decide) x.2) (2^i.val))).trans le
  let l (v : b) : (right v).card*M ≤ B := by
    let f (x : right v) : {z : X // ∀i,v.val i∈S z} :=
      ⟨x.val.val,(mem_filter.mp x.2).2⟩
    let le := É f (λ _ _ h=>Á (Á (Å (λ t : {z : X // ∀i,v.val i∈S z}=>t.val) h)))
    rw [𝒱] at le
    exact (Ä _ le).trans (o v.val v.2)
  let g := (Finset.univ : Ĭ e).card_nsmul_le_sum _ _ (λ x _=> m x)
  let d := (Finset.univ : Ĭ b).sum_le_card_nsmul _ _ (λ v _=>l v)
  let j : (∑x : e,(left x).card)=(∑v : b,(right v).card) :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  simp [card_univ] at g d
  rw [←sum_mul,←j] at d
  let k := (Ä M g).trans d
  rw [←í,←í] at k
  simpa only [Nat.cast_id,b,e,card_linearIndependent (q.trans p),𝓪,Ὄ] using k
end
section
variable {G : Type*} [È G]
def 𝓄 (v : ϕ G) : ï G →ₗ[Ú] (𝒳 G ⧸ ë G) where
  toFun a := č a v
  map_add' a b := by
    induction v using đ with
    | _ u =>
      change (ë G).mkQ _ = (ë G).mkQ _+(ë G).mkQ _
      rw [←map_add];congr 1;funext x y z
      change (a.1 x+b.1 x)*u.1.1 y z=a.1 x*u.1.1 y z+b.1 x*u.1.1 y z
      rw [add_mul]
  map_smul' k a := by
    induction v using đ with
    | _ u =>
      change (ë G).mkQ _ = k • (ë G).mkQ _
      rw [←map_smul];congr 1;funext x y z
      change (k*a.1 x)*u.1.1 y z=k*(a.1 x*u.1.1 y z)
      rw [mul_assoc]
def Ἔ (v : ϕ G) := finrank Ú (𝕴 (𝓄 v))
lemma Ϟ (c : ó G) : Ἔ (ě c)=finrank Ú (ᾘ c) := by
  let eq : 𝓄 (ě c)=ů c := ℶ (Ż c)
  rw [Ἔ,eq]
end
lemma ℄ {Y : Type} [È Y] [Í Y] {d n : ℕ}
    (t : card Y=2^(d+n)) (f : Y→*Ü d) (k : 𝕲 f)
    (hΦ : f.ker ≤ 𝕸 Y) (s : 1 ≤ d) (e : ϕ Y) :
    card {x : 𝕳 (õ f) // 0 < Ἔ (e+x.val)} * 2^(d*(d-1)/2+d) ≤
      (2^d-1) * (card (𝕳 (õ f))*2^(d*n+(d*(d-1)/2+d)-Ἥ Y)) := by
  let : Í (ϕ Y) := þ _ (Ç _)
  obtain ⟨g,rank⟩ := Ϙ (ὥ d) n t f k hΦ
  rw [ĸ,Γ,Ħ n d] at g
  let o : finrank Ú (ï Y)=d := rank.trans (ĸ d)
  let p := d*n+(d*(d-1)/2+d)-Ἥ Y
  let j : ç (Ĥ f) := by
    intro a b eq;apply Á;funext x;obtain ⟨y,rfl⟩ := k x
    exact Å (λ h =>h.val y) eq
  let L := 𝕳 (õ f)
  let S (x : L) := 𝕴 (𝓄 (e+x.val))
  let h := ⅃ S (r:=1) (a:=1) le_rfl (o ▸ s)
    (M:=2^(Ἥ (Ü d))) (B:=card L*2^p) (by
      intro v q
      obtain ⟨a,l⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank.symm).1 j) (v 0)
      let u : a≠0 := λ eq=>q.ne_zero 0 (l.symm.trans (eq ▸ map_zero _))
      let I := {x : L // ∀i,v i∈S x}
      let T := {x : L // č (Ĥ f a) (e+x.val)=0}
      let m (x : I) : T := ⟨x.val,by rw [l];exact x.2 0⟩
      exact (Ä _ (É m (λ x y eq=>Á (Å (λ z =>z.val) eq)))).trans (῝ f a u e _ (by dsimp [p];omega)))
  simpa only [S,Ἔ,Nat.succ_le_iff,Ὄ,Fin.prod_univ_one,Fin.val_zero,pow_zero,
    o,Γ,one_pow,show 2^1-1=1 by decide,mul_one] using h
lemma ῢ {Y : Type} [È Y] [Í Y] {d : ℕ} (f : Y→*Ü d)
    (a : ï (Ü d)) (z : ϕ Y) {K : ℕ}
    (m : finrank Ú (𝕴 (ĕ f)) ≤ K) :
    card {x : 𝕳 (õ f) //
      (Ι Y-č (Ĥ f a)) (z+x.val)=0} * 2^(d*(d-1)/2) ≤
        card (𝕳 (õ f))*2^K := by
  let : Í (ϕ Y) := þ _ (Ç _)
  let : Í (ϕ (Ü d)) := þ _ (Ç _)
  let L := 𝕳 (õ f)
  let B := Ι (Ü d)-č a
  let C := Ι Y-č (Ĥ f a)
  let T := C.comp L.subtype
  let W := (ĕ f).comp (𝕳 B).subtype
  let b : 𝕴 W →ₗ[Ú] 𝕴 (ĕ f) :=
    (((𝕳 B).subtype).comp (𝕴 W).subtype).codRestrict _ (λ x=>x.2)
  let g : finrank Ú (𝕴 W) ≤ K :=
    (ş (f:=b) (λ _ _ k=>Á (Á
      (Å (λ t : 𝕴 (ĕ f)=>t.val) k)))).trans m
  let e : 𝕳 W ≤ 𝕳 T := by
    rintro _ ⟨⟨_,v,rfl⟩,rfl⟩
    refine ⟨(õ f).rangeRestrict v,?_⟩
    change Ι Y (õ f v)-č (Ĥ f a) (õ f v)=ĕ f _
    change _=ĕ f (Ι _ v-č a v)
    rw [map_sub,𝓜,Ἲ]
  let r := Ï W
  let q := Ï T
  let p := Submodule.finrank_mono e
  let o : d*(d-1)/2 ≤ finrank Ú (𝕳 B) := (show d*(d-1)/2 ≤ finrank Ú (𝕳 (Ι (Ü d)-č a)) by
      by_cases l : a=0
      · subst a; exact 𝒣 d
      cases d with
      | zero => simp
      | succ n =>
        let h := ῾ a l
        rw [Γ] at h
        let i : (n+1)*((n+1)-1)/2=n*(n-1)/2+n := by
          cases n with
          | zero => decide
          | succ j =>
            simp
            rw [show (j+1+1)*(j+1)=(j+1)*j+2*(j+1) by ring]
            omega
        rwa [i])
  simp only [map_add]
  apply (Ä _ (ὓ T (C z))).trans
  rw [ò (K:=Ú) (V:=𝕴 T),
    ò (K:=Ú) (V:=L),ø,←Ā,←Ā]
  exact Ð (by omega)
def 𝓅 {Y : Type*} [È Y] (v : ϕ Y) := ∃a : ï Y,(Ι Y-č a) v=0
def exceptional {Y : Type*} [È Y] (v : ϕ Y) := 0 < Ἔ v ∨ 𝓅 v
lemma 𝓽 {Y : Type*} [È Y] (c : ó Y) :
    𝓅 (ě c) ↔ epsilon c=1 := by
  rw [ℰ]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    exact (sub_eq_zero.mp (show ŕ c-ů c a=0 from by
      rw [←ὣ,←Ż];exact b)).symm
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    change Ι Y (ě c)-č a (ě c)=0
    rw [sub_eq_zero,ὣ]
    exact b.symm.trans (Ż c a).symm
lemma ⅄ {Y : Type*} [È Y] (c : ó Y) :
    exceptional (ě c) ↔ 0 < finrank Ú (ᾘ c) ∨ epsilon c=1 := by
  rw [exceptional,Ϟ,𝓽]
lemma 𝓯 {A X : Type*} [Í A] [Í X] (P : A→X→Prop) {q N : ℕ}
    (h : ∀a,card {x : X // P a x}*q ≤ N) :
    card {x : X // ∃a,P a x}*q ≤ card A*N := by
  let := Ć A
  let S := {x : X // ∃a,P a x}
  let T := (a : A) × {x : X // P a x}
  let b (x : S) : T := ⟨x.2.choose,⟨x.1,x.2.choose_spec⟩⟩
  let e := Ä q (É b (λ _ _ d=>Á (Å (λ t =>t.2.1) d)))
  apply e.trans
  rw [Ἠ,Finset.sum_mul]
  simpa [←Nat.card_eq_fintype_card] using Ŀ (s:=Finset.univ) (λ (a : A) _=>h a)
lemma 𝔝 {X : Type*} [Í X] (P Q : X→Prop) :
    card {x : X // P x ∨ Q x}≤card {x : X // P x}+card {x : X // Q x} := by
  let T := {x : X // P x} ⊕ {x : X // Q x}
  let m (x : {x : X // P x ∨ Q x}) : T :=
    if h : P x.1 then .inl ⟨x.1,h⟩ else .inr ⟨x.1,x.2.resolve_left h⟩
  let g := ῗ (ú : {x : X // P x}→X) (ú : {x : X // Q x}→X)
  let id (x : {x : X // P x ∨ Q x}) : g (m x)=x.1 := by dsimp [m];split <;> rfl
  rw [←𝕯]
  exact É m (λ x y a=>Á ((id x).symm.trans ((Å g a).trans (id y))))
lemma ῲ {Y : Type} [È Y] [Í Y] {d n : ℕ}
    (l : card Y=2^(d+n)) (f : Y→*Ü d) (j : 𝕲 f)
    (hΦ : f.ker ≤ 𝕸 Y) (p : 1 ≤ d) (z : ϕ Y) :
    card {x : 𝕳 (õ f) // exceptional (z+x.val)}*2^(d*(d-1)/2) ≤
      card (𝕳 (õ f))*2^(d+1+(d*n+(d*(d-1)/2+d)-Ἥ Y)) := by
  let : Í (ϕ Y) := þ _ (Ç _)
  obtain ⟨g,rank⟩ := Ϙ (ὥ d) n l f j hΦ
  rw [ĸ,Γ,Ħ n d] at g
  let L := 𝕳 (õ f)
  let K := d*n+(d*(d-1)/2+d)-Ἥ Y
  let D := d*(d-1)/2
  let i : ç (Ĥ f) := by
    intro a b o; apply Á;funext x;obtain ⟨y,rfl⟩ := j x
    exact Å (λ c =>c.val y) o
  let B (x : L) := 𝓅 (z+x.val)
  let A (x : L) := 0 < Ἔ (z+x.val)
  let P (a : ï Y) (x : L) := (Ι Y-č a) (z+x.val)=0
  let m := 𝓯 P (q:=2^D) (N:=card L*2^K) (λ a=>by
    obtain ⟨b,rfl⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank.symm).1 i) a
    exact ῢ f b z (by dsimp [K];omega))
  let e : card (ï Y)=2^d := by
    rw [ò (K:=Ú),ø,←ĸ d,←rank]
  rw [e] at m
  let r := ℄ l f j hΦ p z
  let k : card {x : L // A x}*2^D ≤ 2^d*(card L*2^K) :=
    (Ó _ (Ò Ĵ (Ῡ D d))).trans
      (r.trans (Ä _ (έ _ _)))
  calc
    _ ≤ _ := (Ä (2^D) (𝔝 A B))
    _ = _ := 𝔅 ..
    _ ≤ _ := 𝔥 k m
    _ = card L*2^(d+1+K) := by rw [Ā,𝓑];ring
lemma ᾪ {Y : Type} [È Y] [Í Y] {d n : ℕ}
    (e : card Y=2^(d+n)) (f : Y→*Ü d) (a : 𝕲 f)
    (hΦ : f.ker ≤ 𝕸 Y) (b : 1 ≤ d) :
    card {x : ϕ Y // x∉𝕳 (õ f) ∧ exceptional x}*2^(d*(d-1)/2) ≤
      card {x : ϕ Y // x∉𝕳 (õ f)}*2^(d+1+(d*n+(d*(d-1)/2+d)-Ἥ Y)) := by
  let : Í (ϕ Y) := þ _ (Ç _)
  exact Ἕ _ exceptional _ _ (ῲ e f a hΦ b)
section
lemma ť {G H : Type*} [È G] [È H] (q : G →* H) (a : 𝕲 q) :
    (Æ G).map q ≤ Æ H := by
  rw [Æ,Ê,Ã]
  let h (u : À G) : q u.1 ∈ À H :=
    (Ă q a).le (show q u.1 ∈ (À G).map q from ⟨_,u.2,rfl⟩)
  rintro _ ⟨_,(⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩),rfl⟩
  · rw [ď]
    exact Â (.inl ⟨⟨q u.1,h u⟩,rfl⟩)
  · rw [Ĉ]
    exact Â (.inr ⟨(⟨q u.1,h u⟩,q x),rfl⟩)
instance {G : Type*} [È G] : (Æ G).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr λ e => ť (𝕼 e) e.surjective
lemma ῦ {G : Type*} [È G] [Í G] {m : ℕ} (d : card G=2^m)
    (b : 𝕸 G ≤ 𝕹 G) (a : ∀u:𝕸 G,u*u=1) : Æ G=⊥ := by
  apply eq_bot_iff.mpr
  rw [Æ,Ã]
  let hΦ := Ě d
  rintro _ (⟨v,rfl⟩|⟨⟨v,x⟩,rfl⟩)
  · let w : 𝕸 G := ⟨v.1,hΦ.ge v.2⟩
    exact 𝕮 (Å ú (a w))
  · exact 𝕮 (Ň
      (Ñ (b (hΦ.ge v.2)) x).symm)
variable {G Q : Type} [È G] [È Q] [Í G] [Í Q] {m : ℕ}
omit [Í G] [Í Q] in
lemma 𝓗 {Y : Type*} [È Y] (q : G →* Y) (b : 𝕲 q)
    (k : Y →* Q) (f : G →* Q) (d : k.comp q=f) : k.ker ≤ f.ker.map q := by
  intro y a
  obtain ⟨x,rfl⟩ := b y
  exact ⟨x,d ▸ a,rfl⟩
end
section
variable {d : ℕ} {Q : Type} [È Q]
lemma Ž (U : Type*) [È U] :
    let Y := U ⧸ Æ U
    À Y ≤ 𝕹 Y ∧ ∀v:À Y,v*v=1 := by
  let π := mk' (Æ U)
  let hπ := Ë (Æ U)
  let a (v : À (U ⧸ Æ U)) : ∃u:À U, π u.1=v.1 := by
    let ⟨y,hy,he⟩ := ((Ă π hπ).ge v.2)
    exact ⟨⟨y,hy⟩,he⟩
  constructor
  · intro v b
    let ⟨u,hu⟩ := a ⟨v,b⟩
    apply İ
    intro y
    obtain ⟨w,rfl⟩ := hπ y
    rw [←show π u.1=v from hu]
    apply Eq.symm
    apply ę
    rw [←Ĉ]
    exact (é _).mpr (Â (.inr ⟨(u,w),rfl⟩))
  · intro v
    let ⟨u,hu⟩ := a v
    apply Á
    change v.1*v.1=1
    rw [←hu,←ď]
    exact (é _).mpr (Â (.inl ⟨u,rfl⟩))
end
section
variable {d m : ℕ} {Q : Type} [È Q] [Í Q]
lemma Ř {G H : Type*} [È G] [È H] (f : G →* H) (g : 𝕲 f) :
    (Æ G).map f=Æ H := by
  apply ř (ť f g)
  let a (w : À H) : ∃u:À G,f u.1=w.1 := by
    let ⟨x,hx,e⟩ := (Ă f g).ge w.2
    exact ⟨⟨x,hx⟩,e⟩
  apply (Ã _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · obtain ⟨w,b⟩ := a u
    exact ⟨w.1*w.1,Â (.inl ⟨w,rfl⟩),by rw [ď,b]⟩
  · obtain ⟨v,rfl⟩ := g x
    let ⟨w,b⟩ := a u
    exact ⟨⁅w.1,v⁆,Â (.inr ⟨(w,v),rfl⟩),by rw [Ĉ,b]⟩
lemma Δ (Y : Type*) [È Y] : Æ Y ≤ À Y := by
  apply (Ã _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · exact (À Y).mul_mem u.2 u.2
  · exact ŗ Y (æ u.1 x).2
end
lemma ℒ {E G : Type*} [È E] [È G] (F : E →* G) (a : 𝕲 F)
    (d : F.ker ≤ 𝕹 E) (b : card F.ker=2) :
    ∃ x : ϕ G, ∃ e : E ≃* (Ġ x).û, ∀ g, (Ġ x).Č (e g)=F g := by
  let ⟨c,i,hi⟩ := Ϯ F a d b
  let ⟨x,j,hj⟩ := ἱ c
  exact ⟨x,i.trans j,λ g => (hj (i g)).trans (hi g)⟩
def ϗ {X : Type*} (a : ℕ → X → Ĭ X) : ℕ → ℕ → X → ℕ
  | 0, _, _ => 1
  | k+1, i, x => ∑ y ∈ a i x, ϗ a k (i+1) y
section
structure Ū (Q : Type) [È Q] (m : ℕ) where
  group : ê
  𝖌 : group →* Q
  𝖉 : 𝕲 𝖌
  𝖊 : 𝖌.ker ≤ Æ group
  𝖋 : ℕ
  𝖈 : card group=2^(m+𝖋)
  𝖎 : ℕ
  𝖍 : Bool
variable {Q : Type} [È Q] {m : ℕ}
def ℮ [Í Q] (b : card Q=2^m) : Ū Q m :=
  ⟨ł Q,𝕘 Q,À3,by
    intro g a; exact (show g=1 from a) ▸ (Æ Q).one_mem,0,b,0,false⟩
lemma 𝔱 {A B : Type} [È A] [È B] (g : A→*B) (d : 𝕲 g)
    (b : g.ker ≤ Æ A) (k : B→*Q) (a : k.ker ≤ Æ B) :
    (k.comp g).ker ≤ Æ A := by
  let eq := Subgroup.comap_map_eq_self b
  rw [Ř g d] at eq
  exact (Subgroup.comap_mono (f:=g) a).trans eq.le
abbrev Ϧ (x : Ū Q m) :=
  {z : ϕ x.group // (Ġ z).Č.ker ≤ Æ (Ġ z).û}
def Å (x : Ū Q m) (a : Ϧ x) : Ū Q m := by
  let c := Ġ a.1
  refine ⟨ł c.û,x.𝖌.comp c.Č,x.𝖉.comp c.Ν,
    𝔱 c.Č c.Ν a.2 x.𝖌 x.𝖊,x.𝖋+1,?_,
    Ἔ a.1,decide (exceptional a.1)⟩
  rw [show card (ł c.û)=card c.û from rfl,c.ῒ,x.𝖈,
    ←ι,𝓑,Ħ]
def ĵ (i : ℕ) (x : Ū Q m) : Ĭ (Ū Q m) := by
  letI : Í (ϕ x.group) := þ _ (Ç _)
  letI := Ć (Ϧ x)
  exact if i=x.𝖋 then Finset.univ.image (Å x) else ∅
lemma ἖ {i : ℕ} {x y : Ū Q m} : y∈ĵ i x ↔ i=x.𝖋 ∧ ∃a,y=Å x a := by
  let : Í (ϕ x.group) := þ _ (Ç _)
  let := Ć (Ϧ x)
  by_cases h : i=x.𝖋
  · simp [ĵ,h,eq_comm]
  · simp [ĵ,h]
def ὆ {X T : Type*} [ὄ T] (a : X→T) (b : ℕ→X→Ĭ X) :
    ℕ→ℕ→X→Ĭ T
  | 0,_,x => {a x}
  | k+1,i,x => (b i x).biUnion (λ y=>὆ a b k (i+1) y)
lemma 𝒬 {X T : Type*} [ὄ T] (a : X→T) (b : ℕ→X→Ĭ X)
    (t i : ℕ) (x : X) : (὆ a b t i x).card ≤ ϗ b t i x := by
  induction t generalizing i x with
  | zero => simp [὆,ϗ]
  | succ t ih =>
    exact Finset.card_biUnion_le.trans (Ŀ (λ y _=>ih (i+1) y))
def 𝔮 (x : Ū Q m) : ἔ := ĳ _ x.group
lemma 𝔚 [ὄ ἔ] {G : Type} [È G] [Í G] (t : ℕ) (x : Ū Q m)
    (l : card G=2^(m+x.𝖋+t)) (f : G→*x.group) (o : 𝕲 f)
    (n : f.ker ≤ Æ G) :
    ĳ (isIsomorphicSetoid ê) (ł G) ∈ ὆ 𝔮 ĵ t x.𝖋 x := by
  induction t generalizing G x with
  | zero =>
    let e := ℏ f ((ά f).2 ⟨o,l.trans x.𝖈.symm⟩)
    exact (Finset.mem_singleton.mpr) (ἕ ⟨InducedCategory.isoMk (F:=ż) e.toGrpIso⟩)
  | succ j ih =>
    let ⟨Y,q,k,hq,hk',he,hY⟩ := ℿ x.𝖈 j l f o
    let p : card k.ker=2 := by simpa using ţ ŀ hY x.𝖈 k hk'
    let h : k.ker ≤ Æ Y :=
      (𝓗 q hq k f he).trans ((Subgroup.map_mono (f:=q) n).trans (ť q hq))
    let ⟨z,e,hev⟩ := ℒ k hk' (Ὃ _ p) p
    let c := Ġ z
    let a : Ϧ x := ⟨z,(by
      intro a s
      obtain ⟨b,rfl⟩ := e.surjective a
      let i := (hev b).symm.trans s
      exact ť (𝕼 e) e.surjective ⟨b,h i,rfl⟩)⟩
    let y := Å x a
    let g := e.toMonoidHom.comp q
    let d : card G=2^(m+y.𝖋+j) := by
      change card G=2^(m+(x.𝖋+1)+j)
      convert l using 2 ; omega
    exact Finset.mem_biUnion.mpr ⟨y,἖.mpr ⟨rfl,⟨a,rfl⟩⟩,(ih y d g (e.surjective.comp hq) (by
      intro b i;apply n
      change f b=1
      rw [←he,MonoidHom.comp_apply]
      let r := e.injective ((show e (q b)=1 from i).trans e.map_one.symm)
      rw [r,ἀ]))⟩
def ś (Q : Type) [È Q] (m t : ℕ) : Set ἔ :=
  {v | ∃G : ê, card G=2^(m+t) ∧
    (∃ f : G→*Q,𝕲 f ∧ f.ker ≤ Æ G) ∧ ĳ _ G=v}
lemma ⅅ [Í Q] (a : card Q=2^m) (t : ℕ) :
    (ś Q m t).ncard ≤ ϗ ĵ t 0 (℮ a) := by
  let v := ℮ a
  exact ((ϩ (by
    rintro _ ⟨G,e,⟨f,d,b⟩,rfl⟩
    exact 𝔚 t v e f d b) (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)).trans
    (𝒬 𝔮 ĵ t 0 v)
end
section
variable {Y V : Type} [È Y] [È V] (p : Y →* V) (hk : p.ker = À Y)
include hk in
def ᾍ :
    (À (Y ⧸ Æ Y) →* Ἵ) ≃ Ē p := by
  let q := mk' (Æ Y)
  let W := À (Y ⧸ Æ Y)
  let j : (À Y).map q=W := Ă q (Ë (Æ Y))
  let f := (q.comp p.ker.subtype).codRestrict W (λ w => j ▸ (show q w.1 ∈ (À Y).map q from ⟨w.1,hk ▸ w.2,rfl⟩))
  let i : 𝕲 f := by
    intro z
    let ⟨w,b,h⟩ := j.ge z.2
    exact ⟨⟨w,hk ▸ b⟩,Á h⟩
  let g (c : W →* Ἵ) : Ē p := ⟨c.comp f,λ x w => by
    apply Å c
    apply Á
    change q (x*w.1*x⁻¹)=q w.1
    let d : q x*q w.1=q w.1*q x := Ñ ((Ž Y).1 (f w).2) (q x)
    rw [ď,ď,map_inv,d,ĥ]⟩
  apply Equiv.ofBijective g
  constructor
  · intro u v d
    apply Ī
    intro x
    obtain ⟨y,rfl⟩ := i x
    exact Å (λ a : Ē p => a.1 y) d
  · intro a
    let k : f.ker ≤ a.1.ker := by
      intro w b
      let ⟨v,hv,e⟩ := (show Æ Y ≤ a.1.ker.map p.ker.subtype by
          apply (Ã _).mpr
          rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
          · let w : p.ker := ⟨u.1,by rw [hk];exact u.2⟩
            refine ⟨w*w,?_,rfl⟩
            change a.1 (w*w)=1
            rw [ď]
            exact (show ∀ t : Ἵ,t*t=1 by decide) _
          · let w : p.ker := ⟨u.1,by rw [hk];exact u.2⟩
            refine ⟨w*Ŧ p x w⁻¹,?_,?_⟩
            · change a.1 (_*_)=1
              rw [ď,a.2,map_inv,Ů]
            · change u.1*(x*u.1⁻¹*x⁻¹)=⁅u.1,x⁆
              rw [ū];group) ((é _).mp (Å ú (show f w=1 from b)))
      exact (show v=w from Á e) ▸ hv
    exact ⟨f.liftOfSurjective i ⟨a.1,k⟩,Á (f.liftOfRightInverse_comp _ _ _)⟩
lemma ὏ {A : Type} [È A] [Í A] {s : ℕ}
    (d : ∀x:A,x*x=1) (b : card A=2^s) :
    card (A →* Ἵ)=2^s := by
  let ⟨e⟩ := ė d b
  let h : (Ü s →* Ἵ) ≃ ï (Ü s) := {
    toFun f := ⟨λ x=>(f x).toAdd,λ x y=>f.map_mul x y⟩
    invFun a := {
      toFun := λ x=>.ofAdd (a.1 x)
      map_one' := by change a.1 1=0;simpa using a.2 1 1
      map_mul' := a.2 }
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Ą ((e.monoidHomCongrLeftEquiv.trans h).trans (Ἂ s).toEquiv)]
  let _ : Í (Ė Ú (V s)) := ą DFunLike.coe Đ
  let _ := Ć (Ė Ú (V s))
  rw [í,Module.card_eq_pow_finrank (K:=Ú),Ķ,ì,𝓪]
include hk in
lemma ᾕ {s : ℕ} [Í Y] [Í V]
    (a : card (À (Y ⧸ Æ Y))=2^s) :
    finrank Ú (Į (Ē p))=s := by
  let _ := Ć (Į (Ē p))
  let h : card (Į (Ē p))=2^s :=
    (Ą (ᾍ p hk).symm).trans
      (὏ (Ž Y).2 a)
  rw [í,Module.card_eq_pow_finrank (K:=Ú),𝓪] at h
  exact ϔ (by decide : 2 ≤ 2) h
end
section
variable {Y V : Type} [È Y] [È V] (p : Y →* V)
structure Ⅎ where
  s : V → Y
  one : s 1=1
  right : ∀x,p (s x)=x
def K (a : 𝕲 p) : Ⅎ p := by
  let s (x : V) : Y := if x=1 then 1 else (a x).choose
  refine ⟨s,if_pos rfl,λ x => ?_⟩
  dsimp [s]
  split
  · rename_i hx;rw [hx,ἀ]
  · exact (a x).choose_spec
variable {p} (S : Ⅎ p)
def ϰ (y : Y) : p.ker :=
  ⟨y*(S.s (p y))⁻¹,by change p (_*_)=1;rw [ď,map_inv,S.right,Ů]⟩
def Ἱ (x y : V) : p.ker :=
  ⟨S.s x*S.s y*(S.s (x*y))⁻¹,by change p (_*_)=1;rw [ď,ď,map_inv,S.right,S.right,S.right,Ů]⟩
variable (a : Į (Ē p))
def ć (y : Y) : Ú := (a.toMul.1 (ϰ S y)).toAdd
def Η (x y : V) : Ú := (a.toMul.1 (Ἱ S x y)).toAdd
lemma ϝ : ć S a 1=0 := by
  let h : ϰ S 1=1 := Á (by simp [ϰ,S.one])
  simp [ć,h]
lemma ἇ (w : p.ker) : ć S a w.1=(a.toMul.1 w).toAdd := by
  let h : ϰ S w.1=w := Á (by simp [ϰ,show p w.1=1 from w.2,S.one])
  simp [ć,h]
lemma ἆ (x y : Y) :
    ć S a (x*y)=ć S a x+ć S a y+Η S a (p x) (p y) := by
  let eq : ϰ S (x*y)=ϰ S x * Ŧ p (S.s (p x)) (ϰ S y) *
      Ἱ S (p x) (p y) := by
    apply Á
    change x*y*(S.s (p (x*y)))⁻¹=(x*(S.s (p x))⁻¹*(S.s (p x)*(y*(S.s (p y))⁻¹)*(S.s (p x))⁻¹))*
      (S.s (p x)*S.s (p y)*(S.s (p x*p y))⁻¹)
    rw [ď];group
  rw [ć,eq,a.toMul.1.map_mul,a.toMul.1.map_mul,a.toMul.2]
  rfl
def ĺ : ċ V :=
  ⟨⟨Η S a,λ x => by
      let e : Ἱ S 1 x=1 := Á (by simp [Ἱ,S.one])
      simp [Η,e],
    λ x => by
      let e : Ἱ S x 1=1 := Á (by simp [Ἱ,S.one])
      simp [Η,e]⟩,by
    funext x y z
    change Ὥ (Η S a) x y z=0
    let h := Å (ć S a) (mul_assoc (S.s x) (S.s y) (S.s z))
    simp [ἆ,ď,S.right] at h
    dsimp [Ὥ]
    grind⟩
def ἄ : Į (Ē p) →+ ϕ V where
  toFun a := 𝕷 (ĺ S a)
  map_zero' := Å (𝕷 (p:=𝕳 (ý V))) (show ĺ S 0=0 by rfl)
  map_add' a b := Å (𝕷 (p:=𝕳 (ý V))) (show ĺ S (a+b)=ĺ S a+ĺ S b by rfl)
lemma ὧ (a : Į (Ē p)) : ἄ S a ∈ 𝕴 (õ p) := by
  change (𝕷 (Ϗ p (ĺ S a)) : ϕ Y)=0
  apply (Î _).mpr
  refine ⟨⟨ć S a,ϝ S a⟩,?_⟩
  apply Á;apply Á;funext x y
  change ć S a y+ć S a (x*y)+ć S a x=Η S a (p x) (p y)
  rw [ἆ]
  ring_nf ; simp [ŷ]
lemma ὦ
    (b : ∀ χ : Y→*Ἵ,p.ker ≤ χ.ker) : ç (ἄ S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a f
  let ⟨t,e⟩ := (Î _).mp (show (𝕷 (ĺ S a) : ϕ V)=0 from f)
  let ht' (x y : V) : t.1 y+t.1 (x*y)+t.1 x=Η S a x y :=
    Å (λ z => z.1.1 x y) e
  let χ : Y →* Ἵ := {
    toFun y := .ofAdd (ć S a y+t.1 (p y))
    map_one' := by change ć S a 1+t.1 (p 1)=0;rw [ἀ,ϝ,Ľ];exact t.2
    map_mul' x y := by
      change ć S a (x*y)+t.1 (p (x*y))=(ć S a x+t.1 (p x))+(ć S a y+t.1 (p y))
      rw [ἆ,ď,←ht']
      ring_nf ; simp [ŷ] }
  apply Á;apply Ī;intro w
  let d := b χ w.2
  change ć S a w.1+t.1 (p w.1)=0 at d
  rw [ἇ,show p w.1=1 from w.2,show t.1 1=0 from t.2,ğ] at d
  exact d
lemma ῀ (x : ϕ V) (e : x ∈ 𝕴 (õ p)) :
    ∃ a : Į (Ē p),ἄ S a=x := by
  obtain ⟨z,rfl⟩ := Ç (𝕳 (ý V)) x
  let ⟨t,ht⟩ := (Î _).mp (show (𝕷 (Ϗ p z) : ϕ Y)=0 from e)
  let c := Ų z
  let b (u v : Y) : t.1 v+t.1 (u*v)+t.1 u=c.1 (p u) (p v) :=
    Å (λ z => z.1.1 u v) ht
  let left (v : Y) (w : p.ker) : t.1 (w.1*v)=t.1 w.1+t.1 v := by
    let h := b w.1 v
    rw [show p w.1=1 from w.2,c.𝖉] at h
    grind
  let right (v : Y) (w : p.ker) : t.1 (v*w.1)=t.1 v+t.1 w.1 := by
    let h := b v w.1
    rw [show p w.1=1 from w.2,c.𝖈] at h
    grind
  let χ : p.ker →* Ἵ := {
    toFun w := .ofAdd (t.1 w.1)
    map_one' := t.2
    map_mul' w v := left v.1 w }
  let d (g : Y) (w : p.ker) : χ (Ŧ p g w)=χ w := by
    let h := left g (Ŧ p g w)
    change t.1 (g*w.1*g⁻¹*g)=t.1 (g*w.1*g⁻¹)+t.1 g at h
    rw [℉,right g w] at h
    change t.1 (g*w.1*g⁻¹)=t.1 w.1
    grind
  refine ⟨(𝕡 (⟨χ,d⟩ : Ē p)),(œ _).mpr ?_⟩
  refine ⟨⟨λ v=>t.1 (S.s v),by change t.1 (S.s 1)=0;rw [S.one];exact t.2⟩,?_⟩
  apply Á;apply Á;funext u v
  let h := b (S.s u) (S.s v)
  rw [S.right,S.right] at h
  let l := left (S.s (u*v)) (Ἱ S u v)
  change t.1 (S.s u*S.s v*(S.s (u*v))⁻¹*S.s (u*v))=t.1 (Ἱ S u v).1+t.1 (S.s (u*v)) at l
  rw [℉] at l
  change t.1 (S.s v)+t.1 (S.s (u*v))+t.1 (S.s u)=t.1 (Ἱ S u v).1-c.1 u v
  grind
def ᾮ (d : 𝕲 p)
    (b : ∀ χ : Y→*Ἵ,p.ker ≤ χ.ker) :
    Į (Ē p) ≃ₗ[Ú] 𝕴 (õ p) := by
  let S := K p d
  exact LinearEquiv.ofBijective (((ἄ S).toZModLinearMap 2).codRestrict _ (ὧ S)) ⟨λ _ _ e => ὦ S b (Å ú e),
    λ y => by obtain ⟨a,f⟩ := ῀ S y.1 y.2;exact ⟨a,Á f⟩⟩
end
abbrev ℔ (d : ℕ) := d + d*(d-1)/2
lemma ᾄ (d : ℕ) : 2*℔ d = d^2+d := by
  cases d with
  | zero => decide
  | succ n =>
    let a : 2*((n+1)*n/2)=(n+1)*n := by
      rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
      · have h' : (n+1)*n=2*((n+1)*k) := by rw [h];ring
        rw [h',𝕖 _ (by decide)]
      · have h' : (n+1)*n=2*((k+1)*n) := by rw [h];ring
        rw [h',𝕖 _ (by decide)]
    dsimp only [℔]
    simp only [𝓒] at *
    nlinarith only [a]
lemma ἧ {Y V : Type} [È Y] [È V] [Í Y] [Í V]
    (p : Y→*V) (e : 𝕲 p) (b : p.ker=À Y) {s : ℕ}
    (d : card (À (Y ⧸ Æ Y))=2^s) :
    finrank Ú (𝕳 (õ p))+s=Ἥ V := by
  let h := (ᾮ e (λ χ => b ▸ (show À Y≤χ.ker by
      apply (Ã _).mpr
      rintro _ ⟨u,rfl⟩
      change χ (u*u)=1
      rw [ď]
      exact (show ∀v : Ἵ,v*v=1 by decide) _))).finrank_eq
  rw [ᾕ p b d] at h
  let a := Ï (õ p)
  rw [←h] at a
  exact a
lemma Ÿ {Y : Type} [È Y] [Í Y] {d s : ℕ}
    (p : Y→*Ü d) (b : 𝕲 p) (e : p.ker=À Y)
    (a : card (À (Y ⧸ Æ Y))=2^s) :
    finrank Ú (𝕳 (õ p))+s=d*(d+1)/2 := by
  rw [ἧ p b e a,Γ]
  let h := ᾄ d
  dsimp [℔] at h
  let eq : d*(d+1)=d^2+d := by ring
  rw [eq,←h]
  omega
section
variable {Q : Type} [È Q] {m d s : ℕ}
lemma ⅎ (x : Ū Q m) (g : Æ Q=⊥) (f : card (À Q)=2^s) :
    card (À (x.group ⧸ Æ x.group))=2^s := by
  let ⟨e⟩ := (show Ĕ ((x.group ⧸ Æ x.group) ≃* Q) by
      exact ⟨(QuotientGroup.quotientMulEquivOfEq (ř (by
        intro u a
        let h := ť x.𝖌 x.𝖉 ⟨u,a,rfl⟩
        rw [g] at h; exact h) x.𝖊)).trans
        (QuotientGroup.quotientKerEquivOfSurjective x.𝖌 x.𝖉)⟩)
  let b := Ą (e.subgroupMap (À _)).toEquiv
  change card (À _) = card ((À _).map (𝕼 e)) at b
  rw [Ă (𝕼 e) e.surjective] at b
  exact b.trans f
def Ŏ (p : Q →* Ü d) (x : Ū Q m) := p.comp x.𝖌
lemma ἅ (p : Q →* Ü d) (a : p.ker=À Q) (x : Ū Q m) :
    (Ŏ p x).ker=À x.group := by
  let eq := Subgroup.comap_map_eq_self (x.𝖊.trans (Δ x.group))
  rwa [Ă x.𝖌 x.𝖉,←a] at eq
instance finite_h₂ (G : Type*) [È G] [Í G] : Í (ϕ G) :=
  þ _ (Ç _)
lemma ῎ (i : ℕ) (x : Ū Q m) (P : ϕ x.group→Prop) (e : Ū Q m→Prop)
    [DecidablePred e] (h : ∀z : Ϧ x,e (Å x z)→P z.val) :
    ((ĵ i x).filter e).card ≤ card {z : ϕ x.group // P z} := by
  let S := (ĵ i x).filter e
  let b (y : S) : ∃ a : Ϧ x, y.val=Å x a :=
    (἖.mp (ὲ y.2).1).2
  let a (y : S) := (b y).choose
  let f (y : S) : y.val=Å x (a y) := (b y).choose_spec
  let g (y : S) : {z : ϕ x.group // P z} :=
    ⟨(a y).val,h _ ((f y) ▸ (ὲ y.2).2)⟩
  simpa only [𝒱,S] using É g (by
    intro y w eq
    let eq' : a y=a w := Á (Å (λ z =>z.val) eq)
    exact Á ((f y).trans ((Å (Å x) eq').trans (f w).symm)))
lemma 𝔜 (i : ℕ) (x : Ū Q m) : (ĵ i x).card ≤ 2^(Ἥ x.group) := by
  simpa [
    ò (K:=Ú) (V:=ϕ x.group),ø,Ἥ] using (῎ i x (λ _=>True) (λ _=>True) (λ _ _=>trivial))
lemma Ũ {G : Type*} [È G] (z : ϕ G) : ě (Ġ z)=z :=
  (Ç (𝕳 (ý G)) z).choose_spec
def height (b i : ℕ) (x : Ū Q m) := if i=x.𝖋 then Ἥ x.group-b else 0
lemma 𝓾 {b i : ℕ} {x y : Ū Q m} (g : y∈ĵ i x) (n : b < Ἥ x.group)
    (hν : ∀a : Ϧ x, a.val≠0) :
    height b (i+1) y ≤ height b i x+y.𝖎 ∧
      (y.𝖍=false → height b (i+1) y+1 ≤ height b i x) := by
  obtain ⟨rfl,z,rfl⟩ := ἖.mp g
  let c := Ġ z.val
  let f := (Ἤ c (ᾒ _ ((Ũ z.val) ▸ hν z))).1
  rw [←Ϟ,Ũ] at f
  let o := 𝒨 c
  let k : (Å x z).𝖋=x.𝖋+1 := rfl
  simp only [height,k,if_true]
  constructor
  · change Ἥ c.û-b ≤ Ἥ x.group-b+Ἔ z.val
    omega
  · intro j
    let e := of_decide_eq_false j
    rw [←Ũ z.val,⅄] at e
    change ¬(0 < finrank Ú (ᾘ c) ∨ epsilon c=1) at e
    let hε : epsilon c=0 := by omega
    let hâ : finrank Ú (ᾘ c)=0 := by omega
    let l := Ϟ c
    rw [Ũ] at l
    change Ἥ c.û-b+1 ≤ Ἥ x.group-b
    omega
end
section
variable {Y V : Type} [È Y] [È V] (p : Y→*V) (c : ó Y)
lemma Ἦ : ě c ∈ 𝕳 (õ p) ↔
    ∃ b : ó V, ∃ f : c.û →* b.û, b.Č.comp f=p.comp c.Č ∧
      f ĉ=ĉ := by
  constructor
  · rintro ⟨x,l⟩
    obtain ⟨z,rfl⟩ := Ç (𝕳 (ý V)) x
    let b := Ų z
    let ⟨t,ht⟩ := (œ _).mp (show (𝕷 (Ϗ p z) : ϕ Y)=𝕷 c.ϥ from l)
    let o (x y : Y) : t.1 y+t.1 (x*y)+t.1 x=b.1 (p x) (p y)-c.1 x y :=
      Å (λ a : ċ Y => a.1.1 x y) ht
    let f : c.û →* b.û := {
      toFun v := (p v.1,v.2+t.1 v.1)
      map_one' := Ğ p.map_one (by change 0+t.1 1=0;rw [Ľ];exact t.2)
      map_mul' x y := Ğ (p.map_mul x.1 y.1) (by
        change x.2+y.2+c.1 x.1 y.1+t.1 (x.1*y.1)=(x.2+t.1 x.1)+(y.2+t.1 y.1)+b.1 (p x.1) (p y.1)
        linear_combination (norm := (ring_nf; simp [ŷ])) o x.1 y.1) }
    exact ⟨b,f,rfl,Ğ p.map_one (by change 1+t.1 1=1;rw [show t.1 1=0 from t.2,ğ])⟩
  · rintro ⟨b,f,m,n⟩
    let g (v : c.û) : (f v).1=p v.1 := ķ m v
    let d (x : Y) : c.û := (x,0)
    let e : c.û := ĉ
    let t (x : Y) := (f (d x)).2
    let j (v : Y) (i : Ú) : (f ((v,i) : c.û)).2=t v+i := by
      rcases bit_cases i with rfl|rfl
      · exact (ğ _).symm
      · have k : ((v,1) : c.û)=d v*e := by
          change (v,1)=c.prod (v,0) (1,1)
          simp [prod,c.𝖈]
        rw [k,f.map_mul,show f e=ĉ from n]
        change (f (d v)).2+1+b.1 (f (d v)).1 1=t v+1
        rw [b.𝖈,ğ]
    refine ⟨ě b,(œ _).mpr ?_⟩
    refine ⟨⟨t,(Å (λ z : b.û => z.2) f.map_one)⟩,?_⟩
    apply Á;apply Á;funext u v
    let h := Å (λ z : b.û=>z.2) (f.map_mul (d u) (d v))
    change (f ((u*v,0+0+c.1 u v):c.û)).2=(f (d u)).2+(f (d v)).2+b.1 (f (d u)).1 (f (d v)).1 at h
    rw [Ľ,Ľ,j,g (d u),g (d v)] at h
    change t (u*v)+c.1 u v=t u+t v+b.1 (p u) (p v) at h
    change t v+t (u*v)+t u=b.1 (p u) (p v)-c.1 u v
    linear_combination (norm := (ring_nf; simp [ŷ])) h
lemma ϸ {X : Type} [È X] (b : ó X) (k : b.Č.ker) :
    k.1*k.1=1 := by
  rcases k with ⟨⟨x,i⟩,h⟩
  change x=1 at h
  subst x
  change b.prod (1,i) (1,i)=(1,0)
  simp [prod,b.𝖉,ü]
lemma ᾵ {X E : Type} [È X] [È E]
    (b : ó X) (f : E →* b.û) (a : ∀x:X,x*x=1) :
    Æ E ≤ f.ker := by
  let sq : À E ≤ (b.Č.comp f).ker := by
    apply (Ã _).mpr
    rintro _ ⟨y,rfl⟩
    change (b.Č.comp f) (y*y)=1
    rw [ď];exact a _
  apply (Ã _).mpr
  rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
  · change f (w.1*w.1)=1
    rw [f.map_mul]
    exact ϸ b ⟨f w.1,sq w.2⟩
  · change f ⁅w.1,x⁆=1
    rw [Ĉ,᾽]
    exact (Ñ (b.Ϭ (sq w.2)) (f x)).symm
lemma ὖ (d : 𝕲 p)
    (a : Ē (p.comp c.Č))
    (e : (a.1 ⟨ĉ,show p 1=1 from ἀ p⟩).toAdd=1) :
    ě c ∈ 𝕳 (õ p) := by
  let g := p.comp c.Č
  let S := K g (d.comp c.Ν)
  let A := 𝕡 a
  let b := Ų (ĺ S A)
  let f : c.û →* b.û := {
    toFun x := (g x,ć S A x)
    map_one' := Ğ g.map_one (ϝ S A)
    map_mul' x y := Ğ (g.map_mul x y) (ἆ S A x y) }
  apply (Ἦ p c).mpr
  exact ⟨b,f,rfl,Ğ (ἀ p) ((ἇ S A ⟨ĉ,show p 1=1 from ἀ p⟩).trans e)⟩
end
section
lemma ᾱ {A : Type} [È A] [Í A]
    (a : ∀x:A,x*x=1) (w : A) (b : w≠1) :
    ∃ χ : A →* Ἵ,(χ w).toAdd=1 := by
  let d : Ά 2 A := λ u => ⟨1,by simpa [pow_one,ζ] using a u⟩
  let ⟨s,hsize⟩ := d.exists_card_eq
  let ⟨i⟩ := ė a hsize
  let e : ∃ j, (i w).toAdd j≠0 := by
    by_contra! h
    exact (b) (i.injective ((show i w=1 from funext h).trans i.map_one.symm))
  let ⟨j,hj⟩ := e
  let χ : A →* Ἵ :=
    (show ù (V s) →* Ἵ from
      { toFun := λ x=>.ofAdd (x.toAdd j)
        map_one' := rfl
        map_mul' _ _ := rfl }).comp (𝕼 i)
  exact ⟨χ,(bit_cases _).resolve_left hj⟩
variable {E Y V : Type} [È E] [È Y] [È V]
lemma ᾏ (f : E→*Y) (l : 𝕲 f)
    (m : f.ker ≤ 𝕹 E) (n : ∀x:f.ker,x.1*x.1=1)
    (w : E) (j : f w∈À Y) :
    let q := mk' (Æ E)
    q w∈𝕹 (E ⧸ Æ E) ∧ q w*q w=1 := by
  let q := mk' (Æ E)
  let g := Ë (Æ E)
  let ⟨v,hv,e⟩ := (Ă f l).ge j
  let k : f.ker := ⟨v⁻¹*w,by change f (_*_)=1;rw [ď,map_inv,e,inv_mul_cancel]⟩
  let eq : w=v*k.1 := by simp [k]
  let b : q v∈𝕹 (E ⧸ Æ E) := (Ž E).1
    ((Ă q g).le ⟨v,hv,rfl⟩)
  let d : q v*q v=1 := Å ú ((Ž E).2
    ⟨q v,(Ă q g).le ⟨v,hv,rfl⟩⟩)
  let h : q k.1∈𝕹 (E ⧸ Æ E) := by
    apply İ
    intro z
    obtain ⟨x,rfl⟩ := g z
    rw [←ď,←ď,Ñ (m k.2) x]
  let i : q k.1*q k.1=1 := (q.map_mul ..).symm.trans (by rw [n k,ἀ])
  change q w∈_ ∧ q w*q w=1
  rw [eq,q.map_mul]
  refine ⟨(𝕹 _).mul_mem b h,?_⟩
  let a : 𝒹 (q v) (q k.1) := (Ñ b _).symm
  calc
    q v * q k.1 * (q v * q k.1) = (q v*q k.1)^2 := (ζ _).symm
    _ = q v ^ 2*q k.1^2 := a.mul_pow 2
    _ = 1 := by rw [ζ,ζ,d,i,one_mul]
lemma ῃ [Í E] (p : Y→*V) (j : p.ker=À Y)
    (f : E→*Y) (k : 𝕲 f) (m : f.ker ≤ 𝕹 E)
    (n : ∀x:f.ker,x.1*x.1=1) (z : f.ker) (i : z.1∉Æ E) :
    ∃ a : Ē (p.comp f),(a.1 ⟨z.1,by change p (f z.1)=1;rw [show f z.1=1 from z.2,ἀ]⟩).toAdd=1 := by
  let q := mk' (Æ E)
  let g := p.comp f
  let W := g.ker.map q
  let h := (q.comp g.ker.subtype).codRestrict W (λ x=>⟨x.1,x.2,rfl⟩)
  let d (w : g.ker) := ᾏ f k m n w.1 (j ▸ (show f w.1∈p.ker from w.2))
  let sq (v : W) : v*v=1 := by
    let ⟨w,hw,e⟩ := v.2
    apply Á
    change v.1*v.1=1
    rw [←e]
    exact (d ⟨w,hw⟩).2
  let b : g.ker := ⟨z.1,by change p (f z.1)=1;rw [show f z.1=1 from z.2,ἀ]⟩
  let ⟨χ,hχ⟩ := ᾱ sq (h b) (by
    intro l;apply i
    exact (é _).mp (Å ú l))
  refine ⟨⟨(χ.comp h),?_⟩,hχ⟩
  intro x w
  apply Å χ
  apply Á
  change q (x*w.1*x⁻¹)=q w.1
  rw [ď,ď,map_inv,Ñ (d w).1 (q x),ĥ]
end
section
variable {Y V : Type} [È Y] [È V] [Í Y]
lemma ᾜ (p : Y→*V) (g : 𝕲 p) (i : p.ker=À Y)
    (j : ∀x:V,x*x=1) (c : ó Y) :
    (ĉ : c.û) ∈ Æ c.û ↔ ě c ∉ 𝕳 (õ p) := by
  constructor
  · intro d h
    let ⟨b,f,_,hbit⟩ := (Ἦ p c).mp h
    let e : f (ĉ : c.û)=1 := ᾵ b f j d
    rw [hbit] at e
    exact (by decide : (1:Ú)≠0) (Å (λ w => w.2) e)
  · intro h
    by_contra d
    let ⟨a,ha⟩ := ῃ p i c.Č c.Ν c.Ϭ
      (ϸ c) ⟨ĉ,(let b := c; rfl)⟩ d
    exact h (ὖ p c g a ha)
lemma ὒ {d : ℕ} (p : Y→*Ü d)
    (a : 𝕲 p) (b : p.ker=À Y) (c : ó Y) :
    (ĉ : c.û) ∈ Æ c.û ↔ ě c ∉ 𝕳 (õ p) :=
  ᾜ p a b (λ x => show x.toAdd+x.toAdd=0 from ō _) c
end
lemma ᾰ {a exceptional d s i K : ℕ} (m : 64 ≤ d)
    (e : 16*s ≤ d) (f : 8*i ≤ d) (n : K ≤ d*(s+i)+s)
    (b : exceptional*2^(d*(d-1)/2) ≤ a*2^(d+1+K)) :
    exceptional*2^(d^2/4) ≤ a := by
  let l := Ó d e
  let k := Ó d f
  let j := 𝕬 (d^2) 4
  let h := Å (d*·) (show d-1+1=d by omega)
  let g := Ó d m
  apply ℴ (c := 2^(d+1+K)) _ (by positivity)
  rw [ὃ,←Ā]
  exact (Ó exceptional (Ð (by
    apply (Nat.le_div_iff_mul_le Ĵ).mpr
    nlinarith))).trans b
section
structure 𝓩 (d s : ℕ) where
  group : ê
  𝖈 : card group=2^(d+s)
  𝖍 : group →* Ü d
  𝖉 : 𝕲 𝖍
  𝖊 : 𝖍.ker=À group
  𝖋 : Æ group=⊥
  𝖌 : card (À group)=2^s
variable {d s : ℕ} (R : 𝓩 d s)
abbrev δ := Ū R.group (d+s)
abbrev 𝓐 (d s : ℕ) := d*(d+1)/2-s
lemma 𝒩 (d : ℕ) : d*(d-1)/2+d=d*(d+1)/2 := by
  let h := ᾄ d
  dsimp [℔] at h
  rw [show d*(d+1)=d^2+d by ring,←h]
  omega
lemma ὺ (x : δ R) :
    finrank Ú (𝕳 (õ (Ŏ R.𝖍 x)))=𝓐 d s := by
  let h := (let p := R.𝖍; let e := R.𝖉; let b := R.𝖊; let f := R.𝖋; let a := R.𝖌; Ÿ (Ŏ p x) (e.comp x.𝖉) (ἅ p b x) (ⅎ x f a))
  dsimp [𝓐];omega
lemma Ῥ (x : δ R) : 𝓐 d s ≤ Ἥ x.group := by
  rw [←ὺ R x]
  exact 𝕩 _
lemma ᾣ (x : δ R) : 𝓐 d s+height (𝓐 d s) x.𝖋 x=Ἥ x.group := by
  simp [height]
  let h := Ῥ R x
  omega
lemma allowed_outside (x : δ R) (a : Ϧ x) :
    a.1∉𝕳 (õ (Ŏ R.𝖍 x)) := by
  rw [←Ũ a.1]
  exact (ὒ (Ŏ R.𝖍 x) (R.𝖉.comp x.𝖉) (ἅ _ R.𝖊 x) _).mp (a.2 rfl)
lemma 𝓞 (x : δ R) (a : Ϧ x) : 𝓐 d s < Ἥ x.group := by
  let S := 𝕳 (õ (Ŏ R.𝖍 x))
  let b : S<⊤ := lt_top_iff_ne_top.mpr (λ e=>allowed_outside R x a (show a.1∈S from e.symm ▸ 𝔡))
  let h := Submodule.finrank_lt_finrank_of_lt b
  rw [ℷ,ὺ] at h
  exact h
def 𝔴 (i : ℕ) (x : δ R) := if i=x.𝖋 then d*(s+i)+(d*(d-1)/2+d)-Ἥ x.group else 0
lemma 𝔐 (i : ℕ) (x : δ R) : 𝔴 R i x ≤ d*(s+i)+s := by
  by_cases h : i=x.𝖋
  · rw [𝔴,if_pos h,𝒩]
    let a := Ῥ R x
    dsimp [𝓐] at a
    omega
  · simp [𝔴,h]
lemma 𝔭 {i : ℕ} (x : δ R) (P : ϕ x.group→Prop)
    (b : δ R→Prop) [DecidablePred b]
    (e : ∀a : Ϧ x,b (Å x a)→P a.1) {n k : ℕ}
    (g : card {z:ϕ x.group // z∉𝕳 (õ (Ŏ R.𝖍 x)) ∧ P z}*n ≤
      card {z:ϕ x.group // z∉𝕳 (õ (Ŏ R.𝖍 x))}*k) :
    ((ĵ i x).filter b).card*n ≤ 2^(Ἥ x.group)*k := by
  apply ((Ä n (῎ i x (λ z=>z∉𝕳 (õ (Ŏ R.𝖍 x)) ∧ P z) b (λ a h=>And.intro (allowed_outside R x a) (e a h)))).trans g).trans
  apply Ä k
  let f := É
    (ú : {z:ϕ x.group // z∉𝕳 (õ (Ŏ R.𝖍 x))}→ϕ x.group)
    ἁ
  rwa [ò (K:=Ú) (V:=ϕ x.group),ø] at f
lemma 𝓧 (x : δ R) : card x.group=2^(d+(s+x.𝖋)) := by
  rw [x.𝖈,ι]
lemma 𝓹 (x : δ R) : (Ŏ R.𝖍 x).ker ≤ 𝕸 x.group :=
  (ἅ _ R.𝖊 x).le.trans (ς (𝓧 R x))
lemma 𝔑 {i : ℕ} (x : δ R) (g : 64 ≤ d) (e : 16*s ≤ d) (f : 8*i ≤ d) :
    ((ĵ i x).filter (λ y=>y.𝖍)).card*2^(d^2/4) ≤ 2^(𝓐 d s+height (𝓐 d s) i x) := by
  by_cases b : i=x.𝖋
  · subst i
    rw [ᾣ]
    apply ᾰ g e f (𝔐 R x.𝖋 x)
    simpa [𝔴,if_true] using (𝔭 R (i:=x.𝖋) x exceptional (λ v=>v.𝖍) (λ a h=>of_decide_eq_true h) (ᾪ (𝓧 R x) (Ŏ R.𝖍 x) (R.𝖉.comp x.𝖉) (𝓹 R x) (by omega : 1 ≤ d)))
  · simp [ĵ,b]
end
lemma ὴ {G H : Type*} [È G] [È H] (f : G→*H) :
    (À G).map f ≤ À H := by
  rw [À,Ê,Ã]
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact (ď f x x).symm ▸ Â ⟨f x,rfl⟩
lemma ᾅ {G H : Type*} [È G] [È H] (f : G→*H) :
    (Æ G).map f ≤ Æ H := by
  rw [Æ,Ê,Ã]
  let a (x : À G) : f x.1∈À H := ὴ f ⟨x.1,x.2,rfl⟩
  rintro _ ⟨_,(⟨x,rfl⟩|⟨⟨x,y⟩,rfl⟩),rfl⟩
  · rw [ď];exact Â (.inl ⟨⟨_,a x⟩,rfl⟩)
  · rw [Ĉ];exact Â (.inr ⟨(⟨_,a x⟩,f y),rfl⟩)
lemma ᾇ (G : Type*) [È G] : (À G).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr (λ e=>ὴ (𝕼 e))
lemma ϡ {G : Type*} [È G] (H : î G) (h : À G ≤ H) :
    H.Normal := by
  constructor
  intro x a g
  let e : g*x*g⁻¹=⁅g,x⁆*x := by rw [ū];group
  exact e ▸ H.mul_mem (h (ŗ G (æ g x).2)) a
lemma 𝒻 {G : Type} [È G] [Í G] {m : ℕ}
    (b : card G=2^m) (h : À G ≤ Æ G) : À G=⊥ := by
  induction m generalizing G with
  | zero =>
    let d := (Nat.card_eq_one_iff_unique.mp (b)).1
    exact eq_bot_iff.mpr (λ x _=>𝕮 (d.elim x 1))
  | succ m ih =>
    let ⟨u,_,hz,ho⟩ := ŏ ŀ (ň b) ⊤
      (by rw [ᾧ,b];exact ℸ _ (Ῠ _))
    let N := 𝕺 u
    let _ := ń u hz
    let q := mk' N
    let sq := Ë N
    let e : À (G ⧸ N) ≤ Æ (G ⧸ N) := by
      rw [←Ă q sq,←Ř q sq]
      exact Subgroup.map_mono h
    let g := ih (Ŷ Ĵ ho b) e
    let f : À G ≤ N := (ô N) ▸
      (Ŭ _).mp ((Ă q sq).trans g)
    let a : card N=2 := (Κ u).trans ho
    let bit (x : N) : x*x=1 := by
      simpa [a,ζ] using (pow_card_eq_one' (x:=x))
    let z := ῦ b (by rw [Ě b];exact f.trans (ļ hz))
      (λ x=>by
        exact Á (Å (λ z =>z.1) (bit ⟨x.1,(f ((Ě b).le x.2))⟩)))
    exact eq_bot_iff.mpr (h.trans z.le)
lemma Ἢ {G : Type} [È G] [Í G] {m : ℕ} (r : card G=2^m)
    (H : î G) (o : À G ≤ H)
    (i : À G≤(À H).map (𝕻 H) ⊔ Æ G) :
    (À H).map (𝕻 H)=À G ∧
      (Æ H).map (𝕻 H)=Æ G := by
  let h := (show (À H).map (𝕻 H)=À G by
      let := ϡ H o
      let := ᾇ H
      let K := (À H).map (𝕻 H)
      let q := mk' K
      let sq := Ë K
      let le := Subgroup.map_mono (f:=q) i
      rw [Ă q sq,𝕫,((Ŭ _).mpr (ô K).ge),bot_sup_eq,Ř q sq] at le
      let ⟨n,hn⟩ := ((ň r).to_quotient K).exists_card_eq
      exact ř (ὴ (𝕻 H)) (((Ŭ _).mp ((Ă q sq).trans (𝒻 hn le))).trans (ô K).le))
  exact ⟨h,(let hΦ := h; show (Æ H).map (𝕻 H)=Æ G by
      let := ϡ H o
      let K := (Æ H).map (𝕻 H)
      let q := mk' K
      let h := q.comp (𝕻 H)
      let d (x : H) (hx : x∈Æ H) : h x=1 := (é _).mpr ⟨x,hx,rfl⟩
      let a (x : À H) : h x.1*h x.1=1 := by
        rw [←ď]
        exact d _ (Â (.inl ⟨x,rfl⟩))
      let b (x : À H) (y : H) : h x.1*h y=h y*h x.1 := by
        apply ę
        rw [←Ĉ]
        exact d _ (Â (.inr ⟨(x,y),rfl⟩))
      let l (g : G) (x : H) (hx : x∈À H) :
          q (g*x.1*g⁻¹)=h x := by
        let h' := q.comp ((MulAut.conj g).toMonoidHom.comp (𝕻 H))
        apply MonoidHom.eqOn_closure (f:=h') (g:=h) (s:=𝕶 (λ y : H=>y*y)) _ hx
        rintro _ ⟨y,rfl⟩
        let n := ⁅g,y.1⁆
        let ⟨w,hw,he⟩ := (hΦ.ge (ŗ G (æ g y.1).2))
        let p : g*y.1*g⁻¹=w.1*y.1 := by rw [←show n=w.1 from he.symm];dsimp [n,ū];group
        let eq : h' y =h w*h y := by change q (g*y.1*g⁻¹)=q w.1*q y.1;rw [p,ď]
        rw [ď,ď,eq]
        calc
          h w*h y*(h w*h y) = (h w*(h y*h w))*h y := by group
          _ = (h w*h w)*(h y*h y) := by rw [←(b ⟨w,hw⟩ y)];group
          _ = h y*h y := by rw [a ⟨w,hw⟩,one_mul]
      refine ř (ᾅ (𝕻 H)) ?_
      change Æ G ≤ K
      rw [←ô K,Æ,Ã]
      rintro _ (⟨x,rfl⟩|⟨⟨x,g⟩,rfl⟩)
      · obtain ⟨v,j,e⟩ := hΦ.ge x.2
        change q (x.1*x.1)=1
        rw [←e,ď]
        exact a ⟨v,j⟩
      · obtain ⟨v,j,e⟩ := hΦ.ge x.2
        let k := l g v j
        change q (g*v.1*g⁻¹)=q v.1 at k
        rw [ď,ď,map_inv] at k
        change q ⁅x.1,g⁆=1
        rw [←e,Ĉ]
        exact Ň (mul_inv_eq_iff_eq_mul.mp k).symm)⟩
def ℩ {E G : Type*} [È E] [È G] (f : E→*G) (H : î G) :
    H.comap f →* H := (f.comp (H.comap f).subtype).codRestrict H (λ x=>x.2)
lemma ό {E G : Type*} [È E] [È G]
    (f : E→*G) (a : 𝕲 f) (H : î G) :
    𝕲 (℩ f H) := by
  intro x
  let ⟨y,hy⟩ := a x.1
  exact ⟨⟨y,show f y∈H from hy ▸ x.2⟩,Á hy⟩
lemma ℬ {E G : Type} [È E] [Í E] [È G] {m : ℕ}
    (g : card E=2^m) (f : E→*G) (e : 𝕲 f)
    (d : f.ker ≤ Æ E) (H : î G) (i : À G ≤ H)
    (hΦ : (À H).map (𝕻 H)=À G) :
    (Æ (H.comap f)).map (H.comap f).subtype=Æ E := by
  let M := H.comap f
  let sq : À E ≤ M :=
    λ x a=>i ((ὴ f) (show f x ∈ (À E).map f from ⟨x,a,rfl⟩))
  apply (Ἢ g M sq _).2
  intro x a
  let ⟨v,hv,he⟩ := hΦ.ge ((ὴ f) (show f x∈(À E).map f from ⟨x,a,rfl⟩))
  let ⟨w,hw,j⟩ := (Ă (℩ f H) (ό f e H)).ge hv
  let ew' : f w.1=f x := (Å ú j).trans he
  let b : x*w.1⁻¹∈(À M).map (𝕻 M) ⊔ Æ E := (show Æ E ≤ (À M).map (𝕻 M) ⊔ Æ E from 𝒰) (d (by rw [MonoidHom.mem_ker,ď,map_inv,ew',Ů]))
  simpa [℉] using 𝔁 _ b ((show (À M).map (𝕻 M) ≤ (À M).map (𝕻 M) ⊔ Æ E from ᾞ) (show w.1∈(À M).map (𝕻 M) from ⟨w,hw,rfl⟩))
def υ {G : Type*} [È G] (c : ó G) (H : î G) : ó H :=
  Ų (Ϗ (𝕻 H) c.ϥ)
def ῠ {G : Type*} [È G] (c : ó G) (H : î G) :
    (υ c H).û ≃* H.comap c.Č where
  toFun z := ⟨(z.1.1,z.2),z.1.2⟩
  invFun z := (⟨z.1.1,z.2⟩,z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
lemma 𝔒 {G : Type*} [È G] (c : ó G) (S : î c.û)
    (h : ĉ∈S) : c.Č.ker ≤ S := by
  rintro ⟨x,t⟩ (a : x=1)
  subst x
  rcases bit_cases t with rfl|rfl
  · exact S.one_mem
  · exact h
lemma ᾎ {G : Type} [È G] [Í G] {m : ℕ}
    (f : card G=2^m) (H : î G) (g : À G ≤ H)
    (hΦ : (À H).map (𝕻 H)=À G) (c : ó G) :
    ĉ∈Æ (υ c H).û ↔ ĉ∈Æ c.û := by
  let e := ῠ c H
  let M := H.comap c.Č
  let b : card c.û=2^(m+1) := by rw [c.ῒ,f,𝓑,Ħ]
  constructor
  · intro a
    let d : e (ĉ:(υ c H).û)∈Æ M :=
      ᾅ (𝕼 e) ⟨_,a,rfl⟩
    exact ᾅ (𝕻 M) ⟨_,d,rfl⟩
  · intro h
    let ⟨x,a,he⟩ := (ℬ b c.Č c.Ν (𝔒 c _ h) H g hΦ).ge h
    let eq' : x=e (ĉ:(υ c H).û) := Á he
    rw [eq'] at a
    let ⟨y,hy,ey⟩ := (Ř (𝕼 e) e.surjective).ge a
    exact e.injective ey ▸ hy
lemma ὶ {I G : Type} [Ἑ I] [È G] [Í G] (f : I→G)
    (gen : 𝕵 (𝕶 f)=⊤) :
    ∃S : Ĭ I, 𝕵 (f '' (S : Set I))=⊤ ∧ 2^S.card ≤ card G := by
  let H (S : Ĭ I) := 𝕵 (f '' (S : Set I))
  let C := Finset.univ.filter (λ S =>2^S.card ≤ card (H S))
  let ne : C.Nonempty := ⟨∅,Ὶ ⟨Ţ _,by simp [H]⟩⟩
  let ⟨S,hs,maxH⟩ := C.exists_max_image (λ S=>card (H S)) ne
  let b := (ὲ hs).2
  let e : H S=⊤ := by
    by_contra h
    let a : ∃i,f i∉H S := by
      by_contra! hall
      exact h (𝔸 (gen ▸ (Ã (H S)).mpr (by rintro _ ⟨i,rfl⟩;exact hall i)))
    let ⟨i,hi⟩ := a
    let T := insert i S
    let o : i∉S := λ k=>hi (Â ⟨i,k,rfl⟩)
    let sub : H S ≤ H T := Subgroup.closure_mono (Set.image_mono (by intro x p;exact Finset.mem_insert_of_mem p))
    let g : ¬H T ≤ H S := λ h'=>hi (h' (Â ⟨i,Finset.mem_insert_self ..,rfl⟩))
    let j := (H S).relIndex (H T)
    let m : 0 < j := ⅋
    let q : j≠1 := λ h'=> g (Subgroup.relIndex_eq_one.mp h')
    let eq : j*card (H S)=card (H T) := by
      rw [←Ą (Ἶ sub).toEquiv]
      exact ((H S).subgroupOf (H T)).index_mul_card
    let l := eq ▸ Ä _ (show 2 ≤ j by omega)
    let n : T∈C := Ὶ ⟨Ţ _,by
      rw [show T.card=S.card+1 from Ὑ o,pow_succ',Ħ 2]
      exact (Ä 2 b).trans ((Ħ ..).le.trans l)⟩
    let r := maxH T n
    let d := ⅋ (α:=H S)
    omega
  refine ⟨S,e,b.trans (H S).card_le_card_group⟩
lemma ὑ {d p : ℕ} (g : 0 < p) {G : Type*} [È G] (z : Ù d → G)
    (e : ∀ i, z i^p=1) (k : À1 λ i j => 𝒹 (z i) (z j)) :
    Í (𝕵 (𝕶 z)) ∧ card (𝕵 (𝕶 z)) ≤ p^d := by
  let S (i : Ù d) := 𝕺 (z i)
  let b : À1 (λ i j => ∀ (x:S i) (y:S j), 𝒹 ((S i).subtype x) ((S j).subtype y)) := by
    change À1 (λ i j => ∀ (x:S i) (y:S j), 𝒹 (x:G) (y:G))
    intro i j h x y
    let ⟨u,hu⟩ := x.2
    let ⟨v,hv⟩ := y.2
    rw [←hu,←hv]
    exact ((k h).zpow_left _).zpow_right _
  let f := MonoidHom.noncommPiCoprod (λ i => (S i).subtype) b
  let _ (i : Ù d) : Í (S i) := Nat.finite_of_card_ne_zero (by
    rw [Κ]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,g,e i⟩).orderOf_pos.ne')
  let a (i : Ù d) : card (S i) ≤ p := by
    rw [Κ]
    exact 𝔢 g (orderOf_dvd_of_pow_eq_one (e i))
  let sub : 𝕵 (𝕶 z) ≤ f.range := by
    apply (Ã _).mpr
    rintro _ ⟨i,rfl⟩
    rw [MonoidHom.noncommPiCoprod_range (λ i => (S i).subtype) (hcomm := b)]
    exact ((le_iSup (λ i => (S i).subtype.range) i)) (⟨⟨z i,𝕍 _⟩,rfl⟩)
  let _ := þ f.rangeRestrict f.rangeRestrict_surjective
  refine ⟨(ą (Subgroup.inclusion sub) (Ω sub)), ?_⟩
  calc
    _ ≤ card f.range := É _ (Ω sub)
    _ ≤ card ((i:Ù d) → S i) := Õ _ f.rangeRestrict_surjective
    _ = ∏ i : Ù d, card (S i) := 𝓬
    _ ≤ ∏ _ : Ù d, p := Finset.prod_le_prod' (λ i _ => a i)
    _ = _ := by simp
lemma ℥ {Y : Type} [È Y] (x y : Y ⧸ À Y) : 𝒹 x y := by
  let h (a : Y ⧸ À Y) : a*a=1 := by
    obtain ⟨w,rfl⟩ := Ë (À Y) a
    rw [←ď]
    exact (é _).mpr (Â ⟨w,rfl⟩)
  let b (a : Y ⧸ À Y) : a⁻¹=a := ℊ (h a)
  exact calc x*y = (x*y)⁻¹ := (b _).symm
             _ = y*x := by rw [𝕭,b,b]
lemma ᾊ (Y : Type) [È Y] [Í Y] {s : ℕ}
    (l : card (À (Y ⧸ Æ Y))=2^s) :
    ∃ H : î Y, À Y ≤ H ∧
      À Y ≤ (À H).map (𝕻 H) ⊔ Æ Y ∧
      (À Y).relIndex H ≤ 2^s := by
  let _ := Ć Y
  let Q := Y ⧸ Æ Y
  let π := mk' (Æ Y)
  let sq (y:Y) : À Q := ⟨π y*π y,Â ⟨π y,rfl⟩⟩
  let gen : 𝕵 (𝕶 sq)=⊤ := by
    let D := 𝕵 (𝕶 sq)
    let d : À Q ≤ D.map (À Q).subtype := by
      apply (Ã _).mpr
      rintro _ ⟨w,rfl⟩
      obtain ⟨y,rfl⟩ := Ë (Æ Y) w
      exact ⟨sq y,Â ⟨y,rfl⟩,rfl⟩
    apply 𝔸
    intro z _
    let ⟨v,hv,h⟩ := d z.2
    exact (Á h : v=z) ▸ hv
  let ⟨T,hgen,hnum⟩ := ὶ sq gen
  let p := mk' (À Y)
  let e := (𝔉 T).symm
  let z (i : Ù (Fintype.card T)) := p (e i).1
  let H := (𝕵 (𝕶 z)).comap p
  let a (y:Y) (f:y∈T) : y∈H := by
    exact (Â) (⟨e.symm ⟨y,f⟩,by simp [z]⟩)
  let g : p.ker=À Y := ô _
  refine ⟨H,g ▸ Subgroup.ker_le_comap _ _,?_,?_⟩
  · let D := (À H).map (𝕻 H)
    let L := D.map π
    let d : (À Q) ≤ L := by
      let sub : 𝕵 (sq '' (T:Set Y)) ≤ L.comap (À Q).subtype := by
        apply (Ã _).mpr
        rintro _ ⟨y,f,rfl⟩
        let w : H := ⟨y,a y f⟩
        exact ⟨y*y,⟨w*w,Â ⟨w,rfl⟩,rfl⟩,ď π y y⟩
      rw [hgen] at sub
      exact λ x k=>sub (ϧ (⟨x,k⟩:À Q))
    let h := (Subgroup.map_le_iff_le_comap).mp ((Ă π (Ë _)).le.trans d)
    rwa [𝓠,ô] at h
  · have b (i) : (z i)^2=1 := by
      rw [ζ,←show p ((e i).1*(e i).1)=z i*z i from ď ..]
      exact (é _).mpr (Â ⟨(e i).1,rfl⟩)
    rw [←g,Subgroup.relIndex_ker,Subgroup.map_comap_eq_self_of_surjective (Ë _) _]
    exact ((ὑ Ĵ z b (λ i j _=>℥ ..)).2).trans ((𝕌 T) ▸ l ▸ hnum)
lemma Ό {X Y : Type*} [Ď X] [Ď Y]
    [Ő Ú X] [Ő Ú Y] [Í X] [Í Y]
    (L : ă Ú X) (M : ă Ú Y) (f : X→ₗ[Ú]Y)
    (b : M.comap f=L) : finrank Ú (X ⧸ L) ≤ finrank Ú (Y ⧸ M) := by
  let g := L.mapQ M f b.ge
  let a : 𝕴 g=⊥ := by
    apply eq_bot_iff.mpr
    intro t
    induction t using đ with
    | _ t =>
      intro d
      exact ((Î L).mpr) (b.le ((Î M).mp d))
  exact ş (f:=g) (𝔦 a)
def 𝔀 {G : Type} [È G] {d : ℕ} (f : G→*Ü d) :=
  ∀c : ó G,ĉ∈Æ c.û ↔ ě c∉𝕳 (õ f)
lemma ῷ {G : Type} [È G] [Í G] {m d k : ℕ} (e : card G=2^m)
    (H : î G) (g : À G ≤ H) (hΦ : (À H).map (𝕻 H)=À G)
    (f : G→*Ü d) (p : H→*Ü k) (b : 𝔀 f) (a : 𝔀 p) :
    finrank Ú (ϕ G ⧸ 𝕳 (õ f)) ≤
      finrank Ú (ϕ H ⧸ 𝕳 (õ p)) := by
  let : Í (ϕ G) := þ _ (Ç _)
  let : Í (ϕ H) := þ _ (Ç _)
  apply Ό _ _ (õ (𝕻 H))
  ext x
  induction x using đ with
  | _ u =>
    let c := Ų u
    change ě (υ c H)∈𝕳 (õ p) ↔
      ě c∈𝕳 (õ f)
    exact not_iff_not.mp (((a _).symm.trans (ᾎ e H g hΦ c)).trans (b c))
lemma Ἀ (G : Type) [È G] :
    card (À (G ⧸ Æ G))=(Æ G).relIndex (À G) := by
  rw [←Ă (mk' (Æ G)) (Ë _),←Subgroup.relIndex_ker,ô]
lemma ᾆ {G : Type} [È G] [Í G] {k : ℕ}
    (b : (À G).index=2^k) : ∃p : G→*Ü k,𝕲 p ∧ p.ker=À G := by
  let a := Ë (À G)
  let sq (z : G ⧸ À G) : z*z=1 := by
    obtain ⟨x,rfl⟩ := a z
    rw [←ď]
    exact (é _).mpr (Â ⟨x,rfl⟩)
  let ⟨i⟩ := ė sq b
  refine ⟨i.toMonoidHom.comp (mk' (À G)),i.surjective.comp a,?_⟩
  rw [←MonoidHom.comap_ker,MonoidHom.ker_eq_bot _ i.injective,MonoidHom.comap_bot,ô]
lemma ᾋ {G : Type} [È G] [Í G] {m d s j : ℕ}
    (t : card G=2^m) (l : card (À (G ⧸ Æ G))=2^s)
    (x : card (Æ G)=2^j) (f : G→*Ü d) (u : 𝕲 f)
    (i : f.ker=À G)
    (g : ∀ {A : Type} [È A] [Í A] {v : ℕ} (p : A→*Ü v),
      𝕲 p → p.ker=À A → 𝔀 p) :
    Ἥ G+s ≤ d*(d+1)/2+(s*(s+1)+s*j) := by
  let ⟨H,hH,hspan,hsmall⟩ := ᾊ G l
  let ⟨sq,th⟩ := Ἢ t H hH hspan
  let q : card (À (H ⧸ Æ H))=2^s := by
    rw [Ἀ,←Subgroup.relIndex_map_map_of_injective _ _ H.subtype_injective,th,sq,←Ἀ,l]
  let hcdΦ : card (À G)=2^(s+j) := by
    rw [Ἀ] at l
    let eq : (Æ G).relIndex (À G)*card (Æ G)=card (À G) := by
      rw [←Ą (Ἶ (Δ G)).toEquiv]
      exact ((Æ G).subgroupOf (À G)).index_mul_card
    rw [←eq,l,x,Ā]
  let hΦH : card (À H)=2^(s+j) := by
    rw [←ϓ H.subtype_injective,sq,hcdΦ]
  let ⟨k,hk⟩ := (((ň t).to_subgroup H).to_quotient (À H)).exists_card_eq
  change (À H).index=2^k at hk
  let r : k ≤ s := (Ŋ Ģ).mp (hk ▸ (by
    let e := Subgroup.relIndex_map_map_of_injective (À H) ⊤ H.subtype_injective
    rw [sq,←ē,H.range_subtype,Subgroup.relIndex_top_right] at e
    exact e.ge.trans hsmall))
  let ⟨p,hp,hpk⟩ := ᾆ hk
  let a : card H=2^(k+(s+j)) := by rw [←(À H).index_mul_card,hk,hΦH,←Ā]
  let w := ῷ t H hH sq f p (g f u i) (g p hp hpk)
  let : Í (ϕ G) := þ _ (Ç _)
  let : Í (ϕ H) := þ _ (Ç _)
  let o := Submodule.finrank_quotient_add_finrank (𝕳 (õ f))
  let n := Submodule.finrank_quotient_add_finrank (𝕳 (õ p))
  let B := Ÿ f u i l
  let z := Ÿ p hp hpk q
  let b := (Ϙ (ὥ k) (s+j) a p hp (hpk.le.trans (ς a))).1
  rw [ĸ,Γ] at b
  let eq : k*(k-1)/2+k=k*(k+1)/2 := by
    let h := ᾄ k
    dsimp [℔] at h
    let eq : k*(k+1)=k^2+k := by ring
    rw [eq,←h];omega
  rw [eq] at b
  let y := Ó (s+j) r
  nlinarith
lemma ℃ {G : Type} [È G] [Í G] {m d s j : ℕ}
    (i : card G=2^m) (b : card (À (G ⧸ Æ G))=2^s)
    (g : card (Æ G)=2^j) (f : G→*Ü d) (h : 𝕲 f)
    (a : f.ker=À G) :
    Ἥ G+s ≤ d*(d+1)/2+(s*(s+1)+s*j) :=
  ᾋ i b g f h a (λ p e a=>ὒ p e a)
lemma ῐ {G : Type} [È G] [Í G] {m d s j : ℕ}
    (k : card G=2^m) (a : card (À (G ⧸ Æ G))=2^s)
    (i : card (Æ G)=2^j) (f : G→*Ü d) (e : 𝕲 f)
    (b : f.ker=À G) :
    Ἥ G - (d*(d+1)/2-s) ≤ (2*s+1)*s+2*s*j := by
  let h := ℃ k a i f e b
  let g := Ÿ f e b a
  let l : s ≤ d*(d+1)/2 := by omega
  let n : s*(s+1)+s*j≤(2*s+1)*s+2*s*j := by nlinarith
  omega
section
variable {d s : ℕ} (R : 𝓩 d s)
lemma 𝒾 (i : ℕ) (x : δ R) : height (𝓐 d s) i x ≤ (2*s+1)*s+2*s*i := by
  by_cases e : i=x.𝖋
  · subst i
    let f := ř x.𝖊 (by
      intro u b
      let h := ť x.𝖌 x.𝖉 ⟨u,b,rfl⟩
      rwa [R.𝖋] at h)
    let a := ţ ŀ x.𝖈 R.𝖈 x.𝖌 x.𝖉
    rw [f] at a
    simpa [height,if_true] using ῐ x.𝖈 (ⅎ x R.𝖋 R.𝖌)
      a (Ŏ R.𝖍 x) (R.𝖉.comp x.𝖉) (ἅ R.𝖍 R.𝖊 x)
  · simp [height,e]
lemma 𝓴 (i : ℕ) (x : δ R) : (ĵ i x).card ≤ 2^(𝓐 d s+height (𝓐 d s) i x) := by
  by_cases a : i=x.𝖋
  · subst i;rw [ᾣ];exact 𝔜 _ _
  · classical
    simp [ĵ,a]
lemma 𝒽 (i : ℕ) {x y : δ R} (b : y∈ĵ i x) :
    height (𝓐 d s) (i+1) y ≤ height (𝓐 d s) i x+y.𝖎 ∧
    (y.𝖍=false → height (𝓐 d s) (i+1) y+1 ≤ height (𝓐 d s) i x) ∧
    0 < height (𝓐 d s) i x := by
  let ⟨hi,z,hz⟩ := ἖.mp b
  let e := 𝓞 R x z
  let h := 𝓾 b e (λ a f=>allowed_outside R x a (f ▸ Submodule.zero_mem _))
  exact ⟨h.1,h.2,by simpa [height,hi] using Nat.sub_pos_of_lt e⟩
end
def Ρ (B A x : ℕ) := (A+1)*x+B
lemma 𝓮 (B A : ℕ) : Monotone (Ρ B A) :=
  λ _ _ h => Ἇ (Ó _ h) _
def ϫ (b B A : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,i => 2^(b+B+A*i)*ϫ b B A k (i+1)
lemma ῄ (b B A k i : ℕ) :
    ϫ b B A k i=2^(k*(b+B+A*i)+A*∑ j ∈ Finset.range k,j) := by
  induction k generalizing i with
  | zero => simp [ϫ]
  | succ k ih =>
    rw [ϫ,ih,←Ā,Finset.sum_range_succ]
    congr 1
    ring
lemma ῳ {X : Type*} (g : ℕ → X → Ĭ X) (height : ℕ → X → ℕ)
    (a : ℕ → X → X → Bool) {t J L b B A K : ℕ} (Y : J ≤ t)
    (C : ∀ i < t, ∀x, (g i x).card ≤ 2^(b+B+A*i))
    (p : ∀ i < t, ∀x, ∀y∈g i x, 0 < height i x)
    (n : ∀ i < J, ∀x, ∀y∈g i x, a i x y=false → height (i+1) y + 1 ≤ height i x)
    (l : ∀ i ≤ t, ∀x,height i x ≤ B+A*i)
    (q : ∀ i < J, ∀x, ((g i x).filter (λ y => a i x y)).card * 2^L ≤ 2^(b+B+A*i))
    (T : ∀ j < K, ((Ρ B A)^[j]) B < J) (root : X) :
    2^(K*L)*ϗ g t 0 root ≤ 2^(J+t*(b+B)+A*∑ j ∈ Finset.range t,j) := by
  let f := Ρ B A
  let s := 𝓮 B A
  let w (k i : ℕ) (hit : i+k=t) (x : X) (c : ℕ)
      (hneed : ∀ j < c,(f^[j]) (i+height i x) < J) :
      2^(c*L)*ϗ g k i x ≤ 2^(J-i)*ϫ b B A k i := by
    induction k generalizing i x c with
    | zero =>
      let v : c=0 := by
        by_contra! h
        let Q := hneed 0 (by omega)
        simp [𝕟] at Q
        omega
      simp [v,ϗ,ϫ]; exact Ἆ _
    | succ k ih =>
      let u : i < t := by omega
      let R := 2^(J-(i+1))*ϫ b B A k (i+1)
      let M := 2^(b+B+A*i)
      let S := g i x
      by_cases e : i < J
      · have d (y : X) (o : y∈S) : 2^(c*L)*ϗ g k (i+1) y ≤
            (if a i x y then 2^L else 1)*R := by
          cases hflag : a i x y with
          | false =>
            simp [Bool.false_eq_true,one_mul]
            apply ih (i+1) (by omega) y c
            intro j r
            let E := n i e x y o hflag
            exact ((s.iterate j) (by omega : i+1+height (i+1) y ≤ i+height i x)).trans_lt (hneed j r)
          | true =>
            simp
            let U := p i u x y o
            let E := l (i+1) (by omega) y
            let N : i+1+height (i+1) y ≤ f (i+height i x) := by
              let z : i+1 ≤ i+height i x := by omega
              let D := Ó (A+1) z
              change _ ≤ (A+1)*(i+height i x)+B
              nlinarith
            cases c with
            | zero =>
              let hh' := ih (i+1) (by omega) y 0 (by simp)
              exact hh'.trans (À2 _ (by positivity))
            | succ c =>
              let hh' := ih (i+1) (by omega) y c (λ j r => by
                apply ((s.iterate j) N).trans_lt
                simpa [Function.iterate_succ_apply] using hneed (j+1) (by omega))
              rw [Nat.succ_mul,Ā,Ħ _ (2^L),ὃ]
              exact Ó _ hh'
        calc
          _ = ∑ y∈S, 2^(c*L)*ϗ g k (i+1) y := Finset.mul_sum ..
          _ ≤ ∑ y∈S, (if a i x y then 2^L else 1)*R := Ŀ d
          _ = (∑ y∈S, (if a i x y then 2^L else 1))*R := (Finset.sum_mul ..).symm
          _ ≤ (2*M)*R := Ä _ (by
            let O := Finset.sum_filter_add_sum_filter_not S (λ y => a i x y=true)
              (λ y => if a i x y then 2^L else 1)
            let z : (∑ y ∈ S.filter (λ y => a i x y=true), (if a i x y then 2^L else 1)) =
                (S.filter (λ y => a i x y)).card * 2^L := by
              calc
                _ = ∑ _y ∈ S.filter (λ y => a i x y=true), 2^L := Finset.sum_congr rfl
                  (λ y o => if_pos (ὲ o).2)
                _ = _ := by simp
            let D : (∑ y ∈ S.filter (λ y => ¬a i x y=true), (if a i x y then 2^L else 1)) ≤ S.card := by
              calc
                _ = ∑ _y ∈ S.filter (λ y => ¬a i x y=true), 1 := Finset.sum_congr rfl
                  (λ y o => if_neg (ὲ o).2)
                _ ≤ _ := by simpa using Finset.card_filter_le S (λ y => ¬a i x y=true)
            let I : (S.filter (λ y => a i x y)).card*2^L ≤ M := q i e x
            let H : S.card ≤ M := C i u x
            omega)
          _ = _ := by
            dsimp [M,R,ϫ]
            rw [show J-i=(J-(i+1))+1 by omega,𝓑]
            ring
      · have v : c=0 := by
          by_contra! h
          have := hneed 0 (by omega)
          simp [𝕟] at this
          omega
        let d (y : X) (_ : y∈S) : ϗ g k (i+1) y ≤ ϫ b B A k (i+1) := by
          simpa [Nat.sub_eq_zero_of_le (show J ≤ i+1 by omega)] using (ih (i+1) (by omega) y 0 (by simp))
        rw [v,zero_mul,pow_zero,one_mul,Nat.sub_eq_zero_of_le (by omega : J ≤ i),pow_zero,one_mul]
        calc
          _ ≤ ∑ _y∈S, ϫ b B A k (i+1) := Ŀ d
          _ = S.card*ϫ b B A k (i+1) := by simp
          _ ≤ _ := Ä _ (C i u x)
  let m := w t 0 (by simp) root K (λ j r => by
    simpa using ((s.iterate j) (by simpa using l 0 (ὂ _) root)).trans_lt (T j r))
  simpa [ῄ,←Ā,ι] using m
def Τ (J d s t B A : ℕ) := J+(s+t)*(d*(d+1)/2)+t*B+A*∑ j∈Finset.range t,j
lemma ℨ {J m d s t B A : ℕ} (h : d+s+t=m) (o : J ≤ m) (k : 1 ≤ m) :
    2*Τ J d s t B A ≤ (s+t)*d^2 + (2*B+2*A+4)*m^2 := by
  let b : s+t ≤ m := by omega
  let a : t ≤ m := by omega
  let e : m ≤ m^2 := by simpa [ζ] using Ó m k
  let n := Ó (s+t) (𝕬 (d*(d+1)) 2)
  let j := ñ b (by omega)
  let g := Ä B (a.trans e)
  let f := Ó A (by
    calc
      _ ≤ ∑ _j∈Finset.range t,m := Ŀ λ i l => (Finset.mem_range.mp l).le.trans a
      _ = t*m := by simp
      _ ≤ _ := by simpa [ζ] using Ä m a)
  unfold Τ
  nlinarith
lemma 𝔙 (d v : ℕ) : 27*v*d^2 ≤ 4*(d+v)^3 := by
  zify
  nlinarith only [Ź (sq_nonneg ((d:ℤ)-2*v)) (show 0 ≤ 4*(d:ℤ)+v by positivity)]
lemma ῜ {m d v : ℕ} (b : d+v=m) (e : 2*d ≤ m) :
    8*v*d^2 ≤ m^3 := by
  let a : d ≤ v := by omega
  let ⟨w,hw⟩ := Nat.exists_eq_add_of_le a
  rw [←b,hw]
  nlinarith only [ὂ (w^3),ὂ (w^2*d),ὂ (w*d^2)]
lemma ῴ {m d v : ℕ} (b : d ≤ m) (a : 8*v ≤ m) :
    8*v*d^2 ≤ m^3 := by
  let h := ñ a (Ę b 2)
  nlinarith
lemma ᾈ {S C m d s t : ℕ} (a : d+s+t=m) (i : s ≤ S)
    (e : 200*((2*S+1)*S+2*S+C+4) ≤ m) (b : 2*d ≤ m ∨ 100*t ≤ m) :
    27*(Τ 0 d s t ((2*S+1)*S) (2*S)+C*m^2) ≤ 2*m^3 := by
  let B := (2*S+1)*S
  let A := 2*S
  change 200*(B+A+C+4) ≤ m at e
  let f := ℨ (B:=B) (A:=A) a (ὂ _) (by omega)
  let j : 8*(s+t)*d^2 ≤ m^3 := by
    rcases b with h|h
    · exact ῜ (by omega) h
    · exact ῴ (by omega) (by dsimp [A] at e; omega)
  let g := Ä (m^2) e
  nlinarith
lemma 𝓂 {d m : ℕ} (a : m ≤ 2*d) (e : 4 ≤ d) : m^2 ≤ 32*(d^2/4) := by
  let h := ñ a a
  let b : d^2 ≤ 4*(d^2/4)+3 := by omega
  let f := ñ e e
  nlinarith
lemma ᾉ (S C : ℕ) :
    ∃ M K : ℕ, ∀ {m d s t : ℕ}, M ≤ m → d+s+t=m → s ≤ S → m ≤ 2*d → m ≤ 100*t →
      let B := (2*S+1)*S
      let A := 2*S
      let J := m/100
      J ≤ t ∧ 8*J ≤ d ∧ (∀ j < K,((Ρ B A)^[j]) B < J) ∧
        27*(Τ J d s t B A+C*m^2) ≤ 2*m^3+27*(K*(d^2/4)) := by
  let B := (2*S+1)*S
  let A := 2*S
  let K := 32*(B+A+C+2)
  let f := Ρ B A
  refine ⟨(100*((f^[K]) B + 1)+1000),K,?_⟩
  intro m d s t e b _ i l
  let p := e
  refine ⟨by omega,by omega,?_,?_⟩
  · intro j g
    let h : id ≤ f := λ x => by change x≤(A+1)*x+B; nlinarith
    let a : (f^[j]) B ≤ (f^[K]) B := Function.monotone_iterate_of_id_le h g.le B
    exact a.trans_lt (by omega)
  · have n := ℨ (B:=B) (A:=A) b (show m/100 ≤ m by omega) (by omega)
    let k := 𝔙 d (s+t)
    rw [←ι,b] at k
    let o := Ó (B+A+C+2) (𝓂 i (by omega))
    dsimp [K]
    nlinarith
lemma 𝔊 {X : Type*} (a : ℕ→X→Ĭ X) {m b B A : ℕ}
    (d : ∀ i < m, ∀x, (a i x).card ≤ 2^(b+B+A*i)) (k i : ℕ) (e : i+k=m) (x : X) :
    ϗ a k i x ≤ ϫ b B A k i := by
  induction k generalizing i x with
  | zero => simp [ϗ,ϫ]
  | succ k ih =>
    calc
      _ ≤ ∑ _y ∈ a i x, ϫ b B A k (i+1) := Ŀ (λ y _ => ih (i+1) (by omega) y)
      _ = (a i x).card*ϫ b B A k (i+1) := by simp
      _ ≤ _ := Ä _ (d i (by omega) x)
lemma ᾡ {X : Type*} (a : Ĭ X) (f : X→ℕ) {q D s J t B A : ℕ}
    (d : a.card ≤ 2^(s*D)) (b : ∀x∈a, 2^q*f x ≤ 2^(J+t*(D+B)+A*∑ j∈Finset.range t,j)) :
    2^q*(∑ x∈a,f x) ≤ 2^(J+(s+t)*D+t*B+A*∑ j∈Finset.range t,j) := by
  let L := J+t*(D+B)+A*∑ j∈Finset.range t,j
  calc
    _ = ∑ x ∈ a, 2^q*f x := Finset.mul_sum ..
    _ ≤ ∑ _x ∈ a, 2^L := Ŀ b
    _ = a.card*2^L := by simp
    _ ≤ 2^(s*D)*2^L := Ä _ d
    _ = _ := by rw [←Ā]; dsimp [L]; congr 1; ring
lemma ῰ {q Y P C m : ℕ} (a : 2^q*Y ≤ 2^P)
    (b : 27*(P+C*m^2) ≤ 2*m^3+27*q) : Y^27*2^(27*C*m^2) ≤ 2^(2*m^3) := by
  apply ℴ (c:=2^(q*27)) _ (by positivity)
  calc
    _ = (2^q*Y)^27*2^(27*C*m^2) := by rw [𝕓,←ŝ]; ring
    _ ≤ (2^P)^27*2^(27*C*m^2) := Ä _ (Ę a 27)
    _ = 2^(P*27+27*C*m^2) := by rw [←ŝ,←Ā]
    _ ≤ 2^(2*m^3+q*27) := Ð (by linarith)
    _ = _ := Ā _ _ _
lemma ᾛ (S C : ℕ) : ∃ M : ℕ, ∀ (m d s t : ℕ), M ≤ m → d+s+t=m → s ≤ S →
    ∀ {X : Type*} (a : Ĭ X) (h : ℕ→X→Ĭ X) (height : ℕ→X→ℕ) (g : ℕ→X→X→Bool),
    let D := d*(d+1)/2
    let B := (2*S+1)*S
    let A := 2*S
    a.card ≤ 2^(s*D) →
    (∀ i < t, ∀x, (h i x).card ≤ 2^(D+B+A*i)) →
    (∀ i < t, ∀x, ∀y∈h i x, 0 < height i x) →
    (∀ i < t, 8*i ≤ d → ∀x, ∀y∈h i x, g i x y=false → height (i+1) y+1 ≤ height i x) →
    (∀ i ≤ t, ∀x, height i x ≤ B+A*i) →
    (64 ≤ d → 16*s ≤ d → ∀ i < t, 8*i ≤ d → ∀x, ((h i x).filter (λ y => g i x y)).card *
      2^(d^2/4) ≤ 2^(D+B+A*i)) →
      (∑ x∈a, ϗ h t 0 x)^27 * 2^(27*C*m^2) ≤ 2^(2*m^3) := by
  let ⟨M,K,hmar⟩ := ᾉ S C
  let B := (2*S+1)*S
  let A := 2*S
  refine ⟨max M (200*(B+A+C+4)),?_⟩
  intro m d s t j z w X a h height g
  dsimp
  intro E f k l p r
  let e := (le_max_right ..).trans j
  by_cases n : 2*d ≤ m ∨ 100*t ≤ m
  · have v := ᾈ z w e n
    apply ῰ (q:=0) (P:=Τ 0 d s t B A) _ (by simpa using v)
    apply ᾡ (q:=0) a _ E
    intro x _
    simpa [ῄ] using (𝔊 (b:=(d*(d+1)/2)) (B:=B) (A:=A) h f t 0 (by omega) x)
  · have o : m ≤ 2*d := by omega
    let ⟨hJ,hJd,hK,v⟩ := hmar ((le_max_left ..).trans j) z w o (by omega)
    let H : 64 ≤ d ∧ 16*s ≤ d := by dsimp [A] at e; omega
    apply ῰ (q:=K*(d^2/4)) (P:=Τ (m/100) d s t B A) _ v
    apply ᾡ a _ E
    intro x _
    apply ῳ h height g hJ f k _ p _ hK x
    · intro i u
      exact l i (u.trans_le hJ) (by omega)
    · intro i u
      exact r H.1 H.2 i (u.trans_le hJ) (by omega)
def ő (d s : ℕ) : Set ἔ := 𝕶 (λ R : 𝓩 d s=>ĳ _ R.group)
lemma ῡ {n : ℕ} {Y : Type} [È Y] [Í Y] (g : card Y = 2 ^ n) :
    (ĩ n 1 Y).ncard ≤ 2 ^ (Ἥ Y) := by
  let φ : ϕ Y → 𝔄 (isIsomorphicSetoid ê) :=
    λ x => ĳ _ (ł (Ġ x).û)
  let b : card (ϕ Y) = 2 ^ Ἥ Y := by
    rw [ò (K := Ú), ø]
  let d : (𝕶 φ).ncard ≤ card (ϕ Y) := by
    rw [← Ὰ]
    exact Õ (Set.rangeFactorization φ) Set.rangeFactorization_surjective
  exact (ϩ (by
    rintro _ ⟨G, h, ⟨f, e, _⟩, rfl⟩
    let a : card f.ker = 2 := by simpa using ţ ŀ h g f e
    let ⟨c, e1, _⟩ := Ϯ f e (Ὃ f.ker a) a
    let ⟨x, e2, _⟩ := ἱ c
    exact ⟨x, ἕ ⟨InducedCategory.isoMk (F := ż)
      (ℵ (X := (ł (Ġ x).û).toGrp) (Y := G.toGrp) (e1.trans e2).symm)⟩⟩) (Ý φ)).trans (d.trans_eq b)
lemma Ϥ {m : ℕ} {Q : Type} [È Q] [Í Q] (hQ : card Q = 2 ^ m) (j : ℕ) :
    (ĩ m j Q).ncard ≤ 2 ^ (j * Ἥ Q + 𝓤 Q * j.choose 2) := by
  induction j with
  | zero =>
    exact (ϩ (by
      rintro _ ⟨G, hG, ⟨f, hf, _⟩, rfl⟩
      exact Set.mem_singleton_iff.mpr <| ἕ ⟨InducedCategory.isoMk (F := ż) <|
        ℵ (X := G.toGrp) (Y := (ł Q).toGrp) <|
        ℏ f ((ά f).2 ⟨hf, hG.trans (by simpa using hQ.symm)⟩)⟩)
      (Set.finite_singleton _)).trans (by simp)
  | succ j ih =>
    let S := ĩ m j Q
    have : Í S := ((ħ (2 ^ (m + j))).subset (by rintro _ ⟨G, hG, _, rfl⟩; exact ⟨G, hG, rfl⟩)).to_subtype; let : Ἑ S := Ć S
    let rep (y : S) : ê := y.2.choose
    let hcov : ĩ m (j + 1) Q ⊆ ⋃ y : S, ĩ (m + j) 1 (rep y) := by
      rintro _ ⟨G, hG, ⟨f, hf, hfΦ⟩, rfl⟩
      let ⟨u, hu, hz, ho⟩ := ŏ ŀ (ň hG) f.ker
        (ţ ŀ hG hQ f hf ▸ ℸ 2 (Ῠ j))
      let N := 𝕺 u; have : N.Normal := ń u hz
      let Y := ł (G ⧸ N); let q : G →* Y := mk' N
      let hq : 𝕲 q := Ë N
      let hYsz : card Y = 2 ^ (m + j) := Ŷ Ĵ ho (k := m + j) hG
      let y : S := ⟨ĳ _ Y, Y, hYsz, ⟨𝕊 N f (ļ hu),
        λ x => by obtain ⟨g, rfl⟩ := hf x; exact ⟨q g, rfl⟩, λ x hx => by
          obtain ⟨g, rfl⟩ := hq x
          rw [Ě hYsz, ← Ă q hq]
          exact ⟨g, (Ě hG) ▸ hfΦ hx, rfl⟩⟩, rfl⟩
      let e : Y ≃* rep y := (ᾑ y.2.choose_spec.2.2).symm
      exact Set.mem_iUnion.mpr ⟨y, G, hG, ⟨e.toMonoidHom.comp q, e.surjective.comp hq, λ g hg => by
        let hqg : q g = 1 := e.injective (by simpa using hg)
        exact hfΦ (ļ hu ((é g).mp hqg))⟩, rfl⟩
    let h1 := (ϩ hcov (Set.finite_iUnion λ y =>
      (ħ (2 ^ (m + j + 1))).subset (by rintro _ ⟨G, hG, _, rfl⟩; exact ⟨G, hG, rfl⟩))).trans
      (ℹ _)
    let h2 : (∑ y : S, (ĩ (m + j) 1 (rep y)).ncard) ≤ S.ncard * 2 ^ (j * 𝓤 Q + Ἥ Q) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Ĭ S) (λ y => (ĩ (m + j) 1 (rep y)).ncard)
        (2 ^ (j * 𝓤 Q + Ἥ Q)) (λ y _ => by
          let ⟨k, hk, hkΦ⟩ := y.2.choose_spec.2.1
          exact (ῡ y.2.choose_spec.1).trans
            (Ð (by have := (Ϙ hQ j y.2.choose_spec.1 k hk hkΦ).1; omega)))
      simpa [← Nat.card_eq_fintype_card, Ὰ] using this
    apply (h1.trans h2).trans ((Ä _ ih).trans _)
    rw [← Ā]; apply Ð
    rw [Ϫ, Ζ]; exact le_of_eq (by ring)
lemma Ὀ (d s : ℕ) : (ő d s).Finite :=
  (ħ (2 ^ (d + s))).subset (by rintro _ ⟨R, rfl⟩; exact ⟨R.group, R.𝖈, rfl⟩)
lemma ῤ (Q : Type) [È Q] [Í Q] {m : ℕ} (d : card Q=2^m) (t : ℕ) :
    (ś Q m t).Finite := by
  let v := ℮ d
  apply (὆ 𝔮 ĵ t 0 v).finite_toSet.subset
  rintro _ ⟨G,e,⟨f,b,a⟩,rfl⟩
  exact 𝔚 t v e f b a
lemma 𝔻 {Q Q' : ê} (h : ĳ (isIsomorphicSetoid ê) Q=ĳ _ Q')
    (m t : ℕ) : ś Q m t ⊆ ś Q' m t := by
  let ⟨e⟩ := Quotient.exact h
  let i := ((inducedFunctor ż).mapIso e).groupIsoToMulEquiv
  rintro _ ⟨G,g,⟨f,d,b⟩,rfl⟩
  refine ⟨G,g,⟨i.toMonoidHom.comp f,i.surjective.comp d,?_⟩,rfl⟩
  intro x a
  exact b (i.injective ((show i (f x)=1 from a).trans i.map_one.symm))
def ί {d s : ℕ} (z : ő d s) : 𝓩 d s := z.2.choose
def Ὂ (d s t : ℕ) : Set ἔ := ⋃ z : ő d s,ś (ί z).group (d+s) t
lemma 𝓵 (d s t : ℕ) (R : 𝓩 d s) : ś R.group (d+s) t ⊆ Ὂ d s t := by
  let z : ő d s := ⟨ĳ _ R.group,⟨R,rfl⟩⟩
  intro u a
  exact Set.mem_iUnion.mpr ⟨z,(𝔻 z.2.choose_spec.symm (d+s) t) a⟩
lemma 𝒞 (d s t : ℕ) : (Ὂ d s t).Finite := by
  let := (Ὀ d s).to_subtype
  exact Set.finite_iUnion (λ z=>ῤ _ (ί z).𝖈 t)
def Ψ (m S : ℕ) : Set ἔ :=
  {z | ∃G : ê,card G=2^m ∧ card (À (G ⧸ Æ G)) ≤ 2^S ∧ ĳ _ G=z}
abbrev ὤ (m S : ℕ) := {z : Ù (m+1) × Ù (m+1) // z.1.1+z.2.1 ≤ m ∧ z.2.1 ≤ S}
def Ῐ {m S : ℕ} (key : ὤ m S) :=
  Ὂ key.1.1.1 key.1.2.1 (m-(key.1.1.1+key.1.2.1))
lemma ᾩ (S C : ℕ) : ∃M : ℕ,∀m ≥ M,
    (Ψ m S).ncard^27*2^(27*C*m^2) ≤ 2^(2*m^3) := by
  let ⟨M,hM⟩ := (let C := (C+1); show ∃M : ℕ,∀m d s t : ℕ,M ≤ m → d+s+t=m → s ≤ S →
    (Ὂ d s t).ncard^27*2^(27*C*m^2) ≤ 2^(2*m^3) by
      let K := S + S.choose 2
      let ⟨M,per⟩ := (let C := (C+K); show ∃M : ℕ,∀m d s t : ℕ, M ≤ m → d+s+t=m → s ≤ S → ∀R : 𝓩 d s,
    (ś R.group (d+s) t).ncard^27*2^(27*C*m^2) ≤ 2^(2*m^3) by
          let ⟨M,all⟩ := ᾛ S C
          refine ⟨M,?_⟩
          intro m d s t E he g R
          let D := d*(d+1)/2
          let B := (2*S+1)*S
          let A := 2*S
          let hb : 𝓐 d s ≤ D := έ ..
          let U (i : ℕ) (x : δ R) : height (𝓐 d s) i x ≤ B+A*i := by
            exact (𝒾 R i x).trans (𝔥 (ñ (show 2*s+1 ≤ 2*S+1 by omega) g) (Ä i (show 2*s ≤ 2*S by omega)))
          let a (i : ℕ) (x : δ R) : 𝓐 d s+height (𝓐 d s) i x ≤ D+B+A*i := by
            have := U i x;omega
          let b := all m d s t E he g ({(℮ R.𝖈)} : Ĭ (δ R)) ĵ (height (𝓐 d s)) (λ _ _ y=>y.𝖍)
            (by simp [Finset.card_singleton];exact Ἆ _) (λ i hi x=>(𝓴 R i x).trans (Ð (a i x)))
            (λ i _ x y hy=>(𝒽 R i hy).2.2)
            (λ i _ _ x y hy=>(𝒽 R i hy).2.1) (λ i _ x=>U i x)
            (λ N g i _ hi x=>(𝔑 R x N g hi).trans (Ð (a i x)))
          simp [Finset.sum_singleton] at b
          exact (Ä _ (Ę (ⅅ R.𝖈 t) 27)).trans b)
      refine ⟨max M 1,?_⟩
      intro m d s t E he g
      let hm' := (le_max_right ..).trans E
      let := (Ὀ d s).fintype
      let size (z : ő d s) := (ś (ί z).group (d+s) t).ncard
      by_cases hn : Ĕ (ő d s)
      · obtain ⟨z,_,Z⟩ := 𝕚 (Finset.univ : Ĭ (ő d s)) size
          ⟨hn.some,Ţ _⟩
        let f := Finset.sum_le_card_nsmul (Finset.univ : Ĭ (ő d s)) size (size z) (λ w hw=>Z w hw)
        rw [Μ,Set.fintypeCard_eq_ncard,ϟ] at f
        apply (Ä _ (Ę (by
          let N : d ≤ m := by omega
          let hD : d*(d+1)/2 ≤ m^2 := by have : d*(d+1) ≤ 2*m^2 := (by nlinarith); omega
          let L : s*(d*(d+1)/2)+d*s.choose 2 ≤ K*m^2 := by
            let a1 := ñ g hD
            let a2 := ñ (show d ≤ m^2 by nlinarith) (𝔃 2 g)
            dsimp [K]; nlinarith
          exact ((ℹ (λ z =>ś (ί z).group (d+s) t)).trans f).trans (Ä _ (((show (ő d s).ncard ≤ 2^(s*(d*(d+1)/2)+d*s.choose 2) by
              let H : ő d s ⊆ ĩ d s (Ü d) := by
                rintro _ ⟨R, rfl⟩
                exact ⟨R.group, R.𝖈, ⟨R.𝖍, R.𝖉, by rw [R.𝖊, ← Ě R.𝖈]⟩, rfl⟩
              let hbd := (ϩ H
                ((ħ (2 ^ (d + s))).subset (by rintro _ ⟨G, T, _, rfl⟩; exact ⟨G, T, rfl⟩))).trans
                (Ϥ (show card (Ü d) = 2 ^ d by change card (Ù d → Ú) = _; rw [ġ, ā, ø]) s)
              rwa [show Ἥ (Ü d) = d * (d + 1) / 2 from ((ϛ d).finrank_eq.symm).trans (ἦ d), ĸ] at hbd)).trans
            (Ð L)))) 27)).trans
        let J := per m d s t ((le_max_left ..).trans E) he g (ί z)
        calc
          _ = size z^27*2^(27*(C+K)*m^2) := by
            rw [𝕓,←ŝ,Ħ (2^_) (size z^27),ὃ,←Ā]
            congr 2 ; ring
          _ ≤ _ := J
      · let : 𝒶 (ő d s) := not_nonempty_iff.mp hn
        simp [Ὂ])
  refine ⟨max M 2,?_⟩
  intro m E
  let Y : 2 ≤ m := (le_max_right ..).trans E
  let hM' : M ≤ m := (le_max_left ..).trans E
  let I := ὤ m S
  let a (k : I) := (Ῐ k).ncard
  let ⟨k,_,hmax⟩ := 𝕚 (Finset.univ : Ĭ I) a ⟨(⟨(0,0),by simp⟩),Ţ _⟩
  let o : (Ψ m S).ncard ≤ 2^(m^2)*a k := by
    let f := Finset.sum_le_card_nsmul (Finset.univ : Ĭ I) a _ (λ w hw=>hmax w hw)
    rw [Μ,←í,ϟ] at f
    let O := É (ú : I→Ù (m+1)×Ù (m+1)) ἁ
    rw [ģ,ā] at O
    let rank : m+1 ≤ 2^m := by exact (Ᾱ (n:=m))
    let l : card I ≤ 2^(m^2) := by
      let h := ñ rank rank
      rw [←Ā] at h
      exact (O.trans h).trans (Ð (by
        nlinarith))
    let r (k : I) : (Ῐ k).Finite := 𝒞 ..
    exact (((ϩ ((show Ψ m S ⊆ ⋃ k : ὤ m S, Ῐ k by
        intro z Z
        let ⟨d,s,t,h,g,E⟩ := (show ∃ d s t, d+s+t=m ∧ s ≤ S ∧ z∈Ὂ d s t by
            obtain ⟨G,T,hS,rfl⟩ := Z
            let K := Æ G
            let Q := G ⧸ K
            let q := mk' K
            let π := mk' (À Q)
            let sq := Ë K
            let sπ := Ë (À Q)
            let Y := ň T
            let ⟨t,ht⟩ := (Y.to_subgroup K).exists_card_eq
            let hQ := Y.to_quotient K
            let ⟨s,g⟩ := (hQ.to_subgroup (À Q)).exists_card_eq
            let ⟨d,N⟩ := (hQ.to_quotient (À Q)).exists_card_eq
            let j : card Q=2^(d+s) := by
              let h := (À Q).card_eq_card_quotient_mul_card_subgroup
              rw [N,g,←Ā] at h;exact h
            let f : d+s+t=m := by
              let h := K.card_eq_card_quotient_mul_card_subgroup
              rw [T,j,ht,←Ā] at h
              exact (ϔ Ģ h).symm
            let X (u : Q ⧸ À Q) : u*u=1 := by
              obtain ⟨v,rfl⟩ := sπ u
              rw [←ď]
              exact (é _).mpr (Â ⟨v,rfl⟩)
            let ⟨e⟩ := ė X N
            let p := e.toMonoidHom.comp π
            let J : p.ker=À Q := by
              rw [←ô (À Q)]
              ext x
              change e (π x)=1 ↔ π x=1
              rw [←e.map_one,e.injective.eq_iff]
            let bot : Æ Q=⊥ :=
              (Ř q sq).symm.trans ((Ŭ _).mpr (ô _).ge)
            refine ⟨d,s,t,f,(Ŋ Ģ).mp (g ▸ hS),𝓵 d s t (⟨ł Q,j,p,e.surjective.comp sπ,J,bot,g⟩) ?_⟩
            exact ⟨G,f ▸ T,⟨q,sq,(ô _).le⟩,rfl⟩)
        let k : ὤ m S := ⟨(⟨d,by omega⟩,⟨s,by omega⟩),by dsimp;omega,g⟩
        apply Set.mem_iUnion.mpr
        refine ⟨k,?_⟩
        change z∈Ὂ d s (m-(d+s))
        rwa [show m-(d+s)=t by omega])) (Set.finite_iUnion r)).trans
      (ℹ Ῐ)).trans f).trans
        (Ä _ l)
  let J := (hM' |> hM m k.1.1.1 k.1.2.1 (m-(k.1.1.1+k.1.2.1))) (by have := k.2.1;omega) k.2.2
  apply (Ä _ (Ę o 27)).trans
  calc
    _ = a k^27*2^(27*(C+1)*m^2) := by
      rw [𝕓,←ŝ,Ħ (2^_) (a k^27),ὃ,←Ā]
      congr 2 ; ring
    _ ≤ _ := J
lemma Ὠ (G : Type) [È G] :
    card (À G)=card (À (G ⧸ Æ G))*card (Æ G) := by
  rw [←Ă (mk' (Æ G)) (Ë _),←Subgroup.relIndex_ker,
    ô]
  rw [←Ą (Ἶ (Δ G)).toEquiv]
  exact ((Æ G).subgroupOf (À G)).index_mul_card.symm
lemma 𝓕 {d : ℕ} {Q : Type} [È Q] [Í Q]
    (π : 𝓭 (Ù d) →* Q) (hπ : 𝕲 π) : 𝓤 Q ≤ d := by
  let k : ï Q →ₗ[Ú] (Ù d → Ú) := {
    toFun a i := a.1 (π (⅌ i))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let f : ç k := by
    intro a b h
    let j (u : ï Q) : u.1 1 = 0 := by
      let g := u.2 1 1; rw [mul_one] at g
      grind
    let e (u : ï Q) (x : Q) : u.1 x⁻¹ = u.1 x := by
      let g := u.2 x x⁻¹; rw [Ů, j u] at g
      grind
    apply Á; funext q
    obtain ⟨w, rfl⟩ := hπ q
    induction w using FreeGroup.induction_on with
    | C1 => simp [j]
    | of i => exact ð h i
    | inv_of i => rw [map_inv, e a, e b]; exact ð h i
    | mul x y hx hy => rw [ď, a.2, b.2, hx, hy]
  exact (ş f).trans_eq (ì Ú)
lemma ῱ {I:Type} [Í I] {m d b σ} {S : Ε m d σ} {β : ξ d b}
    (E : I→ê) (D : ∀i,ũ S β (E i)) {E₀:ê} (A:ũ S β E₀)
    (e : ∀i,Ĕ ((D i).Q≃*A.Q))
    (k : ∀i j,Ĕ ((D i).H≃*(D j).H)→i=j) :
    card I ≤ 2^(S.t*(σ*(σ+1)/2+ω A.Q)+σ*S.t.choose 2) := by
  let T := ĩ S.h S.t (A.Q)
  let n : T.Finite := (ħ (2^(S.h+S.t))).subset (by
    rintro _ ⟨G,o,_,rfl⟩;exact ⟨G,o,rfl⟩)
  have : Í T := n.to_subtype
  let key (i:I) : T := ⟨𝕅 (D i).H,(D i).H,(D i).𝖓,⟨(e i).some.toMonoidHom.comp (D i).π,
    (e i).some.surjective.comp (D i).𝖉,by
      intro x p
      apply (D i).𝖑
      apply (e i).some.injective
      exact (show (e i).some ((D i).π x)=1 from p).trans (e i).some.map_one.symm⟩,rfl⟩
  let l : ç key := λ i j h=>k i j ⟨ᾑ (Å ú h)⟩
  let f := (É _ l).trans_eq (Ὰ ..)
  let a := A.π ∘ A.base
  let gen : 𝕵 (𝕶 a)=⊤ := by
    rw [Ì,←Ê, A.gen,←ē,Ô]
    exact A.𝖉
  exact f.trans ((let π := (FreeGroup.lift a); let hπ := (MonoidHom.range_eq_top.mp ((FreeGroup.range_lift_eq_closure).trans gen)); let q := A.𝖏; let g := A.𝖔; let j := S.t; (Ϥ q j).trans (Ð
    (𝔥 (Ó j (ϲ π hπ g))
      (Ä _ (𝓕 π hπ))))))
def F (x : ℝ) := x^2*(1-x)/2
def ὅ (x y z w : ℝ) :=
  x^2*(y+z-w)/2+x*y*w/2+(w*y-w^2/2)*z+w*z^2/2
def Ń (x y z w : ℝ) :=
  x^2*(y+z-w)/2+(w*y-w^2/2)*z+w*z^2/2
lemma 𝔾 (x : ℝ) : 2/27 - F x = (x-2/3)^2*(x+1/3)/2 := by unfold F; ring
lemma 𝔯 {x y z w : ℝ} (i : x+y+z=1) (e : 3/5 ≤ x)
    (g : 0 ≤ y) (d : 0 ≤ z) (f : 0 ≤ w) : ὅ x y z w ≤ F x := by
  let b : 0 ≤ x := by linarith
  let a : x ≤ 1 := by linarith
  let h : x/2-x^2+(1-3*x/2)*z-z^2/2-w*z/2 ≤ 0 := by
    nlinarith only [e,Ź b (sub_nonneg.mpr a),
      sq_nonneg (z-(1-3*x/2)),Ź f d]
  let hy' : y=1-x-z := by linarith
  unfold ὅ F
  rw [hy']
  nlinarith
lemma 𝔏 {x y : ℝ} (d : 0 ≤ x) (a : x ≤ y) (g : y ≤ 2/3) : F x ≤ F y := by
  let b := d.trans a
  let f : x^2+x*y+y^2 ≤ 3*y*(x+y)/2 := by nlinarith
  let e : x^2+x*y+y^2 ≤ x+y := by nlinarith
  unfold F
  nlinarith
def ὀ (x w : ℝ) := F x+w*(1-2*x)/2-w^2*(1-x)/2
lemma 𝒮 {x y z w : ℝ} (e : x+y+z=1) (b : 0 ≤ w)
    (a : w ≤ y) : Ń x y z w ≤ ὀ x w := by
  let d : z=1-x-y := by linarith
  unfold Ń ὀ F
  rw [d]
  nlinarith only [Ź (Ź b (b.trans a)) (sub_nonneg.mpr a)]
lemma 𝓘 {x w : ℝ} (_ : 0 ≤ x) (_ : 0 ≤ w) (f : w ≤ x)
    (i : x ≤ 1/2) : ὀ x w ≤ 1/16 := by
  by_cases j : x ≤ 2/7
  · have base : 0 ≤ 1-4*x+2*x^2 := by
      let h : 0 ≤ (2/7-x)*(4-2*(x+2/7)) := by
        apply Ź <;> linarith
      nlinarith only [h]
    let a : 0 ≤ (1-2*x)-(1-x)*(w+x) := by
      nlinarith only [base,Ź (sub_nonneg.mpr f) (show 0 ≤ 1-x by linarith)]
    unfold ὀ F
    nlinarith only [Ź (sub_nonneg.mpr f) a, sq_nonneg (x-1/4)]
  · have g : 2/7 ≤ x := by linarith
    let b : 0 ≤ 4*((x-1/2)^2+(1/2-x)*(3/14)+(3/14)^2)+2 := by
      nlinarith only [sq_nonneg (x-1/2),i]
    let e : 0 ≤ 4*x^3-6*x^2+5*x-1 := by
      nlinarith only [Ź (sub_nonneg.mpr g) b]
    let d : 16*(1-x)*(ὀ x w-1/16) ≤ 0 := by
      unfold ὀ F
      nlinarith only [Ź (show 0 ≤ 1-2*x by linarith) e,
        sq_nonneg (2*(1-x)*w-(1-2*x))]
    by_contra! h
    exact (not_lt_of_ge d) (mul_pos (by linarith) (sub_pos.mpr h))
lemma 𝕀 {x y z w : ℝ} (j : x+y+z=1) (g : 0 ≤ x) (f : x ≤ 3/5)
    (e : 0 ≤ w) (b : w ≤ y) (d : w ≤ x) (i : 0 ≤ z) : Ń x y z w ≤ 9/125 := by
  by_cases k : x ≤ 1/2
  · exact ((𝒮 j e b).trans (𝓘 g e d k)).trans (by norm_num)
  · have h : z=1-x-y := by linarith
    let l : Ń x y z w ≤ F x := by
      let a : 0 ≤ w*(2*x-1+y^2)+w^2*z := by
        apply add_nonneg
        · apply Ź e; nlinarith
        · exact Ź (sq_nonneg w) i
      rw [h] at a ⊢
      unfold Ń F
      nlinarith
    exact l.trans ((𝔏 g f (by norm_num : (3:ℝ)/5 ≤ 2/3)).trans (by norm_num [F]))
lemma ῂ {x y z w ε : ℝ} (g : x+y+z=1) (e : 3/5 ≤ x)
    (d : 0 ≤ y) (b : 0 ≤ z) (f : 0 ≤ w) (hε : ε^2 ≤ (x-2/3)^2) :
    ὅ x y z w ≤ 2/27-7*ε^2/15 := by
  let a : (14:ℝ)/15 ≤ x+1/3 := by linarith
  linarith only [𝔯 g e d b f,𝔾 x,hε,(mul_le_mul_of_nonneg_left a (sq_nonneg (x-2/3)))]
def profileExponent (d b u q : ℕ) : ℕ :=
  (b-q)*d.choose 2 + (d.choose 2)*u + (q*b-q.choose 2)*u + q*u.choose 2
lemma 𝔨 {m d : ℕ} (i : 0 < m)
    (f : ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d)) :
    (1/3000:ℝ)^2≤((d:ℝ)/m-2/3)^2 := by
  let b : (0:ℝ) < m := by exact_mod_cast i
  let a : 3000*d+ m ≤ 2000*m ∨ 2000*m + m ≤ 3000*d := by omega
  rcases a with h|h
  · have j : 3000*(d:ℝ)+m ≤ 2000*m := by exact_mod_cast h
    let g : (d:ℝ)/m ≤ 2/3-1/3000 := (div_le_iff₀ b).mpr (by linarith)
    nlinarith only [Ź (show 0 ≤ 2/3-(d:ℝ)/m-1/3000 by linarith)
      (show 0 ≤ 2/3-(d:ℝ)/m+1/3000 by linarith)]
  · have j : 2000*(m:ℝ)+m ≤ 3000*d := by exact_mod_cast h
    let e : (2/3+1/3000:ℝ) ≤ d/m := (le_div_iff₀ b).mpr (by linarith)
    nlinarith only [Ź (show 0≤(d:ℝ)/m-2/3-1/3000 by linarith)
      (show 0≤(d:ℝ)/m-2/3+1/3000 by linarith)]
lemma 𝒪 (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + a*b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Ϫ,Ϫ b,
      Ζ,Ζ,ih]
    ring
lemma ᾬ {m d b σ n q ν t u : ℕ} (s : d+b ≤ m)
    (E : u=m-d-b) (g : t ≤ u) (r : n+σ ≤ d) (I : q=σ-1) (v : q ≤ b)
    (hν : ν+q.choose 2≤σ*b) :
    t*(σ*(σ+1)/2+ν)+σ*t.choose 2+t*(n*σ+n.choose 2) ≤
      d.choose 2*u+(q*b-q.choose 2)*u+q*u.choose 2+4*m^2 := by
  let e (a : ℕ) : a.choose 2 ≤ a*a := by
    rw [Ŗ]
    exact (ℎ _ _).trans (Ó _ (έ ..))
  let l := (e q).trans (Ó q v)
  let hσ : σ ≤ q+1 := by omega
  let H : σ*b ≤ q*b+b := by simpa [𝔅] using Ä b hσ
  let p : ν ≤ q*b-q.choose 2+b := by omega
  let o : σ*(σ+1)/2=σ.choose 2+σ := by
    calc
      _ = (σ+1).choose 2 := by rw [Ŗ];simp [Ħ]
      _ = _ := by rw [Ϫ,Ζ,add_comm]
  let j := 𝔃 2 r
  rw [𝒪] at j
  let f : σ*(σ+1)/2+(n*σ+n.choose 2) ≤ d.choose 2+σ := by rw [o];omega
  let i : u ≤ m := by omega
  let w : σ ≤ m := by omega
  let k := g.trans i
  let x : b ≤ m := by omega
  have tσ := ñ k w
  let z := ñ k x
  let y := (e u).trans (ñ i i)
  let D := ñ hσ (𝔃 2 g)
  let C := Ó t f
  let B := Ó t p
  let J := Ó (d.choose 2) g
  let A := Ó (q*b-q.choose 2) g
  nlinarith
lemma № {I:Type} [Í I] {m d b σ} {S : Ε m d σ} {β : ξ d b}
    (E : I→ê) (D : ∀i,ũ S β (E i)) (R : d+b ≤ m) (O : σ-1 ≤ b)
    (B : ∀i j,Ĕ (E i≃*E j)→i=j) :
    let t := m-d-b
    card I ≤ 2^(d.choose 2*t+((σ-1)*b-(σ-1).choose 2)*t+(σ-1)*t.choose 2+9*m^2) := by
  cases 𝒵 I with
  | inl h => simp
  | inr h =>
    let q := σ-1
    let u := m-d-b
    let L := σ*b-q.choose 2
    let w := S.t*(σ*(σ+1)/2+L)+σ*S.t.choose 2
    let p := S.t*(S.n*σ+S.n.choose 2)
    have hl : L+q.choose 2≤σ*b := by
      have ch : q.choose 2 ≤ q*b := by
        rw [Ŗ]
        exact (ℎ ..).trans (Ó _ ((έ ..).trans O))
      dsimp only [L];rw [Nat.sub_add_cancel (ch.trans (Ä b (έ σ 1)))]
    have hd : d ≤ m := by omega
    have T : b ≤ m := by omega
    have N : σ ≤ m := by have := S.𝖌;omega
    have hn : S.n ≤ m := by have := S.𝖌;omega
    have U := ᾬ R (u:=u) rfl (D h.some).𝖐 S.𝖌 (q:=q) rfl O hl
    have x : card I ≤ 2^(m^2)*(2^w * 2^(4*m^2+p)) := by
      apply ᾥ (λ i=>(D i).Q)
      · intro P _ f o
        exact (℟ (λ i=>E (f i)) (λ i=>D (f i)) o).trans
          (Ð (by simpa only [ζ] using ñ T (S.𝖊.trans N)))
      · intro P _ f hf r v
        apply ᾥ (λ i =>(D (f i)).H)
        · intro J _ g A
          have gen : 𝕵 (𝕶 ((D r).π ∘ (D r).base))=⊤ := by
            rw [Ì,←Ê,(D r).gen,←ē,Ô]
            exact (D r).𝖉
          have cap := ὕ _ gen (D r).𝖔 (D r).𝖍 (D r).𝖖 O
          have z : ω (D r).Q ≤ L := by dsimp [L,q];omega
          exact (῱ (λ i =>E (f (g i))) (λ i=>D (f (g i))) (D r) (λ i=>v (g i)) A).trans (Ð (Ἇ
            (Ó _ (Nat.add_le_add_left z _)) _))
        · intro J _ g hg s y
          let M (i:J) : ℈ S β ((D (f s)).H) ((D r).Q) (E (f (g i))) :=
            (D (f (g i))).𝔿 (y i).some (v (g i)).some
          have Z := (D (f s)).𝖓.le.trans (Ð S.𝖏)
          have Y := (D r).𝖏.le.trans (Ð ((Ῡ ..).trans S.𝖏))
          have k {X l : ℕ} (a : X ≤ 2^m) (c : l ≤ m) : X^l ≤ 2^(m^2) := by
            refine (Ę a _).trans ?_;rw [←ŝ,ζ];exact Ð (Ó _ c)
          have C : (2^S.t)^(S.n*σ+S.n*(S.n-1)/2)=2^p := by rw [←ŝ,←Ŗ]
          apply (ℯ (λ i=>E (f (g i))) M (λ i j e=>hg (hf (B _ _ e)))).trans
          rw [C]
          refine (ñ (ñ (k Z N) (ñ (k Y N) (k Y T)))
              (Ä _ (k Z hn))).trans_eq ?_
          simp only [←Ā]
          congr 1;ring
    refine x.trans ?_
    rw [←Ā,←Ā]
    apply Ð
    dsimp only [w,p,u,q,L] at *
    omega
abbrev 𝓌 (m d σ : ℕ) := Ù (σ+1) × Ù (d+1) × Ù (m+1) × Ù (m+1)
abbrev 𝓎 (m d σ : ℕ) (v : 𝓌 m d σ) :=
  (Ù v.1.1 → Ù (2^m)) × (Ù v.2.1.1 → Ù (2^m)) ×
  (Ù v.1.1 → V d) × (Ù σ → V d) × (Ù v.2.1.1 → V d)
abbrev 𝔵 (m d σ : ℕ) := (v : 𝓌 m d σ) × 𝓎 m d σ v
def ℡ {m d σ : ℕ} (x : Ε m d σ) : 𝔵 m d σ :=
  ⟨(⟨x.r,by have := x.𝖊;omega⟩,⟨x.n,by have := x.𝖌;omega⟩,
    ⟨x.h,by have := x.𝖏;omega⟩,⟨x.t,by have := x.𝖏;omega⟩),
    x.𝖈,x.𝖍,x.𝖎,x.𝖋,x.𝖉⟩
def ῅ {m d σ : ℕ} (v : 𝔵 m d σ) : Option (Ε m d σ) :=
  if hn : v.1.2.1.1+σ ≤ d then
    if ht : v.1.2.2.1.1+v.1.2.2.2.1 ≤ m then
      some ⟨v.1.1.1,v.1.2.1.1,v.1.2.2.1.1,v.1.2.2.2.1,by have := v.1.1.isLt;omega,hn,ht,
        v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩
    else none
  else none
lemma ™ {m d σ : ℕ} (x : Ε m d σ) : ῅ (℡ x)=some x := by
  cases x with
  | mk r n h t hr hn ht a b c e f => simp [℡,῅,hn,ht]
lemma ⅏ {m d σ : ℕ} : ç (@℡ m d σ) := λ x y h => Option.some.inj ((™ x).symm.trans ((Å ῅ h).trans (™ y)))
instance (m d σ : ℕ) : Í (Ε m d σ) := ą ℡ ⅏
lemma ῞ {I:Type} [Í I] {m d b σ} (E : I→ê)
    (h : ∀i,∃(β:Ċ d b σ) (S:Ε m d σ),Ĕ (ũ S β.1 (E i)))
    (p : d+b ≤ m) (s : σ ≤ d) (t : σ-1 ≤ b) (l : ∀i j,Ĕ (E i≃*E j)→i=j) :
    card I ≤ 2^(profileExponent d b (m-d-b) (σ-1)+13*(m.sqrt+1)*m^2+19*m^2+19) := by
  let : Í (V d→ₗ[K]V b) := ą DFunLike.coe Đ
  let : Í (ξ d b) := ą DFunLike.coe Đ
  let : Í (Ċ d b σ) := inferInstanceAs (Í (Subtype _))
  choose β S H using h
  let key (i:I) : Ċ d b σ × Ε m d σ := (β i,S i)
  let q := σ-1
  let u := m-d-b
  let P := d.choose 2*u+(q*b-q.choose 2)*u+q*u.choose 2+9*m^2
  let f := Ŕ key (2^P) (λ a=>by
    let F := {i:I // key i=a}
    let D (i:F) : ũ a.2 a.1.1 (E i.1) := by
      let eq := i.2
      let w := Å Prod.snd eq
      rw [←(Å Prod.fst eq),←w];exact (H i.1).some
    exact № (λ i =>E i.1) D p t (λ i j e=>Á (l _ _ e)))
  let k : d ≤ m := by omega
  rw [ģ] at f
  refine f.trans ((Ä _ (ñ (⅁ k (by omega)) ((show card (Ε m d σ) ≤ 2^(10*m^2+10) by
      apply (É (@℡ m d σ) ⅏).trans
      rw [Ἠ]
      let o (v : 𝓌 m d σ) : card (𝓎 m d σ v) ≤ 2^(5*m^2) := by
        let r : v.1.1 ≤ m := by have := v.1.isLt;omega
        let n : v.2.1.1 ≤ m := by have := v.2.1.isLt;omega
        simp [𝓎,V,
          ←ŝ,←Ā]
        apply Ð
        nlinarith only [ñ (le_refl m) r,ñ (le_refl m) n,
          ñ k r,ñ k (s.trans k),ñ k n]
      apply (Ŀ (g:=λ _=>2^(5*m^2)) (λ v _=>o v)).trans
      rw [ᾼ,Μ,←í,ℳ]
      let n : m+1 ≤ 2^m := Ᾱ
      let b : card (𝓌 m d σ) ≤ 2^(4*m) := by
        simp [𝓌]
        calc
          _ ≤ 2^m*(2^m*(2^m*2^m)) := ñ ((Ἇ (s.trans k) 1).trans n)
            (ñ ((Ἇ k 1).trans n) (ñ n n))
          _ = _ := by rw [←Ā,←Ā,←Ā];congr 1;omega
      apply (Ä _ b).trans
      rw [←Ā]
      apply Ð
      nlinarith)))).trans ?_)
  rw [←Ā,←Ā]
  apply Ð
  dsimp [P,q,u,profileExponent]
  omega
lemma ᾭ (C : ℕ) :
    ∀ᶠ m:ℕ in atTop,
    ∀ {I : Type} [Ἑ I] (f : I→ℕ),
      Fintype.card I≤(m+1)^3 →
      (∀i, f i=0 ∨ ∃d b u q, d+b+u=m ∧ q ≤ b ∧ q ≤ d ∧
        ¬(1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d) ∧
        f i ≤ 2^(profileExponent d b u q+13*(m.sqrt+1)*m^2+C*m^2+C)) →
      (∑i,f i)^(27*100000000)*2^(m^3) ≤ 2^(2*100000000*m^3) := by
  filter_upwards [(let J := (27*100000000); show ∀ᶠ m:ℕ in atTop,
    J*(13*(m.sqrt+1)*m^2 + C*m^2 + C + 3*m) ≤ m^3 by
      let B := J*(29+2*C)
      filter_upwards [eventually_ge_atTop (max 1 (B*B))] with m s
      let D : 1 ≤ m := (le_max_left _ _).trans s
      let hs : 1 ≤ m.sqrt := Nat.le_sqrt.mpr D
      let R : B ≤ m.sqrt := Nat.le_sqrt.mpr ((le_max_right _ _).trans s)
      let Q := Ä (m^2) ((Ä m.sqrt R).trans (Nat.sqrt_le m))
      let mq : 1 ≤ m^2 := Nat.one_le_pow _ _ D
      let mq' : m ≤ m^2 := by nlinarith
      let r : 13*(m.sqrt+1)*m^2 + C*m^2 + C + 3*m ≤ (29+2*C)*m.sqrt*m^2 := by
        let h := Ä (m^2) (Ó (16+2*C) hs)
        let c := Ó C mq
        nlinarith
      let h := Ó J r
      dsimp [B] at Q
      nlinarith),eventually_ge_atTop 1] with m s D
  intro I _ f O p
  cases 𝒵 I with
  | inl h => simp
  | inr h =>
    let ⟨i,_,maxi⟩ := 𝕚 Finset.univ f Finset.univ_nonempty
    let size : ∑i,f i ≤ 2^(3*m)*f i := by
      let e := Finset.sum_le_card_nsmul Finset.univ f (f i) maxi
      rw [Μ,ℳ] at e
      let a := Ę (show m+1 ≤ 2^m from Ᾱ) 3
      rw [←ŝ,Ħ m] at a
      exact e.trans (Ä _ (O.trans a))
    rcases p i with zero|⟨d,b,u,q,l,qb,qd,E,pr⟩
    · rw [zero,Nat.mul_zero] at size
      simp [Nat.le_zero.mp size]
    · have v := (let s := D; let e := l; let g := qb; let N := qd; show 27*100000000*profileExponent d b u q + 27*m^3 ≤ 2*100000000*m^3 by
        let j : (0:ℝ) < m := by exact_mod_cast s
        let x : ℝ := d/m
        let y : ℝ := b/m
        let z : ℝ := u/m
        let w : ℝ := q/m
        let Z : x+y+z=1 := by
          let H : (d:ℝ)+b+u=m := by exact_mod_cast e
          dsimp [x,y,z];rw [←add_div,←add_div,H,div_self j.ne']
        let X : 0 ≤ x := by dsimp [x];positivity
        let U : 0 ≤ y := by dsimp [y];positivity
        let T : 0 ≤ z := by dsimp [z];positivity
        let M : 0 ≤ w := by dsimp [w];positivity
        let L : w ≤ y := div_le_div_of_nonneg_right (by exact_mod_cast g) j.le
        let k : Ń x y z w ≤ 2/27-1/100000000 := by
          by_cases Y : 3/5 ≤ x
          · have h := ῂ Z Y U T M (𝔨 s E)
            let A : Ń x y z w ≤ ὅ x y z w := by
              unfold Ń ὅ
              nlinarith only [Ź (Ź X U) M]
            linarith
          · have h := 𝕀 Z X (le_of_not_ge Y) M L (div_le_div_of_nonneg_right (by exact_mod_cast N) j.le) T
            linarith
        let o : Ń x y z w*(m:ℝ)^3 =
            (d:ℝ)^2*(b+u-q)/2+((q:ℝ)*b-(q:ℝ)^2/2)*u+(q:ℝ)*u^2/2 := by
          dsimp [x,y,z,w,Ń]
          field_simp [j.ne']
        let n : (profileExponent d b u q : ℝ) ≤ Ń x y z w*(m:ℝ)^3 := by
          let qq : q.choose 2 ≤ q*b := by
            rw [Ŗ]
            exact (ℎ ..).trans (Ó _ ((έ ..).trans g))
          rw [o,profileExponent]
          push_cast [Nat.cast_sub g,Nat.cast_sub qq,Nat.cast_choose_two]
          nlinarith only [Ź (show 0≤(b:ℝ)-q by exact sub_nonneg.mpr (by exact_mod_cast g))
            (Nat.cast_nonneg d (α:=ℝ)),Ź (Nat.cast_nonneg d (α:=ℝ)) (Nat.cast_nonneg u (α:=ℝ))]
        let S : 27*100000000*(profileExponent d b u q : ℝ)+27*(m:ℝ)^3 ≤ 2*100000000*(m:ℝ)^3 := by
          linarith only [n,(mul_le_mul_of_nonneg_right k (show 0≤(m:ℝ)^3 by positivity))]
        exact_mod_cast S)
      let t := size.trans (Ó _ pr)
      rw [←Ā] at t
      generalize hJ : (27*100000000:ℕ) = J
      apply (Ä _ (Ę t _)).trans
      rw [←ŝ,←Ā]
      apply Ð
      subst hJ; nlinarith
lemma 𝒼 {m : ℕ} (a b : Ἅ (2^m)) (e : Ĕ (Υ a ≃* Υ b)) : a=b := by
  apply Á
  rw [←a.2.choose_spec.2,←b.2.choose_spec.2]
  apply ἕ
  exact ⟨CategoryTheory.InducedCategory.isoMk (F:=ż)
    (ℵ (X:=(Υ a).toGrp) (Y:=(Υ b).toGrp) e.some)⟩
lemma 𝔋 : ∀ᶠ m:ℕ in atTop,
    (card {c:Ἅ (2^m) // ¬ἣ m (Β c)})^(27*100000000) *
      2^(m^3) ≤ 2^(2*100000000*m^3) := by
  filter_upwards [ᾭ 19] with m bound
  let I := {c:Ἅ (2^m) // ¬ἣ m (Β c)}
  let J := Ù (m+1) × Ù (m+1) × Ù (m+1)
  let d (i:I) := Β i.1
  choose b σ db sd qb frames using λ i:I=>𝒤 i.1
  let key (i:I) : J := (⟨d i,by have := db i;change d i+b i ≤ m at this;omega⟩,
    ⟨b i,by have := db i;omega⟩,⟨σ i,by have := sd i;have := db i;omega⟩)
  let C (j:J) := {i:I // key i=j}
  let f (j:J) := card (C j)
  let g : card I=∑j:J,f j := by
    rw [←Ἠ]
    exact (Ą (Equiv.sigmaFiberEquiv key)).symm
  rw [g]
  apply bound f (by dsimp [J];simp [𝓑,ὃ])
  intro j
  by_cases n : Ĕ (C j)
  swap
  · left
    have : 𝒶 (C j) := not_nonempty_iff.mp n
    exact Nat.card_of_isEmpty
  right
  let r := n.some.1
  let a (i:C j) : d i.1=d r ∧ b i.1=b r ∧ σ i.1=σ r := by
    let eq := i.2.trans n.some.2.symm
    exact ⟨Å (λ k:J=>k.1.1) eq,Å (λ k:J=>k.2.1.1) eq,Å (λ k:J=>k.2.2.1) eq⟩
  let s : σ r ≤ d r := sd r
  let l : d r+b r ≤ m := db r
  refine ⟨d r,b r,m-d r-b r,σ r-1,by omega,qb r,by omega,r.2,?_⟩
  let e := (𝔉 (C j)).symm
  change card (C j)≤_
  rw [←Ą e]
  refine ῞ (λ i=>Υ (e i).1.1) ?_ l s (qb r) ?_
  · intro i
    rw [←(a (e i)).1,←(a (e i)).2.1,←(a (e i)).2.2]
    exact frames (e i).1
  · intro i k h
    exact e.injective (Á (Á (𝒼 _ _ h)))
lemma 𝔖 {H : Type*} [È H] [Í H] (m : ℕ)
    (o : Nat.log 2 (card H) ≤ m) :
    ∃ gen : Ù m → H, 𝕵 (𝕶 gen) = ⊤ := by
  let ⟨gen, h⟩ := (show ∀ (n : ℕ) (K : î H), K.index ≤ n → ∀ m : ℕ, Nat.log 2 K.index ≤ m →
      ∃ gen : Ù m → H, K ⊔ 𝕵 (𝕶 gen) = ⊤ by
      intro n
      induction n with
      | zero =>
        intro K k
        exact absurd (Nat.le_zero.mp k) Subgroup.index_ne_zero_of_finite
      | succ n ih =>
        intro K k m o
        by_cases d : K = ⊤
        · exact ⟨λ _ => 1, by rw [d]; exact top_sup_eq _⟩
        · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
            by_contra h
            exact d (eq_top_iff.mpr λ y _ => by_contra λ l => h ⟨y, l⟩)
          let g : K ≤ K ⊔ 𝕺 x := ᾞ
          let b := Subgroup.relIndex_mul_index g
          let e : K.relIndex (K ⊔ 𝕺 x) ≠ 1 := by
            rw [Ne, Subgroup.relIndex_eq_one]
            intro h
            exact hx (h (𝒰 (a := K) (𝕍 x)))
          let f : K.relIndex (K ⊔ 𝕺 x) ≠ 0 := by
            intro h
            rw [h, zero_mul] at b
            exact Subgroup.index_ne_zero_of_finite b.symm
          let p : (K ⊔ 𝕺 x).index * 2 ≤ K.index := by
            rw [← b, mul_comm]
            exact Ä _ (by omega)
          let j : Nat.log 2 (K ⊔ 𝕺 x).index + 1 ≤ Nat.log 2 K.index := by
            rw [← Nat.log_mul_base (by norm_num) Subgroup.index_ne_zero_of_finite]
            exact Nat.log_mono_right p
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          let ⟨gen', hgen'⟩ := ih (K ⊔ 𝕺 x) (by omega) m' (by omega)
          refine ⟨Fin.cons x gen', ?_⟩
          rw [eq_top_iff, ← hgen']
          refine sup_le (sup_le ᾞ ?_) ?_
          · rw [ß]
            exact 𝒰 (a := K) (Â ⟨0, rfl⟩)
          · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
            rintro _ ⟨i, rfl⟩
            exact ⟨i.succ, rfl⟩) _ (⊥ : î H) le_rfl m (by rwa [Subgroup.index_bot])
  exact ⟨gen, by rwa [bot_sup_eq] at h⟩
lemma 𝒭 (G : Type*) [È G] [Í G] (b : ℕ) (d : card G = 2^b) :
    card (𝔆 G) ≤ 2^(b*b) := by
  let ⟨gen, hgen⟩ := 𝔖 (H := G) b
    (by rw [d, Nat.log_pow (by norm_num)])
  let a : ç (λ f : 𝔆 G => λ i => f (gen i)) := by
    intro f g h
    let e : (f : G →* G) = (g : G →* G) :=
      ℋ hgen (by rintro _ ⟨i, rfl⟩; exact ð h i)
    ext x
    exact ķ e x
  have := É _ a
  rw [ġ, ā, d, ← ŝ] at this
  exact this
lemma ᾚ {X : Type*} [Í X] (A : X → Type*) [∀ x, Í (A x)]
    (P : X → Prop) (B : ℕ) (b : ∀ x, card (A x) ≤ B) :
    card {u : (x : X) × A x // P u.1} ≤ card {x // P x} * B := by
  let : Ἑ {x // P x} := Ć _
  let e : {u : (x : X) × A x // P u.1} ≃ (x : {x // P x}) × A x.1 :=
    { toFun := λ u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩
      invFun := λ v => ⟨⟨v.1.1, v.2⟩, v.1.2⟩
      left_inv := λ u => rfl
      right_inv := λ v => rfl }
  rw [Ą e, Ἠ]
  calc ∑ a : {x // P x}, card (A a.1) ≤ ∑ _a : {x // P x}, B :=
        Ŀ λ a _ => b a.1
    _ = card {x // P x} * B := by
        rw [ᾼ, Μ, ϟ, í]
lemma 𝕥 (t b e f a : ℕ) (d : a ≤ (e + f) * (2^(b*b))^t)
    (n : 100000000*(27*t+36) ≤ b)
    (k : e^(27*100000000) * 2^(b^3) ≤ 2^(2*100000000*b^3))
    (o : f^27 * 2^(27*(t+1)*b^2) ≤ 2^(2*b^3)) :
    a^27 * 2^(9*b^2) ≤ 2^(2*b^3) := by
  let i : 2 ≤ b := by omega
  let l : ((2:ℕ)^(b*b))^t = 2^(t*b^2) := by rw [← ŝ]; congr 1; ring
  rw [l] at d
  rcases le_total e f with h | h
  · have j : a ≤ 2 * f * 2^(t*b^2) := d.trans (Ä _ (by omega))
    calc a^27 * 2^(9*b^2) ≤ (2 * f * 2^(t*b^2))^27 * 2^(9*b^2) :=
          Ä _ (Ę j 27)
      _ = f^27 * 2^(27 + 27*t*b^2 + 9*b^2) := by
          rw [𝕓, 𝕓, ← ŝ, Ā, Ā]; ring
      _ ≤ f^27 * 2^(27*(t+1)*b^2) := by
          apply Ó
          apply Ð
          nlinarith [ñ i i]
      _ ≤ 2^(2*b^3) := o
  · have j : a ≤ 2 * e * 2^(t*b^2) := d.trans (Ä _ (by omega))
    let g : a^27 * 2^(9*b^2) ≤ e^27 * 2^(27 + 27*t*b^2 + 9*b^2) := by
      calc a^27 * 2^(9*b^2) ≤ (2 * e * 2^(t*b^2))^27 * 2^(9*b^2) :=
            Ä _ (Ę j 27)
        _ = e^27 * 2^(27 + 27*t*b^2 + 9*b^2) := by
            rw [𝕓, 𝕓, ← ŝ, Ā, Ā]; ring
    refine g.trans ?_
    apply (Nat.pow_le_pow_iff_left (by norm_num : (100000000:ℕ) ≠ 0)).mp
    have E : 100000000 * (27 + 27*t*b^2 + 9*b^2) ≤ b^3 := by
      have m : 1 ≤ b^2 := Nat.one_le_pow _ _ (by omega)
      have := Ä (b^2) n
      let p : b^3 = b * b^2 := by ring
      rw [p]
      nlinarith
    generalize (100000000:ℕ) = N at E k ⊢
    calc (e^27 * 2^(27 + 27*t*b^2 + 9*b^2))^N
          = e^(27*N) * 2^(N * (27 + 27*t*b^2 + 9*b^2)) := by
          rw [𝕓, ← ŝ, ← ŝ, Ħ (27 + 27*t*b^2 + 9*b^2) N]
      _ ≤ e^(27*N) * 2^(b^3) :=
          Ó _ (Ð E)
      _ ≤ 2^(2*N*b^3) := k
      _ = (2^(2*b^3))^N := by rw [← ŝ, Nat.mul_right_comm 2 N (b^3)]
lemma ώ {N : ℕ → ℕ} {E : ℕ → ℕ} (h : ∀ᶠ b in atTop, N b ≤ 2^(E b)) :
    ∃ C, ∀ b, N b ≤ 2^(E b + C*(b+1)) := by
  let ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨∑ b ∈ Finset.range M, N b, λ b => ?_⟩
  by_cases a : M ≤ b
  · exact (hM b a).trans (Ð (Ῡ _ _))
  · have d : N b ≤ ∑ b ∈ Finset.range M, N b :=
      Finset.single_le_sum (f := N) (λ _ _ => ὂ _) (Finset.mem_range.mpr (by omega))
    exact (calc N b ≤ ∑ b ∈ Finset.range M, N b := d
      _ ≤ (∑ b ∈ Finset.range M, N b) * (b+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ < 2^((∑ b ∈ Finset.range M, N b) * (b+1)) := Ᾱ
      _ ≤ 2^(E b + (∑ b ∈ Finset.range M, N b) * (b+1)) :=
          Ð (Nat.le_add_left _ _)).le
def 𝔶 (t b : ℕ) : ℕ :=
  let X := ĳ (isIsomorphicSetoid ê) ''
    {G : ê | card G = 2^b}
  card {u : ((x : X) × (Ù t → 𝔆 (x.2.choose : ê))) //
    let G := u.1.2.choose
    let d := Nat.log 2 (𝕸 G).index
    let F := 𝕵 (𝕶 λ x : G => x*x)
    let K := 𝕵 (𝕶 (λ x : F => x.1*x.1) ∪
      𝕶 (λ z : F × G => ⁅z.1.1,z.2⁆))
    ¬(1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d) ∨ card F < 2^(192*((t+1)*1000)) * card K}^27 * 2^(9*b^2)
lemma key (t : ℕ) : ∀ᶠ b in atTop, 𝔶 t b ≤ 2^(2*b^3) := by
  obtain ⟨r, o⟩ :=
    ᾩ (192*((t+1)*1000)) (t+1)
  filter_upwards [𝔋, eventually_ge_atTop r,
    eventually_ge_atTop (100000000*(27*t+36))] with b hoff hbw hbig
  let X := Ἅ (2^b)
  let G (x : X) : ê := Υ x
  let k (x : X) : Prop :=
    ¬ ἣ b (Β x)
  let j (x : X) : Prop :=
    card (À (G x)) <
      2^(192*((t+1)*1000)) * card (Æ (G x))
  have : Í X := (ħ (2^b)).to_subtype
  have (x : X) : Í (𝔆 (G x)) :=
    ą (λ f : 𝔆 (G x) => (f : G x → G x)) Đ
  let d (x : X) : card (G x) = 2^b := 𝓥 x
  let e : card {u : (x : X) × (Ù t → 𝔆 (G x)) // k u.1 ∨ j u.1} ≤
      (card {x // k x} + card {x // j x}) * (2^(b*b))^t := by
    refine (ᾚ (λ x : X => Ù t → 𝔆 (G x)) (λ x => k x ∨ j x)
      ((2^(b*b))^t) (λ x => ?_)).trans (Ä _ ((let P := k; let Q := j; show card {x // P x ∨ Q x} ≤ card {x // P x} + card {x // Q x} by
          let f : {x // P x ∨ Q x} → {x // P x} ⊕ {x // Q x} := λ x =>
            if h : P x.1 then .inl ⟨x.1, h⟩ else .inr ⟨x.1, x.2.resolve_left h⟩
          let g : {x // P x} ⊕ {x // Q x} → X := ῗ ú ú
          let key : ∀ x, g (f x) = x.1 := by
            intro x
            simp [f]
            split <;> rfl
          have := É f (λ a b h =>
            Á ((key a).symm.trans ((Å g h).trans (key b))))
          rwa [𝕯] at this)))
    rw [ġ, ā]
    exact Ę (𝒭 (G x) b (d x)) t
  let m : card {x // j x} ≤
      (Ψ b (192*((t+1)*1000))).ncard := by
    let i : (Ψ b (192*((t+1)*1000))).Finite := by
      apply (ħ (2^b)).subset
      rintro c ⟨H, p, _, n⟩
      exact ⟨H, p, n⟩
    have := i.to_subtype
    let l (x : {x // j x}) :
        Ψ b (192*((t+1)*1000)) := by
      refine ⟨x.1.1, G x.1, d x.1, ?_, x.1.2.choose_spec.2⟩
      let h : card (À (G x.1)) <
          2^(192*((t+1)*1000)) * card (Æ (G x.1)) := x.2
      rw [Ὠ] at h
      exact (Nat.lt_of_mul_lt_mul_right h).le
    let le := É l (by
      intro a c n
      let q := Å ú n
      exact Á (Á q))
    rwa [Ὰ] at le
  rw [show card {c // ¬ἣ b (Β c)} = card {x // k x} from rfl] at hoff
  exact 𝕥 t b _ _ _ (e.trans (Ä _ (Nat.add_le_add_left m _))) hbig hoff (o b hbw)
theorem sol : ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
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
    ¬strip ∨ Nat.card F < 2^(192*((t+1)*1000)) * Nat.card K}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1)) := by
  intro t
  exact ώ (N := 𝔶 t) (E := fun b => 2*b^3+6*t*b^2)
    ((key t).mono fun b hb => hb.trans (Ð (Ῡ _ _)))
end OMA_E1160_C

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 :=
  OMA_E1160_C.sol
