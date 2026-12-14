import OMAReductions.R_wp_mckay_conjecture_R2

-- Credit: @bigdegenenergy

open CategoryTheory OMA.S_wp_mckay_conjecture OMA.R_wp_mckay_conjecture_R2
open scoped BigOperators

namespace McKaySplit
noncomputable section

variable {G : Type} [Group G]

private def q0 (f : G →* ℂ) : FDRep ℂ G :=
  FDRep.of ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp f)

private lemma q1 (f : G →* ℂ) (g : G) : (q0 f).character g = f g := by
  change LinearMap.trace ℂ ℂ (algebraMap ℂ (Module.End ℂ ℂ) (f g)) = f g
  change LinearMap.trace ℂ ℂ (f g • LinearMap.id) = f g
  simp

private lemma q2 (f : G →* ℂ) : Module.finrank ℂ (q0 f) = 1 :=
  Module.finrank_self ℂ

private lemma q3 [Fintype G] (f : G →* ℂ) : Simple (q0 f) := by
  apply (FDRep.simple_iff_char_is_norm_one _).mpr
  simp only [q1, ← map_mul, mul_inv_cancel, map_one]
  simp [Nat.card_eq_fintype_card]

private abbrev q4 (V : FDRep ℂ G) (f : G →* ℂ) := Module.finrank ℂ (V ⟶ q0 f)

private lemma q5 [Fintype G] (V : FDRep ℂ G) (f : G →* ℂ) :
    (q4 V f : ℂ) = (Nat.card G : ℂ)⁻¹ * ∑ g, f g * V.character g⁻¹ := by
  letI := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  simpa only [q1] using (FDRep.scalar_product_char_eq_finrank_equivariant V (q0 f)).symm

private lemma q6 [Fintype G] (V : FDRep ℂ G) [Simple V] (f : G →* ℂ)
    (h : q4 V f ≠ 0) : V.character = f := by
  haveI := q3 f
  obtain ⟨i⟩ : Nonempty (V ≅ q0 f) := by
    by_contra hn
    exact h (by simp [q4, FDRep.finrank_hom_simple_simple, hn])
  exact (FDRep.char_iso i).trans (funext (q1 f))

private def q7 (A : Type) [CommGroup A] : AddChar (Additive A) ℂ ≃ (A →* ℂ) :=
  AddChar.toMonoidHomEquiv

private lemma q8 (A : Type) [CommGroup A] [Finite A] : Finite (A →* ℂ) :=
  Finite.of_equiv _ (q7 A)

private lemma q9 {A : Type} [CommGroup A] [Fintype A] [Fintype (A →* ℂ)]
    [DecidableEq A] (a : A) : ∑ f : A →* ℂ, f a = if a = 1 then (Nat.card A : ℂ) else 0 := by
  classical
  calc
    _ = ∑ f : AddChar (Additive A) ℂ, f (Additive.ofMul a) :=
      ((q7 A).sum_comp (fun f => f a)).symm
    _ = _ := by
      rw [AddChar.sum_apply_eq_ite]
      split_ifs <;> simp_all [Nat.card_eq_fintype_card]

private lemma q10 {A : Type} [CommGroup A] [Fintype A] [Fintype (A →* ℂ)]
    (V : FDRep ℂ A) : ∑ f : A →* ℂ, q4 V f = Module.finrank ℂ V := by
  classical
  apply Nat.cast_injective (R := ℂ)
  push_cast
  simp_rw [q5]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, q9]
  simp [ite_mul, FDRep.char_one, Nat.card_pos.ne']

private lemma q11 [Fintype G] (p : ℕ) [hp : Fact p.Prime]
    (h : ∀ (V : FDRep ℂ G), Simple V → ¬ p ∣ Module.finrank ℂ V → ∃ f : G →* ℂ, V.character = f) :
    p'Count G p = Nat.card (G →* ℂ) := by
  classical
  unfold p'Count
  have eqs : {χ : G → ℂ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V} = Set.range ((⇑) : (G →* ℂ) → (G → ℂ)) := by
    ext χ
    constructor
    · rintro ⟨V, hv, rfl, hd⟩
      obtain ⟨f, hf⟩ := h V hv hd
      exact ⟨f, hf.symm⟩
    · rintro ⟨f, rfl⟩
      exact ⟨q0 f, q3 f, funext (q1 f), by rw [q2]; exact hp.out.not_dvd_one⟩
  rw [eqs, Set.ncard_range_of_injective DFunLike.coe_injective]

private lemma q12 (A : Type) [CommGroup A] [Finite A] (p : ℕ) [Fact p.Prime] :
    p'Count A p = Nat.card (A →* ℂ) := by
  classical
  letI := Fintype.ofFinite A
  letI := q8 A
  letI := Fintype.ofFinite (A →* ℂ)
  apply q11
  intro V hV hd
  obtain ⟨f, hf⟩ : ∃ f : A →* ℂ, q4 V f ≠ 0 := by
    by_contra! hz
    exact hd (by rw [← q10 V]; simp [hz])
  exact ⟨f, q6 V f hf⟩

section split
open SemidirectProduct
variable {A B : Type} [CommGroup A] [CommGroup B] (φ : B →* MulAut A)

private def q13 (f : A →* ℂ) := ∀ b : B, ∀ a : A, f (φ b a) = f a

private def q14 (f : A →* ℂ) (hf : q13 φ f) (t : B →* ℂ) :
    (A ⋊[φ] B) →* ℂ where
  toFun x := f x.left * t x.right
  map_one' := by simp
  map_mul' x y := by simp [hf x.right y.left]; ring

private def q15 (b : B) (f : A →* ℂ) := f.comp (φ b⁻¹).toMonoidHom

private def q16 (V : FDRep ℂ (A ⋊[φ] B)) : FDRep ℂ A :=
  (Action.res (FGModuleCat ℂ) inl).obj V

private lemma q17 (V : FDRep ℂ (A ⋊[φ] B)) (a : A) :
    (q16 φ V).character a = V.character (inl a) := congrFun (character_res_comp inl V) a

private lemma q18 [Fintype A] (V : FDRep ℂ (A ⋊[φ] B)) (b : B) (f : A →* ℂ) :
    q4 (q16 φ V) (q15 φ b f) = q4 (q16 φ V) f := by
  classical
  apply Nat.cast_injective (R := ℂ)
  rw [q5, q5]
  congr 1
  apply Fintype.sum_equiv (φ b⁻¹).toEquiv
  intro a
  unfold q15
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, q17]
  change f ((φ b⁻¹) a) * _ = f ((φ b⁻¹) a) * V.character (inl ((φ b⁻¹ a)⁻¹))
  rw [← map_inv, inl_aut, map_inv SemidirectProduct.inr b⁻¹, V.char_conj]

private lemma q19 [Fintype (A →* ℂ)]
    (p : ℕ) [Fact p.Prime] (hB : IsPGroup p B) (m : (A →* ℂ) → ℕ)
    (hm : ∀ b f, m (q15 φ b f) = m f) (hd : ¬ p ∣ ∑ f, m f) :
    ∃ f : A →* ℂ, q13 φ f ∧ m f ≠ 0 := by
  classical
  let X := Σ f : A →* ℂ, Fin (m f)
  let act (b : B) (x : X) : X := ⟨q15 φ b x.1, ⟨x.2.val, by rw [hm]; exact x.2.isLt⟩⟩
  have eqX (x y : X) (h : x.1 = y.1) (h' : x.2.val = y.2.val) : x = y := by
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    dsimp at h
    subst y
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h'))
  letI : MulAction B X := {
    smul := act
    one_smul x := eqX _ _ (by apply MonoidHom.ext; intro a; change x.1 (φ (1 : B)⁻¹ a) = x.1 a; simp) rfl
    mul_smul b c x := eqX _ _ (by apply MonoidHom.ext; intro a; change x.1 (φ (b*c)⁻¹ a) = x.1 (φ c⁻¹ (φ b⁻¹ a)); simp) rfl }
  have hc : Nat.card X = ∑ f, m f := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp
  obtain ⟨x,hx⟩ := hB.nonempty_fixed_point_of_prime_not_dvd_card X (hc ▸ hd)
  refine ⟨x.1, ?_, Nat.ne_zero_of_lt x.2.isLt⟩
  intro b a
  have eq := DFunLike.congr_fun (congrArg Sigma.fst (hx b⁻¹)) a
  change x.1 (φ (b⁻¹)⁻¹ a) = x.1 a at eq
  simpa using eq

private lemma q20 [Finite A] [Finite B] (p : ℕ) [Fact p.Prime] (hB : IsPGroup p B) :
    p'Count (A ⋊[φ] B) p = Nat.card ((A ⋊[φ] B) →* ℂ) := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  letI := q8 A
  letI := q8 B
  letI := Fintype.ofFinite (A →* ℂ)
  letI := Fintype.ofFinite (B →* ℂ)
  let e : (A ⋊[φ] B) ≃ A × B := equivProd
  letI := Fintype.ofEquiv _ e.symm
  apply q11
  intro V hv hd
  have hd' : ¬ p ∣ ∑ f, q4 (q16 φ V) f := by rw [q10]; exact hd
  obtain ⟨f,hf,hm⟩ := q19 φ p hB _ (q18 φ V) hd'
  by_contra! hn
  have hz (t : B →* ℂ) : (∑ x : A ⋊[φ] B, q14 φ f hf t x * V.character x⁻¹) = 0 := by
    have h : q4 V (q14 φ f hf t) = 0 := by
      by_contra h
      exact hn _ (q6 V _ h)
    have hh := q5 V (q14 φ f hf t)
    rw [h, Nat.cast_zero, eq_comm, mul_eq_zero] at hh
    exact hh.resolve_left (inv_ne_zero (NeZero.ne _))
  have hs : (∑ x : A ⋊[φ] B, (∑ t : B →* ℂ, t x.right) * (f x.left * V.character x⁻¹)) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa only [q14, MonoidHom.coe_mk, OneHom.coe_mk, mul_left_comm, mul_assoc] using
      (show (∑ t : B →* ℂ, ∑ x : A ⋊[φ] B, q14 φ f hf t x * V.character x⁻¹) = 0 by simp [hz])
  rw [← e.symm.sum_comp] at hs
  simp only [Fintype.sum_prod_type, e, equivProd, Equiv.coe_fn_symm_mk] at hs
  simp_rw [q9, ite_mul, zero_mul] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  have he : (∑ a : A, f a * (q16 φ V).character a⁻¹) = 0 := by
    change (∑ a : A, (Nat.card B : ℂ) * (f a * V.character ((inl a)⁻¹))) = 0 at hs
    rw [← Finset.mul_sum, mul_eq_zero] at hs
    simpa only [q17, map_inv] using hs.resolve_left (NeZero.ne _)
  have hm' := q5 (q16 φ V) f
  simp [he, hm] at hm'

private def q21 : Subgroup A where
  carrier := {a | ∀ b, φ b a = a}
  one_mem' := fun b => map_one _
  mul_mem' := fun {x y} hx hy b => by rw [map_mul, hx b, hy b]
  inv_mem' := fun {x} hx b => by rw [map_inv, hx b]

private def q22 : (q21 φ × B) →* (A ⋊[φ] B) where
  toFun x := ⟨x.1.val, x.2⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp [y.1.property x.2]

private def q23 [Fintype B] : A →* q21 φ where
  toFun a := ⟨∏ b : B, φ b a, fun c => by
    simp_rw [map_prod, ← MulAut.mul_apply, ← map_mul]
    exact Equiv.prod_comp (Equiv.mulLeft c) (fun b => φ b a)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a a' := Subtype.ext (by simp [Finset.prod_mul_distrib])

private lemma q24 [Fintype B] (c : B) (a : A) : q23 φ (φ c a) = q23 φ a := by
  apply Subtype.ext
  change ∏ b : B, φ b (φ c a) = ∏ b : B, φ b a
  simp_rw [← MulAut.mul_apply, ← map_mul]
  exact Equiv.prod_comp (Equiv.mulRight c) (fun b => φ b a)

private lemma q25 [Fintype B] (f : (A ⋊[φ] B) →* ℂ) (a : A) :
    f (inl (q23 φ a : A)) = f (inl (a ^ Nat.card B)) := by
  have hinv (b : B) : f (inl (φ b a)) = f (inl a) := by
    rw [inl_aut, map_mul, map_mul, mul_comm (f (inr b)), mul_assoc, ← map_mul, ← map_mul]
    simp
  change (f.comp inl) (∏ b : B, φ b a) = _
  rw [map_prod]
  simpa only [MonoidHom.comp_apply, hinv, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card, map_pow]

private def q26 [Fintype B] : (A ⋊[φ] B) →* q21 φ × B where
  toFun x := (q23 φ x.left, x.right)
  map_one' := by simp
  map_mul' x y := by simp [q24]

private lemma q27 [Finite A] [Fintype B] (hc : (Nat.card A).Coprime (Nat.card B)) :
    Function.Bijective (fun f : (A ⋊[φ] B) →* ℂ => f.comp (q22 φ)) := by
  classical
  constructor
  · intro f g h
    have val (a : q21 φ) (b : B) := DFunLike.congr_fun h (a,b)
    have hA (a : A) : f (inl a) = g (inl a) := by
      obtain ⟨x,hx⟩ := (powCoprime hc).surjective a
      change x ^ Nat.card B = a at hx
      rw [← hx, ← q25 φ, ← q25 φ]
      exact val (q23 φ x) 1
    have hB (b : B) : f (inr b) = g (inr b) := val 1 b
    ext s
    rw [← inl_left_mul_inr_right s, map_mul, map_mul, hA, hB]
  · intro f
    have hcop := hc.coprime_dvd_left (q21 φ).card_subgroup_dvd_card
    let e : q21 φ ≃* q21 φ := MulEquiv.ofBijective (powMonoidHom (Nat.card B)) (powCoprime hcop).bijective
    let q := (e.symm.prodCongr (MulEquiv.refl B)).toMonoidHom.comp (q26 φ)
    refine ⟨f.comp q, ?_⟩
    apply MonoidHom.ext
    rintro ⟨a,b⟩
    change f (e.symm (q23 φ (a : A)), b) = f (a,b)
    congr 2
    apply e.symm_apply_eq.mpr
    apply Subtype.ext
    change ∏ c : B, φ c (a : A) = (a : A) ^ Nat.card B
    have ha : ∀ c, φ c (a : A) = a := a.property
    simp [ha, Nat.card_eq_fintype_card]

private lemma q28 :
    Subgroup.normalizer ((inr : B →* A ⋊[φ] B).range : Set (A ⋊[φ] B)) = (q22 φ).range := by
  ext s
  constructor
  · intro hs
    have fix (b : B) : φ b s.left = s.left := by
      have hh := (Subgroup.mem_normalizer_iff.mp hs (inr b)).mp ⟨b,rfl⟩
      obtain ⟨c,hc⟩ := hh
      have eq : inr c * s = s * inr b := by rw [hc, inv_mul_cancel_right]
      have eqr := congrArg SemidirectProduct.right eq
      have hcb : c = b := by simpa [mul_comm s.right b] using eqr
      simpa [hcb] using congrArg SemidirectProduct.left eq
    exact ⟨(⟨s.left,fix⟩,s.right),rfl⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    apply Subgroup.centralizer_le_normalizer
    rintro _ ⟨c,rfl⟩
    ext <;> simp [q22, a.property c, mul_comm]

private def q29 : q21 φ × B ≃* (q22 φ).range :=
  MulEquiv.ofBijective (q22 φ).rangeRestrict ⟨by
    intro x y h
    have he := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg SemidirectProduct.left he)) (congrArg SemidirectProduct.right he), (q22 φ).rangeRestrict_surjective⟩

private theorem q30 [Finite A] [Finite B] (p : ℕ) [Fact p.Prime]
    (hB : IsPGroup p B) (hc : (Nat.card A).Coprime (Nat.card B)) :
    p'Count (A ⋊[φ] B) p = p'Count (Subgroup.normalizer ((inr : B →* A ⋊[φ] B).range : Set (A ⋊[φ] B))) p := by
  classical
  let _ := Fintype.ofFinite B
  let _ : Finite (A ⋊[φ] B) := Finite.of_equiv (A × B) equivProd.symm
  rw [q28, ← p'Count_congr p (q29 φ), q12, q20 φ p hB]
  exact Nat.card_congr (Equiv.ofBijective _ (q27 φ hc))

end split
end
end McKaySplit

open SemidirectProduct

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R2.H1 := by
  classical
  intro G _ _ p hp P K hK hP hc hcomp
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := isMulCommutative_iff.mp hc }
  let _ : CommGroup (P : Subgroup G) := { (inferInstance : Group (P : Subgroup G)) with mul_comm := isMulCommutative_iff.mp hP }
  let φ := K.normalizerMonoidHom.comp (Subgroup.inclusion (show (P : Subgroup G) ≤ Subgroup.normalizer K from Subgroup.le_normalizer_of_normal))
  let e : K ⋊[φ] (P : Subgroup G) ≃* G := mulEquivSubgroup hcomp
  let _ : Finite (K ⋊[φ] (P : Subgroup G)) := Finite.of_equiv G e.symm.toEquiv
  let R := (inr : (P : Subgroup G) →* K ⋊[φ] (P : Subgroup G)).range
  have he (b : (P : Subgroup G)) : e (inr b) = b := by change (1 : G) * b.val = b.val; simp
  have hR : R.map e.toMonoidHom = (P : Subgroup G) := by
    ext x
    constructor
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      exact he b ▸ b.property
    · intro hx
      exact ⟨inr ⟨x,hx⟩, ⟨⟨x,hx⟩,rfl⟩, he ⟨x,hx⟩⟩
  have hN : (Subgroup.normalizer (R : Set _)).map e.toMonoidHom = Subgroup.normalizer (P : Set G) := by
    rw [Subgroup.map_equiv_normalizer_eq, hR]; rfl
  have hcop : (Nat.card K).Coprime (Nat.card (P : Subgroup G)) := by
    rw [← hcomp.index_eq_card, Sylow.card_eq_multiplicity]
    exact hp.out.coprime_pow_of_not_dvd P.not_dvd_index
  let N := Subgroup.normalizer (R : Set (K ⋊[φ] (P : Subgroup G)))
  let t : N.map e.toMonoidHom ≃* Subgroup.normalizer (P : Set G) := MulEquiv.subgroupCongr hN
  calc
    p'Count G p = p'Count (K ⋊[φ] (P : Subgroup G)) p := (p'Count_congr p e).symm
    _ = p'Count N p := McKaySplit.q30 φ p P.isPGroup' hcop
    _ = _ := p'Count_congr p ((e.subgroupMap N).trans t)
