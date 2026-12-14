import OMAReductions.R_oeis_a395473_R1

/-! Complex Dirichlet character fields and the divisors of the Carmichael exponent. -/

namespace A395473Fields

open ArithmeticFunction

noncomputable def rootField (d : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((Units.val : ℂˣ → ℂ) '' (rootsOfUnity d ℂ : Set ℂˣ))

theorem character_orders (n d : ℕ) [NeZero n] :
    (∃ χ : DirichletCharacter ℂ n, orderOf χ = d) ↔ d ∣ carmichael n := by
  rw [carmichael_eq_exponent' n]
  let e := (MulChar.mulEquiv_units (ZMod n) ℂ).some
  constructor
  · rintro ⟨χ,rfl⟩
    rw [← e.orderOf_eq χ]
    exact Monoid.order_dvd_exponent _
  · intro hd
    obtain ⟨x,hx⟩ := Monoid.exists_orderOf_eq_exponent (G := (ZMod n)ˣ)
      Monoid.ExponentExists.of_finite
    rw [← hx] at hd
    refine ⟨e.symm (x ^ (orderOf x / d)), (e.symm.orderOf_eq _).trans ?_⟩
    exact orderOf_pow_orderOf_div (orderOf_pos x).ne' hd

theorem character_range {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    χ.toUnitHom.range = rootsOfUnity (orderOf χ) ℂ := by
  classical
  let f := χ.toUnitHom
  let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hf : orderOf f = orderOf χ := MulChar.mulEquivToUnitHom.orderOf_eq χ
  have hfpos : orderOf f ≠ 0 := by
    rw [hf]
    let e := (MulChar.mulEquiv_units (ZMod n) ℂ).some
    rw [← e.orderOf_eq χ]
    exact (orderOf_pos _).ne'
  let : NeZero (orderOf f) := ⟨hfpos⟩
  change f.range = rootsOfUnity (orderOf χ) ℂ
  rw [← hf]
  apply Subgroup.eq_of_le_of_card_ge
  · rintro y ⟨x,rfl⟩
    apply (mem_rootsOfUnity _ _).mpr
    change f x ^ orderOf f = 1
    rw [← MonoidHom.pow_apply, pow_orderOf_eq_one]
    rfl
  · rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity]
    apply Nat.le_of_dvd Nat.card_pos
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.pow_apply]
    change f x ^ Nat.card f.range = 1
    have hc := orderOf_dvd_natCard (f.rangeRestrict x)
    have he := orderOf_dvd_iff_pow_eq_one.mp hc
    exact congrArg Subtype.val he

theorem character_field {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    IntermediateField.adjoin ℚ (Set.range χ) = rootField (orderOf χ) := by
  classical
  unfold rootField
  rw [← character_range χ]
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨x,rfl⟩
    by_cases h : IsUnit x
    · rw [DirichletCharacter.toUnitHom_eq_char' χ h]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_,⟨_,rfl⟩,rfl⟩
    · rw [MulChar.map_nonunit _ h]
      exact zero_mem _
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    rw [MulChar.coe_toUnitHom]
    exact IntermediateField.subset_adjoin ℚ _ ⟨_,rfl⟩

theorem registered_count (n : ℕ) [NeZero n] :
    OMA.S_oeis_a395473.a n =
    (rootField '' {d : ℕ | d ∣ carmichael n}).ncard := by
  unfold OMA.S_oeis_a395473.a
  congr 1
  ext K
  constructor
  · rintro ⟨χ,rfl⟩
    exact ⟨_, (character_orders n _).mp ⟨χ,rfl⟩, (character_field χ).symm⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨χ,rfl⟩ := (character_orders n d).mpr hd
    exact ⟨χ,(character_field χ).symm⟩

theorem simple_rootField {d : ℕ} [NeZero d] {ζ : ℂ} (h : IsPrimitiveRoot ζ d) :
    rootField d = IntermediateField.adjoin ℚ {ζ} := by
  unfold rootField
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨i,_,hi⟩ := h.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' d u).mp hu)
    rw [← hi]
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)) i
  · intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    let hunit := h.isUnit (NeZero.ne d)
    refine IntermediateField.subset_adjoin ℚ _ ⟨hunit.unit,?_,hunit.unit_spec⟩
    apply (mem_rootsOfUnity' d _).mpr
    simpa only [IsUnit.unit_spec] using h.pow_eq_one

theorem rootField_degree (d : ℕ) [NeZero d] :
    Module.finrank ℚ (rootField d) = d.totient := by
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ d
  rw [simple_rootField h, IntermediateField.adjoin.finrank ((h.isIntegral (NeZero.pos d)).tower_top (A := ℚ)),
    ← h.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos d)),
    Polynomial.natDegree_cyclotomic]

instance (d : ℕ) [NeZero d] : FiniteDimensional ℚ (rootField d) := by
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ d
  rw [simple_rootField h]
  exact IntermediateField.adjoin.finiteDimensional ((h.isIntegral (NeZero.pos d)).tower_top (A := ℚ))

theorem rootField_mono {a b : ℕ} (h : a ∣ b) : rootField a ≤ rootField b := by
  apply IntermediateField.adjoin_le_iff.mpr
  exact (Set.image_mono (rootsOfUnity_le_of_dvd (M := ℂ) h)).trans (IntermediateField.subset_adjoin ℚ _)

theorem odd_rootField {d : ℕ} [NeZero d] (h : Odd d) : rootField d = rootField (2*d) := by
  apply IntermediateField.eq_of_le_of_finrank_eq (rootField_mono (dvd_mul_left d 2))
  rw [rootField_degree,rootField_degree,Nat.totient_two_mul_of_odd h]

theorem has_primitive (d : ℕ) [NeZero d] :
    ∃ x : rootField d, IsPrimitiveRoot x d := by
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ d
  have hm : ζ ∈ rootField d := by
    rw [simple_rootField h]
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)
  refine ⟨⟨ζ,hm⟩,?_⟩
  exact IsPrimitiveRoot.of_map_of_injective (f := (rootField d).val) h (rootField d).val.injective

theorem even_rootField_injective {a b : ℕ} [NeZero a] [NeZero b]
    (ha : Even a) (hb : Even b) (h : rootField a = rootField b) : a = b := by
  obtain ⟨x,hx⟩ := has_primitive a
  obtain ⟨y,hy⟩ : ∃ y : rootField a, IsPrimitiveRoot y b := h ▸ has_primitive b
  have hl := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hx hy
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos (NeZero.pos a) (NeZero.pos b)))
  rw [rootField_degree] at hl
  have hlpos : 0 < (Nat.lcm a b).totient := Nat.totient_pos.mpr (Nat.lcm_pos (NeZero.pos a) (NeZero.pos b))
  have hdeg : a.totient = b.totient := by rw [← rootField_degree a,← rootField_degree b,h]
  have hl' := Nat.le_of_dvd hlpos (Nat.totient_dvd_of_dvd (Nat.dvd_lcm_left a b))
  have left := Even.eq_of_totient_eq_totient (Nat.dvd_lcm_left a b) ha (le_antisymm hl' hl)
  have right := Even.eq_of_totient_eq_totient (Nat.dvd_lcm_right a b) hb (hdeg.symm.trans (le_antisymm hl' hl))
  exact left.trans right.symm

theorem count_even_spectrum {m : ℕ} (hm : 0 < m) :
    (rootField '' {d : ℕ | d ∣ 2*m}).ncard = m.divisors.card := by
  classical
  have hs : rootField '' {d : ℕ | d ∣ 2*m} =
      (fun i => rootField (2*i)) '' (↑m.divisors : Set ℕ) := by
    ext K
    constructor
    · rintro ⟨d,hd,rfl⟩
      change d ∣ 2*m at hd
      let : NeZero d := ⟨ne_zero_of_dvd_ne_zero (by positivity) hd⟩
      rcases Nat.even_or_odd d with he | ho
      · obtain ⟨i,hi⟩ := he.two_dvd
        subst d
        exact ⟨i,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd,hm.ne'⟩,rfl⟩
      · refine ⟨d,Nat.mem_divisors.mpr ⟨?_,hm.ne'⟩,(odd_rootField ho).symm⟩
        exact (Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left hd
    · rintro ⟨i,hi,rfl⟩
      exact ⟨2*i,Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hi).1,rfl⟩
  have inj : Set.InjOn (fun i => rootField (2*i)) (↑m.divisors : Set ℕ) := by
    intro i hi j hj h
    let : NeZero i := ⟨ne_zero_of_dvd_ne_zero hm.ne' (Nat.mem_divisors.mp hi).1⟩
    let : NeZero j := ⟨ne_zero_of_dvd_ne_zero hm.ne' (Nat.mem_divisors.mp hj).1⟩
    have eq := even_rootField_injective (even_two.mul_right i) (even_two.mul_right j) h
    omega
  rw [hs,inj.ncard_image]
  simp

theorem field_count_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    OMA.S_oeis_a395473.a n = (carmichael n / 2).divisors.card := by
  let : NeZero n := ⟨by omega⟩
  let : Fact (2 < n) := ⟨by omega⟩
  have hpos : carmichael n ≠ 0 := by
    rw [carmichael_eq_exponent']
    exact Monoid.exponent_ne_zero_of_finite
  have he : Even (carmichael n) := by
    rcases Nat.even_or_odd (carmichael n) with h | h
    · exact h
    · have hbad := pow_carmichael (-1 : (ZMod n)ˣ)
      rw [h.neg_one_pow] at hbad
      exact (ZMod.neg_one_ne_one (by exact congrArg Units.val hbad)).elim
  obtain ⟨m,hm⟩ := he.two_dvd
  rw [registered_count,hm,count_even_spectrum (by omega : 0 < m)]
  simp

end A395473Fields

theorem OMA.solution : OMA.R_oeis_a395473_R1.H1 := fun _ hn => A395473Fields.field_count_of_three_le hn
