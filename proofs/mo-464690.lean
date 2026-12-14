import OMAStatements.S_mo_464690

private def upperTriangular (k : Type*) [Field k] :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) k) :=
  OMA.S_mo_464690.gamma0 (⊥ : Ideal k)

private def sl2TransvectionUpper {R : Type*} [CommRing R] (x : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

private def sl2TransvectionLower {R : Type*} [CommRing R] (x : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

private lemma sl2_gen_by_transvections {k : Type*} [Field k]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) k))
    (hU : ∀ x : k, sl2TransvectionUpper x ∈ H)
    (hL : ∀ x : k, sl2TransvectionLower x ∈ H)
    (g : Matrix.SpecialLinearGroup (Fin 2) k) : g ∈ H := by
  have hcase : ∀ (M : Matrix.SpecialLinearGroup (Fin 2) k), M.1 1 0 ≠ 0 → M ∈ H := by
    intro M hc
    have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      have := M.2
      rw [Matrix.det_fin_two] at this
      exact this
    have heq : M = sl2TransvectionUpper ((M.1 0 0 - 1) / M.1 1 0) *
        sl2TransvectionLower (M.1 1 0) *
        sl2TransvectionUpper ((M.1 1 1 - 1) / M.1 1 0) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2TransvectionUpper, sl2TransvectionLower, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hc]; ring
      · have hb : M.1 0 1 = (M.1 0 0 * M.1 1 1 - 1) / M.1 1 0 := by
          field_simp [hc]; linear_combination -hdet
        rw [hb]; field_simp [hc]; ring
      · field_simp [hc]; ring
    rw [heq]
    exact H.mul_mem (H.mul_mem (hU _) (hL _)) (hU _)
  by_cases hc : g.1 1 0 ≠ 0
  · exact hcase g hc
  · push Not at hc
    have ha : g.1 0 0 ≠ 0 := by
      intro h0
      have hdet := g.2
      rw [Matrix.det_fin_two, h0, hc] at hdet
      simp at hdet
    have hprod_c : (sl2TransvectionLower (1 : k) * g).1 1 0 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp [sl2TransvectionLower, Matrix.mul_apply, Fin.sum_univ_two, hc, ha]
    have hmem : sl2TransvectionLower (1 : k) * g ∈ H := hcase _ hprod_c
    have := H.mul_mem (H.inv_mem (hL 1)) hmem
    simpa [mul_assoc] using this

private lemma upperTriangular_index_eq {k : Type*} [Field k] [Finite k] :
    (upperTriangular k).index = Nat.card k + 1 := by
  classical
  let φ : Matrix.SpecialLinearGroup (Fin 2) k → Option k := fun g =>
    if g.1 1 0 = 0 then none else some (g.1 0 0 / g.1 1 0)
  have hφ_well : ∀ (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) k),
      QuotientGroup.leftRel (upperTriangular k) g₁ g₂ → φ g₁ = φ g₂ := by
    intro g₁ g₂ hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    change (g₁⁻¹ * g₂).1 1 0 = 0 at hrel
    have hmul : (g₁⁻¹ * g₂).1 1 0 = - g₁.1 1 0 * g₂.1 0 0 + g₁.1 0 0 * g₂.1 1 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp [Matrix.of_apply]
    rw [hmul] at hrel
    have hcross : g₁.1 0 0 * g₂.1 1 0 = g₁.1 1 0 * g₂.1 0 0 := by
      linear_combination hrel
    dsimp only [φ]
    by_cases h1 : g₁.1 1 0 = 0 <;> by_cases h2 : g₂.1 1 0 = 0
    · simp [h1, h2]
    · exfalso
      have ha1 : g₁.1 0 0 ≠ 0 := by
        intro h0
        have hdet := g₁.2
        rw [Matrix.det_fin_two, h0, h1] at hdet
        simp at hdet
      rw [h1, zero_mul] at hcross
      exact (mul_ne_zero ha1 h2) hcross
    · exfalso
      have ha2 : g₂.1 0 0 ≠ 0 := by
        intro h0
        have hdet := g₂.2
        rw [Matrix.det_fin_two, h0, h2] at hdet
        simp at hdet
      rw [h2, mul_zero] at hcross
      exact (mul_ne_zero h1 ha2) hcross.symm
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq]
      field_simp [h1, h2]
      exact hcross
  let f : Matrix.SpecialLinearGroup (Fin 2) k ⧸ upperTriangular k → Option k :=
    Quotient.lift φ hφ_well
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun g₁ g₂ h => ?_) hxy
      apply Quotient.sound
      change QuotientGroup.leftRel (upperTriangular k) g₁ g₂
      rw [QuotientGroup.leftRel_apply]
      change (g₁⁻¹ * g₂).1 1 0 = 0
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      dsimp only [f, Quotient.lift_mk, φ] at h
      by_cases h1 : g₁.1 1 0 = 0 <;> by_cases h2 : g₂.1 1 0 = 0
      · simp [h1, h2]
      · simp [h1, h2] at h
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        have hcross : g₁.1 0 0 * g₂.1 1 0 = g₁.1 1 0 * g₂.1 0 0 := by
          field_simp [h1, h2] at h
          exact h
        linear_combination hcross
    · intro y
      rcases y with _ | x
      · refine ⟨Quotient.mk _ 1, ?_⟩
        simp [f, φ]
      · let g : Matrix.SpecialLinearGroup (Fin 2) k :=
          ⟨!![x, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
        refine ⟨Quotient.mk _ g, ?_⟩
        change φ g = some x
        simp [φ, g]
  rw [Subgroup.index, Nat.card_congr (Equiv.ofBijective f hf_bij)]
  have := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

private lemma finite_poly_quotient {p : ℕ} [Fact p.Prime]
    (P : Ideal (Polynomial (ZMod p))) (hP_ne : P ≠ ⊥) :
    Finite (Polynomial (ZMod p) ⧸ P) := by
  obtain ⟨f, hf⟩ := Submodule.IsPrincipal.principal P
  have hf_ne : f ≠ 0 := by
    intro h0
    apply hP_ne
    rw [hf, h0, Ideal.span_singleton_eq_bot]
  let g : (Fin f.natDegree → ZMod p) → Polynomial (ZMod p) ⧸ P := fun c =>
    Ideal.Quotient.mk P (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (c i))
  have hg_surj : Function.Surjective g := by
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    let r := q % f
    refine ⟨fun i => r.coeff i.1, ?_⟩
    dsimp only [g]
    have hr_eq : (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (r.coeff i.1)) = r := by
      ext n
      rw [Polynomial.finset_sum_coeff]
      by_cases hn : n < f.natDegree
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp [Polynomial.coeff_monomial]
        · intro b _ hb
          have : b.1 ≠ n := fun h => hb (Fin.ext h)
          simp [Polynomial.coeff_monomial, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · symm
          by_cases hr0 : r = 0
          · simp [hr0]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hdeg : r.degree < f.degree := Polynomial.degree_mod_lt q hf_ne
            rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf_ne] at hdeg
            have : r.natDegree < f.natDegree := by exact_mod_cast hdeg
            omega
        · intro b _
          have : b.1 ≠ n := by omega
          simp [Polynomial.coeff_monomial, this]
    rw [hr_eq, Ideal.Quotient.eq]
    rw [hf, Ideal.mem_span_singleton]
    have hdiv := EuclideanDomain.div_add_mod q f
    refine ⟨-(q / f), ?_⟩
    dsimp only [r]
    linear_combination hdiv
  exact Finite.of_surjective g hg_surj

theorem OMA.solution : type_of% @OMA.S_mo_464690.main := by
  intro p _ P N hP hP_ne hcop
  have : P.IsMaximal := hP.isMaximal hP_ne
  let : Field (Polynomial (ZMod p) ⧸ P) := Ideal.Quotient.field P
  have : Finite (Polynomial (ZMod p) ⧸ P) := finite_poly_quotient P hP_ne
  let π : Polynomial (ZMod p) →+* Polynomial (ZMod p) ⧸ P := Ideal.Quotient.mk P
  let red : Matrix.SpecialLinearGroup (Fin 2) (Polynomial (ZMod p)) →*
      Matrix.SpecialLinearGroup (Fin 2) (Polynomial (ZMod p) ⧸ P) :=
    Matrix.SpecialLinearGroup.map π
  let res : OMA.S_mo_464690.gamma0 N →*
      Matrix.SpecialLinearGroup (Fin 2) (Polynomial (ZMod p) ⧸ P) :=
    red.comp (OMA.S_mo_464690.gamma0 N).subtype
  have hres_surj : Function.Surjective res := by
    intro g
    suffices g ∈ res.range by
      rcases this with ⟨x, hx⟩
      exact ⟨x, hx⟩
    apply sl2_gen_by_transvections
    · intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨⟨sl2TransvectionUpper a, ?_⟩, ?_⟩
      · change (sl2TransvectionUpper a).1 1 0 ∈ N
        simp [sl2TransvectionUpper]
      · apply Subtype.ext
        change (Matrix.SpecialLinearGroup.map π (sl2TransvectionUpper a)).1 =
          (sl2TransvectionUpper (π a)).1
        rw [Matrix.SpecialLinearGroup.map_apply_coe]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [sl2TransvectionUpper, Matrix.map_apply]
    · intro x
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h1 : (1 : Polynomial (ZMod p)) ∈ P ⊔ N := by
        rw [hcop]; trivial
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨u, hu, v, hv, huv⟩
      refine ⟨⟨sl2TransvectionLower (b₀ * v), ?_⟩, ?_⟩
      · change (sl2TransvectionLower (b₀ * v)).1 1 0 ∈ N
        simpa [sl2TransvectionLower] using N.mul_mem_left b₀ hv
      · apply Subtype.ext
        change (Matrix.SpecialLinearGroup.map π (sl2TransvectionLower (b₀ * v))).1 =
          (sl2TransvectionLower (π b₀)).1
        rw [Matrix.SpecialLinearGroup.map_apply_coe]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [sl2TransvectionLower, Matrix.map_apply]
        change Ideal.Quotient.mk P (b₀ * v) = Ideal.Quotient.mk P b₀
        rw [Ideal.Quotient.eq]
        have hsub : b₀ * v - b₀ = -(b₀ * u) := by
          have : u + v = 1 := huv
          linear_combination b₀ * this
        rw [hsub]
        exact P.neg_mem (P.mul_mem_left b₀ hu)
  have hpre : (OMA.S_mo_464690.gamma0 (P * N)).subgroupOf (OMA.S_mo_464690.gamma0 N) =
      (upperTriangular (Polynomial (ZMod p) ⧸ P)).comap res := by
    ext ⟨g, hg⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    change g.1 1 0 ∈ P * N ↔ π (g.1 1 0) = 0
    rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop),
      Ideal.mem_inf, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => h.1, fun h => ⟨h, hg⟩⟩
  rw [Subgroup.relIndex, hpre, Subgroup.index_comap_of_surjective _ hres_surj]
  exact upperTriangular_index_eq
