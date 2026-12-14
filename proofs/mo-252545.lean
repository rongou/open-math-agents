import OMAStatements.S_mo_252545

open OMA.S_mo_252545
open scoped BigOperators
open Matrix

private theorem phase_root (N : ℕ) (hN : N ≠ 0) :
    ∃ z : ℂˣ, IsPrimitiveRoot (phase z) N := by
  let w := Complex.exp (2 * Real.pi * Complex.I / N)
  have hw : IsPrimitiveRoot w N := Complex.isPrimitiveRoot_exp N hN
  have hn := hw.norm'_eq_one hN
  have hz : w ≠ 0 := by
    intro h
    simp [h] at hn
  refine ⟨Units.mk0 w hz, ?_⟩
  simpa [phase, hn] using hw

private theorem pos_sep {a b : ℕ} (h : a ≠ b) :
    ∃ z : ℂˣ, phase z ^ a ≠ phase z ^ b := by
  obtain ⟨z, hz⟩ := phase_root (a + b + 1) (by omega)
  exact ⟨z, fun he => h (hz.pow_inj (by omega) (by omega) he)⟩

private theorem neg_sep {a b : ℕ} (h : 0 < a + b) :
    ∃ z : ℂˣ, (phase z ^ a)⁻¹ ≠ phase z ^ b := by
  obtain ⟨z, hz⟩ := phase_root (a + b + 1) (by omega)
  refine ⟨z, fun he => ?_⟩
  have hn : phase z ≠ 0 := by
    have hh := hz.norm'_eq_one (by omega)
    intro hh'
    simp [hh'] at hh
  have he' : phase z ^ (a+b) = 1 := by
    rw [pow_add, ← he, mul_inv_cancel₀ (pow_ne_zero _ hn)]
  have hh := hz.pow_inj (i := a+b) (j := 0) (by omega) (by omega) (by simpa using he')
  omega

private noncomputable def diagSpace {n : ℕ} (k : Fin n → ℕ) (l : ℕ) :
    Submodule ℂ (Coordinates n → ℂ) :=
  ⨅ z : ℂˣ, LinearMap.ker ((complexNormalForm k z).mulVecLin -
    (phase z ^ l) • LinearMap.id)

private theorem diag_mem {n : ℕ} (k : Fin n → ℕ) (l : ℕ) (x : Coordinates n → ℂ) :
    x ∈ diagSpace k l ↔
    (∀ j : Fin n, 2*k j+1 ≠ l → x (Sum.inl j) = 0) ∧
    (∀ j : Fin n, x (Sum.inr j) = 0) := by
  have hmem : x ∈ diagSpace k l ↔ ∀ z : ℂˣ, ∀ i : Coordinates n,
      (Sum.elim (fun j => phase z ^ (2*k j+1))
        (fun j => (phase z ^ (2*k j+1))⁻¹) i) * x i = phase z ^ l * x i := by
    simp only [diagSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, Matrix.mulVecLin_apply,
      complexNormalForm, funext_iff, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  rw [hmem]
  constructor
  · intro hx
    constructor
    · intro j hj
      obtain ⟨z, hz⟩ := pos_sep hj
      have he := hx z (Sum.inl j)
      exact (mul_eq_mul_right_iff.mp he).resolve_left hz
    · intro j
      obtain ⟨z, hz⟩ := neg_sep (a := 2*k j+1) (b := l) (by omega)
      have he := hx z (Sum.inr j)
      exact (mul_eq_mul_right_iff.mp he).resolve_left hz
  · rintro ⟨hp, hn⟩ z (j | j)
    · by_cases hj : 2*k j+1 = l
      · simp [hj]
      · simp [hp j hj]
    · simp [hn j]

private theorem diag_rank {n : ℕ} (k : Fin n → ℕ) (hk : StrictAnti k) (m : ℕ) :
    Module.finrank ℂ (diagSpace k (m+1)) = if ∃ j, 2*k j = m then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    let v : Coordinates n → ℂ := Pi.single (Sum.inl j) 1
    have hv : v ≠ 0 := by
      intro he
      have := congrFun he (Sum.inl j)
      simp [v] at this
    have hs : diagSpace k (m+1) = ℂ ∙ v := by
      ext x
      rw [diag_mem, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨hp, hn⟩
        refine ⟨x (Sum.inl j), ?_⟩
        funext i
        by_cases hi : i = Sum.inl j
        · subst i
          simp [v]
        · have hx : x i = 0 := by
            rcases i with a | a
            · apply hp
              intro he
              apply hi
              congr 1
              apply hk.injective
              omega
            · exact hn a
          simp [v, Pi.single_eq_of_ne hi, hx]
      · rintro ⟨c, rfl⟩
        constructor
        · intro a ha
          have hne : (Sum.inl a : Coordinates n) ≠ Sum.inl j := by
            intro he
            have : a = j := Sum.inl.inj he
            subst a
            omega
          simp [v, Pi.single_eq_of_ne hne]
        · intro a
          simp [v, Pi.single_eq_of_ne (Sum.inr_ne_inl)]
    rw [hs, finrank_span_singleton hv]
  · have hs : diagSpace k (m+1) = ⊥ := by
      ext x
      rw [diag_mem, Submodule.mem_bot]
      constructor
      · rintro ⟨hp, hn⟩
        funext i
        rcases i with j | j
        · exact hp j (fun he => h ⟨j, by omega⟩)
        · exact hn j
      · rintro rfl
        simp
    rw [hs, finrank_bot]

set_option maxHeartbeats 1000000 in
private theorem weight_rank {n : ℕ} (φ : SymplecticWeilRepresentation n)
    (k : Fin n → ℕ) (hφ : HasHarishChandraParameter φ k) (m : ℕ) :
    Module.finrank ℂ (angularWeightSpace φ (m+1)) = if ∃ j, 2*k j = m then 1 else 0 := by
  classical
  obtain ⟨hk, P, hP⟩ := hφ
  have h1 : P.val * P⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel P)
  have h2 : P⁻¹.val * P.val = 1 := congrArg Subtype.val (inv_mul_cancel P)
  let e := Matrix.toLin'OfInv h1 h2
  have he : ∀ z : ℂˣ, (complexNormalForm k z).mulVecLin.comp e.toLinearMap =
      e.toLinearMap.comp (φ.onComplex z).val.mulVecLin := by
    intro z
    change (complexNormalForm k z).mulVecLin.comp (P⁻¹ : Sp n).val.mulVecLin =
      (P⁻¹ : Sp n).val.mulVecLin.comp (φ.onComplex z).val.mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← hP z]
    have hh : (P⁻¹ * φ.onComplex z * P) * P⁻¹ = P⁻¹ * φ.onComplex z := by
      rw [mul_assoc, mul_inv_cancel, mul_one]
    exact congrArg (fun Q : Sp n => Q.val.mulVecLin) hh
  have hmap : (angularWeightSpace φ (m+1)).map e.toLinearMap = diagSpace k (m+1) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Submodule.mem_map, diagSpace]
    have hmem : (∃ a ∈ angularWeightSpace φ (m+1), e a = e x) ↔
        x ∈ angularWeightSpace φ (m+1) := by
      constructor
      · rintro ⟨a, ha, heq⟩
        rwa [e.injective heq] at ha
      · exact fun hx => ⟨x, hx, rfl⟩
    change (∃ a ∈ angularWeightSpace φ (m+1), e a = e x) ↔ _
    rw [hmem]
    simp only [angularWeightSpace, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, LinearMap.id_apply]
    apply forall_congr'
    intro z
    have h := LinearMap.congr_fun (he z) x
    change (complexNormalForm k z).mulVecLin (e x) = e ((φ.onComplex z).val.mulVecLin x) at h
    rw [h, ← e.map_smul, e.injective.eq_iff]
  rw [← e.finrank_map_eq (angularWeightSpace φ (m+1)), hmap, diag_rank k hk]

theorem OMA.solution : type_of% @OMA.S_mo_252545.main := by
  classical
  intro n φ k hφ
  unfold rootNumber
  simp_rw [weight_rank φ k hφ]
  let s := Finset.univ.image (fun j => 2*k j)
  have hs : ∀ m : ℕ, m ∈ s ↔ ∃ j, 2*k j = m := by
    intro m
    simp [s]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
  · calc
      _ = ∏ m ∈ s, Complex.I ^ (m+2) := by
        apply Finset.prod_congr rfl
        intro m hm
        simp [(hs m).mp hm]
      _ = ∏ j, Complex.I ^ (2*k j+2) := by
        apply Finset.prod_image
        intro a _ b _ h
        change 2 * k a = 2 * k b at h
        exact hφ.1.injective (by omega)
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        rw [show 2*k j+2 = 2*(k j+1) by omega, pow_mul, Complex.I_sq]
  · intro m hm
    by_contra hh
    have hn : ¬ ∃ j, 2*k j = m := fun h => hh ((hs m).mpr h)
    apply hm
    change Complex.I ^ ((m+2) * (if ∃ j, 2*k j = m then 1 else 0)) = 1
    rw [if_neg hn, mul_zero, pow_zero]
