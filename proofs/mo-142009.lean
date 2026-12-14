import OMAStatements.S_mo_142009
open OMA.S_mo_142009 MvPolynomial

noncomputable section
private abbrev D := Fin 5 →₀ ℕ
private def F : R := X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5
private def A : Set R := {X 0 ^ 4, X 1 ^ 4, X 2 ^ 4}
private def I := Ideal.span A
private def J : Ideal R := I ⊔ Ideal.span {X 3}
private def K : Ideal R := J ⊔ Ideal.span {X 4}

private lemma derivs (i : Fin 5) :
    pderiv i F = if i.val < 3 then 5 * X i ^ 4 else 0 := by
  fin_cases i <;> simp +decide [F, pderiv_X]

private lemma jac_eq : jac F = I := by
  have gen (i : Fin 5) (hi : i.val < 3) : (X i : R) ^ 4 ∈ I := by
    apply Ideal.subset_span
    fin_cases i <;> simp_all [A]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p (rfl | ⟨i, rfl⟩)
    · unfold F
      simp only [show 5 = 4 + 1 from rfl, pow_succ (X _ : R) 4]
      exact I.add_mem (I.add_mem (I.mul_mem_right _ (gen 0 (by decide)))
        (I.mul_mem_right _ (gen 1 (by decide)))) (I.mul_mem_right _ (gen 2 (by decide)))
    · change pderiv i F ∈ I
      rw [derivs]
      split
      · exact I.mul_mem_left _ (gen i ‹_›)
      · exact I.zero_mem
  · have h (i : Fin 5) (hi : i.val < 3) : (X i : R) ^ 4 ∈ jac F := by
      have hp : pderiv i F ∈ jac F := Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      rw [derivs, if_pos hi] at hp
      have hc : C (5 : ℂ) * (X i : R) ^ 4 ∈ jac F := by rwa [map_ofNat]
      have ht := (jac F).mul_mem_left (C (5 : ℂ)⁻¹) hc
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul] at ht
    apply Ideal.span_le.mpr
    rintro p (rfl | rfl | h2)
    · exact h 0 (by decide)
    · exact h 1 (by decide)
    · rw [Set.mem_singleton_iff] at h2
      subst p
      exact h 2 (by decide)

private lemma memI (p : R) : p ∈ I ↔ ∀ d ∈ p.support,
    4 ≤ d 0 ∨ 4 ≤ d 1 ∨ 4 ≤ d 2 := by
  have e : A = (fun d : D => monomial d (1 : ℂ)) ''
      {Finsupp.single 0 4, Finsupp.single 1 4, Finsupp.single 2 4} := by
    simp only [A, X_pow_eq_monomial, Set.image_insert_eq, Set.image_singleton]
  unfold I
  rw [e, mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

private lemma memJ (p : R) : p ∈ J ↔ ∀ d ∈ p.support,
    1 ≤ d 3 ∨ 4 ≤ d 0 ∨ 4 ≤ d 1 ∨ 4 ≤ d 2 := by
  have e : insert (X 3) A = (fun d : D => monomial d (1 : ℂ)) ''
      {Finsupp.single 3 1, Finsupp.single 0 4, Finsupp.single 1 4, Finsupp.single 2 4} := by
    simp only [A, X_pow_eq_monomial, Set.image_insert_eq, Set.image_singleton]
    rfl
  unfold J I
  rw [sup_comm, ← Ideal.span_insert, e, mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

private lemma memK (p : R) : p ∈ K ↔ ∀ d ∈ p.support,
    1 ≤ d 4 ∨ 1 ≤ d 3 ∨ 4 ≤ d 0 ∨ 4 ≤ d 1 ∨ 4 ≤ d 2 := by
  have e : insert (X 4) (insert (X 3) A) = (fun d : D => monomial d (1 : ℂ)) ''
      {Finsupp.single 4 1, Finsupp.single 3 1, Finsupp.single 0 4,
       Finsupp.single 1 4, Finsupp.single 2 4} := by
    simp only [A, X_pow_eq_monomial, Set.image_insert_eq, Set.image_singleton]
    rfl
  unfold K J I
  rw [sup_comm (Ideal.span A), ← Ideal.span_insert, sup_comm, ← Ideal.span_insert,
    e, mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

private lemma shift {p : R} {d : D} (hd : d ∈ p.support) (i : Fin 5) :
    d + Finsupp.single i 1 ∈ (p * X i).support := by
  rwa [mem_support_iff, coeff_mul_X, ← mem_support_iff]

private def topDeg : D := Finsupp.equivFunOnFinite.symm
  (fun i : Fin 5 => if i.val < 3 then 3 else 0)

private def soc : R := monomial topDeg 1

private lemma soc_killed (i : Fin 5) : soc * X i ∈ K := by
  apply (memK _).mpr
  intro d hd
  simp only [soc, X, monomial_mul, one_mul, mem_support_iff, coeff_monomial] at hd
  split at hd
  next he =>
    subst d
    fin_cases i <;> simp +decide [topDeg]
  next => contradiction

private lemma soc_unique (p : R) (h : ∀ i, p * X i ∈ K) :
    p - coeff topDeg p • soc ∈ K := by
  apply (memK _).mpr
  intro d hd
  rw [mem_support_iff, coeff_sub, coeff_smul, soc, coeff_monomial] at hd
  by_cases he : topDeg = d
  · subst d
    simp at hd
  simp [he] at hd
  by_contra hb
  have hh (i : Fin 5) := (memK _).mp (h i) _ (shift (mem_support_iff.mpr hd) i)
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  simp +decide at h0 h1 h2
  apply he
  ext i
  fin_cases i
  · change 3 = d 0
    omega
  · change 3 = d 1
    omega
  · change 3 = d 2
    omega
  · change 0 = d 3
    omega
  · change 0 = d 4
    omega

private lemma locus (a : Fin 5 → ℂ) :
    (∀ f ∈ I, eval a f = 0) ↔ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
  constructor
  · intro h
    have g (i : Fin 5) (hi : (X i : R) ^ 4 ∈ A) : a i = 0 := by
      simpa using h _ (Ideal.subset_span hi)
    exact ⟨g 0 (by simp [A]), g 1 (by simp [A]), g 2 (by simp [A])⟩
  · rintro ⟨h0,h1,h2⟩
    change I ≤ RingHom.ker (eval a)
    apply Ideal.span_le.mpr
    simp [A, Set.insert_subset_iff, RingHom.mem_ker, h0,h1,h2]

theorem OMA.solution : type_of% @OMA.S_mo_142009.main := by
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h
    have ht := congrArg (eval (fun _ : Fin 5 => (1 : ℂ))) h
    norm_num [F] at ht
  · exact (((isHomogeneous_X ℂ (0 : Fin 5)).pow 5).add
      ((isHomogeneous_X ℂ 1).pow 5)).add ((isHomogeneous_X ℂ 2).pow 5)
  rw [jac_eq]
  refine ⟨locus, ?_, ?_, ?_, soc, ?_, ?_⟩
  · intro p hp
    apply (memI p).mpr
    intro d hd
    simpa +decide [Finsupp.single_apply] using (memI _).mp hp _ (shift hd 3)
  · intro p hp
    apply (memJ p).mpr
    intro d hd
    simpa +decide [Finsupp.single_apply] using (memJ _).mp hp _ (shift hd 4)
  · intro i
    apply (memK _).mpr
    intro d hd
    rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at hd
    split at hd
    next he => subst d; fin_cases i <;> simp +decide
    next => contradiction
  · intro h
    have t := (memK _).mp h topDeg (by simp [soc, mem_support_iff, coeff_monomial])
    norm_num [topDeg] at t
  · intro p
    constructor
    · exact fun h => ⟨_, soc_unique p h⟩
    · rintro ⟨c,hc⟩ i
      rw [← C_mul'] at hc
      have ht := K.add_mem (K.mul_mem_right (X i) hc) (K.mul_mem_left (C c) (soc_killed i))
      rwa [sub_mul, mul_assoc, sub_add_cancel] at ht
