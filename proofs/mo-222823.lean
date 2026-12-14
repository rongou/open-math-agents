import OMAStatements.S_mo_222823

open OMA.S_mo_222823

private lemma embedU_injective (n : ℕ) : Function.Injective (embedU n) := by
  intro A B h
  have hmat : (embedU n A).1.1 = (embedU n B).1.1 := congrArg (fun x => x.1.1) h
  ext i j
  have hij := congrFun (congrFun hmat (Sum.inl i)) (Sum.inl j)
  simpa [embedU] using hij

private noncomputable def detCircle (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ →* Circle where
  toFun A :=
    ⟨A.1.det, mem_sphere_zero_iff_norm.mpr (by
      have hA : A.1.conjTranspose * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp A.2
      have hdet : (A.1.conjTranspose * A.1).det = 1 := by rw [hA, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_conjTranspose] at hdet
      have hsq : ‖A.1.det‖ ^ 2 = 1 := by
        have hmul : (starRingEnd ℂ A.1.det) * A.1.det = ((‖A.1.det‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have : ((‖A.1.det‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
          simpa [hmul] using hdet
        exact_mod_cast this
      nlinarith [norm_nonneg A.1.det])⟩
  map_one' := by
    ext
    simp
  map_mul' A B := by
    ext
    exact Matrix.det_mul A.1 B.1

private noncomputable def diagU (n : ℕ) (hn : 1 ≤ n) (z : Circle) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun i : Fin n => if i = ⟨0, hn⟩ then (z : ℂ) else 1), by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.diagonal (fun i : Fin n => if i = ⟨0, hn⟩ then (z : ℂ) else 1)).conjTranspose *
      Matrix.diagonal (fun i : Fin n => if i = ⟨0, hn⟩ then (z : ℂ) else 1) = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    by_cases hi : i = ⟨0, hn⟩
    · simp only [hi, ↓reduceIte, Pi.star_apply, RCLike.star_def]
      have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
    · simp [hi]⟩

private lemma detCircle_diagU (n : ℕ) (hn : 1 ≤ n) (z : Circle) :
    detCircle n (diagU n hn z) = z := by
  ext
  change (Matrix.diagonal (fun i : Fin n => if i = ⟨0, hn⟩ then (z : ℂ) else 1)).det = (z : ℂ)
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_mo_222823.main := by
  intro n hn
  have hle : subgroupSU n ≤ subgroupU n := by
    intro x hx
    rcases hx with ⟨A, _, rfl⟩
    exact ⟨A, rfl⟩
  refine ⟨hle, ?_, ?_⟩
  · intro y
    induction y using QuotientGroup.induction_on with
    | H g =>
      exact ⟨QuotientGroup.mk g, rfl⟩
  · intro y
    induction y using QuotientGroup.induction_on with
    | H g =>
      let π : compactSp n ⧸ subgroupSU n → compactSp n ⧸ subgroupU n :=
        Quotient.map' id (fun _ _ h =>
          (QuotientGroup.leftRel_apply).mpr (hle ((QuotientGroup.leftRel_apply).mp h)))
      have hto : ∀ z : Circle, π (QuotientGroup.mk (g * embedU n (diagU n hn z))) =
          QuotientGroup.mk g := by
        intro z
        change (QuotientGroup.mk (g * embedU n (diagU n hn z)) : compactSp n ⧸ subgroupU n) =
          QuotientGroup.mk g
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using (subgroupU n).inv_mem ⟨diagU n hn z, rfl⟩
      let toF : Circle → {x // π x = QuotientGroup.mk g} :=
        fun z => ⟨QuotientGroup.mk (g * embedU n (diagU n hn z)), hto z⟩
      have hinv_aux : ∀ x : {x // π x = QuotientGroup.mk g},
          ∃ z : Circle, toF z = x := by
        rintro ⟨x, hx⟩
        induction x using QuotientGroup.induction_on with
        | H h =>
          have hmem : g⁻¹ * h ∈ subgroupU n := by
            have hq : (QuotientGroup.mk h : compactSp n ⧸ subgroupU n) = QuotientGroup.mk g := hx
            rw [QuotientGroup.eq] at hq
            simpa using (subgroupU n).inv_mem hq
          rcases hmem with ⟨A, hA⟩
          refine ⟨detCircle n A, ?_⟩
          apply Subtype.ext
          change (QuotientGroup.mk (g * embedU n (diagU n hn (detCircle n A))) :
            compactSp n ⧸ subgroupSU n) = QuotientGroup.mk h
          rw [QuotientGroup.eq]
          have hrel : (g * embedU n (diagU n hn (detCircle n A)))⁻¹ * h =
              embedU n ((diagU n hn (detCircle n A))⁻¹ * A) := by
            rw [mul_inv_rev, mul_assoc, ← hA, map_mul, map_inv]
          rw [hrel]
          refine ⟨(diagU n hn (detCircle n A))⁻¹ * A, ?_, rfl⟩
          change ((diagU n hn (detCircle n A))⁻¹ * A).1.det = 1
          have hdet : detCircle n ((diagU n hn (detCircle n A))⁻¹ * A) = 1 := by
            rw [map_mul, map_inv, detCircle_diagU, inv_mul_cancel]
          exact congrArg Subtype.val hdet
      have hto_inj : Function.Injective toF := by
        intro z₁ z₂ h
        have hq : (QuotientGroup.mk (g * embedU n (diagU n hn z₁)) :
            compactSp n ⧸ subgroupSU n) =
            QuotientGroup.mk (g * embedU n (diagU n hn z₂)) :=
          congrArg Subtype.val h
        rw [QuotientGroup.eq] at hq
        have hrel : (g * embedU n (diagU n hn z₁))⁻¹ * (g * embedU n (diagU n hn z₂)) =
            embedU n ((diagU n hn z₁)⁻¹ * diagU n hn z₂) := by
          rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹, inv_mul_cancel, one_mul, map_mul, map_inv]
        rw [hrel] at hq
        rcases hq with ⟨S, hS, hSeq⟩
        have hEq := embedU_injective n hSeq
        have hdet : detCircle n ((diagU n hn z₁)⁻¹ * diagU n hn z₂) = detCircle n S :=
          congrArg (detCircle n) hEq.symm
        have hS1 : detCircle n S = 1 := by
          ext
          exact hS
        rw [hS1, map_mul, map_inv, detCircle_diagU, detCircle_diagU] at hdet
        exact inv_mul_eq_one.mp hdet
      exact ⟨(Equiv.ofBijective toF ⟨hto_inj, hinv_aux⟩).symm⟩
