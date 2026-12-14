import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H2_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H2_R1.H1 := by
  intro d F G hF0 hFdeg
  classical
  have hirred_deg : ∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → 1 ≤ Q.totalDegree := by
    intro Q hQ
    by_contra hlt
    have hdeg0 : Q.totalDegree = 0 := by omega
    have hQC : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : Q.coeff 0 ≠ 0 := by
      intro hc
      apply hQ.ne_zero
      rw [hQC, hc, map_zero]
    have hunit : IsUnit (MvPolynomial.C (Q.coeff 0) : MvPolynomial (Fin 2) ℝ) :=
      (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    rw [← hQC] at hunit
    exact hQ.not_isUnit hunit
  have hprod_ne_and_deg : ∀ s : Multiset (MvPolynomial (Fin 2) ℝ),
      (∀ Q ∈ s, Irreducible Q) → s.prod ≠ 0 ∧ s.card ≤ s.prod.totalDegree := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons Q s ih =>
      have hQ : Irreducible Q := hs Q (Multiset.mem_cons_self Q s)
      have hs' : ∀ R ∈ s, Irreducible R := fun R hR => hs R (Multiset.mem_cons_of_mem hR)
      obtain ⟨hs0, hs_deg⟩ := ih hs'
      have hQ0 : Q ≠ 0 := hQ.ne_zero
      have hQ_deg : 1 ≤ Q.totalDegree := hirred_deg Q hQ
      refine ⟨(Multiset.prod_cons Q s).symm ▸ mul_ne_zero hQ0 hs0, ?_⟩
      rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hQ0 hs0, Multiset.card_cons]
      omega
  have heval_prod_zero : ∀ (s : Multiset (MvPolynomial (Fin 2) ℝ)) (v : Fin 2 → ℝ),
      MvPolynomial.eval v s.prod = 0 → ∃ Q ∈ s, MvPolynomial.eval v Q = 0 := by
    intro s v hv
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.prod_zero, map_one, one_ne_zero] at hv
    | @cons Q s ih =>
      rw [Multiset.prod_cons, map_mul, mul_eq_zero] at hv
      rcases hv with hQ | hs
      · exact ⟨Q, Multiset.mem_cons_self Q s, hQ⟩
      · obtain ⟨R, hRs, hRv⟩ := ih hs
        exact ⟨R, Multiset.mem_cons_of_mem hRs, hRv⟩
  let fs : Multiset (MvPolynomial (Fin 2) ℝ) := UniqueFactorizationMonoid.factors F
  have hfs_irred : ∀ Q ∈ fs, Irreducible Q :=
    fun Q hQ => UniqueFactorizationMonoid.irreducible_of_factor Q hQ
  obtain ⟨hfs_prod0, hfs_card_le⟩ := hprod_ne_and_deg fs hfs_irred
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF0
  have hu0 : (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := Units.ne_zero u
  have hfs_prod_deg : fs.prod.totalDegree ≤ F.totalDegree := by
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain hfs_prod0 hu0]
    exact Nat.le_add_right _ _
  let C : Finset (MvPolynomial (Fin 2) ℝ) := fs.toFinset.filter (fun Q => ¬ Q ∣ G)
  refine ⟨C, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le fs).trans
      (hfs_card_le.trans (hfs_prod_deg.trans hFdeg)))
  · intro Q hQ
    have hQ' := Finset.mem_filter.mp hQ
    have hQfs : Q ∈ fs := Multiset.mem_toFinset.mp hQ'.1
    have hQdvdF : Q ∣ F := by
      have hd1 : Q ∣ fs.prod := Multiset.dvd_prod hQfs
      have hd2 : fs.prod ∣ F := ⟨(u : MvPolynomial (Fin 2) ℝ), hu.symm⟩
      exact hd1.trans hd2
    exact ⟨hfs_irred Q hQfs, (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hQdvdF hF0).trans hFdeg, hQ'.2⟩
  · intro p hpF hpG
    have hprod_eval : MvPolynomial.eval (fun i => p i) fs.prod = 0 := by
      have h1 : MvPolynomial.eval (fun i => p i) fs.prod *
          MvPolynomial.eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) = 0 := by
        rw [← map_mul, hu]
        exact hpF
      have hu_eval_ne : MvPolynomial.eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h0
        have hmul : (u : MvPolynomial (Fin 2) ℝ) * (↑u⁻¹ : MvPolynomial (Fin 2) ℝ) = 1 := u.mul_inv
        have h2 := congrArg (MvPolynomial.eval (fun i => p i)) hmul
        rw [map_mul, h0, zero_mul, map_one] at h2
        exact zero_ne_one h2
      exact (mul_eq_zero.mp h1).resolve_right hu_eval_ne
    obtain ⟨Q, hQfs, hQp⟩ := heval_prod_zero fs (fun i => p i) hprod_eval
    have hQnd : ¬ Q ∣ G := by
      intro ⟨R, hGR⟩
      apply hpG
      rw [hGR, map_mul, hQp, zero_mul]
    exact ⟨Q, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hQfs, hQnd⟩, hQp⟩
