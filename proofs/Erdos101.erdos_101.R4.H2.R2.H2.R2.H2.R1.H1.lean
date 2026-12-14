import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1.H1 := by
  intro S hnc G hGirr ⟨i₀, hi₀_deg⟩ B hB
  classical
  let P : MvPolynomial (Fin 2) ℝ := G i₀
  have hP_irred : Irreducible P := hGirr i₀
  have hP_deg1 : P.totalDegree = 1 := by
    by_contra hne
    have hdeg1_le : P.totalDegree ≤ 1 := hi₀_deg
    have hdeg0 : P.totalDegree = 0 := by omega
    have hPC : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro hc
      apply hP_irred.ne_zero
      rw [hPC, hc, map_zero]
    have hunit : IsUnit (MvPolynomial.C (P.coeff 0) : MvPolynomial (Fin 2) ℝ) :=
      (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    rw [← hPC] at hunit
    exact hP_irred.not_isUnit hunit
  let e00 : Fin 2 →₀ ℕ := 0
  let e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let c₀ : ℝ := P.coeff e00
  let a₀ : ℝ := P.coeff e10
  let b₀ : ℝ := P.coeff e01
  have hP_sup : P.support ⊆ ({e00, e10, e01} : Finset (Fin 2 →₀ ℕ)) := by
    intro e he
    have hdeg : e.sum (fun _ n => n) ≤ 1 := (MvPolynomial.le_totalDegree he).trans_eq hP_deg1
    rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have h01 : e 0 + e 1 = 0 ∨ e 0 = 1 ∧ e 1 = 0 ∨ e 0 = 0 ∧ e 1 = 1 := by omega
    rcases h01 with h00 | ⟨h10, h00⟩ | ⟨h00, h01'⟩
    · left
      ext i
      match i with
      | 0 => simp [e00]; omega
      | 1 => simp [e00]; omega
    · right; left
      ext i
      match i with
      | 0 => simp [e10, h10]
      | 1 => simp [e10, h00]
    · right; right
      ext i
      match i with
      | 0 => simp [e01, h00]
      | 1 => simp [e01, h01']
  have hP_eq : P = MvPolynomial.C c₀ + MvPolynomial.C a₀ * MvPolynomial.X 0 +
      MvPolynomial.C b₀ * MvPolynomial.X 1 := by
    have h10_ne : e00 ≠ e10 := by
      intro h
      have := Finsupp.ext_iff.mp h 0
      simp [e00, e10] at this
    have h01_ne : e00 ≠ e01 := by
      intro h
      have := Finsupp.ext_iff.mp h 1
      simp [e00, e01] at this
    have h12_ne : e10 ≠ e01 := by
      intro h
      have := Finsupp.ext_iff.mp h 0
      simp [e10, e01] at this
    rw [P.as_sum, Finset.sum_subset hP_sup]
    · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [e00, e10, e01, c₀, a₀, b₀, MvPolynomial.monomial_zero', MvPolynomial.X]
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, Finsupp.prod_single_index,
          Finsupp.prod_single_index] <;> simp [MvPolynomial.X, add_assoc]
      · simp [h12_ne]
      · simp [h10_ne, h01_ne]
    · intro e _ henot
      rw [MvPolynomial.notMem_support_iff.mp henot, map_zero]
  have hab_ne : a₀ ≠ 0 ∨ b₀ ≠ 0 := by
    by_contra h
    rcases not_or.mp h with ⟨ha, hb⟩
    have hPC : P = MvPolynomial.C c₀ := by
      rw [hP_eq, not_not.mp ha, not_not.mp hb]
      simp
    have hdeg0 : P.totalDegree = 0 := by rw [hPC]; simp
    omega
  have hP_eval : ∀ p : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval (fun t => p t) P = c₀ + a₀ * p 0 + b₀ * p 1 := by
    intro p
    rw [hP_eq]
    simp
  let A : Finset (EuclideanSpace ℝ (Fin 2)) :=
    S.filter (fun p => MvPolynomial.eval (fun t => p t) P = 0)
  have hA_coll : Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hAne : (A : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hAne
      have hp₀' := hP_eval p₀
      have hz₀ : c₀ + a₀ * p₀ 0 + b₀ * p₀ 1 = 0 := by
        rw [← hp₀']
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp₀)).2
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-b₀, a₀]
      have hD_pos : 0 < a₀ ^ 2 + b₀ ^ 2 := by
        rcases hab_ne with ha | hb
        · nlinarith [sq_pos_iff.mpr ha, sq_nonneg b₀]
        · nlinarith [sq_nonneg a₀, sq_pos_iff.mpr hb]
      refine ⟨p₀, w, fun p hp => ?_⟩
      have hzp : c₀ + a₀ * p 0 + b₀ * p 1 = 0 := by
        rw [← hP_eval p]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hperp : a₀ * (p 0 - p₀ 0) + b₀ * (p 1 - p₀ 1) = 0 := by linarith
      have hax : a₀ * (a₀ * (p 0 - p₀ 0) + b₀ * (p 1 - p₀ 1)) = 0 := by rw [hperp, mul_zero]
      have hbx : b₀ * (a₀ * (p 0 - p₀ 0) + b₀ * (p 1 - p₀ 1)) = 0 := by rw [hperp, mul_zero]
      refine ⟨(-(p 0 - p₀ 0) * b₀ + (p 1 - p₀ 1) * a₀) / (a₀ ^ 2 + b₀ ^ 2), ?_⟩
      apply PiLp.ext
      intro i
      match i with
      | 0 =>
        simp [w, vadd_eq_add]
        field_simp [hD_pos.ne']
        linarith
      | 1 =>
        simp [w, vadd_eq_add]
        field_simp [hD_pos.ne']
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      refine ⟨0, 0, fun p hp => ?_⟩
      rw [hAne] at hp
      exact False.elim hp
  have hA_card : A.card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ A.card := by omega
    obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq h5
    have hTS : (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      exact (Finset.mem_filter.mp (hTA (Finset.mem_coe.mp hx))).1
    have hTcoll : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) :=
      hA_coll.subset (Finset.coe_subset.mpr hTA)
    have hTncard : (T : Set (EuclideanSpace ℝ (Fin 2))).ncard = 5 := by
      simpa using hTcard
    exact hnc (T : Set (EuclideanSpace ℝ (Fin 2))) hTS (Finset.finite_toSet T) hTncard hTcoll
  let j₀ : Fin 3 := if i₀ = 0 then 1 else 0
  have hij : i₀ ≠ j₀ := by
    dsimp [j₀]
    split_ifs with h
    · rw [h]; decide
    · exact h
  let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun L => if h : L ∈ B then ((hB L h).choose i₀, (hB L h).choose j₀) else (0, 0)
  have hB_le : B.card ≤ (A ×ˢ S).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro L hL
      have hL' : L ∈ B := Finset.mem_coe.mp hL
      have hf : f L = ((hB L hL').choose i₀, (hB L hL').choose j₀) := by simp [f, hL']
      rw [hf]
      have hspec := (hB L hL').choose_spec.2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨(hspec i₀).1, (hspec i₀).2.2⟩, (hspec j₀).1⟩
    · intro L₁ hL₁ L₂ hL₂ hfeq
      have h₁ : L₁ ∈ B := Finset.mem_coe.mp hL₁
      have h₂ : L₂ ∈ B := Finset.mem_coe.mp hL₂
      let x₁ := (hB L₁ h₁).choose
      let x₂ := (hB L₂ h₂).choose
      have hline₁ : line[ℝ, x₁ 0, x₁ 1] = L₁ := (hB L₁ h₁).choose_spec.1
      have hline₂ : line[ℝ, x₂ 0, x₂ 1] = L₂ := (hB L₂ h₂).choose_spec.1
      have hspec₁ := (hB L₁ h₁).choose_spec.2
      have hspec₂ := (hB L₂ h₂).choose_spec.2
      have hx₁_eq : line[ℝ, x₁ i₀, x₁ j₀] = L₁ := by
        have hp : x₁ i₀ ∈ line[ℝ, x₁ 0, x₁ 1] := hline₁ ▸ (hspec₁ i₀).2.1
        have hq : x₁ j₀ ∈ line[ℝ, x₁ 0, x₁ 1] := hline₁ ▸ (hspec₁ j₀).2.1
        have hne : x₁ i₀ ≠ x₁ j₀ := fun h => hij (x₁.injective h)
        exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne).trans hline₁
      have hx₂_eq : line[ℝ, x₂ i₀, x₂ j₀] = L₂ := by
        have hp : x₂ i₀ ∈ line[ℝ, x₂ 0, x₂ 1] := hline₂ ▸ (hspec₂ i₀).2.1
        have hq : x₂ j₀ ∈ line[ℝ, x₂ 0, x₂ 1] := hline₂ ▸ (hspec₂ j₀).2.1
        have hne : x₂ i₀ ≠ x₂ j₀ := fun h => hij (x₂.injective h)
        exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne).trans hline₂
      have hf₁ : f L₁ = (x₁ i₀, x₁ j₀) := by simp [f, h₁, x₁]
      have hf₂ : f L₂ = (x₂ i₀, x₂ j₀) := by simp [f, h₂, x₂]
      rw [hf₁, hf₂] at hfeq
      have hp1 : x₁ i₀ = x₂ i₀ := congrArg Prod.fst hfeq
      have hp2 : x₁ j₀ = x₂ j₀ := congrArg Prod.snd hfeq
      calc
        L₁ = line[ℝ, x₁ i₀, x₁ j₀] := hx₁_eq.symm
        _ = line[ℝ, x₂ i₀, x₂ j₀] := by rw [hp1, hp2]
        _ = L₂ := hx₂_eq
  calc
    B.card ≤ (A ×ˢ S).card := hB_le
    _ = A.card * S.card := Finset.card_product A S
    _ ≤ 4 * S.card := Nat.mul_le_mul_right S.card hA_card
