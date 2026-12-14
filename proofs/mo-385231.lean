import OMAStatements.S_mo_385231

namespace OMA_Proof_385231

open OMA.S_mo_385231

private lemma unitCube_compact (n : ℕ) : IsCompact (unitCube n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma unitCube_nonempty (n : ℕ) : (unitCube n).Nonempty :=
  ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

private lemma continuous_evalReal {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (evalReal p) := by
  unfold evalReal
  exact (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

private lemma continuous_norm_evalReal {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x => ‖evalReal p x‖) :=
  (continuous_evalReal p).norm

private lemma bddAbove_image_unitCube {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    BddAbove ((fun x => ‖evalReal p x‖) '' unitCube n) :=
  ((unitCube_compact n).image (continuous_norm_evalReal p)).bddAbove

private lemma norm_evalReal_le_supNorm {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    ‖evalReal p x‖ ≤ supNorm p :=
  le_csSup (bddAbove_image_unitCube p) ⟨x, hx, rfl⟩

private lemma supNorm_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    0 ≤ supNorm p := by
  rcases unitCube_nonempty n with ⟨x, hx⟩
  exact le_trans (norm_nonneg _) (norm_evalReal_le_supNorm p hx)

private lemma supNorm_mul_le {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) :
    supNorm (p * q) ≤ supNorm p * supNorm q := by
  apply csSup_le ((unitCube_nonempty n).image _)
  rintro _ ⟨x, hx, rfl⟩
  have heval : evalReal (p * q) x = evalReal p x * evalReal q x := by
    simp [evalReal]
  dsimp only
  rw [heval, norm_mul]
  exact mul_le_mul (norm_evalReal_le_supNorm p hx) (norm_evalReal_le_supNorm q hx)
    (norm_nonneg _) (supNorm_nonneg p)

private lemma l1Norm_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    0 ≤ l1Norm p :=
  MeasureTheory.setIntegral_nonneg (unitCube_compact n).measurableSet
    fun _ _ => norm_nonneg _

private lemma integrableOn_norm_evalReal {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    MeasureTheory.IntegrableOn (fun x => ‖evalReal p x‖) (unitCube n) :=
  (continuous_norm_evalReal p).continuousOn.integrableOn_compact (unitCube_compact n)

private lemma l1Norm_pderiv_mul_le {n : ℕ} (k : Fin n) (p q : MvPolynomial (Fin n) ℂ) :
    l1Norm (MvPolynomial.pderiv k (p * q)) ≤
      l1Norm (MvPolynomial.pderiv k p) * supNorm q +
        supNorm p * l1Norm (MvPolynomial.pderiv k q) := by
  have hle_pt : ∀ x ∈ unitCube n,
      ‖evalReal (MvPolynomial.pderiv k (p * q)) x‖ ≤
        ‖evalReal (MvPolynomial.pderiv k p) x‖ * supNorm q +
          supNorm p * ‖evalReal (MvPolynomial.pderiv k q) x‖ := by
    intro x hx
    have hderiv : MvPolynomial.pderiv k (p * q) =
        MvPolynomial.pderiv k p * q + p * MvPolynomial.pderiv k q := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
      ring
    have heval : evalReal (MvPolynomial.pderiv k (p * q)) x =
        evalReal (MvPolynomial.pderiv k p) x * evalReal q x +
          evalReal p x * evalReal (MvPolynomial.pderiv k q) x := by
      rw [hderiv]
      simp [evalReal]
    rw [heval]
    calc ‖evalReal (MvPolynomial.pderiv k p) x * evalReal q x +
            evalReal p x * evalReal (MvPolynomial.pderiv k q) x‖
        ≤ ‖evalReal (MvPolynomial.pderiv k p) x * evalReal q x‖ +
            ‖evalReal p x * evalReal (MvPolynomial.pderiv k q) x‖ := norm_add_le _ _
      _ = ‖evalReal (MvPolynomial.pderiv k p) x‖ * ‖evalReal q x‖ +
            ‖evalReal p x‖ * ‖evalReal (MvPolynomial.pderiv k q) x‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖evalReal (MvPolynomial.pderiv k p) x‖ * supNorm q +
            supNorm p * ‖evalReal (MvPolynomial.pderiv k q) x‖ := by
          gcongr
          · exact norm_evalReal_le_supNorm q hx
          · exact norm_evalReal_le_supNorm p hx
  have hint1 : MeasureTheory.IntegrableOn
      (fun x => ‖evalReal (MvPolynomial.pderiv k p) x‖ * supNorm q) (unitCube n) :=
    (integrableOn_norm_evalReal (MvPolynomial.pderiv k p)).mul_const (supNorm q)
  have hint2 : MeasureTheory.IntegrableOn
      (fun x => supNorm p * ‖evalReal (MvPolynomial.pderiv k q) x‖) (unitCube n) :=
    (integrableOn_norm_evalReal (MvPolynomial.pderiv k q)).const_mul (supNorm p)
  have hint_rhs := hint1.add hint2
  have hmono : l1Norm (MvPolynomial.pderiv k (p * q)) ≤
      ∫ x in unitCube n,
        (‖evalReal (MvPolynomial.pderiv k p) x‖ * supNorm q +
          supNorm p * ‖evalReal (MvPolynomial.pderiv k q) x‖) :=
    MeasureTheory.setIntegral_mono_on (integrableOn_norm_evalReal _) hint_rhs
      (unitCube_compact n).measurableSet hle_pt
  have hadd :
      (∫ x in unitCube n,
        (‖evalReal (MvPolynomial.pderiv k p) x‖ * supNorm q +
          supNorm p * ‖evalReal (MvPolynomial.pderiv k q) x‖)) =
      l1Norm (MvPolynomial.pderiv k p) * supNorm q +
        supNorm p * l1Norm (MvPolynomial.pderiv k q) := by
    rw [MeasureTheory.integral_add hint1 hint2,
        MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
    rfl
  linarith

end OMA_Proof_385231

theorem OMA.solution : type_of% @OMA.S_mo_385231.main := by
  intro n p q
  unfold OMA.S_mo_385231.polyNorm
  set sp := OMA.S_mo_385231.supNorm p
  set sq := OMA.S_mo_385231.supNorm q
  set dp := ∑ k : Fin n, OMA.S_mo_385231.l1Norm (MvPolynomial.pderiv k p)
  set dq := ∑ k : Fin n, OMA.S_mo_385231.l1Norm (MvPolynomial.pderiv k q)
  have hsp : 0 ≤ sp := OMA_Proof_385231.supNorm_nonneg p
  have hsq : 0 ≤ sq := OMA_Proof_385231.supNorm_nonneg q
  have hdp : 0 ≤ dp := Finset.sum_nonneg fun k _ => OMA_Proof_385231.l1Norm_nonneg _
  have hdq : 0 ≤ dq := Finset.sum_nonneg fun k _ => OMA_Proof_385231.l1Norm_nonneg _
  have hsup : OMA.S_mo_385231.supNorm (p * q) ≤ sp * sq :=
    OMA_Proof_385231.supNorm_mul_le p q
  have hsum :
      ∑ k : Fin n, OMA.S_mo_385231.l1Norm (MvPolynomial.pderiv k (p * q)) ≤
        dp * sq + sp * dq := by
    calc ∑ k : Fin n, OMA.S_mo_385231.l1Norm (MvPolynomial.pderiv k (p * q))
        ≤ ∑ k : Fin n, (OMA.S_mo_385231.l1Norm (MvPolynomial.pderiv k p) * sq +
            sp * OMA.S_mo_385231.l1Norm (MvPolynomial.pderiv k q)) :=
          Finset.sum_le_sum fun k _ => OMA_Proof_385231.l1Norm_pderiv_mul_le k p q
      _ = (∑ k : Fin n, OMA.S_mo_385231.l1Norm (MvPolynomial.pderiv k p) * sq) +
            (∑ k : Fin n, sp * OMA.S_mo_385231.l1Norm (MvPolynomial.pderiv k q)) :=
          Finset.sum_add_distrib
      _ = dp * sq + sp * dq := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdpq : 0 ≤ dp * dq := mul_nonneg hdp hdq
  nlinarith
