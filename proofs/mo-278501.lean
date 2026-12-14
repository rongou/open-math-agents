import OMAStatements.S_mo_278501

namespace OMA.P_mo_278501

open OMA.S_mo_278501

section GeneralMCF

variable {C0 C1 C2 H1 : Type}
  [NormedAddCommGroup C0] [NormedSpace ℝ C0]
  [NormedAddCommGroup C1] [NormedSpace ℝ C1]
  [NormedAddCommGroup C2] [NormedSpace ℝ C2]
  [NormedAddCommGroup H1] [NormedSpace ℝ H1]

private lemma cohom_d0 (D : DeRhamOneComplex C0 C1 C2 H1) (f : C0) :
    D.cohom (D.d0 f) = 0 :=
  (D.cohom_eq_zero_iff (D.d0 f) (D.d1_comp_d0 f)).mpr ⟨f, rfl⟩

private lemma cohom_hasDerivAt {D : DeRhamOneComplex C0 C1 C2 H1} {lam : ℝ} {α : ℝ → C1}
    (hMCF : IsKahlerEinsteinMCF D lam α) (t : ℝ) :
    HasDerivAt (fun s => D.cohom (α s)) (lam • D.cohom (α t)) t := by
  have hcomp :
      HasDerivAt (fun s => D.cohom (α s))
        (D.cohom (-(D.d0 (D.dStar (α t))) + lam • α t)) t :=
    D.cohom.hasFDerivAt.comp_hasDerivAt t (hMCF.2 t)
  have hval : D.cohom (-(D.d0 (D.dStar (α t))) + lam • α t) = lam • D.cohom (α t) := by
    rw [map_add, map_neg, map_smul, cohom_d0, neg_zero, zero_add]
  rwa [hval] at hcomp

private lemma cohom_eq_exp_smul {D : DeRhamOneComplex C0 C1 C2 H1} {lam : ℝ} {α : ℝ → C1}
    (hMCF : IsKahlerEinsteinMCF D lam α) (t : ℝ) :
    D.cohom (α t) = Real.exp (lam * t) • D.cohom (α 0) := by
  let g : ℝ → H1 := fun s => Real.exp (-lam * s) • D.cohom (α s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ => -lam * u) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-lam * u))
        (Real.exp (-lam * s) * (-lam)) s :=
      (Real.hasDerivAt_exp (-lam * s)).comp s hlin
    have hprod :
        HasDerivAt g
          (Real.exp (-lam * s) • (lam • D.cohom (α s)) +
            (Real.exp (-lam * s) * (-lam)) • D.cohom (α s)) s :=
      hexp.smul (cohom_hasDerivAt hMCF s)
    have hzero :
        Real.exp (-lam * s) • (lam • D.cohom (α s)) +
          (Real.exp (-lam * s) * (-lam)) • D.cohom (α s) = 0 := by
      rw [smul_smul, ← add_smul]
      have hcoeff : Real.exp (-lam * s) * lam + Real.exp (-lam * s) * (-lam) = 0 := by ring
      rw [hcoeff, zero_smul]
    rwa [hzero] at hprod
  have hdiff : Differentiable ℝ g := fun s => (hg s).differentiableAt
  have hderiv : ∀ s : ℝ, deriv g s = 0 := fun s => (hg s).deriv
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero hdiff hderiv t 0
  have h0 : g 0 = D.cohom (α 0) := by
    change Real.exp (-lam * 0) • D.cohom (α 0) = D.cohom (α 0)
    rw [mul_zero, Real.exp_zero, one_smul]
  have ht : Real.exp (-lam * t) • D.cohom (α t) = D.cohom (α 0) := hconst.trans h0
  calc
    D.cohom (α t) = (1 : ℝ) • D.cohom (α t) := (one_smul ℝ _).symm
    _ = (Real.exp (lam * t) * Real.exp (-lam * t)) • D.cohom (α t) := by
      rw [← Real.exp_add]
      have hex : lam * t + -lam * t = 0 := by ring
      rw [hex, Real.exp_zero]
    _ = Real.exp (lam * t) • (Real.exp (-lam * t) • D.cohom (α t)) := by
      rw [mul_smul]
    _ = Real.exp (lam * t) • D.cohom (α 0) := by
      rw [ht]

private lemma isHamiltonianFlow_iff_cohom_zero
    {D : DeRhamOneComplex C0 C1 C2 H1} {lam : ℝ} {α : ℝ → C1}
    (hMCF : IsKahlerEinsteinMCF D lam α) :
    IsHamiltonianFlow D α ↔ D.cohom (α 0) = 0 := by
  constructor
  · intro hHam
    exact (D.cohom_eq_zero_iff (α 0) (hMCF.1 0)).mpr (hHam 0)
  · intro h0 t
    have ht : D.cohom (α t) = 0 := by
      rw [cohom_eq_exp_smul hMCF t, h0, smul_zero]
    exact (D.cohom_eq_zero_iff (α t) (hMCF.1 t)).mp ht

private lemma isHamiltonianFlow_iff_isExact_zero
    {D : DeRhamOneComplex C0 C1 C2 H1} {lam : ℝ} {α : ℝ → C1}
    (hMCF : IsKahlerEinsteinMCF D lam α) :
    IsHamiltonianFlow D α ↔ IsExact D (α 0) := by
  rw [isHamiltonianFlow_iff_cohom_zero hMCF, D.cohom_eq_zero_iff (α 0) (hMCF.1 0)]
  rfl

end GeneralMCF

section TorusWitness

private noncomputable def torusComplex : DeRhamOneComplex ℝ (ℝ × ℝ × ℝ) ℝ (ℝ × ℝ) where
  d0 := ContinuousLinearMap.prod (0 : ℝ →L[ℝ] ℝ)
    (ContinuousLinearMap.prod (0 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ))
  d1 := 0
  dStar := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  d1_comp_d0 := fun _ => rfl
  cohom := ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  cohom_eq_zero_iff := by
    intro ⟨h1, h2, e⟩ _
    constructor
    · intro h
      have h10 : h1 = 0 := congrArg Prod.fst h
      have h20 : h2 = 0 := congrArg Prod.snd h
      refine ⟨e, ?_⟩
      subst h10; subst h20
      rfl
    · rintro ⟨f, hf⟩
      have h10 : h1 = 0 := congrArg Prod.fst hf
      have h20 : h2 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hf
      exact Prod.ext h10 h20

private lemma torus_witness_ham (lam : ℝ) :
    ∃ α_ham : ℝ → ℝ × ℝ × ℝ,
      IsKahlerEinsteinMCF torusComplex lam α_ham ∧
      IsHamiltonianFlow torusComplex α_ham ∧
      α_ham 0 ≠ 0 := by
  refine ⟨fun t => (0, 0, Real.exp ((lam - 1) * t)), ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_⟩
    intro t
    have hlin : HasDerivAt (fun s : ℝ => (lam - 1) * s) (lam - 1) t := by
      simpa using (hasDerivAt_id t).const_mul (lam - 1)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp ((lam - 1) * s))
        (Real.exp ((lam - 1) * t) * (lam - 1)) t :=
      (Real.hasDerivAt_exp ((lam - 1) * t)).comp t hlin
    have hder : HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ), Real.exp ((lam - 1) * s)))
        ((0 : ℝ), (0 : ℝ), Real.exp ((lam - 1) * t) * (lam - 1)) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk hexp)
    have heq :
        ((0 : ℝ), (0 : ℝ), Real.exp ((lam - 1) * t) * (lam - 1)) =
        -(torusComplex.d0 (torusComplex.dStar (0, 0, Real.exp ((lam - 1) * t)))) +
          lam • ((0 : ℝ), (0 : ℝ), Real.exp ((lam - 1) * t)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 : ℝ) = -0 + lam * 0
        ring
      · change (0 : ℝ) = -0 + lam * 0
        ring
      · change Real.exp ((lam - 1) * t) * (lam - 1) =
          -Real.exp ((lam - 1) * t) + lam * Real.exp ((lam - 1) * t)
        ring
    rwa [heq] at hder
  · intro t
    exact ⟨Real.exp ((lam - 1) * t), rfl⟩
  · intro h
    have h3 : Real.exp ((lam - 1) * 0) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    rw [mul_zero, Real.exp_zero] at h3
    exact one_ne_zero h3

private lemma torus_witness_non (lam : ℝ) :
    ∃ α_non : ℝ → ℝ × ℝ × ℝ,
      IsKahlerEinsteinMCF torusComplex lam α_non ∧
      torusComplex.cohom (α_non 0) ≠ 0 ∧
      ∀ t : ℝ, ¬ IsExact torusComplex (α_non t) := by
  refine ⟨fun t => (Real.exp (lam * t), 0, 0), ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_⟩
    intro t
    have hlin : HasDerivAt (fun s : ℝ => lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (lam * s))
        (Real.exp (lam * t) * lam) t :=
      (Real.hasDerivAt_exp (lam * t)).comp t hlin
    have hder : HasDerivAt (fun s : ℝ => (Real.exp (lam * s), (0 : ℝ), (0 : ℝ)))
        (Real.exp (lam * t) * lam, (0 : ℝ), (0 : ℝ)) t :=
      hexp.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ)))
    have heq :
        (Real.exp (lam * t) * lam, (0 : ℝ), (0 : ℝ)) =
        -(torusComplex.d0 (torusComplex.dStar (Real.exp (lam * t), 0, 0))) +
          lam • (Real.exp (lam * t), (0 : ℝ), (0 : ℝ)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change Real.exp (lam * t) * lam = -0 + lam * Real.exp (lam * t)
        ring
      · change (0 : ℝ) = -0 + lam * 0
        ring
      · change (0 : ℝ) = -0 + lam * 0
        ring
    rwa [heq] at hder
  · intro h
    have h1 : Real.exp (lam * 0) = 0 := congrArg Prod.fst h
    rw [mul_zero, Real.exp_zero] at h1
    exact one_ne_zero h1
  · intro t ⟨f, hf⟩
    have h1 : Real.exp (lam * t) = 0 := congrArg Prod.fst hf
    exact Real.exp_ne_zero (lam * t) h1

end TorusWitness

end OMA.P_mo_278501

theorem OMA.solution : type_of% @OMA.S_mo_278501.main := by
  refine ⟨?_, ?_⟩
  · intro C0 C1 C2 H1 _ _ _ _ _ _ _ _ D lam α hMCF
    exact ⟨OMA.P_mo_278501.cohom_hasDerivAt hMCF,
           OMA.P_mo_278501.cohom_eq_exp_smul hMCF,
           OMA.P_mo_278501.isHamiltonianFlow_iff_cohom_zero hMCF,
           OMA.P_mo_278501.isHamiltonianFlow_iff_isExact_zero hMCF⟩
  · exact ⟨OMA.P_mo_278501.torusComplex, fun lam =>
      ⟨OMA.P_mo_278501.torus_witness_ham lam, OMA.P_mo_278501.torus_witness_non lam⟩⟩
