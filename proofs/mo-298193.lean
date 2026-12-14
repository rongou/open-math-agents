import OMAStatements.S_mo_298193

open OMA.S_mo_298193

namespace OMA.P_mo_298193

noncomputable section
open scoped Classical

private instance coeffObjAddCommGroup {R : Type} [CommRing R] {G : Type} [Group G]
    (M : CoeffSys R G) (H : Subgroup G) : AddCommGroup (M.obj H) :=
  M.addCommGroup H

private instance coeffObjModule {R : Type} [CommRing R] {G : Type} [Group G]
    (M : CoeffSys R G) (H : Subgroup G) : Module R (M.obj H) :=
  M.module H

private instance chainObjAddCommGroup {R : Type} [CommRing R]
    (C : ChainComplexR R) (n : ℕ) : AddCommGroup (C.obj n) :=
  C.addCommGroup n

private instance chainObjModule {R : Type} [CommRing R]
    (C : ChainComplexR R) (n : ℕ) : Module R (C.obj n) :=
  C.module n

/-! ### Part 1: Illman's singular Bredon chain complex -/

private lemma preBredonBoundary_orbitRel
    (R : Type) [CommRing R] (G : Type) [Group G]
    (M : CoeffSys R G) (X : GSimplicialSet G) (n : ℕ) :
    letI : ∀ σ : X.simplex (n + 1), AddCommGroup (M.obj (stab X (n + 1) σ)) :=
      fun _ => M.addCommGroup _
    letI : ∀ σ : X.simplex (n + 1), Module R (M.obj (stab X (n + 1) σ)) :=
      fun _ => M.module _
    letI : ∀ σ : X.simplex n, AddCommGroup (M.obj (stab X n σ)) :=
      fun _ => M.addCommGroup _
    letI : ∀ σ : X.simplex n, Module R (M.obj (stab X n σ)) :=
      fun _ => M.module _
    orbitRelSubmodule R G M X (n + 1) ≤
      (orbitRelSubmodule R G M X n).comap (preBredonBoundary R G M X n) := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨σ, g, m, rfl⟩
  change preBredonBoundary R G M X n _ ∈ orbitRelSubmodule R G M X n
  rw [map_sub]
  unfold preBredonBoundary
  rw [DFinsupp.lsum_single, DFinsupp.lsum_single]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    DFinsupp.lsingle_apply]
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ ?_
  intro i _
  rw [← smul_sub]
  refine zsmul_mem ?_ _
  have hface : X.face n i (X.act (n + 1) g σ) = X.act n g (X.face n i σ) :=
    X.face_act n i g σ
  have hstab_face : ∀ h ∈ stab X (n + 1) σ, (1 : G)⁻¹ * h * 1 ∈ stab X n (X.face n i σ) := by
    intro h hh
    show X.act n (1⁻¹ * h * 1) (X.face n i σ) = X.face n i σ
    rw [inv_one, one_mul, mul_one, ← X.face_act, hh]
  have hstab_conj_face : ∀ h ∈ stab X n (X.face n i σ),
      (g⁻¹)⁻¹ * h * g⁻¹ ∈ stab X n (X.act n g (X.face n i σ)) := by
    intro h hh
    show X.act n ((g⁻¹)⁻¹ * h * g⁻¹) (X.act n g (X.face n i σ)) = X.act n g (X.face n i σ)
    rw [inv_inv, ← X.act_mul, mul_assoc (g * h), inv_mul_cancel, mul_one, X.act_mul, hh]
  have hgen : DFinsupp.single (X.face n i σ) (M.map 1 hstab_face m) -
      DFinsupp.single (X.act n g (X.face n i σ))
        (M.map g⁻¹ hstab_conj_face (M.map 1 hstab_face m)) ∈
      orbitRelSubmodule R G M X n :=
    Submodule.subset_span ⟨X.face n i σ, g, M.map 1 hstab_face m, rfl⟩
  suffices hEq :
      DFinsupp.single (β := fun τ => M.obj (stab X n τ)) (X.face n i (X.act (n + 1) g σ))
        (M.map (H := stab X (n + 1) (X.act (n + 1) g σ))
            (K := stab X n (X.face n i (X.act (n + 1) g σ))) 1 (fun h hh => by
            show X.act n (1⁻¹ * h * 1) (X.face n i (X.act (n + 1) g σ)) =
              X.face n i (X.act (n + 1) g σ)
            rw [inv_one, one_mul, mul_one, ← X.face_act, hh])
          (M.map (H := stab X (n + 1) σ) (K := stab X (n + 1) (X.act (n + 1) g σ)) g⁻¹ (fun h hh => by
            show X.act (n + 1) ((g⁻¹)⁻¹ * h * g⁻¹) (X.act (n + 1) g σ) = X.act (n + 1) g σ
            rw [inv_inv, ← X.act_mul, mul_assoc (g * h), inv_mul_cancel, mul_one,
                X.act_mul, hh]) m)) =
      DFinsupp.single (β := fun τ => M.obj (stab X n τ)) (X.act n g (X.face n i σ))
        (M.map g⁻¹ hstab_conj_face (M.map 1 hstab_face m)) by
    rw [hEq]
    exact hgen
  have haux : ∀ (τ₁ τ₂ : X.simplex n) (hτ : τ₁ = τ₂)
      (h1 : ∀ h ∈ stab X (n + 1) (X.act (n + 1) g σ), (1 : G)⁻¹ * h * 1 ∈ stab X n τ₁)
      (h2 : ∀ h ∈ stab X (n + 1) σ, (g⁻¹)⁻¹ * h * g⁻¹ ∈ stab X (n + 1) (X.act (n + 1) g σ))
      (h3 : ∀ h ∈ stab X n (X.face n i σ), (g⁻¹)⁻¹ * h * g⁻¹ ∈ stab X n τ₂),
      DFinsupp.single (β := fun τ => M.obj (stab X n τ)) τ₁ (M.map 1 h1 (M.map g⁻¹ h2 m)) =
      DFinsupp.single (β := fun τ => M.obj (stab X n τ)) τ₂ (M.map g⁻¹ h3 (M.map 1 hstab_face m)) := by
    intro τ₁ τ₂ hτ h1 h2 h3
    subst hτ
    congr 1
    rw [← M.map_comp g⁻¹ 1 h2 h1 m, ← M.map_comp 1 g⁻¹ hstab_face h3 m]
    exact M.map_coset (g⁻¹ * 1) (1 * g⁻¹) _ _ (by
      rw [mul_one, one_mul, inv_mul_cancel]
      exact (stab X n τ₁).one_mem) m
  exact haux _ _ hface _ _ hstab_conj_face

private lemma preBredonBoundary_sq
    (R : Type) [CommRing R] (G : Type) [Group G]
    (M : CoeffSys R G) (X : GSimplicialSet G) (n : ℕ) :
    letI : ∀ σ : X.simplex (n + 2), AddCommGroup (M.obj (stab X (n + 2) σ)) :=
      fun _ => M.addCommGroup _
    letI : ∀ σ : X.simplex (n + 2), Module R (M.obj (stab X (n + 2) σ)) :=
      fun _ => M.module _
    letI : ∀ σ : X.simplex n, AddCommGroup (M.obj (stab X n σ)) :=
      fun _ => M.addCommGroup _
    letI : ∀ σ : X.simplex n, Module R (M.obj (stab X n σ)) :=
      fun _ => M.module _
    ∀ x : PreBredonChain R G M X (n + 2),
      preBredonBoundary R G M X n (preBredonBoundary R G M X (n + 1) x) = 0 := by
  intro x
  suffices hcomp : (preBredonBoundary R G M X n).comp (preBredonBoundary R G M X (n + 1)) = 0 by
    exact LinearMap.congr_fun hcomp x
  apply DFinsupp.lhom_ext'
  intro σ
  apply LinearMap.ext
  intro m
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, DFinsupp.lsingle_apply]
  unfold preBredonBoundary
  rw [DFinsupp.lsum_single]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    DFinsupp.lsingle_apply, map_sum, map_zsmul, DFinsupp.lsum_single]
  let F : Fin (n + 2) → Fin (n + 3) → PreBredonChain R G M X n := fun i j =>
    DFinsupp.single (X.face n i (X.face (n + 1) j σ))
      (M.map (H := stab X (n + 2) σ) (K := stab X n (X.face n i (X.face (n + 1) j σ))) 1
        (fun h hh => by
          show X.act n (1⁻¹ * h * 1) (X.face n i (X.face (n + 1) j σ)) =
            X.face n i (X.face (n + 1) j σ)
          rw [inv_one, one_mul, mul_one, ← X.face_act, ← X.face_act, hh]) m)
  have hF_eq : ∀ (j : Fin (n + 3)) (i : Fin (n + 2)),
      DFinsupp.single (β := fun τ => M.obj (stab X n τ)) (X.face n i (X.face (n + 1) j σ))
        (M.map (H := stab X (n + 1) (X.face (n + 1) j σ))
            (K := stab X n (X.face n i (X.face (n + 1) j σ))) 1 (fun h hh => by
            show X.act n (1⁻¹ * h * 1) (X.face n i (X.face (n + 1) j σ)) =
              X.face n i (X.face (n + 1) j σ)
            rw [inv_one, one_mul, mul_one, ← X.face_act, hh])
          (M.map (H := stab X (n + 2) σ) (K := stab X (n + 1) (X.face (n + 1) j σ)) 1 (fun h hh => by
            show X.act (n + 1) (1⁻¹ * h * 1) (X.face (n + 1) j σ) = X.face (n + 1) j σ
            rw [inv_one, one_mul, mul_one, ← X.face_act, hh]) m)) = F i j := by
    intro j i
    congr 1
    rw [← M.map_comp 1 1 _ _ m]
    exact M.map_coset (1 * 1) 1 _ _ (by
      rw [mul_one, mul_one, inv_one]
      exact (stab X n _).one_mem) m
  have hF_swap : ∀ (i j : Fin (n + 2)), i.val ≤ j.val →
      F i j.succ = F j i.castSucc := by
    intro i j hij
    have hτ : X.face n i (X.face (n + 1) j.succ σ) =
        X.face n j (X.face (n + 1) i.castSucc σ) :=
      X.face_face n i j hij σ
    have haux : ∀ (τ₁ τ₂ : X.simplex n) (heq : τ₁ = τ₂)
        (h1 : ∀ h ∈ stab X (n + 2) σ, (1 : G)⁻¹ * h * 1 ∈ stab X n τ₁)
        (h2 : ∀ h ∈ stab X (n + 2) σ, (1 : G)⁻¹ * h * 1 ∈ stab X n τ₂),
        DFinsupp.single (β := fun τ => M.obj (stab X n τ)) τ₁ (M.map 1 h1 m) =
        DFinsupp.single (β := fun τ => M.obj (stab X n τ)) τ₂ (M.map 1 h2 m) := by
      intro τ₁ τ₂ heq h1 h2
      subst heq
      rfl
    exact haux _ _ hτ _ _
  trans (∑ p : Fin (n + 2) × Fin (n + 3), ((-1 : ℤ) ^ (p.1.val + p.2.val)) • F p.1 p.2)
  · trans (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i.val + j.val)) • F i j)
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hF_eq j i, smul_smul, ← pow_add, add_comm j.val i.val]
    · rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (n + 2) × Fin (n + 3) => p.1.val < p.2.val)]
  have hbij :
      (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => p.1.val < p.2.val),
        ((-1 : ℤ) ^ (p.1.val + p.2.val)) • F p.1 p.2) =
      -(∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => ¬ p.1.val < p.2.val),
        ((-1 : ℤ) ^ (p.1.val + p.2.val)) • F p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (⟨p.2.val - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have := p.2.isLt; omega⟩, p.1.castSucc))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change ¬ (p.2.val - 1 < p.1.val)
      omega
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h1 := congrArg (fun q : Fin (n + 2) × Fin (n + 3) => q.1.val) h
      have h2 := congrArg (fun q : Fin (n + 2) × Fin (n + 3) => q.2.val) h
      dsimp at h1 h2
      exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
      have hq1 := q.1.isLt
      refine ⟨(⟨q.2.val, by omega⟩, q.1.succ), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change q.2.val < q.1.val + 1
        omega
      · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp2lt := p.2.isLt
      let j' : Fin (n + 2) := ⟨p.2.val - 1, by omega⟩
      have hj'succ : j'.succ = p.2 := Fin.ext (by dsimp [j']; omega)
      have hle : p.1.val ≤ j'.val := by dsimp [j']; omega
      have hswap : F p.1 p.2 = F j' p.1.castSucc := by
        rw [← hj'succ]
        exact hF_swap p.1 j' hle
      rw [hswap]
      have hexp : p.1.val + p.2.val = (j'.val + p.1.castSucc.val) + 1 := by
        dsimp [j']; omega
      rw [hexp, pow_succ, mul_neg_one, neg_zsmul]
  rw [hbij, neg_add_cancel]

private abbrev singularBredonComplex
    (R : Type) [CommRing R] (G : Type) [Group G]
    (M : CoeffSys R G) (X : GSimplicialSet G) : ChainComplexR R where
  obj n := SingularBredonChain R G M X n
  addCommGroup n :=
    letI : ∀ σ : X.simplex n, AddCommGroup (M.obj (stab X n σ)) := fun _ => M.addCommGroup _
    letI : ∀ σ : X.simplex n, Module R (M.obj (stab X n σ)) := fun _ => M.module _
    inferInstance
  module n :=
    letI : ∀ σ : X.simplex n, AddCommGroup (M.obj (stab X n σ)) := fun _ => M.addCommGroup _
    letI : ∀ σ : X.simplex n, Module R (M.obj (stab X n σ)) := fun _ => M.module _
    inferInstance
  d n :=
    letI : ∀ σ : X.simplex (n + 1), AddCommGroup (M.obj (stab X (n + 1) σ)) :=
      fun _ => M.addCommGroup _
    letI : ∀ σ : X.simplex (n + 1), Module R (M.obj (stab X (n + 1) σ)) :=
      fun _ => M.module _
    letI : ∀ σ : X.simplex n, AddCommGroup (M.obj (stab X n σ)) := fun _ => M.addCommGroup _
    letI : ∀ σ : X.simplex n, Module R (M.obj (stab X n σ)) := fun _ => M.module _
    Submodule.liftQ (orbitRelSubmodule R G M X (n + 1))
      ((Submodule.mkQ (orbitRelSubmodule R G M X n)).comp (preBredonBoundary R G M X n))
      (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
        exact preBredonBoundary_orbitRel R G M X n hx)
  d_sq n := by
    intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
    change Submodule.Quotient.mk
      (preBredonBoundary R G M X n (preBredonBoundary R G M X (n + 1) x)) = 0
    rw [preBredonBoundary_sq R G M X n x]
    rfl

private lemma part1_singular_bredon
    (R : Type) [CommRing R] (G : Type) [Group G]
    (M : CoeffSys R G) (X : GSimplicialSet G) :
    ∃ C : ChainComplexR R,
      (∀ n, C.obj n = SingularBredonChain R G M X n) ∧
      (∀ n (x : PreBredonChain R G M X (n + 1)),
        letI : ∀ σ : X.simplex (n + 1), AddCommGroup (M.obj (stab X (n + 1) σ)) :=
          fun _ => M.addCommGroup _
        letI : ∀ σ : X.simplex (n + 1), Module R (M.obj (stab X (n + 1) σ)) :=
          fun _ => M.module _
        letI : ∀ σ : X.simplex n, AddCommGroup (M.obj (stab X n σ)) :=
          fun _ => M.addCommGroup _
        letI : ∀ σ : X.simplex n, Module R (M.obj (stab X n σ)) :=
          fun _ => M.module _
        ∃ (h1 : C.obj (n + 1) = SingularBredonChain R G M X (n + 1))
          (h0 : C.obj n = SingularBredonChain R G M X n),
          cast h0 (C.d n (cast h1.symm (Submodule.Quotient.mk x))) =
            Submodule.Quotient.mk (preBredonBoundary R G M X n x)) :=
  ⟨singularBredonComplex R G M X, fun _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-! ### Part 2: Bredon dimension axiom on transitive orbits `G/H` -/

private lemma altSum_fin (k : ℕ) :
    (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val) = if Even k then 0 else 1 := by
  induction k with
  | zero =>
      rw [Fin.sum_univ_two]
      decide
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by
          intro h
          rcases hk with ⟨a, rfl⟩
          rcases h with ⟨b, hb⟩
          omega
        simp only [hk, hk1, ↓reduceIte, zero_add]
        rcases hk with ⟨a, rfl⟩
        have hpow : a + a + 2 = 2 * (a + 1) := by omega
        rw [hpow, pow_mul]
        simp
      · have hk1 : Even (k + 1) := by
          obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hk
          exact ⟨a + 1, by omega⟩
        simp only [hk, hk1, ↓reduceIte]
        obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hk
        have hpow : k + 2 = 2 * (a + 1) + 1 := by omega
        rw [hpow, pow_succ, pow_mul]
        simp

private lemma orbit_stab_conj {G : Type} [Group G] (H : Subgroup G) (n : ℕ)
    (σ : (orbitSimplicialSet G H).simplex n) :
    ∀ h ∈ stab (orbitSimplicialSet G H) n σ, (Quotient.out σ)⁻¹ * h * Quotient.out σ ∈ H := by
  intro h hh
  have hact : (orbitSimplicialSet G H).act n h σ = σ := hh
  have hout : Quotient.mk (leftCosetSetoid G H) (Quotient.out σ) = σ := Quotient.out_eq σ
  rw [← hout] at hact
  have hrel : (leftCosetSetoid G H).r (h * Quotient.out σ) (Quotient.out σ) :=
    Quotient.exact hact
  have hmem : (h * Quotient.out σ)⁻¹ * Quotient.out σ ∈ H := hrel
  have hinv := H.inv_mem hmem
  simpa [mul_assoc] using hinv

private def orbitChainEquiv
    (R : Type) [CommRing R] (G : Type) [Group G]
    (H : Subgroup G) (M : CoeffSys R G) (n : ℕ) :
    letI := M.addCommGroup H
    letI := M.module H
    letI : ∀ σ : (orbitSimplicialSet G H).simplex n,
      AddCommGroup (M.obj (stab (orbitSimplicialSet G H) n σ)) := fun _ => M.addCommGroup _
    letI : ∀ σ : (orbitSimplicialSet G H).simplex n,
      Module R (M.obj (stab (orbitSimplicialSet G H) n σ)) := fun _ => M.module _
    SingularBredonChain R G M (orbitSimplicialSet G H) n ≃ₗ[R] M.obj H := by
  let X := orbitSimplicialSet G H
  let eH : X.simplex n := Quotient.mk (leftCosetSetoid G H) 1
  have heH_stab : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ stab X n eH := by
    intro h hh
    show X.act n (1⁻¹ * h * 1) eH = eH
    rw [inv_one, one_mul, mul_one]
    exact Quotient.sound (by
      show (h * 1)⁻¹ * 1 ∈ H
      rw [mul_one, mul_one]
      exact H.inv_mem hh)
  let rawTo : PreBredonChain R G M X n →ₗ[R] M.obj H :=
    DFinsupp.lsum R (fun σ => M.map (Quotient.out σ) (orbit_stab_conj H n σ))
  have hker : orbitRelSubmodule R G M X n ≤ LinearMap.ker rawTo := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨σ, g, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    dsimp [rawTo]
    rw [DFinsupp.lsum_single, DFinsupp.lsum_single, ← M.map_comp g⁻¹ (Quotient.out (X.act n g σ))]
    have hcoset : (Quotient.out σ)⁻¹ * (g⁻¹ * Quotient.out (X.act n g σ)) ∈ H := by
      have h1 : Quotient.mk (leftCosetSetoid G H) (g * Quotient.out σ) = X.act n g σ := by
        have hout := Quotient.out_eq σ
        conv_rhs => rw [← hout]
        rfl
      have h2 : Quotient.mk (leftCosetSetoid G H) (Quotient.out (X.act n g σ)) = X.act n g σ :=
        Quotient.out_eq _
      have hrel : (leftCosetSetoid G H).r (g * Quotient.out σ) (Quotient.out (X.act n g σ)) :=
        Quotient.exact (h1.trans h2.symm)
      have hmem : (g * Quotient.out σ)⁻¹ * Quotient.out (X.act n g σ) ∈ H := hrel
      simpa [mul_assoc] using hmem
    have hEq := M.map_coset (Quotient.out σ) (g⁻¹ * Quotient.out (X.act n g σ)) (orbit_stab_conj H n σ) (fun h hh => by have h1 := (by show X.act n ((g⁻¹)⁻¹ * h * g⁻¹) (X.act n g σ) = X.act n g σ; rw [inv_inv, ← X.act_mul, mul_assoc (g * h), inv_mul_cancel, mul_one, X.act_mul, hh] : (g⁻¹)⁻¹ * h * g⁻¹ ∈ stab X n (X.act n g σ)); have h2 := orbit_stab_conj H n (X.act n g σ) _ h1; simpa [mul_assoc] using h2) hcoset m
    rw [hEq, sub_self]
  let toFun : SingularBredonChain R G M X n →ₗ[R] M.obj H :=
    Submodule.liftQ (orbitRelSubmodule R G M X n) rawTo hker
  let invFun : M.obj H →ₗ[R] SingularBredonChain R G M X n :=
    (Submodule.mkQ (orbitRelSubmodule R G M X n)).comp
      ((DFinsupp.lsingle (R := R) (M := fun τ : X.simplex n => M.obj (stab X n τ)) eH).comp
        (M.map (H := H) (K := stab X n eH) 1 heH_stab))
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · ext m
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, Submodule.mkQ_apply,
      DFinsupp.lsingle_apply, Submodule.liftQ_apply, rawTo, DFinsupp.lsum_single]
    rw [← M.map_comp 1 (Quotient.out eH)]
    have hcos : (1 * Quotient.out eH)⁻¹ * 1 ∈ H := by
      have hout : Quotient.mk (leftCosetSetoid G H) (Quotient.out eH) =
          Quotient.mk (leftCosetSetoid G H) 1 := Quotient.out_eq eH
      have hrel : (Quotient.out eH)⁻¹ * 1 ∈ H := Quotient.exact hout
      simpa [one_mul] using hrel
    rw [M.map_coset (1 * Quotient.out eH) 1 _ (fun h hh => by simpa using hh) hcos m]
    exact M.map_id H m
  · apply LinearMap.ext
    intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
    change invFun (toFun (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha σ m f _ _ ih =>
        rw [Submodule.Quotient.mk_add, map_add, map_add, ih]
        congr 1
        simp only [toFun, invFun, Submodule.liftQ_apply, rawTo, DFinsupp.lsum_single,
          LinearMap.comp_apply, Submodule.mkQ_apply, DFinsupp.lsingle_apply]
        rw [Submodule.Quotient.eq]
        let g := Quotient.out σ
        have hgact : X.act n g eH = σ := by
          change Quotient.mk (leftCosetSetoid G H) (g * 1) = σ
          rw [mul_one]
          exact Quotient.out_eq σ
        let m1 : M.obj (stab X n eH) :=
          M.map 1 heH_stab (M.map g (orbit_stab_conj H n σ) m)
        have hrel_gen : DFinsupp.single eH m1 -
            DFinsupp.single (X.act n g eH)
              (M.map g⁻¹ (fun h hh => by
                show X.act n ((g⁻¹)⁻¹ * h * g⁻¹) (X.act n g eH) = X.act n g eH
                rw [inv_inv, ← X.act_mul, mul_assoc (g * h), inv_mul_cancel, mul_one,
                    X.act_mul, hh]) m1) ∈
            orbitRelSubmodule R G M X n :=
          Submodule.subset_span ⟨eH, g, m1, rfl⟩
        suffices hEq :
            DFinsupp.single (β := fun τ => M.obj (stab X n τ)) (X.act n g eH)
              (M.map g⁻¹ (fun h hh => by
                show X.act n ((g⁻¹)⁻¹ * h * g⁻¹) (X.act n g eH) = X.act n g eH
                rw [inv_inv, ← X.act_mul, mul_assoc (g * h), inv_mul_cancel, mul_one,
                    X.act_mul, hh]) m1) =
            DFinsupp.single (β := fun τ => M.obj (stab X n τ)) σ m by
          rw [← hEq]
          exact hrel_gen
        have haux : ∀ (τ : X.simplex n) (hτ : τ = σ)
            (hconj : ∀ h ∈ stab X n eH, (g⁻¹)⁻¹ * h * g⁻¹ ∈ stab X n τ),
            DFinsupp.single (β := fun τ => M.obj (stab X n τ)) τ (M.map g⁻¹ hconj m1) =
            DFinsupp.single (β := fun τ => M.obj (stab X n τ)) σ m := by
          intro τ hτ hconj
          subst hτ
          congr 1
          dsimp [m1]
          rw [← M.map_comp 1 g⁻¹, ← M.map_comp g (1 * g⁻¹)]
          have hcos : (g * (1 * g⁻¹))⁻¹ * 1 ∈ stab X n τ := by
            rw [one_mul, mul_inv_cancel, inv_one, mul_one]
            exact (stab X n τ).one_mem
          rw [M.map_coset (g * (1 * g⁻¹)) 1 _ (fun h hh => by simpa using hh) hcos m]
          exact M.map_id (stab X n τ) m
        exact haux (X.act n g eH) hgact _

private lemma orbitChainEquiv_mk_single
    (R : Type) [CommRing R] (G : Type) [Group G]
    (H : Subgroup G) (M : CoeffSys R G) (n : ℕ)
    (σ : (orbitSimplicialSet G H).simplex n)
    (m : M.obj (stab (orbitSimplicialSet G H) n σ)) :
    orbitChainEquiv R G H M n (Submodule.Quotient.mk (DFinsupp.single (β := fun τ => M.obj (stab (orbitSimplicialSet G H) n τ)) σ m)) =
      M.map (Quotient.out σ) (orbit_stab_conj H n σ) m := by
  exact DFinsupp.lsum_single R
    (fun τ : (orbitSimplicialSet G H).simplex n => M.map (Quotient.out τ) (orbit_stab_conj H n τ))
    σ m

private lemma orbit_d_comm
    (R : Type) [CommRing R] (G : Type) [Group G]
    (H : Subgroup G) (M : CoeffSys R G) (n : ℕ)
    (z : SingularBredonChain R G M (orbitSimplicialSet G H) (n + 1)) :
    orbitChainEquiv R G H M n
      ((singularBredonComplex R G M (orbitSimplicialSet G H)).d n z) =
      (if Even n then (0 : ℤ) else 1) • orbitChainEquiv R G H M (n + 1) z := by
  let X := orbitSimplicialSet G H
  rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha σ m f _ _ ih =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, smul_add, ih]
      congr 1
      change orbitChainEquiv R G H M n
        (Submodule.mkQ (orbitRelSubmodule R G M X n)
          (preBredonBoundary R G M X n (DFinsupp.single σ m))) = _
      unfold preBredonBoundary
      rw [DFinsupp.lsum_single]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        DFinsupp.lsingle_apply, map_sum, map_zsmul]
      have hterm : ∀ i : Fin (n + 2),
          orbitChainEquiv R G H M n
            (Submodule.mkQ (orbitRelSubmodule R G M X n) (DFinsupp.single (X.face n i σ)
              (M.map (H := stab X (n + 1) σ) (K := stab X n (X.face n i σ)) 1 (fun h hh => by
                show X.act n (1⁻¹ * h * 1) (X.face n i σ) = X.face n i σ
                rw [inv_one, one_mul, mul_one, ← X.face_act, hh]) m))) =
          orbitChainEquiv R G H M (n + 1) (Submodule.Quotient.mk (DFinsupp.single σ m)) := by
        intro i
        rw [Submodule.mkQ_apply, orbitChainEquiv_mk_single, orbitChainEquiv_mk_single]
        have hface : X.face n i σ = σ := rfl
        rw [← M.map_comp 1 (Quotient.out (X.face n i σ))]
        exact M.map_coset (1 * Quotient.out (X.face n i σ)) (Quotient.out σ) _ _ (by
          rw [hface, one_mul, inv_mul_cancel]; exact H.one_mem) m
      have hsum_zsmul : ∀ (s : Finset (Fin (n + 2))) (v : M.obj H),
          (∑ i ∈ s, ((-1 : ℤ) ^ i.val) • v) = (∑ i ∈ s, (-1 : ℤ) ^ i.val) • v := by
        intro s v
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_zsmul]
      simp only [hterm]
      rw [hsum_zsmul, altSum_fin]

private lemma part2_dimension_axiom
    (R : Type) [CommRing R] (G : Type) [Group G]
    (H : Subgroup G) (M : CoeffSys R G) :
    letI := M.addCommGroup H
    letI := M.module H
    ∃ C : ChainComplexR R,
      (∀ n, C.obj n = SingularBredonChain R G M (orbitSimplicialSet G H) n) ∧
      (∀ n (x : PreBredonChain R G M (orbitSimplicialSet G H) (n + 1)),
        letI : ∀ σ : (orbitSimplicialSet G H).simplex (n + 1),
          AddCommGroup (M.obj (stab (orbitSimplicialSet G H) (n + 1) σ)) :=
          fun _ => M.addCommGroup _
        letI : ∀ σ : (orbitSimplicialSet G H).simplex (n + 1),
          Module R (M.obj (stab (orbitSimplicialSet G H) (n + 1) σ)) :=
          fun _ => M.module _
        letI : ∀ σ : (orbitSimplicialSet G H).simplex n,
          AddCommGroup (M.obj (stab (orbitSimplicialSet G H) n σ)) :=
          fun _ => M.addCommGroup _
        letI : ∀ σ : (orbitSimplicialSet G H).simplex n,
          Module R (M.obj (stab (orbitSimplicialSet G H) n σ)) :=
          fun _ => M.module _
        ∃ (h1 : C.obj (n + 1) = SingularBredonChain R G M (orbitSimplicialSet G H) (n + 1))
          (h0 : C.obj n = SingularBredonChain R G M (orbitSimplicialSet G H) n),
          cast h0 (C.d n (cast h1.symm (Submodule.Quotient.mk x))) =
            Submodule.Quotient.mk (preBredonBoundary R G M (orbitSimplicialSet G H) n x)) ∧
      (letI := C.addCommGroup 0
       letI := C.module 0
       letI := C.addCommGroup 1
       letI := C.module 1
       Nonempty (Homology C 0 ≃ₗ[R] M.obj H)) ∧
      (∀ n : ℕ,
        letI := C.addCommGroup n
        letI := C.module n
        letI := C.addCommGroup (n + 1)
        letI := C.module (n + 1)
        letI := C.addCommGroup (n + 2)
        letI := C.module (n + 2)
        ∀ z : Homology C (n + 1), z = 0) := by
  let X := orbitSimplicialSet G H
  let C := singularBredonComplex R G M X
  refine ⟨C, fun _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · have hd0 : C.d 0 = 0 := by
      apply LinearMap.ext
      intro z
      apply (orbitChainEquiv R G H M 0).injective
      have hcomm := orbit_d_comm R G H M 0 z
      change orbitChainEquiv R G H M 0 (C.d 0 z) = orbitChainEquiv R G H M 0 0
      rw [map_zero]
      simpa using hcomm
    have hrange : LinearMap.range (C.d 0) = ⊥ := by rw [hd0, LinearMap.range_zero]
    exact ⟨(Submodule.quotEquivOfEq _ _ hrange).trans
      ((Submodule.quotEquivOfEqBot _ rfl).trans (orbitChainEquiv R G H M 0))⟩
  · intro n z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨x, hx⟩, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by
        intro h
        rcases hn with ⟨a, rfl⟩
        rcases h with ⟨b, hb⟩
        omega
      let y : C.obj (n + 2) :=
        (orbitChainEquiv R G H M (n + 2)).symm (orbitChainEquiv R G H M (n + 1) x)
      refine ⟨y, ?_⟩
      apply (orbitChainEquiv R G H M (n + 1)).injective
      have hcomm := orbit_d_comm R G H M (n + 1) y
      simp only [hn1, ↓reduceIte, one_zsmul, LinearEquiv.apply_symm_apply, y] at hcomm
      exact hcomm
    · have hx0 : x = 0 := by
        apply (orbitChainEquiv R G H M (n + 1)).injective
        have hcomm := orbit_d_comm R G H M n x
        have hdx : (singularBredonComplex R G M (orbitSimplicialSet G H)).d n x = 0 := hx
        rw [hdx] at hcomm
        simp only [hn, ↓reduceIte, one_zsmul] at hcomm
        exact hcomm.symm.trans (map_zero (orbitChainEquiv R G H M n)) |>.trans
          (map_zero (orbitChainEquiv R G H M (n + 1))).symm
      refine ⟨0, ?_⟩
      change C.d (n + 1) 0 = x
      rw [map_zero, hx0]

/-! ### Part 3: Cellular-to-singular homology comparison theorem -/

private lemma vanish_below_succ {R : Type} [CommRing R]
    (FC : FilteredChainComplex R) (hV : CellularVanishing FC) (m : ℕ) :
    ∀ k : ℕ, k ≤ m → ∀ x ∈ FC.F k (m + 1), FC.C.d m x = 0 →
      ∃ y ∈ FC.F k (m + 2), FC.C.d (m + 1) y = x := by
  intro k
  induction k with
  | zero =>
      intro _ x hx hdx
      have hdx' : FC.C.d m x ∈ FC.F ((0 : ℤ) - 1) m := by
        rw [hdx]; exact (FC.F _ m).zero_mem
      rcases hV.2 0 m (by omega) x hx hdx' with ⟨y, hy, hsub⟩
      have h01 : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
      rw [h01, FC.F_neg (-1) (by omega) (m + 1), Submodule.mem_bot] at hsub
      exact ⟨y, hy, (sub_eq_zero.mp hsub).symm⟩
  | succ k ih =>
      intro hkm x hx hdx
      have hdx' : FC.C.d m x ∈ FC.F (((k + 1 : ℕ) : ℤ) - 1) m := by
        rw [hdx]; exact (FC.F _ m).zero_mem
      rcases hV.2 (k + 1) m (by omega) x hx hdx' with ⟨y₁, hy₁, hsub⟩
      have hsub' : x - FC.C.d (m + 1) y₁ ∈ FC.F k (m + 1) := by
        have hk : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
        rwa [hk] at hsub
      have hd_sub : FC.C.d m (x - FC.C.d (m + 1) y₁) = 0 := by
        rw [map_sub, hdx, FC.C.d_sq, sub_self]
      rcases ih (by omega) _ hsub' hd_sub with ⟨y₂, hy₂, hdy₂⟩
      refine ⟨y₁ + y₂, (FC.F (k + 1) (m + 2)).add_mem hy₁ (FC.F_mono (by omega) (m + 2) hy₂), ?_⟩
      rw [map_add, hdy₂, add_sub_cancel]

private lemma push_cycle_down_zero {R : Type} [CommRing R]
    (FC : FilteredChainComplex R) (hV : CellularVanishing FC) :
    ∀ k : ℕ, ∀ x ∈ FC.F k 0,
      letI := FC.C.addCommGroup 0
      ∃ y ∈ FC.F k 1, x - FC.C.d 0 y ∈ FC.F 0 0 := by
  intro k
  induction k with
  | zero =>
      intro x hx
      exact ⟨0, (FC.F 0 1).zero_mem, by rw [map_zero, sub_zero]; exact hx⟩
  | succ k ih =>
      intro x hx
      rcases hV.1 (k + 1) (by omega) x hx with ⟨y₁, hy₁, hsub⟩
      have hsub' : x - FC.C.d 0 y₁ ∈ FC.F k 0 := by
        have hk : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
        rwa [hk] at hsub
      rcases ih _ hsub' with ⟨y₂, hy₂, hsub2⟩
      refine ⟨y₁ + y₂, (FC.F (k + 1) 1).add_mem hy₁ (FC.F_mono (by omega) 1 hy₂), ?_⟩
      rw [map_add, ← sub_sub]
      exact hsub2

private lemma push_cycle_down_succ {R : Type} [CommRing R]
    (FC : FilteredChainComplex R) (hV : CellularVanishing FC) (m : ℕ) :
    ∀ k : ℕ, m + 1 ≤ k → ∀ x ∈ FC.F k (m + 1), FC.C.d m x = 0 →
      letI := FC.C.addCommGroup (m + 1)
      ∃ y ∈ FC.F k (m + 2), x - FC.C.d (m + 1) y ∈ FC.F (m + 1) (m + 1) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
      intro hmk x hx hdx
      by_cases heq : k = m
      · subst heq
        exact ⟨0, (FC.F (k + 1) (k + 2)).zero_mem, by rw [map_zero, sub_zero]; exact hx⟩
      · have hdx' : FC.C.d m x ∈ FC.F (((k + 1 : ℕ) : ℤ) - 1) m := by
          rw [hdx]; exact (FC.F _ m).zero_mem
        rcases hV.2 (k + 1) m (by omega) x hx hdx' with ⟨y₁, hy₁, hsub⟩
        have hsub' : x - FC.C.d (m + 1) y₁ ∈ FC.F k (m + 1) := by
          have hk : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
          rwa [hk] at hsub
        have hd_sub : FC.C.d m (x - FC.C.d (m + 1) y₁) = 0 := by
          rw [map_sub, hdx, FC.C.d_sq, sub_self]
        rcases ih (by omega) _ hsub' hd_sub with ⟨y₂, hy₂, hsub2⟩
        refine ⟨y₁ + y₂, (FC.F (k + 1) (m + 2)).add_mem hy₁ (FC.F_mono (by omega) (m + 2) hy₂), ?_⟩
        rw [map_add, ← sub_sub]
        exact hsub2

private lemma push_boundary_down {R : Type} [CommRing R]
    (FC : FilteredChainComplex R) (hV : CellularVanishing FC) (n : ℕ) :
    ∀ k : ℕ, n + 1 ≤ k → ∀ w ∈ FC.F k (n + 1), FC.C.d n w ∈ FC.F n n →
      ∃ w' ∈ FC.F (n + 1) (n + 1), FC.C.d n w' = FC.C.d n w := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
      intro hnk w hw hdw
      by_cases heq : k = n
      · subst heq
        exact ⟨w, hw, rfl⟩
      · have hdw' : FC.C.d n w ∈ FC.F (((k + 1 : ℕ) : ℤ) - 1) n := by
          have hk : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
          rw [hk]
          exact FC.F_mono (by omega) n hdw
        rcases hV.2 (k + 1) n (by omega) w hw hdw' with ⟨u, _, hsub⟩
        have hsub' : w - FC.C.d (n + 1) u ∈ FC.F k (n + 1) := by
          have hk : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
          rwa [hk] at hsub
        have hd_eq : FC.C.d n (w - FC.C.d (n + 1) u) = FC.C.d n w := by
          rw [map_sub, FC.C.d_sq, sub_zero]
        rcases ih (by omega) _ hsub' (by rw [hd_eq]; exact hdw) with ⟨w', hw', hdw'⟩
        exact ⟨w', hw', hdw'.trans hd_eq⟩

private lemma d_mem_relCycle {R : Type} [CommRing R]
    (FC : FilteredChainComplex R) (k : ℕ) (x : ↥(RelCycle FC (k + 1))) :
    FC.C.d k x.1 ∈ RelCycle FC k := by
  cases k with
  | zero => exact x.2.2
  | succ m =>
      refine ⟨x.2.2, ?_⟩
      show FC.C.d m (FC.C.d (m + 1) x.1) ∈ FC.F m m
      rw [FC.C.d_sq]
      exact (FC.F m m).zero_mem

private abbrev cellularComplex {R : Type} [CommRing R] (FC : FilteredChainComplex R) :
    ChainComplexR R where
  obj k := CellularChain FC k
  addCommGroup k :=
    letI := FC.C.addCommGroup k
    letI := FC.C.module k
    inferInstance
  module k :=
    letI := FC.C.addCommGroup k
    letI := FC.C.module k
    inferInstance
  d k :=
    letI := FC.C.addCommGroup k
    letI := FC.C.module k
    letI := FC.C.addCommGroup (k + 1)
    letI := FC.C.module (k + 1)
    letI := FC.C.addCommGroup (k + 2)
    letI := FC.C.module (k + 2)
    let raw : ↥(RelCycle FC (k + 1)) →ₗ[R] CellularChain FC k :=
      { toFun := fun x => Submodule.Quotient.mk ⟨FC.C.d k x.1, d_mem_relCycle FC k x⟩
        map_add' := fun x y => by
          rw [← Submodule.Quotient.mk_add]
          congr 1
          exact Subtype.ext (map_add (FC.C.d k) x.1 y.1)
        map_smul' := fun r x => by
          rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
          congr 1
          exact Subtype.ext (map_smul (FC.C.d k) r x.1) }
    Submodule.liftQ (RelBoundary FC (k + 1)) raw (by
      intro x hx
      rw [LinearMap.mem_ker]
      change (Submodule.Quotient.mk (⟨FC.C.d k x.1, d_mem_relCycle FC k x⟩ : ↥(RelCycle FC k)) : CellularChain FC k) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hx' : x.1 ∈ LinearMap.range ((FC.C.d (k + 1)).domRestrict (FC.F (k + 1) (k + 2))) ⊔
          FC.F (((k + 1 : ℕ) : ℤ) - 1) (k + 1) := hx
      rcases Submodule.mem_sup.mp hx' with ⟨b, ⟨⟨y, _⟩, rfl⟩, c, hc, hbc⟩
      have hc' : c ∈ FC.F k (k + 1) := by
        have hk : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
        rwa [hk] at hc
      have hdx : FC.C.d k x.1 = FC.C.d k c := by
        have hbc' : FC.C.d (k + 1) y + c = x.1 := hbc
        rw [← hbc', map_add, FC.C.d_sq, zero_add]
      show FC.C.d k x.1 ∈ LinearMap.range ((FC.C.d k).domRestrict (FC.F k (k + 1))) ⊔
        FC.F ((k : ℤ) - 1) k
      rw [hdx]
      exact Submodule.mem_sup_left ⟨⟨c, hc'⟩, rfl⟩)
  d_sq k := by
    intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
    change (Submodule.Quotient.mk (⟨FC.C.d k (FC.C.d (k + 1) x.1), d_mem_relCycle FC k ⟨FC.C.d (k + 1) x.1, d_mem_relCycle FC (k + 1) x⟩⟩ : ↥(RelCycle FC k)) : CellularChain FC k) = 0
    have h0 : (⟨FC.C.d k (FC.C.d (k + 1) x.1), d_mem_relCycle FC k ⟨FC.C.d (k + 1) x.1,
        d_mem_relCycle FC (k + 1) x⟩⟩ : ↥(RelCycle FC k)) = 0 :=
      Subtype.ext (FC.C.d_sq k x.1)
    rw [h0]
    rfl

private lemma part3_cellular_comparison
    (R : Type) [CommRing R] (FC : FilteredChainComplex R) (hV : CellularVanishing FC) :
    ∃ Ccell : ChainComplexR R,
      (∀ k, Ccell.obj k = CellularChain FC k) ∧
      (∀ k (x : ↥(RelCycle FC (k + 1))),
        letI := FC.C.addCommGroup (k + 1)
        letI := FC.C.module (k + 1)
        letI := FC.C.addCommGroup k
        letI := FC.C.module k
        ∃ (h1 : Ccell.obj (k + 1) = CellularChain FC (k + 1))
          (h0 : Ccell.obj k = CellularChain FC k)
          (hmem : FC.C.d k x.1 ∈ RelCycle FC k),
          cast h0 (Ccell.d k (cast h1.symm (Submodule.Quotient.mk x))) =
            Submodule.Quotient.mk ⟨FC.C.d k x.1, hmem⟩) ∧
      (letI := Ccell.addCommGroup 0
       letI := Ccell.module 0
       letI := Ccell.addCommGroup 1
       letI := Ccell.module 1
       letI := FC.C.addCommGroup 0
       letI := FC.C.module 0
       letI := FC.C.addCommGroup 1
       letI := FC.C.module 1
       Nonempty (Homology Ccell 0 ≃ₗ[R] Homology FC.C 0)) ∧
      (∀ n : ℕ,
        letI := Ccell.addCommGroup n
        letI := Ccell.module n
        letI := Ccell.addCommGroup (n + 1)
        letI := Ccell.module (n + 1)
        letI := Ccell.addCommGroup (n + 2)
        letI := Ccell.module (n + 2)
        letI := FC.C.addCommGroup n
        letI := FC.C.module n
        letI := FC.C.addCommGroup (n + 1)
        letI := FC.C.module (n + 1)
        letI := FC.C.addCommGroup (n + 2)
        letI := FC.C.module (n + 2)
        Nonempty (Homology Ccell (n + 1) ≃ₗ[R] Homology FC.C (n + 1))) := by
  let Ccell := cellularComplex FC
  refine ⟨Ccell, fun _ => rfl, fun k x => ⟨rfl, rfl, d_mem_relCycle FC k x, rfl⟩, ?_, ?_⟩
  · -- Degree 0 isomorphism: Homology Ccell 0 ≃ₗ[R] Homology FC.C 0
    let raw0 : ↥(RelCycle FC 0) →ₗ[R] Homology FC.C 0 :=
      (Submodule.mkQ (LinearMap.range (FC.C.d 0))).comp (RelCycle FC 0).subtype
    have hkerB0 : RelBoundary FC 0 ≤ LinearMap.ker raw0 := by
      intro x hx
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk x.1 = (0 : Homology FC.C 0)
      rw [Submodule.Quotient.mk_eq_zero]
      have hx' : x.1 ∈ LinearMap.range ((FC.C.d 0).domRestrict (FC.F 0 1)) ⊔
          FC.F ((0 : ℤ) - 1) 0 := hx
      have h01 : ((0 : ℤ) - 1) = -1 := rfl
      rw [h01, FC.F_neg (-1) (by omega) 0, sup_bot_eq] at hx'
      rcases hx' with ⟨⟨y, _⟩, hy⟩
      exact ⟨y, hy⟩
    let mid0 : CellularChain FC 0 →ₗ[R] Homology FC.C 0 :=
      Submodule.liftQ (RelBoundary FC 0) raw0 hkerB0
    have hkerD0 : LinearMap.range (Ccell.d 0) ≤ LinearMap.ker mid0 := by
      rintro _ ⟨z, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ z with ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (FC.C.d 0 w.1) = (0 : Homology FC.C 0)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨w.1, rfl⟩
    let Ψ0 : Homology Ccell 0 →ₗ[R] Homology FC.C 0 :=
      Submodule.liftQ (LinearMap.range (Ccell.d 0)) mid0 hkerD0
    have hbij0 : Function.Bijective Ψ0 := by
      constructor
      · intro a b hab
        rw [← sub_eq_zero, ← map_sub] at hab
        suffices hker : LinearMap.ker Ψ0 = ⊥ by
          have hmem : a - b ∈ LinearMap.ker Ψ0 := hab
          rw [hker, Submodule.mem_bot] at hmem
          exact sub_eq_zero.mp hmem
        rw [Submodule.eq_bot_iff]
        intro u hu
        rcases Submodule.Quotient.mk_surjective _ u with ⟨v, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ v with ⟨x, rfl⟩
        have hx0 : Submodule.Quotient.mk x.1 = (0 : Homology FC.C 0) := hu
        rw [Submodule.Quotient.mk_eq_zero] at hx0
        rcases hx0 with ⟨w, hdw⟩
        rcases FC.F_exhaustive 1 w with ⟨k, hwk⟩
        have hwk' : w ∈ FC.F ((max k 1 : ℕ) : ℤ) 1 := FC.F_mono (by omega) 1 hwk
        have hdwF : FC.C.d 0 w ∈ FC.F 0 0 := by rw [hdw]; exact x.2
        rcases push_boundary_down FC hV 0 (max k 1) (by omega) w hwk' hdwF with ⟨w', hw', hdw'⟩
        have hw'cyc : w' ∈ RelCycle FC 1 := ⟨hw', by show FC.C.d 0 w' ∈ FC.F 0 0; rw [hdw', hdw]; exact x.2⟩
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨Submodule.Quotient.mk ⟨w', hw'cyc⟩, ?_⟩
        change Submodule.Quotient.mk ⟨FC.C.d 0 w', _⟩ = Submodule.Quotient.mk x
        congr 1
        exact Subtype.ext (hdw'.trans hdw)
      · intro u
        rcases Submodule.Quotient.mk_surjective _ u with ⟨x, rfl⟩
        rcases FC.F_exhaustive 0 x with ⟨k, hxk⟩
        rcases push_cycle_down_zero FC hV k x hxk with ⟨y, _, hsub⟩
        refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨x - FC.C.d 0 y, hsub⟩), ?_⟩
        change Submodule.Quotient.mk (x - FC.C.d 0 y) = (Submodule.Quotient.mk x : Homology FC.C 0)
        rw [Submodule.Quotient.eq]
        refine ⟨-y, ?_⟩
        rw [map_neg]
        abel
    exact ⟨LinearEquiv.ofBijective Ψ0 hbij0⟩
  · -- Degree n + 1 isomorphism via double quotient from M_n = F_{n+1} C_{n+1} ⊓ ker(d_n)
    intro n
    let Mn : Submodule R (FC.C.obj (n + 1)) := FC.F (n + 1) (n + 1) ⊓ LinearMap.ker (FC.C.d n)
    have hMn_rel : ∀ x : ↥Mn, x.1 ∈ RelCycle FC (n + 1) := fun x =>
      ⟨x.2.1, by
        show FC.C.d n x.1 ∈ FC.F n n
        rw [LinearMap.mem_ker.mp x.2.2]
        exact (FC.F n n).zero_mem⟩
    let πSing : ↥Mn →ₗ[R] Homology FC.C (n + 1) :=
      { toFun := fun x => Submodule.Quotient.mk ⟨x.1, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let πCell : ↥Mn →ₗ[R] Homology Ccell (n + 1) :=
      { toFun := fun x =>
          Submodule.Quotient.mk
            ⟨Submodule.Quotient.mk ⟨x.1, hMn_rel x⟩, by
              rw [LinearMap.mem_ker]
              change (Submodule.Quotient.mk (⟨FC.C.d n x.1, d_mem_relCycle FC n ⟨x.1, hMn_rel x⟩⟩ : ↥(RelCycle FC n)) : CellularChain FC n) = 0
              have h0 : (⟨FC.C.d n x.1, d_mem_relCycle FC n ⟨x.1, hMn_rel x⟩⟩ :
                  ↥(RelCycle FC n)) = 0 :=
                Subtype.ext (LinearMap.mem_ker.mp x.2.2)
              rw [h0]; rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hSurjSing : Function.Surjective πSing := by
      intro u
      rcases Submodule.Quotient.mk_surjective _ u with ⟨⟨x, hx⟩, rfl⟩
      rcases FC.F_exhaustive (n + 1) x with ⟨k, hxk⟩
      have hxk' : x ∈ FC.F ((max k (n + 1) : ℕ) : ℤ) (n + 1) := FC.F_mono (by omega) (n + 1) hxk
      rcases push_cycle_down_succ FC hV n (max k (n + 1)) (by omega) x hxk' hx with ⟨y, _, hsub⟩
      have hker_sub : x - FC.C.d (n + 1) y ∈ LinearMap.ker (FC.C.d n) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.mp hx, FC.C.d_sq, sub_self]
      refine ⟨⟨x - FC.C.d (n + 1) y, ⟨hsub, hker_sub⟩⟩, ?_⟩
      change Submodule.Quotient.mk ⟨x - FC.C.d (n + 1) y, hker_sub⟩ =
        (Submodule.Quotient.mk ⟨x, hx⟩ : Homology FC.C (n + 1))
      rw [Submodule.Quotient.eq]
      exact ⟨-y, by change FC.C.d (n + 1) (-y) = (x - FC.C.d (n + 1) y) - x; rw [map_neg]; abel⟩
    have hSurjCell : Function.Surjective πCell := by
      intro u
      rcases Submodule.Quotient.mk_surjective _ u with ⟨⟨z, hz⟩, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
      have hdxB : FC.C.d n x.1 ∈
          LinearMap.range ((FC.C.d n).domRestrict (FC.F n (n + 1))) ⊔ FC.F ((n : ℤ) - 1) n := by
        have hz' : Submodule.Quotient.mk ⟨FC.C.d n x.1, d_mem_relCycle FC n x⟩ =
            (0 : CellularChain FC n) := hz
        exact (Submodule.Quotient.mk_eq_zero (RelBoundary FC n)).mp hz'
      rcases Submodule.mem_sup.mp hdxB with ⟨_, ⟨⟨a, ha⟩, rfl⟩, b, hb, hab⟩
      have hdb_eq : FC.C.d n (x.1 - a) = b := by
        rw [map_sub]
        exact sub_eq_of_eq_add' hab.symm
      have hb_bdry : ∃ c ∈ FC.F n (n + 1), FC.C.d n c = b := by
        cases n with
        | zero =>
            have h01 : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
            rw [h01, FC.F_neg (-1) (by omega) 0, Submodule.mem_bot] at hb
            exact ⟨0, (FC.F 0 1).zero_mem, by rw [map_zero, hb]⟩
        | succ m =>
            have hb' : b ∈ FC.F m (m + 1) := by
              have hm : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
              rwa [hm] at hb
            have hdb0 : FC.C.d m b = 0 := by rw [← hdb_eq, FC.C.d_sq]
            rcases vanish_below_succ FC hV m m le_rfl b hb' hdb0 with ⟨c, hc, hdc⟩
            exact ⟨c, FC.F_mono (by omega) (m + 2) hc, hdc⟩
      rcases hb_bdry with ⟨c, hc, hdc⟩
      let x' : FC.C.obj (n + 1) := x.1 - a - c
      have hx'F : x' ∈ FC.F (n + 1) (n + 1) :=
        (FC.F (n + 1) (n + 1)).sub_mem
          ((FC.F (n + 1) (n + 1)).sub_mem x.2.1 (FC.F_mono (by omega) (n + 1) ha))
          (FC.F_mono (by omega) (n + 1) hc)
      have hx'ker : x' ∈ LinearMap.ker (FC.C.d n) := by
        rw [LinearMap.mem_ker]
        dsimp [x']
        rw [map_sub, hdb_eq, hdc, sub_self]
      refine ⟨⟨x', ⟨hx'F, hx'ker⟩⟩, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      apply Subtype.ext
      change Submodule.Quotient.mk ⟨x', _⟩ = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      show x' - x.1 ∈ LinearMap.range ((FC.C.d (n + 1)).domRestrict (FC.F (n + 1) (n + 2))) ⊔
        FC.F (((n + 1 : ℕ) : ℤ) - 1) (n + 1)
      apply Submodule.mem_sup_right
      have hn1 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
      rw [hn1]
      have hdiff : x' - x.1 = -(a + c) := by dsimp [x']; abel
      rw [hdiff]
      exact (FC.F n (n + 1)).neg_mem ((FC.F n (n + 1)).add_mem ha hc)
    have hKerEq : LinearMap.ker πCell = LinearMap.ker πSing := by
      ext x
      simp only [LinearMap.mem_ker]
      constructor
      · intro hxCell
        have hxCell' : (⟨Submodule.Quotient.mk ⟨x.1, hMn_rel x⟩, _⟩ :
            ↥(LinearMap.ker (Ccell.d n))) ∈
            (LinearMap.range (Ccell.d (n + 1))).comap (LinearMap.ker (Ccell.d n)).subtype :=
          (Submodule.Quotient.mk_eq_zero _).mp hxCell
        rcases hxCell' with ⟨z, hz⟩
        rcases Submodule.Quotient.mk_surjective _ z with ⟨w, rfl⟩
        have heq_q : Submodule.Quotient.mk ⟨FC.C.d (n + 1) w.1, d_mem_relCycle FC (n + 1) w⟩ =
            (Submodule.Quotient.mk ⟨x.1, hMn_rel x⟩ : CellularChain FC (n + 1)) := hz
        have hdiff_mem : FC.C.d (n + 1) w.1 - x.1 ∈
            LinearMap.range ((FC.C.d (n + 1)).domRestrict (FC.F (n + 1) (n + 2))) ⊔
            FC.F (((n + 1 : ℕ) : ℤ) - 1) (n + 1) :=
          (Submodule.Quotient.eq (RelBoundary FC (n + 1))).mp heq_q
        rcases Submodule.mem_sup.mp hdiff_mem with ⟨_, ⟨⟨u, _⟩, rfl⟩, v, hv, huv⟩
        have hv' : v ∈ FC.F n (n + 1) := by
          have hn1 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
          rwa [hn1] at hv
        have hdv0 : FC.C.d n v = 0 := by
          have hv_eq : v = FC.C.d (n + 1) w.1 - x.1 - FC.C.d (n + 1) u := by
            have huv' : FC.C.d (n + 1) u + v = FC.C.d (n + 1) w.1 - x.1 := huv
            rw [← huv']; abel
          rw [hv_eq, map_sub, map_sub, FC.C.d_sq, FC.C.d_sq, LinearMap.mem_ker.mp x.2.2,
              sub_zero, sub_zero]
        rcases vanish_below_succ FC hV n n le_rfl v hv' hdv0 with ⟨c, _, hdc⟩
        change Submodule.Quotient.mk ⟨x.1, x.2.2⟩ = (0 : Homology FC.C (n + 1))
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨w.1 - u - c, ?_⟩
        change FC.C.d (n + 1) (w.1 - u - c) = x.1
        rw [map_sub, map_sub, hdc]
        have hrel : FC.C.d (n + 1) u + v = FC.C.d (n + 1) w.1 - x.1 := huv
        calc FC.C.d (n + 1) w.1 - FC.C.d (n + 1) u - v
            = FC.C.d (n + 1) w.1 - (FC.C.d (n + 1) u + v) := by abel
          _ = FC.C.d (n + 1) w.1 - (FC.C.d (n + 1) w.1 - x.1) := by rw [hrel]
          _ = x.1 := by abel
      · intro hxSing
        have hxSing' : x.1 ∈ LinearMap.range (FC.C.d (n + 1)) := by
          have h0 : Submodule.Quotient.mk (⟨x.1, x.2.2⟩ : ↥(LinearMap.ker (FC.C.d n))) =
              (0 : Homology FC.C (n + 1)) := hxSing
          exact (Submodule.Quotient.mk_eq_zero
            ((LinearMap.range (FC.C.d (n + 1))).comap (LinearMap.ker (FC.C.d n)).subtype)).mp h0
        rcases hxSing' with ⟨w, hdw⟩
        rcases FC.F_exhaustive (n + 2) w with ⟨k, hwk⟩
        have hwk' : w ∈ FC.F ((max k (n + 2) : ℕ) : ℤ) (n + 2) := FC.F_mono (by omega) (n + 2) hwk
        have hdwF : FC.C.d (n + 1) w ∈ FC.F (n + 1) (n + 1) := by rw [hdw]; exact x.2.1
        rcases push_boundary_down FC hV (n + 1) (max k (n + 2)) (by omega) w hwk' hdwF with
          ⟨w', hw', hdw'⟩
        have hw'cyc : w' ∈ RelCycle FC (n + 2) := ⟨hw', by show FC.C.d (n + 1) w' ∈ FC.F (n + 1) (n + 1); rw [hdw', hdw]; exact x.2.1⟩
        change Submodule.Quotient.mk _ = (0 : Homology Ccell (n + 1))
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨Submodule.Quotient.mk ⟨w', hw'cyc⟩, ?_⟩
        change (Submodule.Quotient.mk ⟨FC.C.d (n + 1) w', d_mem_relCycle FC (n + 1) ⟨w', hw'cyc⟩⟩ : CellularChain FC (n + 1)) = Submodule.Quotient.mk ⟨x.1, hMn_rel x⟩
        congr 1
        exact Subtype.ext (hdw'.trans hdw)
    let eCell : (↥Mn ⧸ LinearMap.ker πCell) ≃ₗ[R] Homology Ccell (n + 1) :=
      LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker πCell) πCell le_rfl)
        ⟨fun a b hab => by
          rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
          rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
          rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub]
          exact sub_eq_zero.mpr hab,
         fun y => by
          rcases hSurjCell y with ⟨x, rfl⟩
          exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
    let eSing : (↥Mn ⧸ LinearMap.ker πSing) ≃ₗ[R] Homology FC.C (n + 1) :=
      LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker πSing) πSing le_rfl)
        ⟨fun a b hab => by
          rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
          rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
          rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub]
          exact sub_eq_zero.mpr hab,
         fun y => by
          rcases hSurjSing y with ⟨x, rfl⟩
          exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
    exact ⟨(eCell.symm.trans (Submodule.quotEquivOfEq _ _ hKerEq)).trans eSing⟩

end

end OMA.P_mo_298193

theorem OMA.solution : type_of% @OMA.S_mo_298193.main := by
  exact ⟨OMA.P_mo_298193.part1_singular_bredon,
         OMA.P_mo_298193.part2_dimension_axiom,
         OMA.P_mo_298193.part3_cellular_comparison⟩
