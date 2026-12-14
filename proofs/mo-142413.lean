import OMAStatements.S_mo_142413

-- Crux: For every N n : ℕ and every left ideal I : Ideal (Stage N n),
-- there exists e : Stage N n with e * e = e and
-- ∀ X : Stage N n, X ∈ I ↔ X * e = X.

open OMA.S_mo_142413

noncomputable section

private theorem stageIdealProjector (N n : ℕ) (I : Ideal (Stage N n)) :
    ∃ e : Stage N n, e * e = e ∧ ∀ X : Stage N n, X ∈ I ↔ X * e = X := by
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  let p := I.projectionOnto J hIJ
  let e : Stage N n := p 1
  have hp (X : Stage N n) : (p X : Stage N n) = X * e := by
    have h := congrArg Subtype.val (p.map_smul X 1)
    simpa only [Submodule.coe_smul, smul_eq_mul, mul_one] using h
  have he (X : Stage N n) : X ∈ I ↔ X * e = X := by
    constructor
    · intro hX
      rw [← hp X]
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hIJ ⟨X, hX⟩)
    · intro hX
      rw [← hX, ← hp X]
      exact (p X).property
  exact ⟨e, (he e).1 (p 1).property, he⟩

private theorem incl_stageMap {N i j : ℕ} (h : i ≤ j) (X : Stage N i) :
    incl N j (stageMap N i j h X) = incl N i X :=
  DirectLimit.Algebra.of_f _ _

private theorem incl_exists {N : ℕ} (a : Limit N) :
    ∃ (i : ℕ) (X : Stage N i), incl N i X = a := by
  obtain ⟨i, X, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) a
  exact ⟨i, X, rfl⟩

private theorem incl_mem_relations {N : ℕ} (P : Code N) (i : ℕ) (X : Stage N i) :
    incl N i X ∈ relations P ↔ X * P.projector i = X := by
  constructor
  · rintro ⟨j, Y, hYX, hY⟩
    obtain ⟨k, hjk, hik, hk⟩ := Quotient.exact hYX
    apply (P.compatible i k hik X).1
    rw [← hk]
    exact (P.compatible j k hjk Y).2 hY
  · intro hX
    exact ⟨i, X, rfl, hX⟩

private theorem relations_coatom {N : ℕ} (P : Code N) : IsCoatom (relations P) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : incl N 0 1 ∈ relations P := by rw [h]; trivial
    exact P.proper 0 (by simpa using (incl_mem_relations P 0 1).1 h1)
  · intro J hJ
    obtain ⟨a, ha, haP⟩ := SetLike.exists_of_lt hJ
    obtain ⟨i, X, rfl⟩ := incl_exists a
    obtain ⟨j, hij, Y, hY⟩ :=
      P.generates i X (fun hX => haP ((incl_mem_relations P i X).2 hX))
    have hprod : incl N j Y * incl N i X ∈ J :=
      J.mul_mem_left (incl N j Y) ha
    have hdiff : incl N j Y * incl N i X - 1 ∈ J := by
      have hm := hJ.le ((incl_mem_relations P j _).2 hY)
      rwa [map_sub, map_mul, map_one, incl_stageMap hij X] at hm
    exact J.eq_top_iff_one.2 (by simpa using J.sub_mem hprod hdiff)

private theorem code_of_coatom {N : ℕ} (I : Ideal (Limit N)) (hI : IsCoatom I) :
    ∃ P : Code N, relations P = I := by
  classical
  choose e he hfixed using fun n => stageIdealProjector N n (I.comap (incl N n))
  have hmem (n : ℕ) (X : Stage N n) : incl N n X ∈ I ↔ X * e n = X := hfixed n X
  letI : IsSimpleModule (Limit N) (Limit N ⧸ I) := isSimpleModule_iff_isCoatom.2 hI
  let P : Code N :=
    { projector := e
      idempotent := he
      proper := fun n h => hI.ne_top (I.eq_top_iff_one.2 (by
        have h1 := (hmem n 1).2 (by simp [h])
        rwa [map_one] at h1))
      compatible := fun i j hij X => by
        rw [← hmem j, ← hmem i, incl_stageMap hij]
      generates := fun i X hX => by
        have hXq : I.mkQ (incl N i X) ≠ 0 := fun h =>
          hX ((hmem i X).1 ((Submodule.Quotient.mk_eq_zero I).1 h))
        obtain ⟨a, ha⟩ :=
          IsSimpleModule.toSpanSingleton_surjective (Limit N) hXq (I.mkQ 1)
        obtain ⟨k, Y, rfl⟩ := incl_exists a
        let j := max i k
        let h : i ≤ j := le_max_left i k
        let g : k ≤ j := le_max_right i k
        refine ⟨j, h, stageMap N k j g Y, (hmem j _).1 ?_⟩
        apply (Submodule.Quotient.mk_eq_zero I).1
        change I.mkQ (incl N j (stageMap N k j g Y * stageMap N i j h X - 1)) = 0
        rw [map_sub, map_mul, map_one, incl_stageMap g, incl_stageMap h, map_sub]
        change I.mkQ (incl N k Y • incl N i X) - I.mkQ 1 = 0
        rw [map_smul]
        exact sub_eq_zero.2 ha }
  refine ⟨P, SetLike.ext fun a => ?_⟩
  obtain ⟨i, X, rfl⟩ := incl_exists a
  exact (incl_mem_relations P i X).trans (hmem i X).symm

private theorem stage_action_zero {N : ℕ} (Q : Code N) (i j : ℕ)
    (X : Stage N i) (B : Stage N j) :
    incl N i X • (relations Q).mkQ (incl N j B) = 0 ↔
      let k := max i j
      let Z := stageMap N i k (le_max_left i j) X * stageMap N j k (le_max_right i j) B
      Z * Q.projector k = Z := by
  let k := max i j
  let f := stageMap N i k (le_max_left i j)
  let g := stageMap N j k (le_max_right i j)
  change incl N i X • (relations Q).mkQ (incl N j B) = 0 ↔
    (f X * g B) * Q.projector k = f X * g B
  rw [← map_smul]
  change (relations Q).mkQ (incl N i X * incl N j B) = 0 ↔ _
  rw [← incl_stageMap (le_max_left i j) X, ← incl_stageMap (le_max_right i j) B, ← map_mul]
  exact (Submodule.Quotient.mk_eq_zero (relations Q)).trans (incl_mem_relations Q k _)

private theorem same_representation {N : ℕ} (P Q : Code N) :
    Nonempty (Representation P ≃ₗ[Limit N] Representation Q) ↔ SameRepresentation P Q := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨b, hb⟩ := (relations Q).mkQ_surjective (e ((relations P).mkQ 1))
    obtain ⟨j, B, rfl⟩ := incl_exists b
    refine ⟨j, B, ?_, fun i X => ?_⟩
    · intro hB
      have hBq : (relations Q).mkQ (incl N j B) = 0 :=
        (Submodule.Quotient.mk_eq_zero (relations Q)).2 ((incl_mem_relations Q j B).2 hB)
      rw [hb] at hBq
      exact (relations_coatom P).ne_top
        ((relations P).eq_top_iff_one.2
          ((Submodule.Quotient.mk_eq_zero (relations P)).1 (e.map_eq_zero_iff.1 hBq)))
    · apply (incl_mem_relations P i X).symm.trans
      apply (Submodule.Quotient.mk_eq_zero (relations P)).symm.trans
      apply e.map_eq_zero_iff.symm.trans
      change e ((relations P).mkQ (incl N i X)) = 0 ↔ _
      have hmul : (relations P).mkQ (incl N i X) =
          incl N i X • (relations P).mkQ 1 := by
        rw [← map_smul]
        change _ = (relations P).mkQ (incl N i X * 1)
        rw [mul_one]
      rw [hmul, map_smul, ← hb]
      exact stage_action_zero Q i j X B
  · rintro ⟨j, B, hB, h⟩
    letI : IsSimpleModule (Limit N) (Representation Q) :=
      isSimpleModule_iff_isCoatom.2 (relations_coatom Q)
    let b := (relations Q).mkQ (incl N j B)
    let f := LinearMap.toSpanSingleton (Limit N) (Representation Q) b
    have hb : b ≠ 0 := fun hz =>
      hB ((incl_mem_relations Q j B).1 ((Submodule.Quotient.mk_eq_zero (relations Q)).1 hz))
    have hf : f.ker = relations P := by
      apply SetLike.ext
      intro a
      obtain ⟨i, X, rfl⟩ := incl_exists a
      change incl N i X • b = 0 ↔ incl N i X ∈ relations P
      exact (stage_action_zero Q i j X B).trans
        ((h i X).symm.trans (incl_mem_relations P i X).symm)
    change Nonempty (((Limit N) ⧸ (relations P)) ≃ₗ[Limit N] Representation Q)
    rw [← hf]
    exact ⟨f.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective (Limit N) hb)⟩

theorem OMA.solution : type_of% @OMA.S_mo_142413.main := by
  intro N _
  refine ⟨?_, same_representation⟩
  intro M _ _
  constructor
  · intro h
    obtain ⟨I, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 h
    have hI : IsCoatom I := isSimpleModule_iff_isCoatom.1 (e.isSimpleModule_iff.1 h)
    obtain ⟨P, hP⟩ := code_of_coatom I hI
    refine ⟨P, ?_⟩
    change Nonempty (M ≃ₗ[Limit N] (Limit N ⧸ relations P))
    rw [hP]
    exact ⟨e⟩
  · rintro ⟨P, ⟨e⟩⟩
    exact e.isSimpleModule_iff.2 (isSimpleModule_iff_isCoatom.2 (relations_coatom P))
