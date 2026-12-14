import OMAStatements.S_mo_273661

/-
Crux: For every m : ℕ and d : Fin m → ℕ, let
  A : MvPolynomial (Vars d) ℚ →ₐ[ℚ] MvPolynomial (Vars d) ℚ := MvPolynomial.aeval (elem d).
Then (∀ p q : MvPolynomial (Vars d) ℚ, A p = A q → p = q) and
  ∀ p : MvPolynomial (Vars d) ℚ,
    (∃ q : MvPolynomial (Vars d) ℚ, A q = p) ↔
      ∀ e : Equiv.Perm (Vars d), (∀ i : Vars d, (e i).1 = i.1) → MvPolynomial.rename e p = p.
-/

open OMA.S_mo_273661 MvPolynomial
open scoped BigOperators

noncomputable section

private def blockSplit {m : ℕ} (d : Fin (m + 1) → ℕ) :
    Fin (d 0) ⊕ Vars (d ∘ Fin.succ) ≃ Vars d where
  toFun := Sum.elim (fun i => ⟨0, i⟩) (fun i => ⟨i.1.succ, i.2⟩)
  invFun x := Fin.cases (motive := fun b => Fin (d b) → _) Sum.inl
    (fun b i => Sum.inr ⟨b, i⟩) x.1 x.2
  left_inv := by
    rintro (i | ⟨b, i⟩)
    · exact congrFun (Fin.cases_zero ..) i
    · simp [Fin.cases_succ]
  right_inv := by
    rintro ⟨b, i⟩
    induction b using Fin.cases with
    | zero => simp [Fin.cases_zero]
    | succ b => simp [Fin.cases_succ]

private def iterBlocks {m : ℕ} (d : Fin (m + 1) → ℕ) :
    MvPolynomial (Vars d) ℚ ≃ₐ[ℚ] MvPolynomial (Fin (d 0)) (MvPolynomial (Vars (d ∘ Fin.succ)) ℚ) :=
  (renameEquiv ℚ (blockSplit d).symm).trans (sumAlgEquiv _ _ _)

@[simp] private lemma iterBlocks_head {m : ℕ} (d : Fin (m + 1) → ℕ) (i : Fin (d 0)) :
    iterBlocks d (X ⟨0, i⟩) = X i := by
  change iterBlocks d (X (blockSplit d (.inl i))) = X i
  simp [iterBlocks]

@[simp] private lemma iterBlocks_tail {m : ℕ} (d : Fin (m + 1) → ℕ) (i : Vars (d ∘ Fin.succ)) :
    iterBlocks d (X ⟨i.1.succ, i.2⟩) = C (X i) := by
  change iterBlocks d (X (blockSplit d (.inr i))) = C (X i)
  simp [iterBlocks]

private def headEval (n : ℕ) (B : Type*) [CommRing B] :
    MvPolynomial (Fin n) B →ₐ[B] MvPolynomial (Fin n) B :=
  aeval fun i : Fin n => esymm (Fin n) B (i.val + 1)

private lemma headEval_injective (n : ℕ) (B : Type*) [CommRing B] :
    Function.Injective (headEval n B) := by
  intro p q hpq
  apply (esymmAlgEquiv (Fin n) B (Fintype.card_fin n)).injective
  apply Subtype.ext
  simpa only [esymmAlgEquiv_apply, esymmAlgHom_apply, headEval] using hpq

private lemma headEval_range {n : ℕ} {B : Type*} [CommRing B]
    {p : MvPolynomial (Fin n) B} (hp : p.IsSymmetric) :
    ∃ q, headEval n B q = p := by
  obtain ⟨q, hq⟩ := (esymmAlgEquiv (Fin n) B (Fintype.card_fin n)).surjective
    (⟨p, hp⟩ : symmetricSubalgebra (Fin n) B)
  refine ⟨q, ?_⟩
  simpa only [esymmAlgEquiv_apply, esymmAlgHom_apply, headEval] using congrArg Subtype.val hq

private lemma headEval_map {n : ℕ} {B : Type*} [CommRing B] [Algebra ℚ B]
    (f : B →ₐ[ℚ] B) (p : MvPolynomial (Fin n) B) :
    mapAlgHom f (headEval n B p) = headEval n B (mapAlgHom f p) := by
  let g := (headEval n B).restrictScalars ℚ
  have he : (mapAlgHom f).comp g = g.comp (mapAlgHom f) := by
    apply MvPolynomial.algHom_ext'
    · ext1 b
      change mapAlgHom f (headEval n B (C b)) = headEval n B (mapAlgHom f (C b))
      simp [headEval, mapAlgHom_apply, algebraMap_eq]
    · intro i
      change mapAlgHom f (headEval n B (X i)) = headEval n B (mapAlgHom f (X i))
      simp [headEval, mapAlgHom_apply, map_esymm]
  exact DFunLike.congr_fun he p

private def iterAction {m : ℕ} (d : Fin (m + 1) → ℕ)
    (a : Equiv.Perm (Fin (d 0))) (b : Equiv.Perm (Vars (d ∘ Fin.succ))) :
    Equiv.Perm (Vars d) :=
  (blockSplit d).symm.trans ((Equiv.sumCongr a b).trans (blockSplit d))

private lemma iterAction_fst {m : ℕ} (d : Fin (m + 1) → ℕ)
    (a : Equiv.Perm (Fin (d 0))) (b : Equiv.Perm (Vars (d ∘ Fin.succ)))
    (hb : ∀ i, (b i).1 = i.1) (x : Vars d) : (iterAction d a b x).1 = x.1 := by
  obtain ⟨i, rfl⟩ := (blockSplit d).surjective x
  rcases i with (i | i)
  · simp [iterAction]
    rfl
  · simp [iterAction]
    exact congrArg Fin.succ (hb i)

private lemma iterBlocks_action {m : ℕ} (d : Fin (m + 1) → ℕ)
    (a : Equiv.Perm (Fin (d 0))) (b : Equiv.Perm (Vars (d ∘ Fin.succ)))
    (p : MvPolynomial (Vars d) ℚ) :
    iterBlocks d (rename (iterAction d a b) p) =
      mapAlgHom (rename b) (rename a (iterBlocks d p)) := by
  let g := (rename (R := MvPolynomial (Vars (d ∘ Fin.succ)) ℚ) a).restrictScalars ℚ
  have he : (iterBlocks d).toAlgHom.comp (rename (iterAction d a b)) =
      (mapAlgHom (rename b)).comp (g.comp (iterBlocks d).toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro x
    obtain ⟨i, rfl⟩ := (blockSplit d).surjective x
    rcases i with (i | i)
    · change iterBlocks d (rename (iterAction d a b) (X (blockSplit d (.inl i)))) =
        mapAlgHom (rename b) (rename a (iterBlocks d (X ⟨0, i⟩)))
      simp only [rename_X, iterAction, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inl]
      change iterBlocks d (X ⟨0, a i⟩) = mapAlgHom (rename b) (rename a (iterBlocks d (X ⟨0, i⟩)))
      simp [mapAlgHom_apply]
    · change iterBlocks d (rename (iterAction d a b) (X (blockSplit d (.inr i)))) =
        mapAlgHom (rename b) (rename a (iterBlocks d (X ⟨i.1.succ, i.2⟩)))
      simp only [rename_X, iterAction, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inr]
      change iterBlocks d (X ⟨(b i).1.succ, (b i).2⟩) =
        mapAlgHom (rename b) (rename a (iterBlocks d (X ⟨i.1.succ, i.2⟩)))
      simp [mapAlgHom_apply]
  exact DFunLike.congr_fun he p

private lemma iterBlocks_elem_head {m : ℕ} (d : Fin (m + 1) → ℕ) (i : Fin (d 0)) :
    iterBlocks d (elem d ⟨0, i⟩) = esymm (Fin (d 0)) (MvPolynomial (Vars (d ∘ Fin.succ)) ℚ)
      (i.val + 1) := by
  change ((iterBlocks d).toAlgHom.comp (rename (fun j : Fin (d 0) => ⟨0, j⟩)))
    (esymm (Fin (d 0)) ℚ (i.val + 1)) = _
  have he : (iterBlocks d).toAlgHom.comp (rename (fun j : Fin (d 0) => ⟨0, j⟩)) =
      mapAlgHom (Algebra.ofId ℚ (MvPolynomial (Vars (d ∘ Fin.succ)) ℚ)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [mapAlgHom_apply]
  rw [he, mapAlgHom_apply, map_esymm]

private lemma iterBlocks_elem_tail {m : ℕ} (d : Fin (m + 1) → ℕ)
    (i : Vars (d ∘ Fin.succ)) :
    iterBlocks d (elem d ⟨i.1.succ, i.2⟩) = C (elem (d ∘ Fin.succ) i) := by
  let B := MvPolynomial (Vars (d ∘ Fin.succ)) ℚ
  let D := MvPolynomial (Fin (d 0)) B
  change ((iterBlocks d).toAlgHom.comp (rename (fun j : Fin (d i.1.succ) => ⟨i.1.succ, j⟩)))
    (esymm (Fin (d i.1.succ)) ℚ (i.2.val + 1)) = _
  have he : (iterBlocks d).toAlgHom.comp (rename (fun j : Fin (d i.1.succ) => ⟨i.1.succ, j⟩)) =
      (IsScalarTower.toAlgHom ℚ B D).comp
        (rename (fun j : Fin (d i.1.succ) => ⟨i.1, j⟩)) := by
    apply MvPolynomial.algHom_ext
    intro j
    change iterBlocks d (rename _ (X j)) = C (rename _ (X j))
    simpa only [rename_X] using iterBlocks_tail d ⟨i.1, j⟩
  rw [he]
  rfl

private lemma iterBlocks_eval {m : ℕ} (d : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Vars d) ℚ) :
    iterBlocks d (aeval (R := ℚ) (elem d) p) =
      headEval (d 0) (MvPolynomial (Vars (d ∘ Fin.succ)) ℚ)
        (mapAlgHom (aeval (R := ℚ) (elem (d ∘ Fin.succ))) (iterBlocks d p)) := by
  let g := (headEval (d 0) (MvPolynomial (Vars (d ∘ Fin.succ)) ℚ)).restrictScalars ℚ
  have he : (iterBlocks d).toAlgHom.comp (aeval (R := ℚ) (elem d)) =
      g.comp ((mapAlgHom (aeval (R := ℚ) (elem (d ∘ Fin.succ)))).comp (iterBlocks d).toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro x
    obtain ⟨i, rfl⟩ := (blockSplit d).surjective x
    rcases i with (i | i)
    · change iterBlocks d (aeval (R := ℚ) (elem d) (X ⟨0, i⟩)) =
        headEval _ _ (mapAlgHom (aeval (R := ℚ) (elem (d ∘ Fin.succ))) (iterBlocks d (X ⟨0, i⟩)))
      simp [headEval, mapAlgHom_apply, iterBlocks_elem_head]
    · change iterBlocks d (aeval (R := ℚ) (elem d) (X ⟨i.1.succ, i.2⟩)) =
        headEval _ _ (mapAlgHom (aeval (R := ℚ) (elem (d ∘ Fin.succ))) (iterBlocks d (X ⟨i.1.succ, i.2⟩)))
      simp [headEval, mapAlgHom_apply, algebraMap_eq, iterBlocks_elem_tail]
  exact DFunLike.congr_fun he p

private lemma elem_fixed {m : ℕ} (d : Fin m → ℕ) (i : Vars d)
    (e : Equiv.Perm (Vars d)) (he : ∀ j, (e j).1 = j.1) :
    rename e (elem d i) = elem d i := by
  let b := i.1
  let u : Fin (d b) → Vars d := fun j => ⟨b, j⟩
  have he' (j : Vars d) : (e.symm j).1 = j.1 := by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm j)).symm
  let v (f : Vars d → Vars d) (hf : ∀ j, (f j).1 = j.1) (j : Fin (d b)) : Fin (d b) :=
    (congrArg d (hf (u j))) ▸ (f (u j)).2
  have v_spec (f : Vars d → Vars d) (hf : ∀ j, (f j).1 = j.1) (j : Fin (d b)) :
      u (v f hf j) = f (u j) := by
    refine Sigma.ext (x := u (v f hf j)) (hf (u j)).symm ?_
    exact eqRec_heq (congrArg d (hf (u j))) (f (u j)).2
  let g : Equiv.Perm (Fin (d b)) :=
    { toFun := v e he
      invFun := v e.symm he'
      left_inv := fun j => by
        have hu : Function.Injective u := fun x y h => by simpa [u] using h
        apply hu
        rw [v_spec e.symm he', v_spec e he, Equiv.symm_apply_apply]
      right_inv := fun j => by
        have hu : Function.Injective u := fun x y h => by simpa [u] using h
        apply hu
        rw [v_spec e he, v_spec e.symm he', Equiv.apply_symm_apply] }
  change rename e (rename u (esymm _ ℚ _)) = rename u (esymm _ ℚ _)
  rw [rename_rename, show (e : Vars d → Vars d) ∘ u = u ∘ g from
    funext (fun j => (v_spec e he j).symm), ← rename_rename]
  rw [esymm_isSymmetric _ _ _ g]

private lemma block_crux (m : ℕ) (d : Fin m → ℕ) :
    Function.Injective (aeval (R := ℚ) (elem d)) ∧
      ∀ p : MvPolynomial (Vars d) ℚ, p ∈ Set.range (aeval (R := ℚ) (elem d)) ↔
        ∀ e : Equiv.Perm (Vars d), (∀ i, (e i).1 = i.1) → rename e p = p := by
  have forward {k : ℕ} (a : Fin k → ℕ) (p : MvPolynomial (Vars a) ℚ) :
      p ∈ Set.range (aeval (R := ℚ) (elem a)) →
        ∀ e : Equiv.Perm (Vars a), (∀ i, (e i).1 = i.1) → rename e p = p := by
    rintro ⟨q, rfl⟩ e he
    have h : (rename e).comp (aeval (R := ℚ) (elem a)) = aeval (R := ℚ) (elem a) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [elem_fixed a i e he]
    exact DFunLike.congr_fun h q
  induction m with
  | zero =>
    have hid : aeval (R := ℚ) (elem d) = AlgHom.id ℚ (MvPolynomial (Vars d) ℚ) := by
      apply MvPolynomial.algHom_ext
      exact fun i => Fin.elim0 i.1
    rw [hid]
    exact ⟨fun _ _ h => h, fun p => ⟨by simpa only [← hid] using forward d p,
      fun _ => ⟨p, rfl⟩⟩⟩
  | succ m ih =>
    let t := d ∘ Fin.succ
    obtain ⟨hi, hr⟩ := ih t
    refine ⟨?_, fun p => ⟨forward d p, ?_⟩⟩
    · intro p q hpq
      apply (iterBlocks d).injective
      apply map_injective (f := (aeval (R := ℚ) (elem t)).toRingHom) hi
      apply headEval_injective (d 0)
      change headEval (d 0) _ (mapAlgHom (aeval (R := ℚ) (elem (d ∘ Fin.succ))) (iterBlocks d p)) =
        headEval (d 0) _ (mapAlgHom (aeval (R := ℚ) (elem (d ∘ Fin.succ))) (iterBlocks d q))
      rw [← iterBlocks_eval, ← iterBlocks_eval, hpq]
    · intro hp
      have hs : (iterBlocks d p).IsSymmetric := by
        intro a
        have ha := congrArg (iterBlocks d)
          (hp (iterAction d a (Equiv.refl _)) (iterAction_fst d a _ (fun _ => rfl)))
        simpa [iterBlocks_action, mapAlgHom_apply, rename_id] using ha
      obtain ⟨q, hq⟩ := headEval_range hs
      have hcoeff (l : Fin (d 0) →₀ ℕ) : coeff l q ∈ Set.range (aeval (R := ℚ) (elem t)) := by
        apply (hr _).mpr
        intro e he
        have ha := congrArg (iterBlocks d)
          (hp (iterAction d (Equiv.refl _) e) (iterAction_fst d _ e he))
        have hq' : mapAlgHom (rename e) q = q := by
          apply headEval_injective (d 0)
          rw [← headEval_map, hq]
          simpa [iterBlocks_action, rename_id] using ha
        simpa [mapAlgHom_apply, coeff_map] using congrArg (coeff l) hq'
      have hmem : q ∈ Set.range (map (σ := Fin (d 0)) (aeval (R := ℚ) (elem t)).toRingHom) := by
        apply mem_range_map_iff_coeffs_subset.mpr
        intro z hz
        obtain ⟨l, _, rfl⟩ := mem_coeffs_iff.mp hz
        exact hcoeff l
      obtain ⟨u, hu⟩ := hmem
      refine ⟨(iterBlocks d).symm u, (iterBlocks d).injective ?_⟩
      rw [iterBlocks_eval, AlgEquiv.apply_symm_apply]
      exact (congrArg (headEval (d 0) _) hu).trans hq

private lemma factor_coeff_zero {R : Type*} [CommRing R] {r : ℕ} (c : Fin r → R) :
    (factor c).coeff 0 = 1 := by
  simp [factor, Polynomial.coeff_monomial]

private lemma factor_coeff_succ {R : Type*} [CommRing R] {r : ℕ} (c : Fin r → R) (j : ℕ) :
    (factor c).coeff (j + 1) = if h : j < r then c ⟨j, h⟩ else 0 := by
  classical
  simp only [factor, Polynomial.coeff_add, Polynomial.coeff_one, Nat.add_one_ne_zero,
    if_false, zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.add_right_cancel_iff]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin r)]
    · simp
    · intro i hi hne
      exact if_neg (fun h => hne (Fin.ext h))
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have hi : (i : ℕ) ≠ j := fun h => hj (h ▸ i.isLt)
    simp [hi]

private lemma map_factor {A R : Type*} [CommRing A] [CommRing R]
    (f : A →+* R) {r : ℕ} (c : Fin r → A) :
    Polynomial.map f (factor c) = factor (fun i => f (c i)) := by
  change Polynomial.mapRingHom f (factor c) = _
  rw [factor, factor, map_add, map_one, map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => Polynomial.map_monomial f)

private lemma coeff_prod_linear {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (x : ι → R) (n : ℕ) :
    PowerSeries.coeff n (∏ i, (1 + PowerSeries.monomial 1 (x i))) =
      ∑ t ∈ Finset.univ.powersetCard n, ∏ i ∈ t, x i := by
  rw [Finset.prod_one_add, map_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  rw [PowerSeries.prod_monomial]
  simp [PowerSeries.coeff_monomial, eq_comm]

private lemma elem_factor_series {m : ℕ} (d : Fin m → ℕ) (b : Fin m) :
    (↑(factor (fun i : Fin (d b) => elem d ⟨b, i⟩)) :
      PowerSeries (MvPolynomial (Vars d) ℚ)) =
    ∏ i : Fin (d b), (1 + PowerSeries.monomial 1 (X (⟨b, i⟩ : Vars d))) := by
  classical
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, coeff_prod_linear]
  cases n with
  | zero => simp [factor_coeff_zero, Finset.powersetCard_zero]
  | succ j =>
    rw [factor_coeff_succ]
    split_ifs with hj
    · simp [elem, esymm, map_sum, map_prod]
    · have h : (Finset.univ : Finset (Fin (d b))).powersetCard (j + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp; omega)
      rw [h, Finset.sum_empty]

private def geom {R : Type*} [CommRing R] (x : R) : PowerSeries R :=
  PowerSeries.mk fun n => (-x) ^ n

private lemma linear_mul_geom {R : Type*} [CommRing R] (x : R) :
    (1 + PowerSeries.monomial 1 x) * geom x = 1 := by
  have hm : PowerSeries.monomial 1 x = PowerSeries.C x * PowerSeries.X := by
    apply PowerSeries.ext
    intro n
    simp [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_ite]
  rw [hm, add_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [geom, PowerSeries.coeff_C_mul]
  | succ n =>
    simp [geom, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one, pow_succ]
    ring

private lemma geom_product {σ : Type*} [Fintype σ] [DecidableEq σ] :
    (∏ i : σ, geom (X i : MvPolynomial σ ℚ)) =
      PowerSeries.mk (fun n => (-1) ^ n * hsymm σ ℚ n) := by
  classical
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_prod, PowerSeries.coeff_mk]
  simp only [geom, PowerSeries.coeff_mk]
  have hf (l : σ →₀ ℕ) (hl : l ∈ Finset.finsuppAntidiag Finset.univ n) :
      ∏ i : σ, (-1 : MvPolynomial σ ℚ) ^ l i = (-1) ^ n := by
    rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_finsuppAntidiag.mp hl).1]
  calc
    _ = ∑ l ∈ Finset.finsuppAntidiag Finset.univ n,
        (-1 : MvPolynomial σ ℚ) ^ n * ∏ i : σ, X i ^ l i :=
      Finset.sum_congr rfl (fun l hl => by
        simp_rw [← neg_one_mul (X _ : MvPolynomial σ ℚ), mul_pow]
        rw [Finset.prod_mul_distrib, hf l hl])
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      unfold hsymm
      let e : {l // l ∈ Finset.finsuppAntidiag (Finset.univ : Finset σ) n} ≃ Sym σ n :=
        (Equiv.subtypeEquivRight (fun l => by
          rw [Finset.mem_finsuppAntidiag']
          simp [Function.id_def])).trans (Sym.equivNatSum σ n).symm
      rw [← Finset.sum_attach]
      apply Fintype.sum_equiv e
      intro l
      change (∏ i : σ, X i ^ (l : σ →₀ ℕ) i) = ((Finsupp.toMultiset l.1).map X).prod
      rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
      rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun a k l => pow_add a k l)]
      exact (Finsupp.prod_fintype _ _ (fun _ => pow_zero _)).symm

private lemma raw_inverse {m : ℕ} (d : Fin m → ℕ) :
    (∏ b : Fin m, (↑(factor (fun i : Fin (d b) => elem d ⟨b, i⟩)) :
      PowerSeries (MvPolynomial (Vars d) ℚ))) *
      PowerSeries.mk (fun n => (-1) ^ n * hsymm (Vars d) ℚ n) = 1 := by
  classical
  simp_rw [elem_factor_series]
  have hu : (Finset.univ : Finset (Fin m)).sigma (fun b => (Finset.univ : Finset (Fin (d b)))) =
      (Finset.univ : Finset (Vars d)) := by ext; simp
  rw [Finset.prod_sigma', hu, ← geom_product, ← Finset.prod_mul_distrib]
  simp [linear_mul_geom]

private def blockGen {m : ℕ} (d : Fin m → ℕ) (i : Vars d) : blockSymmetric d :=
  ⟨elem d i, Algebra.subset_adjoin (Set.mem_range_self i)⟩

private def blockSeries {m : ℕ} {d : Fin m → ℕ} {R : Type*} [CommRing R]
    (x : Vars d → R) : PowerSeries R :=
  ∏ b : Fin m, (↑(factor (fun i : Fin (d b) => x ⟨b, i⟩)) : PowerSeries R)

private lemma map_series_factor {A R : Type*} [CommRing A] [CommRing R]
    (f : A →+* R) {r : ℕ} (c : Fin r → A) :
    PowerSeries.map f (↑(factor c)) = (↑(factor (fun i => f (c i))) : PowerSeries R) := by
  rw [← Polynomial.polynomial_map_coe, map_factor]

private lemma map_blockSeries {m : ℕ} {d : Fin m → ℕ} {A R : Type*} [CommRing A] [CommRing R]
    (f : A →+* R) (x : Vars d → A) :
    PowerSeries.map f (blockSeries x) = blockSeries (fun i => f (x i)) := by
  simp only [blockSeries, map_prod, map_series_factor]

private lemma blockSeries_inverse {m : ℕ} (d : Fin m → ℕ) (h : ℕ → blockSymmetric d)
    (hh : ∀ j, (h j : MvPolynomial (Vars d) ℚ) = hsymm (Vars d) ℚ j) :
    blockSeries (blockGen d) * PowerSeries.mk (fun n => (-1) ^ n * h n) = 1 := by
  let f := (blockSymmetric d).val.toRingHom
  apply PowerSeries.map_injective f Subtype.val_injective
  rw [map_mul, map_blockSeries, map_one]
  have he : PowerSeries.map f (PowerSeries.mk (fun n => (-1) ^ n * h n)) =
      PowerSeries.mk (fun n => (-1) ^ n * hsymm (Vars d) ℚ n) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      map_mul, map_pow, map_neg, map_one]
    rw [show f (h n) = hsymm (Vars d) ℚ n from hh n]
  rw [he]
  exact raw_inverse d

private lemma relations_iff_series {m r : ℕ} {d : Fin m → ℕ}
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : Full d r →ₐ[ℚ] R) :
    (∀ a ∈ relationsA d r, f a = 0) ↔
      blockSeries (fun i : Vars d => f (X (.inl i))) *
        (↑(factor (fun i : Fin r => f (X (.inr i)))) : PowerSeries R) = 1 := by
  let p : Polynomial (Full d r) :=
    ∏ b : Fin m, factor (fun i : Fin (d b) => X (.inl ⟨b, i⟩))
  let q : Polynomial (Full d r) := factor (fun i : Fin r => X (.inr i))
  have hm : PowerSeries.map f.toRingHom (↑(p * q)) =
      blockSeries (fun i : Vars d => f (X (.inl i))) *
        (↑(factor (fun i : Fin r => f (X (.inr i)))) : PowerSeries R) := by
    rw [Polynomial.coe_mul, map_mul]
    have hp : (↑p : PowerSeries (Full d r)) = blockSeries (fun i : Vars d => X (.inl i)) := by
      simpa only [Polynomial.coeToPowerSeries.ringHom_apply, blockSeries] using
        (map_prod (Polynomial.coeToPowerSeries.ringHom (R := Full d r))
          (fun b : Fin m => factor (fun i : Fin (d b) =>
            (X (.inl ⟨b, i⟩) : Full d r))) Finset.univ)
    simp only [hp, q, map_blockSeries, map_series_factor] <;> rfl
  change (relationsA d r ≤ RingHom.ker f.toRingHom) ↔ _
  change Ideal.span (Set.range (fun j : ℕ => (p * q).coeff (j + 1))) ≤ _ ↔ _
  rw [Ideal.span_le, Set.range_subset_iff]
  constructor
  · intro h
    ext n
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, blockSeries, map_mul, map_prod,
        Polynomial.constantCoeff_coe, factor_coeff_zero, Finset.prod_const_one, one_mul, map_one]
    | succ j =>
      rw [← hm, PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero j)]
      exact h j
  · intro h j
    have hc := congrArg (PowerSeries.coeff (j + 1)) (hm.trans h)
    change f.toRingHom ((p * q).coeff (j + 1)) = 0
    simpa only [PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_one,
      Nat.add_one_ne_zero, if_false] using hc

private lemma factor_eq_series {R : Type*} [CommRing R] {r : ℕ}
    (c : Fin r → R) (S : PowerSeries R) :
    (↑(factor c) : PowerSeries R) = S ↔
      PowerSeries.coeff 0 S = 1 ∧
      (∀ i : Fin r, c i = PowerSeries.coeff (i.val + 1) S) ∧
      (∀ j : ℕ, PowerSeries.coeff (r + j + 1) S = 0) := by
  constructor
  · rintro rfl
    simp only [Polynomial.coeff_coe, factor_coeff_zero, true_and]
    constructor
    · intro i
      rw [factor_coeff_succ, dif_pos i.isLt]
    · intro j
      rw [factor_coeff_succ, dif_neg (by omega)]
  · rintro ⟨h0, hlo, hhi⟩
    ext n
    cases n with
    | zero => simpa only [Polynomial.coeff_coe, factor_coeff_zero] using h0.symm
    | succ k =>
      rw [Polynomial.coeff_coe, factor_coeff_succ]
      split_ifs with hk
      · exact hlo ⟨k, hk⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
        exact (hhi j).symm

set_option maxHeartbeats 800000 in
private lemma quotient_presentation {m : ℕ} (d : Fin m → ℕ) (r : ℕ)
    (E : MvPolynomial (Vars d) ℚ ≃ₐ[ℚ] blockSymmetric d)
    (hE : ∀ i, E (X i) = blockGen d i)
    (h : ℕ → blockSymmetric d)
    (hh : ∀ j, (h j : MvPolynomial (Vars d) ℚ) = hsymm (Vars d) ℚ j) :
    let J : Ideal (blockSymmetric d) := Ideal.span (Set.range fun j : ℕ => h (r + j + 1))
    ∃ f : (Full d r ⧸ relationsA d r) ≃ₐ[ℚ] (blockSymmetric d ⧸ J),
      (∀ i : Vars d, f (Ideal.Quotient.mk _ (X (.inl i))) =
        Ideal.Quotient.mk J (blockGen d i)) ∧
      (∀ i : Fin r, f (Ideal.Quotient.mk _ (X (.inr i))) =
        Ideal.Quotient.mk J ((-1) ^ (i.val + 1) * h (i.val + 1))) := by
  classical
  intro J
  let I := relationsA d r
  let B := blockSymmetric d
  let mkA : Full d r →ₐ[ℚ] Full d r ⧸ I := Ideal.Quotient.mkₐ ℚ I
  let mkB : B →ₐ[ℚ] B ⧸ J := Ideal.Quotient.mkₐ ℚ J
  let s : ℕ → B := fun n => (-1) ^ n * h n
  let H : PowerSeries B := PowerSeries.mk s
  have h0 : s 0 = 1 := by
    apply Subtype.ext
    simpa [s, hh, hsymm_zero]
  have hInv (R : Type) [CommRing R] (g : B →+* R) :
      blockSeries (fun i => g (blockGen d i)) * PowerSeries.map g H = 1 := by
    simpa only [map_mul, map_blockSeries, map_one] using
      congrArg (PowerSeries.map g) (blockSeries_inverse d h hh)
  have coeffH (R : Type) [CommRing R] (g : B →+* R) (n : ℕ) :
      PowerSeries.coeff n (PowerSeries.map g H) = g (s n) := by
    rw [PowerSeries.coeff_map]
    change g (PowerSeries.coeff n (PowerSeries.mk s)) = g (s n)
    rw [PowerSeries.coeff_mk]
  let u : Full d r →ₐ[ℚ] B ⧸ J :=
    aeval (Sum.elim (fun i => mkB (blockGen d i)) (fun i : Fin r => mkB (s (i.val + 1))))
  have uL (i : Vars d) : u (X (.inl i)) = mkB (blockGen d i) := by simp [u]
  have uR (i : Fin r) : u (X (.inr i)) = mkB (s (i.val + 1)) := by simp [u]
  have mkB_tail (j : ℕ) : mkB (h (r + j + 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_range_self (f := fun j => h (r + j + 1)))
  have hu : ∀ a ∈ I, u a = 0 := by
    refine (relations_iff_series (d := d) (r := r) (R := B ⧸ J) u).mpr ?_
    simp only [uL, uR]
    have hQ : (↑(factor (fun i : Fin r => mkB (s (i.val + 1)))) : PowerSeries (B ⧸ J)) =
        PowerSeries.map mkB.toRingHom H := by
      apply (factor_eq_series _ _).mpr
      simp only [coeffH, AlgHom.coe_toRingHom]
      refine ⟨by simp [h0], fun _ => rfl, fun j => ?_⟩
      change mkB ((-1) ^ (r + j + 1) * h (r + j + 1)) = 0
      rw [map_mul, mkB_tail, mul_zero]
    rw [hQ]
    have hinv := hInv (B ⧸ J) mkB.toRingHom
    change blockSeries (fun i => mkB (blockGen d i)) * PowerSeries.map mkB.toRingHom H = 1 at hinv
    exact hinv
  let fw : (Full d r ⧸ I) →ₐ[ℚ] B ⧸ J := Ideal.Quotient.liftₐ I u hu
  have fw_mk (a : Full d r) : fw (mkA a) = u a :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I u hu) a
  let v : B →ₐ[ℚ] Full d r ⧸ I :=
    mkA.comp ((rename Sum.inl).comp E.symm.toAlgHom)
  have vL (i : Vars d) : v (blockGen d i) = mkA (X (.inl i)) := by
    rw [← hE]
    simp [v]
  have hQ : (↑(factor (fun i : Fin r => mkA (X (.inr i)))) : PowerSeries (Full d r ⧸ I)) =
      PowerSeries.map v.toRingHom H := by
    let P := blockSeries (fun i : Vars d => mkA (X (.inl i)))
    let Q : PowerSeries (Full d r ⧸ I) := ↑(factor (fun i : Fin r => mkA (X (.inr i))))
    let T := PowerSeries.map v.toRingHom H
    have hpq : P * Q = 1 :=
      (relations_iff_series (d := d) (r := r) (R := Full d r ⧸ I) mkA).mp (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    have hpt : P * T = 1 := by
      have hinv := hInv _ v.toRingHom
      change blockSeries (fun i => v (blockGen d i)) * T = 1 at hinv
      simpa only [vL] using hinv
    calc
      Q = Q * (P * T) := by rw [hpt, mul_one]
      _ = (P * Q) * T := by ac_rfl
      _ = T := by rw [hpq, one_mul]
  obtain ⟨_, vR, vTail⟩ := (factor_eq_series _ _).mp hQ
  simp only [coeffH] at vR vTail
  have vR' (i : Fin r) : mkA (X (.inr i)) = v (s (i.val + 1)) := vR i
  have hv : ∀ a ∈ J, v a = 0 := by
    change J ≤ RingHom.ker v.toRingHom
    change Ideal.span (Set.range (fun j : ℕ => h (r + j + 1))) ≤ _
    rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    change v (h _) = 0
    have hz := vTail j
    change v ((-1) ^ (r + j + 1) * h (r + j + 1)) = 0 at hz
    rw [map_mul, map_pow, map_neg, map_one] at hz
    exact ((isUnit_neg_one.pow (r + j + 1)).mul_right_inj).mp (hz.trans (mul_zero _).symm)
  let bw : B ⧸ J →ₐ[ℚ] Full d r ⧸ I := Ideal.Quotient.liftₐ J v hv
  have bw_mk (a : B) : bw (mkB a) = v a :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J v hv) a
  have fw_v : fw.comp v = mkB := by
    have hs : (fw.comp v).comp E.toAlgHom = mkB.comp E.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      change fw (v (E (X i))) = mkB (E (X i))
      rw [hE, vL, fw_mk, uL]
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := E.surjective a
    exact DFunLike.congr_fun hs p
  have hf : fw.comp bw = AlgHom.id ℚ (B ⧸ J) := by
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro a
    change fw (bw (mkB a)) = mkB a
    rw [bw_mk]
    exact DFunLike.congr_fun fw_v a
  have hg : bw.comp fw = AlgHom.id ℚ (Full d r ⧸ I) := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change bw (fw (mkA (X i))) = mkA (X i)
    rcases i with (i | i)
    · rw [fw_mk, uL, bw_mk, vL]
    · rw [fw_mk, uR, bw_mk, ← vR']
  refine ⟨AlgEquiv.ofAlgHom fw bw hf hg, fun i => ?_, fun i => ?_⟩
  · change fw (mkA (X (.inl i))) = mkB (blockGen d i)
    rw [fw_mk, uL]
  · change fw (mkA (X (.inr i))) = mkB (s (i.val + 1))
    rw [fw_mk, uR]

theorem OMA.solution : type_of% @OMA.S_mo_273661.main := by
  intro m r d
  obtain ⟨hInj, hRange⟩ := block_crux m d
  have hMem (p : MvPolynomial (Vars d) ℚ) :
      p ∈ blockSymmetric d ↔
        ∀ e : Equiv.Perm (Vars d), (∀ i, (e i).1 = i.1) → rename e p = p := by
    rw [blockSymmetric, Algebra.adjoin_range_eq_range_aeval]
    exact hRange p
  refine ⟨hMem, ?_⟩
  let h : ℕ → blockSymmetric d := fun j =>
    ⟨hsymm (Vars d) ℚ j, (hMem _).mpr (fun e _ => hsymm_isSymmetric _ _ j e)⟩
  have hh (j : ℕ) : (h j : MvPolynomial (Vars d) ℚ) = hsymm (Vars d) ℚ j := rfl
  let g : MvPolynomial (Vars d) ℚ →ₐ[ℚ] blockSymmetric d := aeval (blockGen d)
  have hval : (blockSymmetric d).val.comp g = aeval (elem d) := by
    apply MvPolynomial.algHom_ext
    intro i
    change ((g (X i) : blockSymmetric d) : MvPolynomial (Vars d) ℚ) = aeval (elem d) (X i)
    rw [show g (X i) = blockGen d i from aeval_X _ _, aeval_X]
    rfl
  have hval' (p : MvPolynomial (Vars d) ℚ) : (g p).val = aeval (elem d) p :=
    DFunLike.congr_fun hval p
  have hBij : Function.Bijective g := by
    constructor
    · intro p q hpq
      apply hInj
      rw [← hval', ← hval', hpq]
    · intro p
      have hp : p.val ∈ Set.range (aeval (R := ℚ) (elem d)) := by
        change p.val ∈ (aeval (R := ℚ) (elem d)).range
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact p.property
      obtain ⟨q, hq⟩ := hp
      exact ⟨q, Subtype.ext ((hval' q).trans hq)⟩
  let E := AlgEquiv.ofBijective g hBij
  have hE (i : Vars d) : E (X i) = blockGen d i := aeval_X _ _
  exact ⟨h, hh, quotient_presentation d r E hE h hh⟩
