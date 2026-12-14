import OMAStatements.S_mo_472235

namespace OMA.P_mo_472235

open CategoryTheory Limits Module

section AlgebraPrelims

private lemma x_pow_n_eq_zero (k : Type*) [Field k] (n : ℕ) :
    OMA.S_mo_472235.x k n ^ n = 0 := by
  simpa only [map_pow, AdjoinRoot.mk_X] using
    (AdjoinRoot.mk_self (f := (Polynomial.X : Polynomial k) ^ n))

private noncomputable def basisA (k : Type*) [Field k] (n : ℕ) :
    Basis (Fin n) k (OMA.S_mo_472235.A k n) :=
  (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow n)).basis.reindex
    (finCongr (Polynomial.natDegree_X_pow n))

private lemma basisA_apply (k : Type*) [Field k] (n : ℕ) (i : Fin n) :
    basisA k n i = OMA.S_mo_472235.x k n ^ (i : ℕ) := by
  dsimp [basisA]
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private lemma finite_A (k : Type*) [Field k] (n : ℕ) :
    Module.Finite k (OMA.S_mo_472235.A k n) :=
  Module.Finite.of_basis (basisA k n)

private lemma finrank_A (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k (OMA.S_mo_472235.A k n) = n := by
  rw [Module.finrank_eq_card_basis (basisA k n), Fintype.card_fin]

private noncomputable def aug (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    OMA.S_mo_472235.A k n →ₐ[k] k :=
  AdjoinRoot.liftAlgHom ((Polynomial.X : Polynomial k) ^ n) (Algebra.ofId k k) (0 : k)
    (by simp [zero_pow (show n ≠ 0 by omega)])

private lemma aug_algebraMap {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n) (c : k) :
    aug k hn (algebraMap k (OMA.S_mo_472235.A k n) c) = c :=
  (aug k hn).commutes c

private lemma aug_x {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n) :
    aug k hn (OMA.S_mo_472235.x k n) = 0 := by
  simp [aug, OMA.S_mo_472235.x]

private lemma aug_eq_repr_zero {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    (u : OMA.S_mo_472235.A k n) :
    aug k hn u = (basisA k n).repr u ⟨0, by omega⟩ := by
  have hu : u = ∑ i : Fin n, (basisA k n).repr u i • basisA k n i :=
    ((basisA k n).sum_repr u).symm
  conv_lhs => rw [hu]
  rw [map_sum, Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [basisA_apply, pow_zero, Algebra.smul_def, mul_one, aug_algebraMap]
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [basisA_apply, Algebra.smul_def, map_mul, aug_algebraMap, map_pow, aug_x,
      zero_pow hi0, mul_zero]
  · simp

private lemma repr_mul_x {k : Type*} [Field k] {n : ℕ}
    (u : OMA.S_mo_472235.A k n) (m : ℕ) (hm : m + 1 < n) :
    (basisA k n).repr (OMA.S_mo_472235.x k n * u) ⟨m + 1, hm⟩ =
      (basisA k n).repr u ⟨m, by omega⟩ := by
  have hu : u = ∑ i : Fin n, (basisA k n).repr u i • basisA k n i :=
    ((basisA k n).sum_repr u).symm
  have hxu : OMA.S_mo_472235.x k n * u =
      ∑ i : Fin n, if h : (i : ℕ) + 1 < n then
        (basisA k n).repr u i • basisA k n ⟨i + 1, h⟩
      else 0 := by
    conv_lhs => rw [hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, basisA_apply, ← pow_succ']
    by_cases hi : (i : ℕ) + 1 < n
    · rw [dif_pos hi, basisA_apply]
    · have hpow : (i : ℕ) + 1 = n := by omega
      rw [dif_neg hi, hpow, x_pow_n_eq_zero, smul_zero]
  rw [hxu, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single ⟨m, by omega⟩]
  · simp [hm]
  · intro i _ hi
    by_cases h : (i : ℕ) + 1 < n
    · rw [dif_pos h, map_smul, Basis.repr_self, Finsupp.smul_apply]
      have hi' : (i : ℕ) ≠ m := fun h0 => hi (Fin.ext h0)
      have hne : (⟨(i : ℕ) + 1, h⟩ : Fin n) ≠ ⟨m + 1, hm⟩ := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · rw [dif_neg h, map_zero, Finsupp.zero_apply]
  · simp

private lemma repr_one_mul_x {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    (u : OMA.S_mo_472235.A k n) :
    (basisA k n).repr (OMA.S_mo_472235.x k n * u) ⟨1, by omega⟩ = aug k hn u := by
  rw [repr_mul_x u 0 (by omega), aug_eq_repr_zero hn u]

private lemma repr_last_mul_x {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    (u : OMA.S_mo_472235.A k n) :
    (basisA k n).repr (OMA.S_mo_472235.x k n * u) ⟨n - 1, by omega⟩ =
      (basisA k n).repr u ⟨n - 2, by omega⟩ := by
  have h := repr_mul_x u (n - 2) (by omega)
  convert h using 2
  ext
  dsimp
  omega

private lemma mul_b_eq_smul {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    (u : OMA.S_mo_472235.A k n) :
    OMA.S_mo_472235.b k n * u = aug k hn u • OMA.S_mo_472235.b k n := by
  have hu : u = ∑ i : Fin n, (basisA k n).repr u i • basisA k n i :=
    ((basisA k n).sum_repr u).symm
  conv_lhs => rw [hu, Finset.mul_sum]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [basisA_apply, aug_eq_repr_zero hn]
  · intro i _ hi
    have hi0 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    rw [mul_smul_comm, basisA_apply]
    change (basisA k n).repr u i •
      (OMA.S_mo_472235.x k n ^ (n - 1) * OMA.S_mo_472235.x k n ^ (i : ℕ)) = 0
    rw [← pow_add, show n - 1 + (i : ℕ) = n + ((i : ℕ) - 1) by omega, pow_add,
      x_pow_n_eq_zero, zero_mul, smul_zero]
  · simp

private lemma repr_mul_b {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    (u : OMA.S_mo_472235.A k n) (i : Fin n) :
    (basisA k n).repr (OMA.S_mo_472235.b k n * u) i =
      if (i : ℕ) = n - 1 then aug k hn u else 0 := by
  rw [mul_b_eq_smul hn u, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hb : OMA.S_mo_472235.b k n = basisA k n ⟨n - 1, by omega⟩ := by
    rw [basisA_apply]
  rw [hb, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2; have := congrArg Fin.val h1; exact this.symm
  · exfalso; apply h1; ext; exact h2.symm
  · simp

private lemma repr_one_mul_b {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    (u : OMA.S_mo_472235.A k n) :
    (basisA k n).repr (OMA.S_mo_472235.b k n * u) ⟨1, by omega⟩ = 0 := by
  rw [repr_mul_b hn u ⟨1, by omega⟩]
  simp [show (1 : ℕ) ≠ n - 1 by omega]

private lemma repr_last_mul_b {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    (u : OMA.S_mo_472235.A k n) :
    (basisA k n).repr (OMA.S_mo_472235.b k n * u) ⟨n - 1, by omega⟩ = aug k hn u := by
  rw [repr_mul_b hn u ⟨n - 1, by omega⟩]
  simp

private lemma eq_zero_of_mul_x_eq_zero {k : Type*} [Field k] {n : ℕ}
    {u : OMA.S_mo_472235.A k n} (h : OMA.S_mo_472235.x k n * u = 0)
    (m : ℕ) (hm : m + 1 < n) :
    (basisA k n).repr u ⟨m, by omega⟩ = 0 := by
  rw [← repr_mul_x u m hm, h, map_zero, Finsupp.coe_zero, Pi.zero_apply]

private lemma aug_eq_zero_of_mul_x_eq_zero {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {u : OMA.S_mo_472235.A k n} (h : OMA.S_mo_472235.x k n * u = 0) :
    aug k hn u = 0 := by
  rw [aug_eq_repr_zero hn u]
  exact eq_zero_of_mul_x_eq_zero h 0 (by omega)

private lemma repr_pred_last_eq_zero_of_mul_x_eq_zero {k : Type*} [Field k] {n : ℕ}
    (hn : 3 ≤ n) {u : OMA.S_mo_472235.A k n} (h : OMA.S_mo_472235.x k n * u = 0) :
    (basisA k n).repr u ⟨n - 2, by omega⟩ = 0 :=
  eq_zero_of_mul_x_eq_zero h (n - 2) (by omega)

private lemma exists_x_mul_of_aug_eq_zero {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {u : OMA.S_mo_472235.A k n} (hu : aug k hn u = 0) :
    ∃ v, OMA.S_mo_472235.x k n * v = u := by
  refine ⟨∑ i : Fin n, if _h : 0 < (i : ℕ) then
      (basisA k n).repr u i • OMA.S_mo_472235.x k n ^ ((i : ℕ) - 1) else 0, ?_⟩
  rw [Finset.mul_sum]
  have hsum : (∑ i : Fin n, OMA.S_mo_472235.x k n *
      if _h : 0 < (i : ℕ) then
        (basisA k n).repr u i • OMA.S_mo_472235.x k n ^ ((i : ℕ) - 1) else 0) =
      ∑ i : Fin n, (basisA k n).repr u i • basisA k n i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < (i : ℕ)
    · rw [dif_pos hi, mul_smul_comm, ← pow_succ', show (i : ℕ) - 1 + 1 = (i : ℕ) by omega,
        basisA_apply]
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [dif_neg hi, mul_zero, hi0, ← aug_eq_repr_zero hn u, hu, zero_smul]
  rw [hsum, (basisA k n).sum_repr]

end AlgebraPrelims

section Part1And2

private def restrictFinEquiv (k : Type u) [Field k] (n : ℕ) (r : ℕ) :
    (Fin r → OMA.S_mo_472235.A k n) ≃ₗ[k]
      (ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj
        (ModuleCat.of (OMA.S_mo_472235.A k n) (Fin r → OMA.S_mo_472235.A k n)) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    dsimp only [RingHom.id_apply, id_eq]
    let v' : (ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj
        (ModuleCat.of (OMA.S_mo_472235.A k n) (Fin r → OMA.S_mo_472235.A k n)) := v
    change (c • v : Fin r → OMA.S_mo_472235.A k n) = c • v'
    rw [ModuleCat.restrictScalars.smul_def (algebraMap k (OMA.S_mo_472235.A k n)) c v']
    funext i
    simp only [Pi.smul_apply, Algebra.smul_def]
    rfl

private lemma finiteDimensional_X {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) (j : ℤ) :
    FiniteDimensional k
      ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj
        ((OMA.S_mo_472235.P hn a).X j)) := by
  have hfin : Module.Finite k (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) :=
    @FiniteDimensional.finiteDimensional_pi' k _ (Fin (OMA.S_mo_472235.termRank j)) _
      (fun _ => OMA.S_mo_472235.A k n) _ _ (fun _ => finite_A k n)
  exact (Module.Finite.equiv_iff (restrictFinEquiv k n (OMA.S_mo_472235.termRank j))).mp hfin

private lemma finrank_X {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) (j : ℤ) :
    Module.finrank k
      ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj
        ((OMA.S_mo_472235.P hn a).X j)) =
      OMA.S_mo_472235.termRank j * n := by
  have : Module.Finite k (OMA.S_mo_472235.A k n) := finite_A k n
  change Module.finrank k
      ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj
        (ModuleCat.of (OMA.S_mo_472235.A k n)
          (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n))) = _
  rw [← (restrictFinEquiv k n (OMA.S_mo_472235.termRank j)).finrank_eq]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_A]

private lemma isZero_X {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) (j : ℤ)
    (hj : j < 0 ∨ 5 < j) :
    Limits.IsZero ((OMA.S_mo_472235.P hn a).X j) := by
  have hr : OMA.S_mo_472235.termRank j = 0 := by
    simp only [OMA.S_mo_472235.termRank]
    split_ifs <;> omega
  have : Subsingleton ((OMA.S_mo_472235.P hn a).X j) := by
    change Subsingleton (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n)
    rw [hr]
    infer_instance
  exact ModuleCat.isZero_of_subsingleton _

end Part1And2

section Part3Homology

private noncomputable def mulXMap (k : Type*) [Field k] (n : ℕ) :
    OMA.S_mo_472235.A k n →ₗ[k] OMA.S_mo_472235.A k n where
  toFun u := OMA.S_mo_472235.x k n * u
  map_add' u v := mul_add _ _ _
  map_smul' c u := by simp [Algebra.smul_def, mul_left_comm]

private noncomputable def mulBMap (k : Type*) [Field k] (n : ℕ) :
    OMA.S_mo_472235.A k n →ₗ[k] OMA.S_mo_472235.A k n where
  toFun u := OMA.S_mo_472235.b k n * u
  map_add' u v := mul_add _ _ _
  map_smul' c u := by simp [Algebra.smul_def, mul_left_comm]

private lemma range_mulXMap (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    LinearMap.range (mulXMap k n) = LinearMap.ker (aug k hn).toLinearMap := by
  ext u
  simp only [LinearMap.mem_range, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  constructor
  · rintro ⟨v, rfl⟩
    change aug k hn (OMA.S_mo_472235.x k n * v) = 0
    rw [map_mul, aug_x, zero_mul]
  · intro hu
    exact exists_x_mul_of_aug_eq_zero hn hu

private lemma finrank_range_mulXMap (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank k (LinearMap.range (mulXMap k n)) = n - 1 := by
  rw [range_mulXMap k hn]
  have : FiniteDimensional k (OMA.S_mo_472235.A k n) := finite_A k n
  have hrk := LinearMap.finrank_range_add_finrank_ker (aug k hn).toLinearMap
  have hrange : LinearMap.range (aug k hn).toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨algebraMap k (OMA.S_mo_472235.A k n) c, aug_algebraMap hn c⟩
  rw [hrange, finrank_top, Module.finrank_self, finrank_A] at hrk
  omega

private lemma range_mulBMap (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    LinearMap.range (mulBMap k n) = Submodule.span k {OMA.S_mo_472235.b k n} := by
  ext u
  simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨aug k hn v, (mul_b_eq_smul hn v).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨algebraMap k (OMA.S_mo_472235.A k n) c, ?_⟩
    change OMA.S_mo_472235.b k n * algebraMap k (OMA.S_mo_472235.A k n) c =
      c • OMA.S_mo_472235.b k n
    rw [mul_comm, Algebra.smul_def]

private lemma finrank_range_mulBMap (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank k (LinearMap.range (mulBMap k n)) = 1 := by
  rw [range_mulBMap k hn]
  have hb : OMA.S_mo_472235.b k n ≠ 0 := by
    have h := (basisA k n).ne_zero ⟨n - 1, by omega⟩
    rwa [basisA_apply] at h
  exact finrank_span_singleton hb

private lemma finrank_homology_add_ranges {k : Type u} [Field k] {n : ℕ}
    (S : ShortComplex (ModuleCat.{u} (OMA.S_mo_472235.A k n)))
    [FiniteDimensional k ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj S.X₁)]
    [FiniteDimensional k ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj S.X₂)]
    [FiniteDimensional k ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj S.X₃)] :
    Module.finrank k
        ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj S.homology) +
      Module.finrank k
        (LinearMap.range ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).map S.f).hom) +
      Module.finrank k
        (LinearMap.range ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).map S.g).hom) =
      Module.finrank k
        ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj S.X₂) := by
  let res := ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))
  have eH : res.obj S.homology ≃ₗ[k] res.obj S.moduleCatLeftHomologyData.H :=
    (res.mapIso S.moduleCatHomologyIso).toLinearEquiv
  rw [eH.finrank_eq]
  let gK : res.obj S.X₂ →ₗ[k] res.obj S.X₃ := (res.map S.g).hom
  let fK : res.obj S.X₁ →ₗ[k] res.obj S.X₂ := (res.map S.f).hom
  let K : Submodule k (res.obj S.X₂) := LinearMap.ker gK
  let φ : K →ₗ[k] res.obj S.moduleCatLeftHomologyData.H :=
    { toFun := fun v => Submodule.Quotient.mk ⟨(v.1 : S.X₂), v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => by
        let x : LinearMap.ker S.g.hom := ⟨(v.1 : S.X₂), v.2⟩
        let y : LinearMap.ker S.g.hom := ⟨((c • v).1 : S.X₂), (c • v).2⟩
        have hsm : (y : S.X₂) =
            algebraMap k (OMA.S_mo_472235.A k n) c • (x : S.X₂) :=
          ModuleCat.restrictScalars.smul_def
            (algebraMap k (OMA.S_mo_472235.A k n)) c (v.1 : res.obj S.X₂)
        have h1 : y = algebraMap k (OMA.S_mo_472235.A k n) c • x :=
          Subtype.ext hsm
        have h2 : (Submodule.Quotient.mk y : S.moduleCatLeftHomologyData.H) =
            algebraMap k (OMA.S_mo_472235.A k n) c •
              (Submodule.Quotient.mk x : S.moduleCatLeftHomologyData.H) :=
          (congrArg (Submodule.Quotient.mk : LinearMap.ker S.g.hom →
              S.moduleCatLeftHomologyData.H) h1).trans
            (Submodule.Quotient.mk_smul _ (algebraMap k (OMA.S_mo_472235.A k n) c) x)
        let q : res.obj S.moduleCatLeftHomologyData.H := Submodule.Quotient.mk x
        have h3 : c • q =
            algebraMap k (OMA.S_mo_472235.A k n) c •
              (Submodule.Quotient.mk x : S.moduleCatLeftHomologyData.H) :=
          ModuleCat.restrictScalars.smul_def
            (algebraMap k (OMA.S_mo_472235.A k n)) (M := S.moduleCatLeftHomologyData.H) c q
        exact h2.trans h3.symm }
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | H v => exact ⟨⟨v.1, v.2⟩, rfl⟩
  have hker : LinearMap.ker φ ≃ₗ[k] LinearMap.range fK := by
    refine
      { toFun := fun ⟨⟨v, hv⟩, hmem⟩ =>
          ⟨v, by
            rw [LinearMap.mem_ker] at hmem
            change (Submodule.Quotient.mk ⟨v, hv⟩ : S.moduleCatLeftHomologyData.H) = 0 at hmem
            rw [Submodule.Quotient.mk_eq_zero] at hmem
            obtain ⟨u, hu⟩ := hmem
            exact ⟨u, congrArg Subtype.val hu⟩⟩
        invFun := fun ⟨v, hv⟩ =>
          ⟨⟨v, by
            obtain ⟨u, rfl⟩ := hv
            change S.g (S.f u) = 0
            exact S.zero_apply u⟩, by
            rw [LinearMap.mem_ker]
            change (Submodule.Quotient.mk _ : S.moduleCatLeftHomologyData.H) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            obtain ⟨u, rfl⟩ := hv
            exact ⟨u, rfl⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun c ⟨⟨v, hv⟩, hmem⟩ => by
          ext
          rfl }
  have hrk1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, hker.finrank_eq] at hrk1
  have hrk2 := LinearMap.finrank_range_add_finrank_ker gK
  change Module.finrank k (LinearMap.range gK) + Module.finrank k K = _ at hrk2
  calc
    Module.finrank k (res.obj S.moduleCatLeftHomologyData.H) +
        Module.finrank k (LinearMap.range fK) + Module.finrank k (LinearMap.range gK)
      = Module.finrank k K + Module.finrank k (LinearMap.range gK) := by
          rw [hrk1]
    _ = Module.finrank k (LinearMap.range gK) + Module.finrank k K := Nat.add_comm _ _
    _ = Module.finrank k (res.obj S.X₂) := hrk2

private lemma finrank_restrict_range_matrix {k : Type u} [Field k] {n : ℕ}
    {r m : ℕ} (M : Matrix (Fin r) (Fin m) (OMA.S_mo_472235.A k n)) :
    Module.finrank k
      (LinearMap.range
        ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).map
          (ModuleCat.ofHom (X := ModuleCat.of (OMA.S_mo_472235.A k n) (Fin m → OMA.S_mo_472235.A k n))
            (Y := ModuleCat.of (OMA.S_mo_472235.A k n) (Fin r → OMA.S_mo_472235.A k n))
            (Matrix.toLin' M))).hom) =
      Module.finrank k (LinearMap.range ((Matrix.toLin' M).restrictScalars k)) := by
  let e := (LinearMap.range ((Matrix.toLin' M).restrictScalars k)).equivMapOfInjective
    (restrictFinEquiv k n r).toLinearMap (restrictFinEquiv k n r).injective
  refine (LinearEquiv.finrank_eq ?_).symm
  refine e.trans (LinearEquiv.ofEq _ _ ?_)
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_restrictScalars, ModuleCat.restrictScalars.map_apply]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨(restrictFinEquiv k n m) v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨Matrix.toLin' M ((restrictFinEquiv k n m).symm v), ⟨_, rfl⟩, rfl⟩

private lemma finrank_range_d0 {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) :
    Module.finrank k (LinearMap.range ((Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 0)).restrictScalars k)) = n - 1 := by
  let M : Matrix (Fin 2) (Fin 1) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 0
  have hM : M = !![OMA.S_mo_472235.x k n; 0] := by
    simp [M, OMA.S_mo_472235.differentialMatrix]
  change Module.finrank k (LinearMap.range ((Matrix.toLin' M).restrictScalars k)) = n - 1
  rw [hM, ← finrank_range_mulXMap k hn]
  refine LinearEquiv.finrank_eq ?_
  refine
    { toFun := fun ⟨y, hy⟩ => ⟨y 0, by
        obtain ⟨v, rfl⟩ := hy
        refine ⟨v 0, ?_⟩
        simp [mulXMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]⟩
      invFun := fun ⟨u, hu⟩ => ⟨![u, 0], by
        obtain ⟨t, rfl⟩ := hu
        refine ⟨fun _ => t, ?_⟩
        ext i
        fin_cases i <;>
          simp [mulXMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]⟩
      left_inv := fun ⟨y, hy⟩ => by
        obtain ⟨v, rfl⟩ := hy
        ext i
        fin_cases i <;>
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      right_inv := fun ⟨u, hu⟩ => by ext; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma finrank_range_d4 {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) :
    Module.finrank k (LinearMap.range ((Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 4)).restrictScalars k)) = n - 1 := by
  let M : Matrix (Fin 1) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 4
  have hM : M = !![0, OMA.S_mo_472235.x k n] := by
    simp [M, OMA.S_mo_472235.differentialMatrix]
  change Module.finrank k (LinearMap.range ((Matrix.toLin' M).restrictScalars k)) = n - 1
  rw [hM, ← finrank_range_mulXMap k hn]
  refine LinearEquiv.finrank_eq ?_
  refine
    { toFun := fun ⟨y, hy⟩ => ⟨y 0, by
        obtain ⟨v, rfl⟩ := hy
        refine ⟨v 1, ?_⟩
        simp [mulXMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]⟩
      invFun := fun ⟨u, hu⟩ => ⟨![u], by
        obtain ⟨t, rfl⟩ := hu
        refine ⟨![0, t], ?_⟩
        ext i
        fin_cases i
        simp [mulXMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]⟩
      left_inv := fun ⟨y, hy⟩ => by
        ext i
        fin_cases i
        rfl
      right_inv := fun ⟨u, hu⟩ => by ext; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma finrank_range_fin2_prod {k : Type u} [Field k] {n : ℕ}
    (M : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n))
    (S₁ S₂ : Submodule k (OMA.S_mo_472235.A k n))
    (hmem : ∀ v : Fin 2 → OMA.S_mo_472235.A k n,
      Matrix.mulVec M v 0 ∈ S₁ ∧ Matrix.mulVec M v 1 ∈ S₂)
    (hsurj : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∃ v : Fin 2 → OMA.S_mo_472235.A k n,
      Matrix.mulVec M v 0 = u₁ ∧ Matrix.mulVec M v 1 = u₂) :
    Module.finrank k (LinearMap.range ((Matrix.toLin' M).restrictScalars k)) =
      Module.finrank k S₁ + Module.finrank k S₂ := by
  have : FiniteDimensional k (OMA.S_mo_472235.A k n) := finite_A k n
  rw [← Module.finrank_prod]
  refine LinearEquiv.finrank_eq ?_
  refine
    { toFun := fun ⟨y, hy⟩ =>
        ⟨⟨y 0, by obtain ⟨v, rfl⟩ := hy; exact (hmem v).1⟩,
         ⟨y 1, by obtain ⟨v, rfl⟩ := hy; exact (hmem v).2⟩⟩
      invFun := fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ =>
        ⟨![u₁, u₂], by
          obtain ⟨v, hv₁, hv₂⟩ := hsurj u₁ hu₁ u₂ hu₂
          refine ⟨v, ?_⟩
          ext i
          fin_cases i
          · exact hv₁
          · exact hv₂⟩
      left_inv := fun ⟨y, hy⟩ => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by ext <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma finrank_range_d1 {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) :
    Module.finrank k (LinearMap.range ((Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 1)).restrictScalars k)) = n := by
  let M : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 1
  have hM : M = !![0, OMA.S_mo_472235.x k n; OMA.S_mo_472235.b k n, 0] := by
    simp [M, OMA.S_mo_472235.differentialMatrix]
  change Module.finrank k (LinearMap.range ((Matrix.toLin' M).restrictScalars k)) = n
  rw [hM]
  have h := finrank_range_fin2_prod !![0, OMA.S_mo_472235.x k n; OMA.S_mo_472235.b k n, 0]
    (LinearMap.range (mulXMap k n)) (LinearMap.range (mulBMap k n))
    (fun v => by
      simp [Matrix.mulVec, dotProduct, mulXMap, mulBMap])
    (fun u₁ hu₁ u₂ hu₂ => by
      obtain ⟨t₁, rfl⟩ := hu₁
      obtain ⟨t₂, rfl⟩ := hu₂
      refine ⟨![t₂, t₁], ?_⟩
      simp [Matrix.mulVec, dotProduct, mulXMap, mulBMap])
  rw [h, finrank_range_mulXMap k hn, finrank_range_mulBMap k hn]
  omega

private lemma finrank_range_d2 {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) :
    Module.finrank k (LinearMap.range ((Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 2)).restrictScalars k)) = 2 := by
  let M : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 2
  have hM : M = !![OMA.S_mo_472235.b k n, 0; OMA.S_mo_472235.b k n, OMA.S_mo_472235.b k n] := by
    simp [M, OMA.S_mo_472235.differentialMatrix]
  change Module.finrank k (LinearMap.range ((Matrix.toLin' M).restrictScalars k)) = 2
  rw [hM]
  have h := finrank_range_fin2_prod
    !![OMA.S_mo_472235.b k n, 0; OMA.S_mo_472235.b k n, OMA.S_mo_472235.b k n]
    (LinearMap.range (mulBMap k n)) (LinearMap.range (mulBMap k n))
    (fun v => by
      constructor
      · refine ⟨v 0, ?_⟩
        simp [Matrix.mulVec, dotProduct, mulBMap]
      · refine ⟨v 0 + v 1, ?_⟩
        simp [Matrix.mulVec, dotProduct, mulBMap, mul_add])
    (fun u₁ hu₁ u₂ hu₂ => by
      obtain ⟨t₁, rfl⟩ := hu₁
      obtain ⟨t₂, rfl⟩ := hu₂
      refine ⟨![t₁, t₂ - t₁], ?_⟩
      simp [Matrix.mulVec, dotProduct, mulBMap, mul_sub])
  rw [h, finrank_range_mulBMap k hn]

private lemma finrank_range_d3 {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) :
    Module.finrank k (LinearMap.range ((Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 3)).restrictScalars k)) = n := by
  let M : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 3
  have hM : M = !![0, OMA.S_mo_472235.x k n; OMA.S_mo_472235.b k n,
      algebraMap k (OMA.S_mo_472235.A k n) a * OMA.S_mo_472235.b k n] := by
    simp [M, OMA.S_mo_472235.differentialMatrix]
  change Module.finrank k (LinearMap.range ((Matrix.toLin' M).restrictScalars k)) = n
  rw [hM]
  have h := finrank_range_fin2_prod
    !![0, OMA.S_mo_472235.x k n; OMA.S_mo_472235.b k n,
      algebraMap k (OMA.S_mo_472235.A k n) a * OMA.S_mo_472235.b k n]
    (LinearMap.range (mulXMap k n)) (LinearMap.range (mulBMap k n))
    (fun v => by
      constructor
      · refine ⟨v 1, ?_⟩
        simp [Matrix.mulVec, dotProduct, mulXMap]
      · refine ⟨v 0 + algebraMap k (OMA.S_mo_472235.A k n) a * v 1, ?_⟩
        simp [Matrix.mulVec, dotProduct, mulBMap]
        ring)
    (fun u₁ hu₁ u₂ hu₂ => by
      obtain ⟨t₁, rfl⟩ := hu₁
      obtain ⟨t₂, rfl⟩ := hu₂
      refine ⟨![t₂ - algebraMap k (OMA.S_mo_472235.A k n) a * t₁, t₁], ?_⟩
      constructor
      · simp [Matrix.mulVec, dotProduct, mulXMap]
      · simp [Matrix.mulVec, dotProduct, mulBMap]
        ring)
  rw [h, finrank_range_mulXMap k hn, finrank_range_mulBMap k hn]
  omega

private lemma P_d_succ {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) (j : ℤ) :
    (OMA.S_mo_472235.P hn a).d j (j + 1) =
      ModuleCat.ofHom (Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a j)) := by
  dsimp only [OMA.S_mo_472235.P]
  exact CochainComplex.of_d _ _ j

private lemma finrank_restrict_range_P_d {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) (j : ℤ) :
    Module.finrank k
      (LinearMap.range
        ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).map
          ((OMA.S_mo_472235.P hn a).d j (j + 1))).hom) =
      Module.finrank k (LinearMap.range ((Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a j)).restrictScalars k)) := by
  rw [P_d_succ hn a j]
  exact finrank_restrict_range_matrix _

private lemma finrank_homology_step {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k)
    (i j l : ℤ) (hi : i + 1 = j) (hl : j + 1 = l) :
    Module.finrank k
        ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj
          ((OMA.S_mo_472235.P hn a).homology j)) +
      Module.finrank k (LinearMap.range ((Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a i)).restrictScalars k)) +
      Module.finrank k (LinearMap.range ((Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a j)).restrictScalars k)) =
      OMA.S_mo_472235.termRank j * n := by
  subst hi
  subst hl
  let res := ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))
  have hsc : ((OMA.S_mo_472235.P hn a).sc (i + 1)) ≅
      ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)) :=
    (OMA.S_mo_472235.P hn a).isoSc' i (i + 1) (i + 1 + 1)
      ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl))
      ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel (i + 1) (i + 1 + 1) from rfl))
  have eH : res.obj ((OMA.S_mo_472235.P hn a).homology (i + 1)) ≃ₗ[k]
      res.obj ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)).homology :=
    (res.mapIso (ShortComplex.homologyMapIso hsc)).toLinearEquiv
  have hd := @finrank_homology_add_ranges k _ n
    ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1))
    (finiteDimensional_X hn a i)
    (finiteDimensional_X hn a (i + 1))
    (finiteDimensional_X hn a (i + 1 + 1))
  have hf'' : Module.finrank k
      (LinearMap.range (res.map ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)).f).hom) =
      Module.finrank k (LinearMap.range (res.map ((OMA.S_mo_472235.P hn a).d i (i + 1))).hom) :=
    rfl
  have hg'' : Module.finrank k
      (LinearMap.range (res.map ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)).g).hom) =
      Module.finrank k (LinearMap.range (res.map ((OMA.S_mo_472235.P hn a).d (i + 1) (i + 1 + 1))).hom) :=
    rfl
  have hx2'' : Module.finrank k
      (res.obj ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)).X₂) =
      Module.finrank k (res.obj ((OMA.S_mo_472235.P hn a).X (i + 1))) :=
    rfl
  change Module.finrank k (res.obj ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)).homology) +
      Module.finrank k (LinearMap.range (res.map ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)).f).hom) +
      Module.finrank k (LinearMap.range (res.map ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)).g).hom) =
      Module.finrank k (res.obj ((OMA.S_mo_472235.P hn a).sc' i (i + 1) (i + 1 + 1)).X₂) at hd
  rw [hf'', hg'', hx2''] at hd
  dsimp only [res] at hd eH
  rw [finrank_restrict_range_P_d hn a i, finrank_restrict_range_P_d hn a (i + 1),
    finrank_X hn a (i + 1), ← eH.finrank_eq] at hd
  exact hd

private lemma finrank_homology_eq {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) (j : ℤ) :
    Module.finrank k
        ((ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))).obj
          ((OMA.S_mo_472235.P hn a).homology j)) =
      if j = 2 ∨ j = 3 then n - 2 else if 0 ≤ j ∧ j ≤ 5 then 1 else 0 := by
  let res := ModuleCat.restrictScalars.{u} (algebraMap k (OMA.S_mo_472235.A k n))
  by_cases hj : 0 ≤ j ∧ j ≤ 5
  · have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hs := finrank_homology_step hn a (-1) 0 1 (by omega) (by omega)
      have hm1 : OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a (-1) = 0 := by
        simp [OMA.S_mo_472235.differentialMatrix]
      rw [hm1, map_zero, LinearMap.restrictScalars_zero, LinearMap.range_zero, finrank_bot,
        finrank_range_d0 hn a] at hs
      simp [OMA.S_mo_472235.termRank] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 0 1 2 (by omega) (by omega)
      rw [finrank_range_d0 hn a, finrank_range_d1 hn a] at hs
      simp [OMA.S_mo_472235.termRank] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 1 2 3 (by omega) (by omega)
      rw [finrank_range_d1 hn a, finrank_range_d2 hn a] at hs
      simp [OMA.S_mo_472235.termRank] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 2 3 4 (by omega) (by omega)
      rw [finrank_range_d2 hn a, finrank_range_d3 hn a] at hs
      simp [OMA.S_mo_472235.termRank] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 3 4 5 (by omega) (by omega)
      rw [finrank_range_d3 hn a, finrank_range_d4 hn a] at hs
      simp [OMA.S_mo_472235.termRank] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 4 5 6 (by omega) (by omega)
      have h5 : OMA.S_mo_472235.differentialMatrix (k := k) (n := n) a 5 = 0 := by
        simp [OMA.S_mo_472235.differentialMatrix]
      rw [h5, map_zero, LinearMap.restrictScalars_zero, LinearMap.range_zero, finrank_bot,
        finrank_range_d4 hn a] at hs
      simp [OMA.S_mo_472235.termRank] at hs ⊢
      omega
  · have hzero : IsZero ((OMA.S_mo_472235.P hn a).X j) := isZero_X hn a j (by omega)
    have hsubX : Subsingleton ((OMA.S_mo_472235.P hn a).X j) :=
      ModuleCat.subsingleton_of_isZero hzero
    have hsubK : Subsingleton (LinearMap.ker ((OMA.S_mo_472235.P hn a).sc j).g.hom) :=
      ⟨fun x y => Subtype.ext (hsubX.elim x.1 y.1)⟩
    have hsubH : Subsingleton (res.obj ((OMA.S_mo_472235.P hn a).sc j).moduleCatLeftHomologyData.H) :=
      ⟨fun x y => by
        induction x using Submodule.Quotient.induction_on with
        | H vx =>
          induction y using Submodule.Quotient.induction_on with
          | H vy =>
            have hv : vx = vy := hsubK.elim vx vy
            subst hv
            rfl⟩
    have eH : res.obj ((OMA.S_mo_472235.P hn a).homology j) ≃ₗ[k]
        res.obj ((OMA.S_mo_472235.P hn a).sc j).moduleCatLeftHomologyData.H :=
      (res.mapIso ((OMA.S_mo_472235.P hn a).sc j).moduleCatHomologyIso).toLinearEquiv
    rw [eH.finrank_eq]
    have : Subsingleton (res.obj ((OMA.S_mo_472235.P hn a).sc j).moduleCatLeftHomologyData.H) :=
      hsubH
    rw [Module.finrank_zero_of_subsingleton]
    split_ifs <;> omega

end Part3Homology

section Part4LiftingAndMatrixChase

private def idx0 {j : ℤ} (h : 0 < OMA.S_mo_472235.termRank j := by decide) :
    Fin (OMA.S_mo_472235.termRank j) := ⟨0, h⟩

private def idx1 {j : ℤ} (h : 1 < OMA.S_mo_472235.termRank j := by decide) :
    Fin (OMA.S_mo_472235.termRank j) := ⟨1, h⟩

private lemma isKProjective_P {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) :
    (OMA.S_mo_472235.P hn a).IsKProjective := by
  have : (OMA.S_mo_472235.P hn a).IsStrictlyLE 5 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact isZero_X hn a i (Or.inr hi)
  have : ∀ j : ℤ, Projective ((OMA.S_mo_472235.P hn a).X j) := fun j =>
    ModuleCat.projective_of_free (Pi.basisFun (OMA.S_mo_472235.A k n) (Fin (OMA.S_mo_472235.termRank j)))
  exact CochainComplex.isKProjective_of_projective _ 5

private lemma lift_derived_mor {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (OMA.S_mo_472235.A k n))]
    (α β : k)
    (φ : DerivedCategory.Q.obj (OMA.S_mo_472235.P hn α) ⟶
      DerivedCategory.Q.obj (OMA.S_mo_472235.P hn β)) :
    ∃ f : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β,
      DerivedCategory.Q.map f = φ := by
  let C := ModuleCat.{u} (OMA.S_mo_472235.A k n)
  have : (OMA.S_mo_472235.P hn α).IsKProjective := isKProjective_P hn α
  let K := OMA.S_mo_472235.P hn α
  let L := OMA.S_mo_472235.P hn β
  let ψ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj K) ⟶
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj L) :=
    (DerivedCategory.quotientCompQhIso C).hom.app K ≫ φ ≫
      (DerivedCategory.quotientCompQhIso C).inv.app L
  obtain ⟨fh, hfh⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K _).surjective ψ
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective fh
  have hnat : (DerivedCategory.quotientCompQhIso C).hom.app K ≫ DerivedCategory.Q.map f =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f) ≫
        (DerivedCategory.quotientCompQhIso C).hom.app L :=
    ((DerivedCategory.quotientCompQhIso C).hom.naturality f).symm
  have hq : DerivedCategory.Q.map f = φ := by
    rw [← cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app K), hnat, hfh]
    simp [ψ, L, Category.assoc]
  exact ⟨f, hq⟩

private lemma homotopy_of_Q_map_eq {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (OMA.S_mo_472235.A k n))]
    (α β : k) {f g : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β}
    (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    Nonempty (Homotopy f g) := by
  let C := ModuleCat.{u} (OMA.S_mo_472235.A k n)
  have : (OMA.S_mo_472235.P hn α).IsKProjective := isKProjective_P hn α
  have hQh : DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map g) := by
    rw [← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app (OMA.S_mo_472235.P hn β))]
    simp [h]
  have hq := (CochainComplex.IsKProjective.Qh_map_bijective (OMA.S_mo_472235.P hn α) _).injective hQh
  exact ⟨HomotopyCategory.homotopyOfEq _ _ hq⟩

private noncomputable def augScalar {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {α β : k} (f : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β) : k :=
  aug k hn ((f.f 0 (fun _ => 1)) idx0)

private lemma augScalar_id {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) :
    augScalar hn (𝟙 (OMA.S_mo_472235.P hn a)) = 1 := by
  unfold augScalar
  let v0 : (OMA.S_mo_472235.P hn a).X 0 := fun _ => 1
  change aug k hn (((𝟙 ((OMA.S_mo_472235.P hn a).X 0)) v0) idx0) = 1
  rw [ModuleCat.id_apply]
  simp [v0]

private lemma augScalar_zero {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (α β : k) :
    augScalar hn (0 : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β) = 0 := by
  unfold augScalar
  let v0 : (OMA.S_mo_472235.P hn α).X 0 := fun _ => 1
  change aug k hn (((0 : (OMA.S_mo_472235.P hn α).X 0 ⟶
    (OMA.S_mo_472235.P hn β).X 0) v0) idx0) = 0
  simp
  exact map_zero (aug k hn)

private lemma augScalar_comp {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {α β γ : k}
    (f : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β)
    (g : OMA.S_mo_472235.P hn β ⟶ OMA.S_mo_472235.P hn γ) :
    augScalar hn (f ≫ g) = augScalar hn f * augScalar hn g := by
  unfold augScalar
  let v0 : (OMA.S_mo_472235.P hn α).X 0 := fun _ => 1
  let v0' : (OMA.S_mo_472235.P hn β).X 0 := fun _ => 1
  have hv : f.f 0 v0 = ((f.f 0 v0) idx0) • v0' := by
    funext i
    have hi : (i : ℕ) = 0 := by
      have := i.isLt
      simp only [OMA.S_mo_472235.termRank] at this
      dsimp at this
      omega
    have hidx : i = idx0 := Fin.ext hi
    rw [hidx]
    change (f.f 0 v0) idx0 = (f.f 0 v0) idx0 * v0' idx0
    simp [v0']
  change aug k hn ((g.f 0 (f.f 0 v0)) idx0) = aug k hn ((f.f 0 v0) idx0) * aug k hn ((g.f 0 v0') idx0)
  conv_lhs => rw [hv, map_smul]
  have hsm : ((f.f 0 v0 idx0 • g.f 0 v0') :
      Fin (OMA.S_mo_472235.termRank 0) → OMA.S_mo_472235.A k n) idx0 =
      f.f 0 v0 idx0 * g.f 0 v0' idx0 := rfl
  rw [hsm, map_mul]

private lemma augScalar_eq_of_homotopy {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {α β : k} {f g : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β}
    (h : Homotopy f g) :
    augScalar hn f = augScalar hn g := by
  unfold augScalar
  have hcomm := h.comm 0
  have h1 : dNext (0 : ℤ) h.hom =
      (OMA.S_mo_472235.P hn α).d 0 1 ≫ h.hom 1 0 :=
    dNext_eq h.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  have h2 : prevD (0 : ℤ) h.hom =
      h.hom 0 (-1) ≫ (OMA.S_mo_472235.P hn β).d (-1) 0 :=
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
  have hd0 : (OMA.S_mo_472235.P hn α).d 0 1 =
      ModuleCat.ofHom (Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 0)) :=
    P_d_succ hn α 0
  have hdneg : (OMA.S_mo_472235.P hn β).d (-1) 0 = 0 := by
    dsimp only [OMA.S_mo_472235.P]
    simp [CochainComplex.of.d, OMA.S_mo_472235.differentialMatrix]
    rfl
  have hf0 : f.f 0 = (OMA.S_mo_472235.P hn α).d 0 1 ≫ h.hom 1 0 + g.f 0 := by
    rw [hcomm, h1, h2, hdneg, comp_zero, add_zero]
  have happ := congrArg (fun (m : (OMA.S_mo_472235.P hn α).X 0 ⟶ (OMA.S_mo_472235.P hn β).X 0) =>
    (m (fun _ => 1)) idx0) hf0
  change (f.f 0 (fun _ => 1)) idx0 =
    ((h.hom 1 0) (((OMA.S_mo_472235.P hn α).d 0 1) (fun _ => 1))) idx0 +
      (g.f 0 (fun _ => 1)) idx0 at happ
  let e1 : (OMA.S_mo_472235.P hn α).X 1 := ![1, 0]
  have hv : ((OMA.S_mo_472235.P hn α).d 0 1) (fun _ => 1) =
      OMA.S_mo_472235.x k n • e1 := by
    rw [hd0]
    funext i
    change (Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 0)
      (fun _ => 1)) i = _
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
      have := i.isLt
      simp only [OMA.S_mo_472235.termRank] at this
      dsimp at this
      omega
    rcases hi with hi0 | hi1
    · have : i = idx0 := Fin.ext hi0
      rw [this]
      change (Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 0)
        (fun _ => 1)) idx0 = OMA.S_mo_472235.x k n * 1
      simp [idx0, OMA.S_mo_472235.differentialMatrix, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct]
    · have : i = idx1 := Fin.ext hi1
      rw [this]
      change (Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 0)
        (fun _ => 1)) idx1 = OMA.S_mo_472235.x k n * 0
      simp [idx1, OMA.S_mo_472235.differentialMatrix, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct]
  rw [hv, map_smul] at happ
  have hsm : ((OMA.S_mo_472235.x k n • (h.hom 1 0) e1) :
      Fin (OMA.S_mo_472235.termRank 0) → OMA.S_mo_472235.A k n) idx0 =
      OMA.S_mo_472235.x k n * ((h.hom 1 0) e1) idx0 := rfl
  rw [hsm] at happ
  rw [happ, map_add, map_mul, aug_x, zero_mul, zero_add]

private noncomputable def basisVec {A : Type*} [Ring A] (r : ℕ) (l : Fin r) : Fin r → A :=
  fun t => if l = t then 1 else 0

private noncomputable def matOf {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {α β : k} (f : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β) (j : ℤ) :
    Matrix (Fin (OMA.S_mo_472235.termRank j)) (Fin (OMA.S_mo_472235.termRank j))
      (OMA.S_mo_472235.A k n) :=
  Matrix.of fun i l => ((f.f j).hom (basisVec (OMA.S_mo_472235.termRank j) l)) i

private lemma matOf_id {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) (j : ℤ) :
    matOf hn (𝟙 (OMA.S_mo_472235.P hn a)) j = 1 := by
  ext i l
  change basisVec (OMA.S_mo_472235.termRank j) l i = (1 : Matrix _ _ _) i l
  simp [basisVec, Matrix.one_apply, eq_comm]

private lemma matOf_comp {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) {α β γ : k}
    (f : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β)
    (g : OMA.S_mo_472235.P hn β ⟶ OMA.S_mo_472235.P hn γ) (j : ℤ) :
    matOf hn (f ≫ g) j = matOf hn g j * matOf hn f j := by
  ext i l
  let fL : (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) →ₗ[OMA.S_mo_472235.A k n]
      (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) := (f.f j).hom
  let gL : (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) →ₗ[OMA.S_mo_472235.A k n]
      (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) := (g.f j).hom
  change gL (fL (basisVec (OMA.S_mo_472235.termRank j) l)) i =
    (matOf hn g j * matOf hn f j) i l
  have hpi := congrFun (LinearMap.pi_apply_eq_sum_univ gL (fL (basisVec (OMA.S_mo_472235.termRank j) l))) i
  rw [hpi, Finset.sum_apply]
  simp only [matOf, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  change fL (basisVec _ l) m * gL (basisVec _ m) i = gL (basisVec _ m) i * fL (basisVec _ l) m
  exact mul_comm _ _

private lemma hom_eq_zero_of_matOf_eq_zero {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) {a : k}
    {f : OMA.S_mo_472235.P hn a ⟶ OMA.S_mo_472235.P hn a} {j : ℤ}
    (h : matOf hn f j = 0) :
    f.f j = 0 := by
  apply ModuleCat.hom_ext
  let fL : (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) →ₗ[OMA.S_mo_472235.A k n]
      (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) := (f.f j).hom
  change fL = 0
  apply LinearMap.ext
  intro v
  funext i
  rw [LinearMap.pi_apply_eq_sum_univ fL v, Finset.sum_apply, LinearMap.zero_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  have hl : fL (basisVec (OMA.S_mo_472235.termRank j) l) i = 0 :=
    congrFun (congrFun h i) l
  change v l * fL (basisVec (OMA.S_mo_472235.termRank j) l) i = 0
  rw [hl, mul_zero]

private lemma matOf_comm {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {α β : k} (f : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β) (j : ℤ) :
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) β j * matOf hn f j =
      matOf hn f (j + 1) * OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α j := by
  have hc := f.comm j (j + 1)
  rw [P_d_succ hn α j, P_d_succ hn β j] at hc
  ext i l
  let fL : (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) →ₗ[OMA.S_mo_472235.A k n]
      (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) := (f.f j).hom
  let fL' : (Fin (OMA.S_mo_472235.termRank (j + 1)) → OMA.S_mo_472235.A k n) →ₗ[OMA.S_mo_472235.A k n]
      (Fin (OMA.S_mo_472235.termRank (j + 1)) → OMA.S_mo_472235.A k n) := (f.f (j + 1)).hom
  let dα : (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) →ₗ[OMA.S_mo_472235.A k n]
      (Fin (OMA.S_mo_472235.termRank (j + 1)) → OMA.S_mo_472235.A k n) :=
    Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α j)
  let dβ : (Fin (OMA.S_mo_472235.termRank j) → OMA.S_mo_472235.A k n) →ₗ[OMA.S_mo_472235.A k n]
      (Fin (OMA.S_mo_472235.termRank (j + 1)) → OMA.S_mo_472235.A k n) :=
    Matrix.toLin' (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) β j)
  have hfc : dβ (fL (basisVec (OMA.S_mo_472235.termRank j) l)) i =
      fL' (dα (basisVec (OMA.S_mo_472235.termRank j) l)) i := by
    have hcomp := congrArg (fun (m : (OMA.S_mo_472235.P hn α).X j ⟶
        (OMA.S_mo_472235.P hn β).X (j + 1)) =>
      (m.hom (basisVec (OMA.S_mo_472235.termRank j) l)) i) hc
    exact hcomp
  have hL : (OMA.S_mo_472235.differentialMatrix (k := k) (n := n) β j * matOf hn f j) i l =
      dβ (fL (basisVec (OMA.S_mo_472235.termRank j) l)) i := by
    simp [matOf, dβ, fL, Matrix.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rfl
  have hR : (matOf hn f (j + 1) * OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α j) i l =
      fL' (dα (basisVec (OMA.S_mo_472235.termRank j) l)) i := by
    have hvec : dα (basisVec (OMA.S_mo_472235.termRank j) l) =
        fun m => OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α j m l := by
      funext m
      simp [dα, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, basisVec]
    have hpi := congrFun (LinearMap.pi_apply_eq_sum_univ fL'
      (dα (basisVec (OMA.S_mo_472235.termRank j) l))) i
    rw [hpi, Finset.sum_apply, hvec]
    simp only [matOf, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    change fL' (basisVec _ m) i * OMA.S_mo_472235.differentialMatrix α j m l =
      OMA.S_mo_472235.differentialMatrix α j m l * fL' (basisVec _ m) i
    exact mul_comm _ _
  rw [hL, hR, hfc]

private lemma matrix_chase {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {α β : k} (f : OMA.S_mo_472235.P hn α ⟶ OMA.S_mo_472235.P hn β) :
    let c := augScalar hn f
    (aug k hn (matOf hn f 0 idx0 idx0) = c) ∧
    (aug k hn (matOf hn f 1 idx0 idx0) = c ∧ aug k hn (matOf hn f 1 idx1 idx0) = 0 ∧
      aug k hn (matOf hn f 1 idx1 idx1) = c) ∧
    (aug k hn (matOf hn f 2 idx0 idx0) = c ∧ aug k hn (matOf hn f 2 idx0 idx1) = 0 ∧
      aug k hn (matOf hn f 2 idx1 idx0) = 0 ∧ aug k hn (matOf hn f 2 idx1 idx1) = c) ∧
    (aug k hn (matOf hn f 3 idx0 idx0) = c ∧ aug k hn (matOf hn f 3 idx0 idx1) = 0 ∧
      aug k hn (matOf hn f 3 idx1 idx0) = 0 ∧ aug k hn (matOf hn f 3 idx1 idx1) = c) ∧
    (aug k hn (matOf hn f 4 idx0 idx0) = c ∧ aug k hn (matOf hn f 4 idx1 idx0) = 0 ∧
      aug k hn (matOf hn f 4 idx1 idx1) = c) ∧
    (aug k hn (matOf hn f 5 idx0 idx0) = c) ∧
    (β * c = α * c) := by
  let M0 : Matrix (Fin 1) (Fin 1) (OMA.S_mo_472235.A k n) := matOf hn f 0
  let M1 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) := matOf hn f 1
  let M2 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) := matOf hn f 2
  let M3 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) := matOf hn f 3
  let M4 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) := matOf hn f 4
  let M5 : Matrix (Fin 1) (Fin 1) (OMA.S_mo_472235.A k n) := matOf hn f 5
  have hc0 : aug k hn (M0 0 0) = augScalar hn f := by
    change aug k hn (((f.f 0).hom (basisVec 1 0)) (0 : Fin 1)) =
      aug k hn ((f.f 0 (fun _ => 1)) idx0)
    have h1 : (basisVec 1 (0 : Fin 1) : Fin 1 → OMA.S_mo_472235.A k n) = fun _ => 1 := by
      ext i; fin_cases i; simp [basisVec]
    rw [h1]
    rfl
  let Dβ0 : Matrix (Fin 2) (Fin 1) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) β 0
  let Dα0 : Matrix (Fin 2) (Fin 1) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 0
  let Dβ1 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) β 1
  let Dα1 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 1
  let Dβ2 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) β 2
  let Dα2 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 2
  let Dβ3 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) β 3
  let Dα3 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 3
  let Dβ4 : Matrix (Fin 1) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) β 4
  let Dα4 : Matrix (Fin 1) (Fin 2) (OMA.S_mo_472235.A k n) :=
    OMA.S_mo_472235.differentialMatrix (k := k) (n := n) α 4
  have e0 : Dβ0 * M0 = M1 * Dα0 := matOf_comm hn f 0
  have e1 : Dβ1 * M1 = M2 * Dα1 := matOf_comm hn f 1
  have e2 : Dβ2 * M2 = M3 * Dα2 := matOf_comm hn f 2
  have e3 : Dβ3 * M3 = M4 * Dα3 := matOf_comm hn f 3
  have e4 : Dβ4 * M4 = M5 * Dα4 := matOf_comm hn f 4
  have e0_00 : OMA.S_mo_472235.x k n * M0 0 0 = M1 0 0 * OMA.S_mo_472235.x k n := by
    have h := congrFun (congrFun e0 0) 0
    simpa [Dβ0, Dα0, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply] using h
  have e0_10 : 0 = M1 1 0 * OMA.S_mo_472235.x k n := by
    have h := congrFun (congrFun e0 1) 0
    simpa [Dβ0, Dα0, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply] using h
  have h_M1_10_x : OMA.S_mo_472235.x k n * M1 1 0 = 0 := by
    rw [mul_comm]; exact e0_10.symm
  have ha_M1_00 : aug k hn (M1 0 0) = augScalar hn f := by
    have hx : OMA.S_mo_472235.x k n * (M1 0 0 - M0 0 0) = 0 := by
      rw [mul_sub, mul_comm (OMA.S_mo_472235.x k n) (M1 0 0), ← e0_00, sub_self]
    have ha := aug_eq_zero_of_mul_x_eq_zero hn hx
    rw [map_sub, sub_eq_zero] at ha
    rw [ha, hc0]
  have ha_M1_10 : aug k hn (M1 1 0) = 0 :=
    aug_eq_zero_of_mul_x_eq_zero hn h_M1_10_x
  have e1_00 : OMA.S_mo_472235.x k n * M1 1 0 = M2 0 1 * OMA.S_mo_472235.b k n := by
    have h := congrFun (congrFun e1 0) 0
    simpa [Dβ1, Dα1, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have e1_01 : OMA.S_mo_472235.x k n * M1 1 1 = M2 0 0 * OMA.S_mo_472235.x k n := by
    have h := congrFun (congrFun e1 0) 1
    simpa [Dβ1, Dα1, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have e1_10 : OMA.S_mo_472235.b k n * M1 0 0 = M2 1 1 * OMA.S_mo_472235.b k n := by
    have h := congrFun (congrFun e1 1) 0
    simpa [Dβ1, Dα1, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have e1_11 : OMA.S_mo_472235.b k n * M1 0 1 = M2 1 0 * OMA.S_mo_472235.x k n := by
    have h := congrFun (congrFun e1 1) 1
    simpa [Dβ1, Dα1, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have ha_M2_01 : aug k hn (M2 0 1) = 0 := by
    have hb : OMA.S_mo_472235.b k n * M2 0 1 = 0 := by
      rw [mul_comm, ← e1_00, h_M1_10_x]
    have hr := congrArg (fun z => (basisA k n).repr z ⟨n - 1, by omega⟩) hb
    simpa [repr_last_mul_b hn] using hr
  have ha_M2_00_M1_11 : aug k hn (M2 0 0) = aug k hn (M1 1 1) := by
    have hx : OMA.S_mo_472235.x k n * (M2 0 0 - M1 1 1) = 0 := by
      rw [mul_sub, mul_comm (OMA.S_mo_472235.x k n) (M2 0 0), ← e1_01, sub_self]
    have ha := aug_eq_zero_of_mul_x_eq_zero hn hx
    rwa [map_sub, sub_eq_zero] at ha
  have ha_M2_11 : aug k hn (M2 1 1) = augScalar hn f := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨n - 1, by omega⟩) e1_10
    rw [mul_comm (M2 1 1), repr_last_mul_b hn, repr_last_mul_b hn, ha_M1_00] at hr
    exact hr.symm
  have ha_M2_10 : aug k hn (M2 1 0) = 0 := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨1, by omega⟩) e1_11
    rw [mul_comm (M2 1 0), repr_one_mul_b hn, repr_one_mul_x hn] at hr
    exact hr.symm
  have e2_00 : OMA.S_mo_472235.b k n * M2 0 0 =
      (M3 0 0 + M3 0 1) * OMA.S_mo_472235.b k n := by
    have h := congrFun (congrFun e2 0) 0
    simpa [Dβ2, Dα2, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      add_mul] using h
  have e2_01 : OMA.S_mo_472235.b k n * M2 0 1 = M3 0 1 * OMA.S_mo_472235.b k n := by
    have h := congrFun (congrFun e2 0) 1
    simpa [Dβ2, Dα2, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have e2_10 : OMA.S_mo_472235.b k n * (M2 0 0 + M2 1 0) =
      (M3 1 0 + M3 1 1) * OMA.S_mo_472235.b k n := by
    have h := congrFun (congrFun e2 1) 0
    simpa [Dβ2, Dα2, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_add,
      add_mul] using h
  have e2_11 : OMA.S_mo_472235.b k n * (M2 0 1 + M2 1 1) =
      M3 1 1 * OMA.S_mo_472235.b k n := by
    have h := congrFun (congrFun e2 1) 1
    simpa [Dβ2, Dα2, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      mul_add] using h
  have ha_M3_01 : aug k hn (M3 0 1) = 0 := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨n - 1, by omega⟩) e2_01
    rw [mul_comm (M3 0 1), repr_last_mul_b hn, repr_last_mul_b hn, ha_M2_01] at hr
    exact hr.symm
  have ha_M3_00 : aug k hn (M3 0 0) = aug k hn (M2 0 0) := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨n - 1, by omega⟩) e2_00
    rw [mul_comm (M3 0 0 + M3 0 1), repr_last_mul_b hn, repr_last_mul_b hn, map_add,
      ha_M3_01, add_zero] at hr
    exact hr.symm
  have ha_M3_11 : aug k hn (M3 1 1) = augScalar hn f := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨n - 1, by omega⟩) e2_11
    rw [mul_comm (M3 1 1), repr_last_mul_b hn, repr_last_mul_b hn, map_add, ha_M2_01,
      ha_M2_11, zero_add] at hr
    exact hr.symm
  have ha_M3_10 : aug k hn (M3 1 0) + augScalar hn f = aug k hn (M2 0 0) := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨n - 1, by omega⟩) e2_10
    rw [mul_comm (M3 1 0 + M3 1 1), repr_last_mul_b hn, repr_last_mul_b hn, map_add, map_add,
      ha_M2_10, ha_M3_11, add_zero] at hr
    exact hr.symm
  have e3_00 : OMA.S_mo_472235.x k n * M3 1 0 = M4 0 1 * OMA.S_mo_472235.b k n := by
    have h := congrFun (congrFun e3 0) 0
    simpa [Dβ3, Dα3, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have e3_01 : OMA.S_mo_472235.x k n * M3 1 1 =
      M4 0 0 * OMA.S_mo_472235.x k n +
        M4 0 1 * (algebraMap k (OMA.S_mo_472235.A k n) α * OMA.S_mo_472235.b k n) := by
    have h := congrFun (congrFun e3 0) 1
    simpa [Dβ3, Dα3, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have e3_10 : OMA.S_mo_472235.b k n * M3 0 0 +
        (algebraMap k (OMA.S_mo_472235.A k n) β * OMA.S_mo_472235.b k n) * M3 1 0 =
      M4 1 1 * OMA.S_mo_472235.b k n := by
    have h := congrFun (congrFun e3 1) 0
    simpa [Dβ3, Dα3, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have e3_11 : OMA.S_mo_472235.b k n * M3 0 1 +
        (algebraMap k (OMA.S_mo_472235.A k n) β * OMA.S_mo_472235.b k n) * M3 1 1 =
      M4 1 0 * OMA.S_mo_472235.x k n +
        M4 1 1 * (algebraMap k (OMA.S_mo_472235.A k n) α * OMA.S_mo_472235.b k n) := by
    have h := congrFun (congrFun e3 1) 1
    simpa [Dβ3, Dα3, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have ha_M3_10_zero : aug k hn (M3 1 0) = 0 := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨1, by omega⟩) e3_00
    rw [repr_one_mul_x hn, mul_comm (M4 0 1), repr_one_mul_b hn] at hr
    exact hr
  have ha_M2_00 : aug k hn (M2 0 0) = augScalar hn f := by
    rw [← ha_M3_10, ha_M3_10_zero, zero_add]
  have ha_M1_11 : aug k hn (M1 1 1) = augScalar hn f := by
    rw [← ha_M2_00_M1_11, ha_M2_00]
  have ha_M3_00' : aug k hn (M3 0 0) = augScalar hn f := by
    rw [ha_M3_00, ha_M2_00]
  have ha_M4_00 : aug k hn (M4 0 0) = augScalar hn f := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨1, by omega⟩) e3_01
    rw [map_add, Finsupp.add_apply, repr_one_mul_x hn, mul_comm (M4 0 0), repr_one_mul_x hn,
      show M4 0 1 * (algebraMap k (OMA.S_mo_472235.A k n) α * OMA.S_mo_472235.b k n) =
        OMA.S_mo_472235.b k n * (M4 0 1 * algebraMap k (OMA.S_mo_472235.A k n) α) by ring,
      repr_one_mul_b hn, add_zero, ha_M3_11] at hr
    exact hr.symm
  have ha_M4_11 : aug k hn (M4 1 1) = augScalar hn f := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨n - 1, by omega⟩) e3_10
    rw [map_add, Finsupp.add_apply, repr_last_mul_b hn,
      show (algebraMap k (OMA.S_mo_472235.A k n) β * OMA.S_mo_472235.b k n) * M3 1 0 =
        OMA.S_mo_472235.b k n * (algebraMap k (OMA.S_mo_472235.A k n) β * M3 1 0) by ring,
      repr_last_mul_b hn, map_mul, ha_M3_10_zero, mul_zero, add_zero,
      mul_comm (M4 1 1), repr_last_mul_b hn, ha_M3_00'] at hr
    exact hr.symm
  have ha_M4_10 : aug k hn (M4 1 0) = 0 := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨1, by omega⟩) e3_11
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, repr_one_mul_b hn,
      show (algebraMap k (OMA.S_mo_472235.A k n) β * OMA.S_mo_472235.b k n) * M3 1 1 =
        OMA.S_mo_472235.b k n * (algebraMap k (OMA.S_mo_472235.A k n) β * M3 1 1) by ring,
      repr_one_mul_b hn, zero_add,
      mul_comm (M4 1 0), repr_one_mul_x hn,
      show M4 1 1 * (algebraMap k (OMA.S_mo_472235.A k n) α * OMA.S_mo_472235.b k n) =
        OMA.S_mo_472235.b k n * (M4 1 1 * algebraMap k (OMA.S_mo_472235.A k n) α) by ring,
      repr_one_mul_b hn, add_zero] at hr
    exact hr.symm
  have e4_00 : OMA.S_mo_472235.x k n * M4 1 0 = 0 := by
    have h := congrFun (congrFun e4 0) 0
    simpa [Dβ4, Dα4, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have e4_01 : OMA.S_mo_472235.x k n * M4 1 1 = M5 0 0 * OMA.S_mo_472235.x k n := by
    have h := congrFun (congrFun e4 0) 1
    simpa [Dβ4, Dα4, OMA.S_mo_472235.differentialMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h
  have ha_M5_00 : aug k hn (M5 0 0) = augScalar hn f := by
    have hx : OMA.S_mo_472235.x k n * (M5 0 0 - M4 1 1) = 0 := by
      rw [mul_sub, mul_comm (OMA.S_mo_472235.x k n) (M5 0 0), ← e4_01, sub_self]
    have ha := aug_eq_zero_of_mul_x_eq_zero hn hx
    rwa [map_sub, sub_eq_zero, ha_M4_11] at ha
  have hscalar : β * augScalar hn f = α * augScalar hn f := by
    have hr := congrArg (fun z => (basisA k n).repr z ⟨n - 1, by omega⟩) e3_11
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, repr_last_mul_b hn,
      ha_M3_01, zero_add,
      show (algebraMap k (OMA.S_mo_472235.A k n) β * OMA.S_mo_472235.b k n) * M3 1 1 =
        OMA.S_mo_472235.b k n * (algebraMap k (OMA.S_mo_472235.A k n) β * M3 1 1) by ring,
      repr_last_mul_b hn, map_mul, aug_algebraMap, ha_M3_11,
      mul_comm (M4 1 0), repr_last_mul_x hn,
      repr_pred_last_eq_zero_of_mul_x_eq_zero hn e4_00, zero_add,
      show M4 1 1 * (algebraMap k (OMA.S_mo_472235.A k n) α * OMA.S_mo_472235.b k n) =
        OMA.S_mo_472235.b k n * (M4 1 1 * algebraMap k (OMA.S_mo_472235.A k n) α) by ring,
      repr_last_mul_b hn, map_mul, aug_algebraMap, ha_M4_11, mul_comm _ α] at hr
    exact hr
  exact ⟨hc0, ⟨ha_M1_00, ha_M1_10, ha_M1_11⟩,
    ⟨ha_M2_00, ha_M2_01, ha_M2_10, ha_M2_11⟩,
    ⟨ha_M3_00', ha_M3_01, ha_M3_10_zero, ha_M3_11⟩,
    ⟨ha_M4_00, ha_M4_10, ha_M4_11⟩, ha_M5_00, hscalar⟩

end Part4LiftingAndMatrixChase

section Part5PairwiseAndIndecomposable

private lemma pairwise_non_iso {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (OMA.S_mo_472235.A k n))] :
    Pairwise (fun α β : k =>
      ¬ Nonempty (DerivedCategory.Q.obj (OMA.S_mo_472235.P hn α) ≅
        DerivedCategory.Q.obj (OMA.S_mo_472235.P hn β))) := by
  intro α β hne ⟨iso⟩
  obtain ⟨f, hf⟩ := lift_derived_mor hn α β iso.hom
  obtain ⟨g, hg⟩ := lift_derived_mor hn β α iso.inv
  have hfg : DerivedCategory.Q.map (f ≫ g) = DerivedCategory.Q.map (𝟙 (OMA.S_mo_472235.P hn α)) := by
    simp [hf, hg]
  obtain ⟨h⟩ := homotopy_of_Q_map_eq hn α α hfg
  have h1 := augScalar_eq_of_homotopy hn h
  rw [augScalar_comp, augScalar_id] at h1
  have hcf : augScalar hn f ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hsc := (matrix_chase hn f).2.2.2.2.2.2
  exact hne (mul_right_cancel₀ hcf hsc.symm)

private def compPow {C : Type*} [Category* C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | m + 1 => compPow f m ≫ f

private lemma compPow_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X : C} (f : X ⟶ X) (m : ℕ) :
    F.map (compPow f m) = compPow (F.map f) m := by
  induction m with
  | zero => simp [compPow]
  | succ m ih => simp [compPow, ih]

private lemma compPow_idem {C : Type*} [Category* C] {X : C} (e : X ⟶ X)
    (he : e ≫ e = e) {m : ℕ} (hm : 1 ≤ m) :
    compPow e m = e := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [compPow]
    | succ m =>
      rw [compPow, ih (by omega), he]

private lemma matOf_compPow {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) {a : k}
    (f : OMA.S_mo_472235.P hn a ⟶ OMA.S_mo_472235.P hn a) (j : ℤ) (m : ℕ) :
    matOf hn (compPow f m) j = (matOf hn f j) ^ m := by
  induction m with
  | zero =>
    exact matOf_id hn a j
  | succ m ih =>
    rw [compPow, matOf_comp, ih, pow_succ']

private lemma matrix_pow_n_eq_zero_of_aug {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {r : ℕ} (M : Matrix (Fin r) (Fin r) (OMA.S_mo_472235.A k n))
    (hM : ∀ i l, aug k hn (M i l) = 0) :
    M ^ n = 0 := by
  have hfac : ∃ N : Matrix (Fin r) (Fin r) (OMA.S_mo_472235.A k n),
      M = OMA.S_mo_472235.x k n • N := by
    choose N hN using fun i l => exists_x_mul_of_aug_eq_zero hn (hM i l)
    refine ⟨Matrix.of N, ?_⟩
    ext i l
    exact (hN i l).symm
  obtain ⟨N, rfl⟩ := hfac
  rw [smul_pow, x_pow_n_eq_zero, zero_smul]

private lemma end_eq_zero_of_idem_of_augScalar_zero {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (OMA.S_mo_472235.A k n))]
    (a : k) (e : DerivedCategory.Q.obj (OMA.S_mo_472235.P hn a) ⟶
      DerivedCategory.Q.obj (OMA.S_mo_472235.P hn a))
    (he : e ≫ e = e)
    (f : OMA.S_mo_472235.P hn a ⟶ OMA.S_mo_472235.P hn a)
    (hf : DerivedCategory.Q.map f = e)
    (hc : augScalar hn f = 0) :
    e = 0 := by
  have hcomp : compPow f (2 * n) = 0 := by
    apply HomologicalComplex.Hom.ext
    funext j
    by_cases hj : 0 ≤ j ∧ j ≤ 5
    · apply hom_eq_zero_of_matOf_eq_zero hn
      rw [matOf_compPow]
      have hchase := matrix_chase hn f
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : (matOf hn f 0) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          fin_cases i; fin_cases l
          have h00 := hchase.1
          rw [hc] at h00
          exact h00
        rw [show 2 * n = n + n by omega, pow_add, h0, zero_mul]
      · let M1 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) := matOf hn f 1
        have h1 : (M1 ^ 2) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          have ha := hchase.2.1
          rw [hc] at ha
          have ha00 : aug k hn (M1 0 0) = 0 := ha.1
          have ha10 : aug k hn (M1 1 0) = 0 := ha.2.1
          have ha11 : aug k hn (M1 1 1) = 0 := ha.2.2
          fin_cases i <;> fin_cases l <;>
            simp [pow_two, Matrix.mul_apply, ha00, ha10, ha11]
        rw [pow_mul]
        exact h1
      · have h2 : (matOf hn f 2) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          have ha := hchase.2.2.1
          rw [hc] at ha
          fin_cases i <;> fin_cases l
          · exact ha.1
          · exact ha.2.1
          · exact ha.2.2.1
          · exact ha.2.2.2
        rw [show 2 * n = n + n by omega, pow_add, h2, zero_mul]
      · have h3 : (matOf hn f 3) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          have ha := hchase.2.2.2.1
          rw [hc] at ha
          fin_cases i <;> fin_cases l
          · exact ha.1
          · exact ha.2.1
          · exact ha.2.2.1
          · exact ha.2.2.2
        rw [show 2 * n = n + n by omega, pow_add, h3, zero_mul]
      · let M4 : Matrix (Fin 2) (Fin 2) (OMA.S_mo_472235.A k n) := matOf hn f 4
        have h4 : (M4 ^ 2) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          have ha := hchase.2.2.2.2.1
          rw [hc] at ha
          have ha00 : aug k hn (M4 0 0) = 0 := ha.1
          have ha10 : aug k hn (M4 1 0) = 0 := ha.2.1
          have ha11 : aug k hn (M4 1 1) = 0 := ha.2.2
          fin_cases i <;> fin_cases l <;>
            simp [pow_two, Matrix.mul_apply, ha00, ha10, ha11]
        rw [pow_mul]
        exact h4
      · have h5 : (matOf hn f 5) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          fin_cases i; fin_cases l
          have h55 := hchase.2.2.2.2.2.1
          rw [hc] at h55
          exact h55
        rw [show 2 * n = n + n by omega, pow_add, h5, zero_mul]
    · have hz := isZero_X hn a j (by omega)
      exact hz.eq_of_src _ _
  calc
    e = compPow e (2 * n) := (compPow_idem e he (by omega)).symm
    _ = DerivedCategory.Q.map (compPow f (2 * n)) := by rw [← hf, compPow_map]
    _ = DerivedCategory.Q.map 0 := by rw [hcomp]
    _ = 0 := by simp

private lemma indecomposable_P {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (OMA.S_mo_472235.A k n))] (a : k) :
    Indecomposable (DerivedCategory.Q.obj (OMA.S_mo_472235.P hn a)) := by
  refine ⟨?_, ?_⟩
  · intro hz
    have hid : DerivedCategory.Q.map (𝟙 (OMA.S_mo_472235.P hn a)) =
        DerivedCategory.Q.map (0 : OMA.S_mo_472235.P hn a ⟶ OMA.S_mo_472235.P hn a) := by
      simpa using hz.eq_of_src _ _
    obtain ⟨h⟩ := homotopy_of_Q_map_eq hn a a hid
    have h1 := augScalar_eq_of_homotopy hn h
    rw [augScalar_id, augScalar_zero] at h1
    exact one_ne_zero h1
  · intro Y Z iso
    let X := DerivedCategory.Q.obj (OMA.S_mo_472235.P hn a)
    let e : X ⟶ X := iso.hom ≫ biprod.fst ≫ biprod.inl ≫ iso.inv
    have he : e ≫ e = e := by
      simp [e, Category.assoc]
    obtain ⟨f, hf⟩ := lift_derived_mor hn a a e
    have hff : DerivedCategory.Q.map (f ≫ f) = DerivedCategory.Q.map f := by
      simp [hf, he]
    obtain ⟨h⟩ := homotopy_of_Q_map_eq hn a a hff
    have hidem : augScalar hn f * augScalar hn f = augScalar hn f := by
      rw [← augScalar_comp, augScalar_eq_of_homotopy hn h]
    have h01 : augScalar hn f = 0 ∨ augScalar hn f = 1 := by
      have : augScalar hn f * (augScalar hn f - 1) = 0 := by
        rw [mul_sub, mul_one, hidem, sub_self]
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with hc0 | hc1
    · left
      have he0 : e = 0 := end_eq_zero_of_idem_of_augScalar_zero hn a e he f hf hc0
      have hfst : (biprod.fst : Y ⊞ Z ⟶ Y) ≫ (biprod.inl : Y ⟶ Y ⊞ Z) = 0 := by
        have := congrArg (fun p : X ⟶ X => iso.inv ≫ p ≫ iso.hom) he0
        simpa [e, Category.assoc] using this
      have hidY : (𝟙 Y : Y ⟶ Y) = 0 := by
        calc
          𝟙 Y = biprod.inl ≫ (biprod.fst ≫ biprod.inl) ≫ biprod.fst := by
            simp
          _ = 0 := by rw [hfst, zero_comp, comp_zero]
      exact (Limits.IsZero.iff_id_eq_zero Y).mpr hidY
    · right
      let e' : X ⟶ X := 𝟙 X - e
      have he' : e' ≫ e' = e' := by
        simp [e', Preadditive.sub_comp, Preadditive.comp_sub, he]
      let f' : OMA.S_mo_472235.P hn a ⟶ OMA.S_mo_472235.P hn a :=
        𝟙 (OMA.S_mo_472235.P hn a) - f
      have hf' : DerivedCategory.Q.map f' = e' := by
        change DerivedCategory.Q.map (𝟙 (OMA.S_mo_472235.P hn a) - f) = 𝟙 X - e
        rw [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, hf]
      have hc' : augScalar hn f' = 0 := by
        unfold augScalar
        change aug k hn (((𝟙 ((OMA.S_mo_472235.P hn a).X 0) - f.f 0) (fun _ => 1)) idx0) = 0
        have hsub : (((𝟙 ((OMA.S_mo_472235.P hn a).X 0) - f.f 0) (fun _ => 1)) idx0) =
            1 - ((f.f 0 (fun _ => 1)) idx0) := rfl
        rw [hsub, map_sub, map_one]
        change 1 - augScalar hn f = 0
        rw [hc1, sub_self]
      have he'0 : e' = 0 := end_eq_zero_of_idem_of_augScalar_zero hn a e' he' f' hf' hc'
      have he1 : e = 𝟙 X := (sub_eq_zero.mp he'0).symm
      have hfst : (biprod.fst : Y ⊞ Z ⟶ Y) ≫ (biprod.inl : Y ⟶ Y ⊞ Z) = 𝟙 (Y ⊞ Z) := by
        have := congrArg (fun p : X ⟶ X => iso.inv ≫ p ≫ iso.hom) he1
        simpa [e, X, Category.assoc] using this
      have hidZ : (𝟙 Z : Z ⟶ Z) = 0 := by
        calc
          𝟙 Z = biprod.inr ≫ 𝟙 (Y ⊞ Z) ≫ biprod.snd := by simp
          _ = biprod.inr ≫ (biprod.fst ≫ biprod.inl) ≫ biprod.snd := by rw [hfst]
          _ = 0 := by simp
      exact (Limits.IsZero.iff_id_eq_zero Z).mpr hidZ

end Part5PairwiseAndIndecomposable

end OMA.P_mo_472235

theorem OMA.solution : type_of% @OMA.S_mo_472235.main := by
  intro k _ _ n hn _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_472235.finiteDimensional_X hn
  · exact OMA.P_mo_472235.isZero_X hn
  · exact OMA.P_mo_472235.indecomposable_P hn
  · exact OMA.P_mo_472235.pairwise_non_iso hn
  · exact OMA.P_mo_472235.finrank_homology_eq hn
