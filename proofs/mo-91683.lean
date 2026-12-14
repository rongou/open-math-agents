import OMAStatements.S_mo_91683

namespace OMA.P_mo_91683

open OMA.S_mo_91683
open scoped TensorProduct

/-! ### Section 1: Basic properties of `muAlg R n = AddMonoidAlgebra R (ZMod n)` and isomorphism with `R[T]/(T^n - 1)` -/

private lemma muGen_pow_nat (R : Type) [CommRing R] (n : ℕ) (m : ℕ) :
    (muGen R n) ^ m = AddMonoidAlgebra.single (m : ZMod n) (1 : R) := by
  induction m with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, muGen, AddMonoidAlgebra.single_mul_single, one_mul, Nat.cast_succ]

private lemma muGen_pow_n (R : Type) [CommRing R] (n : ℕ) :
    (muGen R n) ^ n = 1 := by
  rw [muGen_pow_nat, ZMod.natCast_self, AddMonoidAlgebra.one_def]

private lemma muComul_single (R : Type) [CommRing R] (n : ℕ) (m : ZMod n) :
    muComul R n (AddMonoidAlgebra.single m (1 : R)) =
      AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := by
  unfold muComul
  rw [AddMonoidAlgebra.lift_single, one_smul]
  simp [AddMonoidAlgebra.of_apply]

private lemma muCounit_single (R : Type) [CommRing R] (n : ℕ) (m : ZMod n) :
    muCounit R n (AddMonoidAlgebra.single m (1 : R)) = 1 := by
  unfold muCounit
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

private lemma pow_mod_eq_of_pow_eq_one {A : Type*} [Monoid A] {x : A} {n : ℕ}
    (hx : x ^ n = 1) (k : ℕ) : x ^ (k % n) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

private lemma zmod_val_one_eq_mod (n : ℕ) [NeZero n] : (1 : ZMod n).val = 1 % n := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      have : Fact (1 < m + 2) := ⟨by omega⟩
      rw [ZMod.val_one, Nat.mod_eq_of_lt (by omega)]

private noncomputable def zmodPowHom {A : Type*} [Monoid A] {n : ℕ} [NeZero n]
    (x : A) (hx : x ^ n = 1) : Multiplicative (ZMod n) →* A where
  toFun m := x ^ (Multiplicative.toAdd m).val
  map_one' := by
    change x ^ (0 : ZMod n).val = 1
    simp
  map_mul' a b := by
    change x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
      x ^ (Multiplicative.toAdd a).val * x ^ (Multiplicative.toAdd b).val
    rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hx, pow_add]

private lemma zmodPowHom_apply {A : Type*} [Monoid A] {n : ℕ} [NeZero n]
    (x : A) (hx : x ^ n = 1) (m : ZMod n) :
    zmodPowHom x hx (Multiplicative.ofAdd m) = x ^ m.val := rfl

private lemma adjoinRoot_pow_n_eq_C (R : Type) [CommRing R] (n : ℕ) (r : R) :
    (AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C r)) ^ n =
      algebraMap R (AdjoinRoot (Polynomial.X ^ n - Polynomial.C r)) r := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ n - Polynomial.C r)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

private noncomputable def muAlg_equiv_adjoinRoot (R : Type) [CommRing R] (n : ℕ) [NeZero n] :
    muAlg R n ≃ₐ[R] AdjoinRoot (Polynomial.X ^ n - (1 : Polynomial R)) := by
  let f : Polynomial R := Polynomial.X ^ n - (1 : Polynomial R)
  have hroot_n : (AdjoinRoot.root f) ^ n = 1 := by
    have h := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
    exact sub_eq_zero.mp h
  let toFun : muAlg R n →ₐ[R] AdjoinRoot f :=
    AddMonoidAlgebra.lift R (AdjoinRoot f) (ZMod n) (zmodPowHom (AdjoinRoot.root f) hroot_n)
  let invFun : AdjoinRoot f →ₐ[R] muAlg R n :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId R (muAlg R n)) (muGen R n) (by
      simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
        muGen_pow_n, sub_self])
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change toFun (invFun (AdjoinRoot.root f)) = AdjoinRoot.root f
    simp only [invFun, AdjoinRoot.liftAlgHom_root]
    change toFun (AddMonoidAlgebra.single (1 : ZMod n) (1 : R)) = AdjoinRoot.root f
    simp only [toFun, AddMonoidAlgebra.lift_single, one_smul, zmodPowHom_apply,
      zmod_val_one_eq_mod, pow_mod_eq_of_pow_eq_one hroot_n, pow_one]
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toFun, AddMonoidAlgebra.lift_single,
        one_smul, zmodPowHom_apply, map_pow, invFun, AdjoinRoot.liftAlgHom_root,
        muGen_pow_nat, ZMod.natCast_zmod_val]
    · ext

/-! ### Section 2: `n`-th root of unity and exact fpqc 1-cocycle condition -/

private lemma torsorCocycle_pow_n {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) :
    (torsorCocycle T) ^ n = 1 := by
  unfold torsorCocycle
  rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow, muGen_pow_n]
  change T.shearEquiv.symm (1 : B ⊗[R] muAlg R n) = 1
  exact map_one T.shearEquiv.symm

private noncomputable def tripleShear {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) :
    ((B ⊗[R] B) ⊗[R] B) ≃ₐ[R] ((B ⊗[R] muAlg R n) ⊗[R] muAlg R n) :=
  (Algebra.TensorProduct.assoc R R R B B B).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B) T.shearEquiv).trans
      ((Algebra.TensorProduct.assoc R R R B B (muAlg R n)).symm.trans
        (Algebra.TensorProduct.congr T.shearEquiv (AlgEquiv.refl : muAlg R n ≃ₐ[R] muAlg R n))))

private lemma congr_tmul_eq {R A₁ A₂ B₁ B₂ : Type} [CommRing R]
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra R A₁] [Algebra R A₂] [Algebra R B₁] [Algebra R B₂]
    (e₁ : A₁ ≃ₐ[R] A₂) (e₂ : B₁ ≃ₐ[R] B₂) (a : A₁) (b : B₁) :
    Algebra.TensorProduct.congr e₁ e₂ (a ⊗ₜ[R] b) = e₁ a ⊗ₜ[R] e₂ b := rfl

private lemma tripleShear_p12Star {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (u : B ⊗[R] B) :
    tripleShear T (p12Star R B u) = T.shearEquiv u ⊗ₜ[R] (1 : muAlg R n) := by
  let lhs : (B ⊗[R] B) →ₐ[R] ((B ⊗[R] muAlg R n) ⊗[R] muAlg R n) :=
    (tripleShear T).toAlgHom.comp (p12Star R B)
  let rhs : (B ⊗[R] B) →ₐ[R] ((B ⊗[R] muAlg R n) ⊗[R] muAlg R n) :=
    (Algebra.TensorProduct.includeLeft :
      (B ⊗[R] muAlg R n) →ₐ[R] ((B ⊗[R] muAlg R n) ⊗[R] muAlg R n)).comp T.shearEquiv.toAlgHom
  have hEq : lhs = rhs := by
    apply Algebra.TensorProduct.ext'
    intro b₁ b₂
    change tripleShear T ((b₁ ⊗ₜ[R] b₂) ⊗ₜ[R] (1 : B)) =
      T.shearEquiv (b₁ ⊗ₜ[R] b₂) ⊗ₜ[R] (1 : muAlg R n)
    simp only [tripleShear, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_tmul,
      congr_tmul_eq, T.shearEquiv_tmul, map_one, mul_one, Algebra.TensorProduct.assoc_symm_tmul]
    rfl
  exact DFunLike.congr_fun hEq u

private lemma tripleShear_p23Star_cocycle {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) :
    tripleShear T (p23Star R B (torsorCocycle T)) =
      ((1 : B) ⊗ₜ[R] (1 : muAlg R n)) ⊗ₜ[R] muGen R n := by
  change (Algebra.TensorProduct.congr T.shearEquiv (AlgEquiv.refl : muAlg R n ≃ₐ[R] muAlg R n))
    ((Algebra.TensorProduct.assoc R R R B B (muAlg R n)).symm
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B) T.shearEquiv)
        ((Algebra.TensorProduct.assoc R R R B B B)
          ((Algebra.TensorProduct.assoc R R R B B B).symm
            ((1 : B) ⊗ₜ[R] torsorCocycle T))))) =
    ((1 : B) ⊗ₜ[R] (1 : muAlg R n)) ⊗ₜ[R] muGen R n
  rw [AlgEquiv.apply_symm_apply, congr_tmul_eq]
  have hsh : T.shearEquiv (torsorCocycle T) = (1 : B) ⊗ₜ[R] muGen R n :=
    T.shearEquiv.apply_symm_apply _
  rw [hsh]
  change (Algebra.TensorProduct.congr T.shearEquiv (AlgEquiv.refl : muAlg R n ≃ₐ[R] muAlg R n))
    (((1 : B) ⊗ₜ[R] (1 : B)) ⊗ₜ[R] muGen R n) =
    ((1 : B) ⊗ₜ[R] (1 : muAlg R n)) ⊗ₜ[R] muGen R n
  rw [congr_tmul_eq]
  have h1 : T.shearEquiv ((1 : B) ⊗ₜ[R] (1 : B)) = (1 : B) ⊗ₜ[R] (1 : muAlg R n) := by
    change T.shearEquiv (1 : B ⊗[R] B) = 1
    exact map_one T.shearEquiv
  rw [h1]
  rfl

private lemma tripleShear_p13Star {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (u : B ⊗[R] B) :
    tripleShear T (p13Star R B u) =
      (Algebra.TensorProduct.assoc R R R B (muAlg R n) (muAlg R n)).symm
        ((Algebra.TensorProduct.map (AlgHom.id R B) (muComul R n)) (T.shearEquiv u)) := by
  let lhs : (B ⊗[R] B) →ₐ[R] ((B ⊗[R] muAlg R n) ⊗[R] muAlg R n) :=
    (tripleShear T).toAlgHom.comp (p13Star R B)
  let rhs : (B ⊗[R] B) →ₐ[R] ((B ⊗[R] muAlg R n) ⊗[R] muAlg R n) :=
    (Algebra.TensorProduct.assoc R R R B (muAlg R n) (muAlg R n)).symm.toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R B) (muComul R n)).comp T.shearEquiv.toAlgHom)
  have hstep : ∀ z : B ⊗[R] muAlg R n,
      (Algebra.TensorProduct.congr T.shearEquiv (AlgEquiv.refl : muAlg R n ≃ₐ[R] muAlg R n))
        ((Algebra.TensorProduct.assoc R R R B B (muAlg R n)).symm ((1 : B) ⊗ₜ[R] z)) =
      (Algebra.TensorProduct.map T.coact (AlgHom.id R (muAlg R n))) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b h =>
      rw [Algebra.TensorProduct.assoc_symm_tmul, congr_tmul_eq, T.shearEquiv_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have h1 : ((1 : B) ⊗ₜ[R] (1 : muAlg R n)) * T.coact b = T.coact b := one_mul _
      rw [h1]
      rfl
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
  have hEq : lhs = rhs := by
    apply Algebra.TensorProduct.ext'
    intro b₁ b₂
    change tripleShear T (p13Star R B (b₁ ⊗ₜ[R] b₂)) =
      (Algebra.TensorProduct.assoc R R R B (muAlg R n) (muAlg R n)).symm
        ((Algebra.TensorProduct.map (AlgHom.id R B) (muComul R n)) (T.shearEquiv (b₁ ⊗ₜ[R] b₂)))
    have hp13 : p13Star R B (b₁ ⊗ₜ[R] b₂) = (b₁ ⊗ₜ[R] (1 : B)) ⊗ₜ[R] b₂ := by
      simp [p13Star]
    have hsplit : (b₁ ⊗ₜ[R] (1 : B)) ⊗ₜ[R] b₂ =
        ((b₁ ⊗ₜ[R] (1 : B)) ⊗ₜ[R] (1 : B)) * (((1 : B) ⊗ₜ[R] (1 : B)) ⊗ₜ[R] b₂) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hp13, hsplit, map_mul, T.shearEquiv_tmul, map_mul, map_mul]
    congr 1
    · simp only [tripleShear, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_tmul,
        congr_tmul_eq, T.shearEquiv_tmul, map_one, mul_one,
        Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change ((b₁ ⊗ₜ[R] (1 : muAlg R n)) ⊗ₜ[R] (1 : muAlg R n)) =
        (Algebra.TensorProduct.assoc R R R B (muAlg R n) (muAlg R n)).symm
          (b₁ ⊗ₜ[R] ((1 : muAlg R n) ⊗ₜ[R] (1 : muAlg R n)))
      simp
    · simp only [tripleShear, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_tmul,
        congr_tmul_eq]
      have hsh : T.shearEquiv ((1 : B) ⊗ₜ[R] b₂) = T.coact b₂ := by
        rw [T.shearEquiv_tmul]
        exact one_mul _
      rw [hsh]
      change (Algebra.TensorProduct.congr T.shearEquiv (AlgEquiv.refl : muAlg R n ≃ₐ[R] muAlg R n))
        ((Algebra.TensorProduct.assoc R R R B B (muAlg R n)).symm ((1 : B) ⊗ₜ[R] T.coact b₂)) = _
      rw [hstep (T.coact b₂)]
      have hco := DFunLike.congr_fun T.coassoc b₂
      simp only [AlgHom.comp_apply] at hco
      exact (AlgEquiv.eq_symm_apply _).mpr hco
  exact DFunLike.congr_fun hEq u

private lemma torsorCocycle_cocycle {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) :
    p12Star R B (torsorCocycle T) * p23Star R B (torsorCocycle T) =
      p13Star R B (torsorCocycle T) := by
  apply (tripleShear T).injective
  rw [map_mul, tripleShear_p12Star, tripleShear_p23Star_cocycle, tripleShear_p13Star]
  have hsh : T.shearEquiv (torsorCocycle T) = (1 : B) ⊗ₜ[R] muGen R n :=
    T.shearEquiv.apply_symm_apply _
  rw [hsh, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, muGen, muComul_single]
  simp only [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

/-! ### Section 3: Weight-`m` eigenspaces and local triviality `B ⊗[R] L_m ≃ₗ[B] B` -/

private lemma mem_descendedLineBundle_iff {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (b : B) :
    b ∈ descendedLineBundle T ↔ T.coact b = b ⊗ₜ[R] muGen R n := by
  unfold descendedLineBundle
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.includeLeft_apply, LinearMap.mulLeft_apply]
  rw [← T.shearEquiv.injective.eq_iff, map_mul, T.shearEquiv_tmul, T.shearEquiv_tmul,
    map_one, mul_one]
  have h1 : ((1 : B) ⊗ₜ[R] (1 : muAlg R n)) * T.coact b = T.coact b := one_mul _
  have h2 : T.shearEquiv (torsorCocycle T) = (1 : B) ⊗ₜ[R] muGen R n :=
    T.shearEquiv.apply_symm_apply _
  rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private noncomputable def muCoord (R : Type) [CommRing R] (n : ℕ) (m : ZMod n) :
    muAlg R n →ₗ[R] R where
  toFun h := h.coeff m
  map_add' x y := by simp
  map_smul' r x := by simp

private lemma muCoord_single (R : Type) [CommRing R] (n : ℕ) (m k : ZMod n) (r : R) :
    muCoord R n m (AddMonoidAlgebra.single k r) = if k = m then r else 0 := by
  change (AddMonoidAlgebra.single k r).coeff m = if k = m then r else 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private noncomputable def coeffMap (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    (n : ℕ) (m : ZMod n) : (B ⊗[R] muAlg R n) →ₗ[R] B :=
  (TensorProduct.rid R B).toLinearMap.comp (LinearMap.lTensor B (muCoord R n m))

private lemma coeffMap_tmul (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    (n : ℕ) (m : ZMod n) (b : B) (h : muAlg R n) :
    coeffMap R B n m (b ⊗ₜ[R] h) = (muCoord R n m h) • b := by
  simp [coeffMap]

private lemma muAlg_eq_sum_single (R : Type) [CommRing R] (n : ℕ) [NeZero n] (h : muAlg R n) :
    h = ∑ m : ZMod n, muCoord R n m h • AddMonoidAlgebra.single m (1 : R) := by
  ext k
  change h.coeff k = (∑ m : ZMod n, h.coeff m • AddMonoidAlgebra.single m (1 : R)).coeff k
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma tensor_muAlg_eq_sum (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    (n : ℕ) [NeZero n] (z : B ⊗[R] muAlg R n) :
    z = ∑ m : ZMod n, coeffMap R B n m z ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b h =>
    conv_lhs => rw [muAlg_eq_sum_single R n h]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeffMap_tmul, TensorProduct.smul_tmul]
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ← ih₁, ← ih₂]

private noncomputable def weightSubmodule {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (m : ZMod n) : Submodule R B :=
  LinearMap.ker
    (T.coact.toLinearMap -
      ((TensorProduct.mk R B (muAlg R n)).flip (AddMonoidAlgebra.single m (1 : R))))

private lemma mem_weightSubmodule_iff {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (m : ZMod n) (b : B) :
    b ∈ weightSubmodule T m ↔ T.coact b = b ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := by
  unfold weightSubmodule
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

private noncomputable def weightProj {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (m : ZMod n) : B →ₗ[R] B :=
  (coeffMap R B n m).comp T.coact.toLinearMap

private lemma coact_weightProj {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} [NeZero n] (T : MuTorsor R n B) (m : ZMod n) (b : B) :
    T.coact (weightProj T m b) = weightProj T m b ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := by
  let extract : ((B ⊗[R] muAlg R n) ⊗[R] muAlg R n) →ₗ[R] (B ⊗[R] muAlg R n) :=
    (TensorProduct.rid R (B ⊗[R] muAlg R n)).toLinearMap.comp
      (LinearMap.lTensor (B ⊗[R] muAlg R n) (muCoord R n m))
  have hco := DFunLike.congr_fun T.coassoc b
  simp only [AlgHom.comp_apply] at hco
  have hco' : (Algebra.TensorProduct.map T.coact (AlgHom.id R (muAlg R n))) (T.coact b) =
      (Algebra.TensorProduct.assoc R R R B (muAlg R n) (muAlg R n)).symm
        ((Algebra.TensorProduct.map (AlgHom.id R B) (muComul R n)) (T.coact b)) :=
    (AlgEquiv.eq_symm_apply _).mpr hco
  have hex := congrArg extract hco'
  have hdec : T.coact b =
      ∑ k : ZMod n, weightProj T k b ⊗ₜ[R] AddMonoidAlgebra.single k (1 : R) :=
    tensor_muAlg_eq_sum R B n (T.coact b)
  rw [hdec] at hex
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, muComul_single,
    Algebra.TensorProduct.assoc_symm_tmul] at hex
  have hlhs : ∀ k : ZMod n,
      extract (T.coact (weightProj T k b) ⊗ₜ[R] AddMonoidAlgebra.single k (1 : R)) =
        if k = m then T.coact (weightProj T k b) else 0 := by
    intro k
    simp only [extract, LinearMap.comp_apply, LinearMap.lTensor_tmul, muCoord_single,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    split_ifs <;> simp
  have hrhs : ∀ k : ZMod n,
      extract ((weightProj T k b ⊗ₜ[R] AddMonoidAlgebra.single k (1 : R)) ⊗ₜ[R]
        AddMonoidAlgebra.single k (1 : R)) =
        if k = m then weightProj T k b ⊗ₜ[R] AddMonoidAlgebra.single k (1 : R) else 0 := by
    intro k
    simp only [extract, LinearMap.comp_apply, LinearMap.lTensor_tmul, muCoord_single,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    split_ifs <;> simp
  simp only [hlhs, hrhs, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hex
  exact hex

private noncomputable def weightProjSub {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} [NeZero n] (T : MuTorsor R n B) (m : ZMod n) : B →ₗ[R] weightSubmodule T m :=
  LinearMap.codRestrict (weightSubmodule T m) (weightProj T m)
    (fun b => (mem_weightSubmodule_iff T m _).mpr (coact_weightProj T m b))

private lemma weightProjSub_of_mem {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} [NeZero n] (T : MuTorsor R n B) (m : ZMod n) (x : weightSubmodule T m) :
    weightProjSub T m x.1 = x := by
  ext
  change coeffMap R B n m (T.coact x.1) = x.1
  rw [(mem_weightSubmodule_iff T m x.1).mp x.2, coeffMap_tmul, muCoord_single, if_pos rfl, one_smul]

private noncomputable def weightMulLinear {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (m : ZMod n) :
    (B ⊗[R] weightSubmodule T m) →ₗ[B] B :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b =>
        { toFun := fun x => b * x.1
          map_add' := fun x y => by simp [mul_add]
          map_smul' := fun r x => by
            simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, Algebra.smul_def]
            ring }
      map_add' := fun b₁ b₂ => by ext x; simp [add_mul]
      map_smul' := fun b₁ b₂ => by ext x; simp [mul_assoc] }

private lemma weightMulLinear_tmul {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (m : ZMod n) (b : B) (x : weightSubmodule T m) :
    weightMulLinear T m (b ⊗ₜ[R] x) = b * x.1 := rfl

private noncomputable def weightMulEquiv {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} [NeZero n] (T : MuTorsor R n B) (m : ZMod n) :
    (B ⊗[R] weightSubmodule T m) ≃ₗ[B] B := by
  let invR : B →ₗ[R] (B ⊗[R] weightSubmodule T m) :=
    (LinearMap.lTensor B (weightProjSub T m)).comp
      (T.shearEquiv.symm.toLinearMap.comp
        ((TensorProduct.mk R B (muAlg R n)).flip (AddMonoidAlgebra.single m (1 : R))))
  have hmul_comp : ∀ w : B ⊗[R] B,
      weightMulLinear T m (LinearMap.lTensor B (weightProjSub T m) w) =
        coeffMap R B n m (T.shearEquiv w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ =>
      simp only [LinearMap.lTensor_tmul, weightMulLinear_tmul, T.shearEquiv_tmul]
      change b₁ * coeffMap R B n m (T.coact b₂) =
        coeffMap R B n m ((b₁ ⊗ₜ[R] (1 : muAlg R n)) * T.coact b₂)
      have hlin : ∀ z : B ⊗[R] muAlg R n,
          b₁ * coeffMap R B n m z = coeffMap R B n m ((b₁ ⊗ₜ[R] (1 : muAlg R n)) * z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul c h =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, coeffMap_tmul,
            Algebra.smul_def]
          ring
        | add z₁ z₂ ih₁ ih₂ =>
          simp only [mul_add, map_add, ih₁, ih₂]
      exact hlin (T.coact b₂)
    | add w₁ w₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
  have hright : Function.RightInverse invR (weightMulLinear T m) := by
    intro b
    change weightMulLinear T m
      (LinearMap.lTensor B (weightProjSub T m)
        (T.shearEquiv.symm (b ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)))) = b
    rw [hmul_comp, T.shearEquiv.apply_symm_apply, coeffMap_tmul, muCoord_single,
      if_pos rfl, one_smul]
  have hleft : Function.LeftInverse invR (weightMulLinear T m) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      change LinearMap.lTensor B (weightProjSub T m)
        (T.shearEquiv.symm ((b * x.1) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R))) = b ⊗ₜ[R] x
      have hsh : T.shearEquiv (b ⊗ₜ[R] x.1) = (b * x.1) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := by
        rw [T.shearEquiv_tmul, (mem_weightSubmodule_iff T m x.1).mp x.2,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [← hsh, T.shearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, weightProjSub_of_mem]
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
  exact LinearEquiv.ofBijective (weightMulLinear T m) ⟨hleft.injective, hright.surjective⟩

private lemma descendedLineBundle_eq_weightOne {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] {n : ℕ} (T : MuTorsor R n B) :
    descendedLineBundle T = weightSubmodule T 1 := by
  ext b
  rw [mem_descendedLineBundle_iff, mem_weightSubmodule_iff]
  rfl

private noncomputable def lineBundleTriv {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} [NeZero n] (T : MuTorsor R n B) :
    (B ⊗[R] descendedLineBundle T) ≃ₗ[B] B :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (LinearEquiv.ofEq _ _ (descendedLineBundle_eq_weightOne T))).trans (weightMulEquiv T 1)

private lemma lineBundleTriv_tmul {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} [NeZero n] (T : MuTorsor R n B) (b : B) (x : descendedLineBundle T) :
    lineBundleTriv T (b ⊗ₜ[R] x) = b * x.1 := rfl

/-! ### Section 4: Canonical trivialization `phi : (⨂[R] (_ : Fin n), descendedLineBundle T) ≃ₗ[R] R` -/

private noncomputable def weightZeroEquiv {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} [NeZero n] (T : MuTorsor R n B) :
    R ≃ₗ[R] weightSubmodule T 0 := by
  have : Module.FaithfullyFlat R B := T.faithfullyFlat
  let toL0 : R →ₗ[R] weightSubmodule T 0 :=
    LinearMap.codRestrict (weightSubmodule T 0) (Algebra.linearMap R B) (fun r => by
      rw [mem_weightSubmodule_iff]
      change T.coact (algebraMap R B r) = algebraMap R B r ⊗ₜ[R] AddMonoidAlgebra.single 0 (1 : R)
      rw [AlgHom.commutes]
      simp only [Algebra.TensorProduct.algebraMap_apply, AddMonoidAlgebra.one_def])
  have hbij_lTensor : Function.Bijective (LinearMap.lTensor B toL0) := by
    have hcomp : (weightMulEquiv T 0).toLinearMap.restrictScalars R ∘ₗ (LinearMap.lTensor B toL0) =
        (TensorProduct.rid R B).toLinearMap := by
      apply TensorProduct.ext
      ext b
      change b * algebraMap R B 1 = (1 : R) • b
      rw [map_one, mul_one, one_smul]
    have hbij_comp : Function.Bijective
        ((weightMulEquiv T 0).toLinearMap.restrictScalars R ∘ₗ (LinearMap.lTensor B toL0)) := by
      rw [hcomp]
      exact (TensorProduct.rid R B).bijective
    exact (Function.Bijective.of_comp_iff' (weightMulEquiv T 0).bijective _).mp hbij_comp
  have hbij : Function.Bijective toL0 :=
    (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R B (f := toL0)).mp hbij_lTensor
  exact LinearEquiv.ofBijective toL0 hbij

private noncomputable def multKLinear {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (k : ℕ) :
    (B ⊗[R] PiTensorProduct R (fun _ : Fin k => descendedLineBundle T)) →ₗ[R] B :=
  TensorProduct.lift
    { toFun := fun b =>
        PiTensorProduct.lift
          { toFun := fun f => b * ∏ i : Fin k, (f i).1
            map_update_add' := fun f i x y => by
              classical
              have hrest : ∀ (z : descendedLineBundle T),
                  ∏ j ∈ Finset.univ.erase i, (Function.update f i z j).1 =
                    ∏ j ∈ Finset.univ.erase i, (f j).1 := fun z =>
                Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i (x + y) j).1)
                  (Finset.mem_univ i),
                ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i x j).1)
                  (Finset.mem_univ i),
                ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i y j).1)
                  (Finset.mem_univ i),
                Function.update_self, Function.update_self, Function.update_self,
                Submodule.coe_add, hrest (x + y), hrest x, hrest y]
              ring
            map_update_smul' := fun f i r x => by
              classical
              have hrest : ∀ (z : descendedLineBundle T),
                  ∏ j ∈ Finset.univ.erase i, (Function.update f i z j).1 =
                    ∏ j ∈ Finset.univ.erase i, (f j).1 := fun z =>
                Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i (r • x) j).1)
                  (Finset.mem_univ i),
                ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i x j).1)
                  (Finset.mem_univ i),
                Function.update_self, Function.update_self, Submodule.coe_smul_of_tower,
                hrest (r • x), hrest x, Algebra.smul_def, Algebra.smul_def]
              ring }
      map_add' := fun b₁ b₂ => by
        apply PiTensorProduct.ext
        ext f
        simp [add_mul]
      map_smul' := fun r b => by
        apply PiTensorProduct.ext
        ext f
        simp [Algebra.smul_def, mul_assoc] }

private lemma multKLinear_tmul_tprod {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) (k : ℕ) (b : B) (f : Fin k → descendedLineBundle T) :
    multKLinear T k (b ⊗ₜ[R] PiTensorProduct.tprod R f) = b * ∏ i : Fin k, (f i).1 := by
  simp [multKLinear]

private lemma multKLinear_bijective {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} [NeZero n] (T : MuTorsor R n B) :
    ∀ k : ℕ, Function.Bijective (multKLinear T k) := by
  intro k
  induction k with
  | zero =>
    let inv0 : B →ₗ[R] (B ⊗[R] PiTensorProduct R (fun _ : Fin 0 => descendedLineBundle T)) :=
      (TensorProduct.mk R B _).flip (PiTensorProduct.tprod R Fin.elim0)
    have hright : Function.RightInverse inv0 (multKLinear T 0) := by
      intro b
      change multKLinear T 0 (b ⊗ₜ[R] PiTensorProduct.tprod R Fin.elim0) = b
      rw [multKLinear_tmul_tprod, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hleft : Function.LeftInverse inv0 (multKLinear T 0) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b t =>
        induction t using PiTensorProduct.induction_on with
        | smul_tprod r f =>
          have hf : f = Fin.elim0 := funext fun i => i.elim0
          subst hf
          rw [TensorProduct.tmul_smul, map_smul, map_smul, multKLinear_tmul_tprod,
            Finset.univ_eq_empty, Finset.prod_empty, mul_one]
          rfl
        | add t₁ t₂ ih₁ ih₂ =>
          simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
      | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
    exact ⟨hleft.injective, hright.surjective⟩
  | succ k ih =>
    let invK : B →ₗ[R] (B ⊗[R] PiTensorProduct R (fun _ : Fin k => descendedLineBundle T)) :=
      (LinearEquiv.ofBijective (multKLinear T k) ih).symm.toLinearMap
    have hinvK_left : ∀ z, invK (multKLinear T k z) = z :=
      (LinearEquiv.ofBijective (multKLinear T k) ih).symm_apply_apply
    have hinvK_right : ∀ b, multKLinear T k (invK b) = b :=
      (LinearEquiv.ofBijective (multKLinear T k) ih).apply_symm_apply
    let inv1 : B →ₗ[R] (B ⊗[R] descendedLineBundle T) :=
      (lineBundleTriv T).symm.toLinearMap.restrictScalars R
    have hinv1_left : ∀ z, inv1 (lineBundleTriv T z) = z :=
      (lineBundleTriv T).symm_apply_apply
    have hinv1_right : ∀ b, lineBundleTriv T (inv1 b) = b :=
      (lineBundleTriv T).apply_symm_apply
    let snocFor (f : Fin k → descendedLineBundle T) :
        (B ⊗[R] descendedLineBundle T) →ₗ[R]
          (B ⊗[R] PiTensorProduct R (fun _ : Fin (k + 1) => descendedLineBundle T)) :=
      TensorProduct.lift
        { toFun := fun b =>
            { toFun := fun x =>
                b ⊗ₜ[R] PiTensorProduct.tprod R
                  (Fin.snoc (α := fun _ => descendedLineBundle T) f x)
              map_add' := fun x y => by
                have hsnoc : Fin.snoc (α := fun _ => descendedLineBundle T) f (x + y) =
                    Function.update (Fin.snoc (α := fun _ => descendedLineBundle T) f x)
                      (Fin.last k) (x + y) := by
                  ext i
                  refine Fin.lastCases ?_ ?_ i
                  · simp
                  · intro j; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
                have hfx : Fin.snoc (α := fun _ => descendedLineBundle T) f x =
                    Function.update (Fin.snoc (α := fun _ => descendedLineBundle T) f x)
                      (Fin.last k) x := by
                  ext i
                  refine Fin.lastCases ?_ ?_ i
                  · simp
                  · intro j; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
                have hfy : Fin.snoc (α := fun _ => descendedLineBundle T) f y =
                    Function.update (Fin.snoc (α := fun _ => descendedLineBundle T) f x)
                      (Fin.last k) y := by
                  ext i
                  refine Fin.lastCases ?_ ?_ i
                  · simp
                  · intro j; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
                rw [hsnoc, (PiTensorProduct.tprod R).map_update_add, ← hfx, ← hfy,
                  TensorProduct.tmul_add]
              map_smul' := fun r x => by
                have hsnoc : Fin.snoc (α := fun _ => descendedLineBundle T) f (r • x) =
                    Function.update (Fin.snoc (α := fun _ => descendedLineBundle T) f x)
                      (Fin.last k) (r • x) := by
                  ext i
                  refine Fin.lastCases ?_ ?_ i
                  · simp
                  · intro j; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
                have hfx : Fin.snoc (α := fun _ => descendedLineBundle T) f x =
                    Function.update (Fin.snoc (α := fun _ => descendedLineBundle T) f x)
                      (Fin.last k) x := by
                  ext i
                  refine Fin.lastCases ?_ ?_ i
                  · simp
                  · intro j; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
                rw [hsnoc, (PiTensorProduct.tprod R).map_update_smul, ← hfx,
                  TensorProduct.tmul_smul, RingHom.id_apply] }
          map_add' := fun b₁ b₂ => by ext x; simp [TensorProduct.add_tmul]
          map_smul' := fun r b => by ext x; simp [TensorProduct.smul_tmul'] }
    let snocStep : (B ⊗[R] PiTensorProduct R (fun _ : Fin k => descendedLineBundle T)) →ₗ[R]
        (B ⊗[R] PiTensorProduct R (fun _ : Fin (k + 1) => descendedLineBundle T)) :=
      TensorProduct.lift
        { toFun := fun b =>
            PiTensorProduct.lift
              { toFun := fun f => snocFor f (inv1 b)
                map_update_add' := fun f i x y => by
                  have hlin : ∀ w : B ⊗[R] descendedLineBundle T,
                      snocFor (Function.update f i (x + y)) w =
                        snocFor (Function.update f i x) w + snocFor (Function.update f i y) w := by
                    intro w
                    induction w using TensorProduct.induction_on with
                    | zero => simp
                    | tmul c z =>
                      simp only [snocFor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
                      have hupd : ∀ u : descendedLineBundle T,
                          Fin.snoc (α := fun _ => descendedLineBundle T) (Function.update f i u) z =
                            Function.update (Fin.snoc (α := fun _ => descendedLineBundle T) f z)
                              i.castSucc u := by
                        intro u; ext j
                        refine Fin.lastCases ?_ ?_ j
                        · simp [Fin.ne_of_gt (Fin.castSucc_lt_last i)]
                        · intro l
                          by_cases hli : l = i
                          · subst hli; simp
                          · simp [Fin.snoc_castSucc, hli, Fin.castSucc_inj]
                      rw [hupd (x + y), hupd x, hupd y,
                        (PiTensorProduct.tprod R).map_update_add, TensorProduct.tmul_add]
                    | add w₁ w₂ ih₁ ih₂ =>
                      simp only [map_add, ih₁, ih₂]; abel
                  exact hlin (inv1 b)
                map_update_smul' := fun f i r x => by
                  have hlin : ∀ w : B ⊗[R] descendedLineBundle T,
                      snocFor (Function.update f i (r • x)) w =
                        r • snocFor (Function.update f i x) w := by
                    intro w
                    induction w using TensorProduct.induction_on with
                    | zero => simp
                    | tmul c z =>
                      simp only [snocFor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
                      have hupd : ∀ u : descendedLineBundle T,
                          Fin.snoc (α := fun _ => descendedLineBundle T) (Function.update f i u) z =
                            Function.update (Fin.snoc (α := fun _ => descendedLineBundle T) f z)
                              i.castSucc u := by
                        intro u; ext j
                        refine Fin.lastCases ?_ ?_ j
                        · simp [Fin.ne_of_gt (Fin.castSucc_lt_last i)]
                        · intro l
                          by_cases hli : l = i
                          · subst hli; simp
                          · simp [Fin.snoc_castSucc, hli, Fin.castSucc_inj]
                      rw [hupd (r • x), hupd x,
                        (PiTensorProduct.tprod R).map_update_smul, TensorProduct.tmul_smul]
                    | add w₁ w₂ ih₁ ih₂ =>
                      simp only [map_add, smul_add, ih₁, ih₂]
                  exact hlin (inv1 b) }
          map_add' := fun b₁ b₂ => by
            apply PiTensorProduct.ext; ext f; simp [map_add]
          map_smul' := fun r b => by
            apply PiTensorProduct.ext; ext f; simp [map_smul] }
    have hsnocStep_tmul : ∀ (b : B) (f : Fin k → descendedLineBundle T),
        snocStep (b ⊗ₜ[R] PiTensorProduct.tprod R f) = snocFor f (inv1 b) := by
      intro b f
      simp [snocStep]
    have hsnoc_mul : ∀ (f : Fin k → descendedLineBundle T) (w : B ⊗[R] descendedLineBundle T),
        multKLinear T (k + 1) (snocFor f w) =
          lineBundleTriv T w * ∏ i : Fin k, (f i).1 := by
      intro f w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul c x =>
        simp only [snocFor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          multKLinear_tmul_tprod, lineBundleTriv_tmul, Fin.prod_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last]
        ring
      | add w₁ w₂ ih₁ ih₂ =>
        simp only [map_add, add_mul, ih₁, ih₂]
    have hstep_mul : ∀ z, multKLinear T (k + 1) (snocStep z) = multKLinear T k z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b t =>
        induction t using PiTensorProduct.induction_on with
        | smul_tprod r f =>
          rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul]
          congr 1
          rw [hsnocStep_tmul, hsnoc_mul, hinv1_right, multKLinear_tmul_tprod]
        | add t₁ t₂ ih₁ ih₂ =>
          simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
      | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
    let invSucc : B →ₗ[R]
        (B ⊗[R] PiTensorProduct R (fun _ : Fin (k + 1) => descendedLineBundle T)) :=
      snocStep.comp invK
    have hright : Function.RightInverse invSucc (multKLinear T (k + 1)) := by
      intro b
      simp only [invSucc, LinearMap.comp_apply, hstep_mul, hinvK_right]
    have hleft : Function.LeftInverse invSucc (multKLinear T (k + 1)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b t =>
        induction t using PiTensorProduct.induction_on with
        | smul_tprod r g =>
          rw [TensorProduct.tmul_smul, map_smul, map_smul]
          congr 1
          let f : Fin k → descendedLineBundle T := Fin.init g
          let x : descendedLineBundle T := g (Fin.last k)
          have hfg : Fin.snoc (α := fun _ => descendedLineBundle T) f x = g :=
            Fin.snoc_init_self g
          have hmul_eq : multKLinear T (k + 1) (b ⊗ₜ[R] PiTensorProduct.tprod R g) =
              multKLinear T k ((b * x.1) ⊗ₜ[R] PiTensorProduct.tprod R f) := by
            rw [multKLinear_tmul_tprod, multKLinear_tmul_tprod, Fin.prod_univ_castSucc]
            change b * ((∏ i : Fin k, (f i).1) * x.1) = b * x.1 * ∏ i : Fin k, (f i).1
            ring
          simp only [invSucc, LinearMap.comp_apply, hmul_eq, hinvK_left, hsnocStep_tmul]
          have hbx : inv1 (b * x.1) = b ⊗ₜ[R] x := by
            rw [← lineBundleTriv_tmul T b x, hinv1_left]
          rw [hbx]
          simp only [snocFor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, hfg]
        | add t₁ t₂ ih₁ ih₂ =>
          simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
      | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
    exact ⟨hleft.injective, hright.surjective⟩

private noncomputable def canonicalTrivialization {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] {n : ℕ} [NeZero n] (T : MuTorsor R n B) :
    { phi : (PiTensorProduct R (fun _ : Fin n => descendedLineBundle T)) ≃ₗ[R] R //
      ∀ f : Fin n → descendedLineBundle T,
        algebraMap R B (phi (PiTensorProduct.tprod R f)) = ∏ i : Fin n, (f i).1 } := by
  have : Module.FaithfullyFlat R B := T.faithfullyFlat
  have hprod_mem : ∀ f : Fin n → descendedLineBundle T,
      (∏ i : Fin n, (f i).1) ∈ weightSubmodule T 0 := by
    intro f
    rw [mem_weightSubmodule_iff, map_prod]
    have hstep : ∀ i : Fin n, T.coact (f i).1 = (f i).1 ⊗ₜ[R] muGen R n :=
      fun i => (mem_descendedLineBundle_iff T (f i).1).mp (f i).2
    simp only [hstep]
    have hprod_tmul : ∀ (s : Finset (Fin n)),
        (∏ i ∈ s, ((f i).1 ⊗ₜ[R] muGen R n)) = (∏ i ∈ s, (f i).1) ⊗ₜ[R] ((muGen R n) ^ s.card) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty =>
        simp
        rfl
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
          ih, Algebra.TensorProduct.tmul_mul_tmul, pow_succ']
    rw [hprod_tmul Finset.univ, Finset.card_univ, Fintype.card_fin, muGen_pow_n,
      AddMonoidAlgebra.one_def]
  let prodToL0 : MultilinearMap R (fun _ : Fin n => descendedLineBundle T) (weightSubmodule T 0) :=
    { toFun := fun f => ⟨∏ i : Fin n, (f i).1, hprod_mem f⟩
      map_update_add' := fun f i x y => by
        classical
        ext
        have hrest : ∀ (z : descendedLineBundle T),
            ∏ j ∈ Finset.univ.erase i, (Function.update f i z j).1 =
              ∏ j ∈ Finset.univ.erase i, (f j).1 := fun z =>
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        change ∏ j : Fin n, (Function.update f i (x + y) j).1 =
          (∏ j : Fin n, (Function.update f i x j).1) + (∏ j : Fin n, (Function.update f i y j).1)
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i (x + y) j).1)
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i x j).1)
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i y j).1)
            (Finset.mem_univ i),
          Function.update_self, Function.update_self, Function.update_self,
          Submodule.coe_add, hrest (x + y), hrest x, hrest y, add_mul]
      map_update_smul' := fun f i r x => by
        classical
        ext
        have hrest : ∀ (z : descendedLineBundle T),
            ∏ j ∈ Finset.univ.erase i, (Function.update f i z j).1 =
              ∏ j ∈ Finset.univ.erase i, (f j).1 := fun z =>
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        change ∏ j : Fin n, (Function.update f i (r • x) j).1 =
          r • (∏ j : Fin n, (Function.update f i x j).1)
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i (r • x) j).1)
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update f i x j).1)
            (Finset.mem_univ i),
          Function.update_self, Function.update_self, Submodule.coe_smul_of_tower,
          hrest (r • x), hrest x, Algebra.smul_def, Algebra.smul_def]
        ring }
  let phiLin : (PiTensorProduct R (fun _ : Fin n => descendedLineBundle T)) →ₗ[R] R :=
    (weightZeroEquiv T).symm.toLinearMap.comp (PiTensorProduct.lift prodToL0)
  have hphi_eq : ∀ f : Fin n → descendedLineBundle T,
      algebraMap R B (phiLin (PiTensorProduct.tprod R f)) = ∏ i : Fin n, (f i).1 := by
    intro f
    have h1 : weightZeroEquiv T (phiLin (PiTensorProduct.tprod R f)) = prodToL0 f := by
      simp [phiLin]
    exact congrArg Subtype.val h1
  have hbij_lTensor : Function.Bijective (LinearMap.lTensor B phiLin) := by
    have hcomp : (TensorProduct.rid R B).toLinearMap ∘ₗ (LinearMap.lTensor B phiLin) =
        multKLinear T n := by
      apply TensorProduct.ext
      apply LinearMap.ext
      intro b
      apply PiTensorProduct.ext
      ext f
      change (TensorProduct.rid R B) (b ⊗ₜ[R] phiLin (PiTensorProduct.tprod R f)) =
        multKLinear T n (b ⊗ₜ[R] PiTensorProduct.tprod R f)
      rw [TensorProduct.rid_tmul, multKLinear_tmul_tprod, Algebra.smul_def, hphi_eq, mul_comm]
    have hbij_comp : Function.Bijective
        ((TensorProduct.rid R B).toLinearMap ∘ₗ (LinearMap.lTensor B phiLin)) := by
      rw [hcomp]
      exact multKLinear_bijective T n
    exact (Function.Bijective.of_comp_iff' (TensorProduct.rid R B).bijective _).mp hbij_comp
  letI : AddCommGroup (PiTensorProduct R (fun _ : Fin n => descendedLineBundle T)) :=
    Module.addCommMonoidToAddCommGroup R
  have hbij : Function.Bijective phiLin :=
    (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R B (f := phiLin)).mp hbij_lTensor
  exact ⟨LinearEquiv.ofBijective phiLin hbij, hphi_eq⟩

/-! ### Section 5: Converse Kummer construction on `kummerAlg R n u = AdjoinRoot (X^n - C u)` -/

private lemma kummerPoly_monic (R : Type) [CommRing R] (n : ℕ) [NeZero n] (u : Rˣ) :
    (Polynomial.X ^ n - Polynomial.C (u : R)).Monic :=
  Polynomial.monic_X_pow_sub_C (u : R) (NeZero.ne n)

private lemma kummerAlg_faithfullyFlat (R : Type) [CommRing R] (n : ℕ) [NeZero n] (u : Rˣ) :
    Module.FaithfullyFlat R (kummerAlg R n u) := by
  by_cases hnt : Nontrivial R
  · let pb := AdjoinRoot.powerBasis' (kummerPoly_monic R n u)
    have hdim : pb.dim = n := by
      change (Polynomial.X ^ n - Polynomial.C (u : R)).natDegree = n
      exact Polynomial.natDegree_X_pow_sub_C
    have : Nonempty (Fin pb.dim) := ⟨⟨0, hdim.symm ▸ Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
    exact Module.FaithfullyFlat.of_linearEquiv R (Fin pb.dim →₀ R) pb.basis.repr
  · have hsubR : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have hsubB : Subsingleton (kummerAlg R n u) := by
      refine ⟨fun x y => ?_⟩
      have h10 : (1 : kummerAlg R n u) = 0 := by
        rw [← map_one (algebraMap R (kummerAlg R n u)), ← map_zero (algebraMap R (kummerAlg R n u)),
          Subsingleton.elim (1 : R) 0]
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [h10]
        _ = 0 := mul_zero x
        _ = y * 0 := (mul_zero y).symm
        _ = y * 1 := by rw [h10]
        _ = y := mul_one y
    let e : kummerAlg R n u ≃ₗ[R] R :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        map_add' := fun _ _ => Subsingleton.elim _ _
        map_smul' := fun _ _ => Subsingleton.elim _ _
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
    exact Module.FaithfullyFlat.of_linearEquiv R R e

private noncomputable def kummerTorsor (R : Type) [CommRing R] (n : ℕ) [NeZero n] (u : Rˣ) :
    MuTorsor R n (kummerAlg R n u) := by
  let f : Polynomial R := Polynomial.X ^ n - Polynomial.C (u : R)
  let B := kummerAlg R n u
  let α : B := AdjoinRoot.root f
  have hαn : α ^ n = algebraMap R B (u : R) := adjoinRoot_pow_n_eq_C R n (u : R)
  let coact : B →ₐ[R] (B ⊗[R] muAlg R n) :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId R (B ⊗[R] muAlg R n)) (α ⊗ₜ[R] muGen R n) (by
      simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        Algebra.TensorProduct.tmul_pow, hαn, muGen_pow_n]
      change (algebraMap R B (u : R) ⊗ₜ[R] (1 : muAlg R n)) -
        algebraMap R (B ⊗[R] muAlg R n) (u : R) = 0
      rw [Algebra.TensorProduct.algebraMap_apply, sub_self])
  have hcoact_α : coact α = α ⊗ₜ[R] muGen R n := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hcoassoc :
      (Algebra.TensorProduct.assoc R R R B (muAlg R n) (muAlg R n)).toAlgHom.comp
        ((Algebra.TensorProduct.map coact (AlgHom.id R (muAlg R n))).comp coact) =
      (Algebra.TensorProduct.map (AlgHom.id R B) (muComul R n)).comp coact := by
    apply AdjoinRoot.algHom_ext
    change (Algebra.TensorProduct.assoc R R R B (muAlg R n) (muAlg R n))
        ((Algebra.TensorProduct.map coact (AlgHom.id R (muAlg R n))) (coact α)) =
      (Algebra.TensorProduct.map (AlgHom.id R B) (muComul R n)) (coact α)
    rw [hcoact_α, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcoact_α,
      Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      muGen, muComul_single]
  have hcounit :
      (Algebra.TensorProduct.rid R R B).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id R B) (muCounit R n)).comp coact) =
      AlgHom.id R B := by
    apply AdjoinRoot.algHom_ext
    change (Algebra.TensorProduct.rid R R B)
        ((Algebra.TensorProduct.map (AlgHom.id R B) (muCounit R n)) (coact α)) = α
    rw [hcoact_α, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, muGen, muCounit_single,
      Algebra.TensorProduct.rid_tmul, one_smul]
  let shearTo : (B ⊗[R] B) →ₐ[R] (B ⊗[R] muAlg R n) :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft coact
      (fun _ _ => Commute.all _ _)
  let aElem : B ⊗[R] B := ((u⁻¹ : Rˣ) : R) • ((α ^ (n - 1)) ⊗ₜ[R] α)
  have haElem_n : aElem ^ n = 1 := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hpow : (α ^ (n - 1)) ^ n = algebraMap R B ((u : R) ^ (n - 1)) := by
      rw [← pow_mul, mul_comm, pow_mul, hαn, map_pow]
    simp only [aElem, smul_pow, Algebra.TensorProduct.tmul_pow, hpow, hαn]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      smul_smul, smul_smul]
    have hcoeff : (u : R) * (((u⁻¹ : Rˣ) : R) ^ n) * (u : R) ^ (n - 1) = 1 := by
      rw [mul_comm (u : R), mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, ← mul_pow,
        Units.inv_mul, one_pow]
    rw [hcoeff, one_smul]
    rfl
  let invRight : muAlg R n →ₐ[R] (B ⊗[R] B) :=
    AddMonoidAlgebra.lift R (B ⊗[R] B) (ZMod n) (zmodPowHom aElem haElem_n)
  have hinvRight_gen : invRight (muGen R n) = aElem := by
    change invRight (AddMonoidAlgebra.single (1 : ZMod n) (1 : R)) = aElem
    simp only [invRight, AddMonoidAlgebra.lift_single, one_smul, zmodPowHom_apply,
      zmod_val_one_eq_mod, pow_mod_eq_of_pow_eq_one haElem_n, pow_one]
  let shearInv : (B ⊗[R] muAlg R n) →ₐ[R] (B ⊗[R] B) :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft invRight
      (fun _ _ => Commute.all _ _)
  have hshear_right : shearTo.comp shearInv = AlgHom.id R (B ⊗[R] muAlg R n) := by
    apply Algebra.TensorProduct.ext
    · apply AdjoinRoot.algHom_ext
      simp [shearTo, shearInv]
    · apply AddMonoidAlgebra.algHom_ext
      · intro m
        change shearTo (shearInv ((1 : B) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R))) =
          (1 : B) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)
        have hpow_m : AddMonoidAlgebra.single m (1 : R) = (muGen R n) ^ m.val := by
          rw [muGen_pow_nat, ZMod.natCast_zmod_val]
        rw [hpow_m]
        have htmul_pow : ((1 : B) ⊗ₜ[R] ((muGen R n) ^ m.val)) = ((1 : B) ⊗ₜ[R] muGen R n) ^ m.val := by
          rw [Algebra.TensorProduct.tmul_pow, one_pow]
        rw [htmul_pow, map_pow, map_pow]
        congr 1
        simp only [shearInv, Algebra.TensorProduct.lift_tmul, map_one, one_mul, hinvRight_gen,
          aElem, map_smul, shearTo, Algebra.TensorProduct.includeLeft_apply, hcoact_α,
          Algebra.TensorProduct.tmul_mul_tmul]
        have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
        rw [← pow_succ, Nat.sub_add_cancel hn, hαn, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul', smul_smul, Units.inv_mul, one_smul]
      · ext
  have hshear_left : shearInv.comp shearTo = AlgHom.id R (B ⊗[R] B) := by
    apply Algebra.TensorProduct.ext
    · apply AdjoinRoot.algHom_ext
      simp [shearTo, shearInv]
    · apply AdjoinRoot.algHom_ext
      change shearInv (shearTo ((1 : B) ⊗ₜ[R] α)) = (1 : B) ⊗ₜ[R] α
      simp only [shearTo, Algebra.TensorProduct.lift_tmul, map_one, one_mul, hcoact_α, shearInv,
        Algebra.TensorProduct.includeLeft_apply, hinvRight_gen, aElem, mul_smul_comm,
        Algebra.TensorProduct.tmul_mul_tmul]
      have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
      rw [← pow_succ', Nat.sub_add_cancel hn, hαn, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul', smul_smul, Units.inv_mul, one_smul]
  exact
    { faithfullyFlat := kummerAlg_faithfullyFlat R n u
      coact := coact
      coassoc := hcoassoc
      counit := hcounit
      shearEquiv := AlgEquiv.ofAlgHom shearTo shearInv hshear_right hshear_left
      shearEquiv_tmul := fun b₁ b₂ => by simp [shearTo] }

/-! ### Main theorem -/

private lemma main_proof : type_of% @OMA.S_mo_91683.main := by
  intro R _ n _
  refine ⟨⟨muAlg_equiv_adjoinRoot R n⟩, ?_, ?_⟩
  · intro B _ _ T
    refine ⟨torsorCocycle_pow_n T, torsorCocycle_cocycle T, mem_descendedLineBundle_iff T,
      ⟨lineBundleTriv T, lineBundleTriv_tmul T⟩, ?_⟩
    obtain ⟨phi, hphi⟩ := canonicalTrivialization T
    exact ⟨phi, hphi⟩
  · intro u
    let T := kummerTorsor R n u
    have hmem : AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (u : R)) ∈
        descendedLineBundle T := by
      rw [mem_descendedLineBundle_iff]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    obtain ⟨phi, hphi⟩ := canonicalTrivialization T
    refine ⟨T, hmem, phi, hphi, ?_⟩
    have : Module.FaithfullyFlat R (kummerAlg R n u) := T.faithfullyFlat
    apply FaithfulSMul.algebraMap_injective R (kummerAlg R n u)
    rw [hphi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact adjoinRoot_pow_n_eq_C R n (u : R)

end OMA.P_mo_91683

theorem OMA.solution : type_of% @OMA.S_mo_91683.main := OMA.P_mo_91683.main_proof
