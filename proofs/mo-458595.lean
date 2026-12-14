import OMAStatements.S_mo_458595

/- For every finite field k of prime characteristic p and every commutative algebra R
over L = FiniteField.Extension k p 2, the map R ⊗[k] L → R × R given on pure
tensors by r ⊗ a ↦ (r * algebraMap L R a, r * algebraMap L R (a ^ Nat.card k))
is bijective, where R is a k-algebra by restriction. For every pair R and S of
such algebras and every L-algebra homomorphism f : R →ₐ[L] S, applying f in each
coordinate after splitting agrees with applying f on the left tensor factor
before splitting. -/

open CategoryTheory
open scoped TensorProduct
open OMA.S_mo_458595

universe u

namespace OMA.Mo458595

noncomputable section

private def twoFactorHom {k A : Type} {R : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (f g : A →ₐ[k] R) : R ⊗[k] A →ₐ[k] R × R :=
  (Algebra.TensorProduct.lift (AlgHom.id k R) f (fun _ _ => Commute.all _ _)).prod
    (Algebra.TensorProduct.lift (AlgHom.id k R) g (fun _ _ => Commute.all _ _))

private theorem twoFactorHom_tmul {k A : Type} {R : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (f g : A →ₐ[k] R) (r : R) (a : A) :
    twoFactorHom f g (r ⊗ₜ[k] a) = (r * f a, r * g a) := by
  simp [twoFactorHom, Algebra.TensorProduct.lift_tmul]

private theorem twoFactorHom_bijective {k A : Type} {R : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (f g : A →ₐ[k] R) (b : Module.Basis (Fin 2) k A)
    (h₀ : b 0 = 1) (h : IsUnit (g (b 1) - f (b 1))) :
    Function.Bijective (twoFactorHom f g) := by
  obtain ⟨d, hd⟩ := h
  let pack (x y : R) : R ⊗[k] A := x ⊗ₜ[k] 1 + y ⊗ₜ[k] b 1
  have unpack (z : R ⊗[k] A) : ∃ x y, pack x y = z := by
    let c := b.baseChange R
    refine ⟨c.repr z 0, c.repr z 1, ?_⟩
    simpa [pack, c, Fin.sum_univ_two, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, h₀] using c.sum_repr z
  have eval (x y : R) :
      twoFactorHom f g (pack x y) = (x + y * f (b 1), x + y * g (b 1)) := by
    simp [pack, twoFactorHom_tmul]
  have gap (x y : R) : (x + y * g (b 1)) - (x + y * f (b 1)) = y * (d : R) := by
    rw [hd]
    ring
  constructor
  · intro u v huv
    obtain ⟨x, y, rfl⟩ := unpack u
    obtain ⟨x', y', rfl⟩ := unpack v
    rw [eval, eval] at huv
    have hf : x + y * f (b 1) = x' + y' * f (b 1) := congrArg Prod.fst huv
    have hg : x + y * g (b 1) = x' + y' * g (b 1) := congrArg Prod.snd huv
    have hy : y * (d : R) = y' * (d : R) := by rw [← gap x y, ← gap x' y', hf, hg]
    have hyy : y = y' := by
      simpa [mul_assoc] using congrArg (fun z : R => z * (↑(d⁻¹) : R)) hy
    subst y'
    have hxx : x = x' := add_right_cancel hf
    subst x'
    rfl
  · rintro ⟨u, v⟩
    let y : R := (v - u) * (↑(d⁻¹) : R)
    let x : R := u - y * f (b 1)
    refine ⟨pack x y, ?_⟩
    have hx : x + y * f (b 1) = u := sub_add_cancel _ _
    have hy : y * (d : R) = v - u := by simp [y, mul_assoc]
    rw [eval]
    refine Prod.ext hx ?_
    change x + y * g (b 1) = v
    apply (sub_left_inj (a := u)).mp
    calc
      x + y * g (b 1) - u = x + y * g (b 1) - (x + y * f (b 1)) := by rw [hx]
      _ = v - u := (gap x y).trans hy

private def basisOfPair {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (t : A) (h : LinearIndependent k ![1, t]) (hd : Module.finrank k A = 2) :
    Module.Basis (Fin 2) k A :=
  basisOfLinearIndependentOfCardEqFinrank h (by simpa using hd.symm)

private theorem basisOfPair_apply {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (t : A) (h : LinearIndependent k ![1, t]) (hd : Module.finrank k A = 2) :
    ⇑(basisOfPair t h hd) = ![1, t] :=
  coe_basisOfLinearIndependentOfCardEqFinrank h _

private theorem frobeniusMoves (k : Type) [Field k] [Fintype k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    ∃ t : FiniteField.Extension k p 2,
      FiniteField.frobeniusAlgEquivOfAlgebraic k (FiniteField.Extension k p 2) t ≠ t := by
  let L := FiniteField.Extension k p 2
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  by_contra! h
  have hg : g = 1 := AlgEquiv.ext h
  have hr : Module.finrank k L = 2 := FiniteField.finrank_extension k p 2
  let i : Fin (Module.finrank k L) := ⟨0, by rw [hr]; decide⟩
  let j : Fin (Module.finrank k L) := ⟨1, by rw [hr]; decide⟩
  have hij : i = j :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).injective
      (by change g ^ (0 : ℕ) = g ^ (1 : ℕ); simp [hg])
  exact Nat.zero_ne_one (congrArg Fin.val hij)

private theorem independentOfMoved {k L : Type} [Field k] [Field L] [Algebra k L]
    (g : L ≃ₐ[k] L) {t : L} (ht : g t ≠ t) :
    LinearIndependent k ![1, t] := by
  rw [LinearIndependent.pair_iff]
  intro x y h
  have hg : x • (1 : L) + y • g t = 0 := by
    simpa only [map_add, map_smul, map_one, map_zero] using congrArg g h
  have he : y • g t = y • t := add_left_cancel (hg.trans h.symm)
  have hz : y • (g t - t) = 0 := by rw [smul_sub, he, sub_self]
  have hy := (smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ht)
  exact ⟨(smul_eq_zero.mp (by simpa [hy] using h : x • (1 : L) = 0)).resolve_right one_ne_zero, hy⟩

private theorem twoFactorHom_natural {k A : Type} {R S : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (f g : A →ₐ[k] R) (f' g' : A →ₐ[k] S)
    (hf : ∀ a, f' a = φ (f a)) (hg : ∀ a, g' a = φ (g a)) (z : R ⊗[k] A) :
    twoFactorHom f' g' (Algebra.TensorProduct.map φ (AlgHom.id k A) z) =
      (φ ((twoFactorHom f g z).1), φ ((twoFactorHom f g z).2)) := by
  let diag := (φ.comp (AlgHom.fst k R R)).prod (φ.comp (AlgHom.snd k R R))
  have hh : (twoFactorHom f' g').comp (Algebra.TensorProduct.map φ (AlgHom.id k A)) =
      diag.comp (twoFactorHom f g) := by
    apply Algebra.TensorProduct.ext'
    intro r a
    simp [diag, twoFactorHom_tmul, hf, hg]
  exact DFunLike.congr_fun hh z

private def factorsIso {k A : Type} {R : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (e : R ⊗[k] A ≃ₐ[k] R × R) :
    CommGrpCat.of (R ⊗[k] A)ˣ ≅ CommGrpCat.of (Rˣ × Rˣ) :=
  ((Units.mapEquiv e.toRingEquiv.toMulEquiv).trans MulEquiv.prodUnits).toCommGrpIso

private theorem factorsIso_natural {k A : Type} {R S : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (e : R ⊗[k] A ≃ₐ[k] R × R) (e' : S ⊗[k] A ≃ₐ[k] S × S)
    (h : ∀ z, e' (Algebra.TensorProduct.map φ (AlgHom.id k A) z) =
      (φ ((e z).1), φ ((e z).2))) (u : (R ⊗[k] A)ˣ) :
    (factorsIso e').hom (Units.map (Algebra.TensorProduct.map φ (AlgHom.id k A)).toMonoidHom u) =
      ((Units.map φ.toMonoidHom).prodMap (Units.map φ.toMonoidHom)) ((factorsIso e).hom u) := by
  apply Prod.ext <;> apply Units.ext
  · exact congrArg Prod.fst (h (↑u))
  · exact congrArg Prod.snd (h (↑u))

private def splitBasis (k : Type) [Field k] : Module.Basis (Fin 2) k (k × k) :=
  basisOfPair (0, 1) (by
    rw [LinearIndependent.pair_iff]
    intro x y h
    have hx : x = 0 := by
      have he : (x • (1 : k × k) + y • ((0, 1) : k × k)).1 = 0 := congrArg Prod.fst h
      simpa using he
    have hy : y = 0 := by
      have he : (x • (1 : k × k) + y • ((0, 1) : k × k)).2 = 0 := congrArg Prod.snd h
      simpa [hx] using he
    exact ⟨hx, hy⟩) (by rw [Module.finrank_prod, Module.finrank_self])

private theorem splitBasis_values (k : Type) [Field k] : ⇑(splitBasis k) = ![1, (0, 1)] := by
  unfold splitBasis
  apply basisOfPair_apply

private def splitFactorEquiv (k : Type) (R : Type u) [Field k] [CommRing R] [Algebra k R] :
    R ⊗[k] (k × k) ≃ₐ[k] R × R := by
  let f := (Algebra.ofId k R).comp (AlgHom.fst k k k)
  let g := (Algebra.ofId k R).comp (AlgHom.snd k k k)
  refine AlgEquiv.ofBijective (twoFactorHom f g) (twoFactorHom_bijective f g (splitBasis k) ?_ ?_)
  · rw [splitBasis_values]
    rfl
  · rw [splitBasis_values]
    change IsUnit (algebraMap k R 1 - algebraMap k R 0)
    simp

private theorem splitUnitsIso (k : Type) [Field k] :
    Nonempty (unitsGroup k (k × k) ≅ splitGroup k) := by
  refine ⟨NatIso.ofComponents (fun R => factorsIso (splitFactorEquiv k R)) ?_⟩
  intro R S φ
  apply CommGrpCat.ext
  intro u
  apply factorsIso_natural φ.hom
  apply twoFactorHom_natural
  · intro a
    exact (φ.hom.commutes a.1).symm
  · intro a
    exact (φ.hom.commutes a.2).symm

private def restrictedAlgebra (k L : Type) [Field k] [Field L] [Algebra k L]
    (R : CommAlgCat.{u} L) : Algebra k R :=
  ((algebraMap L R).comp (algebraMap k L)).toAlgebra

private theorem restrictedTower (k L : Type) [Field k] [Field L] [Algebra k L]
    (R : CommAlgCat.{u} L) :
    letI := restrictedAlgebra k L R
    IsScalarTower k L R := by
  letI := restrictedAlgebra k L R
  exact IsScalarTower.of_algebraMap_eq' rfl

private def extensionFactorEquiv (k L : Type) [Field k] [Field L] [Algebra k L]
    (g : L ≃ₐ[k] L) (b : Module.Basis (Fin 2) k L) (h₀ : b 0 = 1)
    (h₁ : g (b 1) ≠ b 1) (R : CommAlgCat.{u} L) :
    letI := restrictedAlgebra k L R
    R ⊗[k] L ≃ₐ[k] R × R := by
  letI := restrictedAlgebra k L R
  letI := restrictedTower k L R
  let f := IsScalarTower.toAlgHom k L R
  refine AlgEquiv.ofBijective (twoFactorHom f (f.comp g.toAlgHom))
    (twoFactorHom_bijective f (f.comp g.toAlgHom) b h₀ ?_)
  have hunit : IsUnit (g (b 1) - b 1) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h₁)
  simpa only [map_sub, AlgHom.comp_apply, AlgEquiv.coe_algHom] using IsUnit.map f hunit

private theorem extensionUnitsIso (k : Type) [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    let L := FiniteField.Extension k p 2
    Nonempty (restrictAlgebras k L ⋙ unitsGroup k L ≅ splitGroup L) := by
  dsimp only
  let L := FiniteField.Extension k p 2
  letI := Fintype.ofFinite k
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  obtain ⟨t, ht⟩ := frobeniusMoves k p
  let b := basisOfPair t (independentOfMoved g ht) (FiniteField.finrank_extension k p 2)
  have hb : ⇑b = ![1, t] := basisOfPair_apply _ _ _
  have hb₀ : b 0 = 1 := congrFun hb 0
  have hb₁ : g (b 1) ≠ b 1 := by rwa [hb]
  let e := extensionFactorEquiv k L g b hb₀ hb₁
  refine ⟨NatIso.ofComponents (fun R => factorsIso (e R)) ?_⟩
  intro R S φ
  letI := restrictedAlgebra k L R
  letI := restrictedAlgebra k L S
  letI := restrictedTower k L R
  letI := restrictedTower k L S
  apply CommGrpCat.ext
  intro u
  apply factorsIso_natural (φ.hom.restrictScalars k)
  apply twoFactorHom_natural
  · intro a
    exact (φ.hom.commutes a).symm
  · intro a
    exact (φ.hom.commutes (g a)).symm

private def dualBaseHom (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    TrivSqZeroExt k k →ₐ[k] TrivSqZeroExt A A where
  toFun d := (algebraMap k A d.fst, algebraMap k A d.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
  map_add' x y := TrivSqZeroExt.ext (map_add _ x.fst y.fst) (map_add _ x.snd y.snd)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ x.fst y.fst
    · change algebraMap k A (x.fst * y.snd + x.snd * y.fst) =
        algebraMap k A x.fst * algebraMap k A y.snd + algebraMap k A x.snd * algebraMap k A y.fst
      simp
  commutes' r := TrivSqZeroExt.ext rfl (map_zero _)

private def dualTensorHom (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    (TrivSqZeroExt k k ⊗[k] A) →ₐ[k] TrivSqZeroExt A A :=
  Algebra.TensorProduct.lift (dualBaseHom k A) (TrivSqZeroExt.inlAlgHom k A A)
    (fun _ _ => Commute.all _ _)

private theorem dualTensorHom_tmul (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (d : TrivSqZeroExt k k) (a : A) :
    dualTensorHom k A (d ⊗ₜ[k] a) = (d.fst • a, d.snd • a) := by
  rw [dualTensorHom, Algebra.TensorProduct.lift_tmul]
  apply TrivSqZeroExt.ext
  · exact (Algebra.smul_def _ _).symm
  · change algebraMap k A d.fst * 0 + algebraMap k A d.snd * a = d.snd • a
    simp [Algebra.smul_def]

private theorem dualTensorHom_bijective (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    Function.Bijective (dualTensorHom k A) := by
  let unchart (z : TrivSqZeroExt A A) : TrivSqZeroExt k k ⊗[k] A :=
    TrivSqZeroExt.inl (1 : k) ⊗ₜ[k] z.fst + TrivSqZeroExt.inr (1 : k) ⊗ₜ[k] z.snd
  have hadd (x y : TrivSqZeroExt A A) : unchart (x + y) = unchart x + unchart y := by
    simp only [unchart, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TensorProduct.tmul_add]
    abel
  refine ⟨Function.LeftInverse.injective (g := unchart) ?_, Function.RightInverse.surjective (g := unchart) ?_⟩
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [unchart]
    | tmul d a =>
      rw [dualTensorHom_tmul]
      change TrivSqZeroExt.inl (1 : k) ⊗ₜ[k] (d.fst • a) +
        TrivSqZeroExt.inr (1 : k) ⊗ₜ[k] (d.snd • a) = _
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      calc
        d.fst • TrivSqZeroExt.inl (1 : k) + d.snd • TrivSqZeroExt.inr (1 : k) =
            TrivSqZeroExt.inl d.fst + TrivSqZeroExt.inr d.snd := by
          congr 1
          · apply TrivSqZeroExt.ext
            · change d.fst * 1 = d.fst
              exact mul_one _
            · change d.fst * 0 = 0
              exact mul_zero _
          · apply TrivSqZeroExt.ext
            · change d.snd * 0 = 0
              exact mul_zero _
            · change d.snd * 1 = d.snd
              exact mul_one _
        _ = d := TrivSqZeroExt.inl_fst_add_inr_snd_eq d
    | add x y hx hy => rw [map_add, hadd, hx, hy]
  · intro z
    simp only [unchart, map_add, dualTensorHom_tmul]
    change ((1 : k) • z.fst, (0 : k) • z.fst) + ((0 : k) • z.snd, (1 : k) • z.snd) = z
    rw [one_smul, zero_smul, zero_smul, one_smul]
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq z

private theorem hasTangentChart (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    ∃ e, tangentChart k A e := by
  let e := AlgEquiv.ofBijective (dualTensorHom k A) (dualTensorHom_bijective k A)
  have he (d : TrivSqZeroExt k k) (a : A) : e (d ⊗ₜ[k] a) = (d.fst • a, d.snd • a) :=
    dualTensorHom_tmul k A d a
  refine ⟨e, he, ?_⟩
  let proj := Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k k) (AlgHom.id k A)
  have hproj : proj = (Algebra.TensorProduct.includeRight :
      A →ₐ[k] k ⊗[k] A).comp ((TrivSqZeroExt.fstHom k A A).comp e.toAlgHom) := by
    apply Algebra.TensorProduct.ext'
    intro d a
    simp only [proj, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.id_apply,
      TrivSqZeroExt.fstHom_apply, AlgEquiv.coe_algHom, he, Algebra.TensorProduct.includeRight_apply]
    change d.fst ⊗ₜ[k] a = (1 : k) ⊗ₜ[k] (d.fst • a)
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  intro T
  constructor
  · rintro ⟨a, rfl⟩
    let z : TrivSqZeroExt A A := (1, a)
    have hz : IsUnit z := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr isUnit_one
    obtain ⟨u, hu⟩ : IsUnit (e.symm z) := hz.map e.symm.toMonoidHom
    have hzu : e (↑u) = z := by rw [hu, AlgEquiv.apply_symm_apply]
    have hmem : u ∈ tangentPoints k A := by
      change u ∈ (Units.map proj.toMonoidHom).ker
      rw [MonoidHom.mem_ker]
      apply Units.ext
      change proj (↑u) = 1
      rw [hproj]
      change Algebra.TensorProduct.includeRight ((e (↑u)).fst) = 1
      rw [hzu]
      exact map_one (Algebra.TensorProduct.includeRight : A →ₐ[k] k ⊗[k] A)
    refine ⟨⟨u, hmem⟩, ?_⟩
    change Algebra.lmul k A a = Algebra.lmul k A ((e (↑u)).snd)
    rw [hzu]
    rfl
  · rintro ⟨u, rfl⟩
    exact ⟨_, rfl⟩

private def lmulEquiv (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    A ≃ₐ[k] (Algebra.lmul k A).range :=
  AlgEquiv.ofInjective (Algebra.lmul k A) Algebra.lmul_injective

private theorem ordinaryLieEquiv (k : Type) [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    let L := FiniteField.Extension k p 2
    let V := (Algebra.lmul k (k × k)).range
    let W := (Algebra.lmul k L).range
    letI : LieRing V := LieRing.ofAssociativeRing
    letI : LieRing W := LieRing.ofAssociativeRing
    Nonempty (V ≃ₗ⁅k⁆ W) := by
  dsimp only
  let L := FiniteField.Extension k p 2
  letI : LieRing (k × k) := LieRing.ofAssociativeRing
  letI : LieRing L := LieRing.ofAssociativeRing
  letI : LieRing (Algebra.lmul k (k × k)).range := LieRing.ofAssociativeRing
  letI : LieRing (Algebra.lmul k L).range := LieRing.ofAssociativeRing
  let e : (k × k) ≃ₗ[k] L := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, Module.finrank_self, FiniteField.finrank_extension])
  let eLie : (k × k) ≃ₗ⁅k⁆ L :=
    { e with map_lie' := by intro x y; simp [Ring.lie_def, mul_comm] }
  exact ⟨((lmulEquiv k (k × k)).toLieEquiv.symm.trans eLie).trans
    (lmulEquiv k L).toLieEquiv⟩

private theorem noRestrictedEquiv (k : Type) [Field k] [Finite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    let L := FiniteField.Extension k p 2
    let V := (Algebra.lmul k (k × k)).range
    let W := (Algebra.lmul k L).range
    letI : LieRing V := LieRing.ofAssociativeRing
    letI : LieRing W := LieRing.ofAssociativeRing
    ¬ ∃ e : V ≃ₗ⁅k⁆ W, ∀ a, e (a ^ p) = (e a) ^ p := by
  dsimp only
  let L := FiniteField.Extension k p 2
  letI : LieRing (Algebra.lmul k (k × k)).range := LieRing.ofAssociativeRing
  letI : LieRing (Algebra.lmul k L).range := LieRing.ofAssociativeRing
  let l := lmulEquiv k L
  let r := lmulEquiv k (k × k)
  letI := Fintype.ofFinite k
  rintro ⟨e, he⟩
  let f : (k × k) ≃ₗ[k] L := (r.toLinearEquiv.trans e.toLinearEquiv).trans l.symm.toLinearEquiv
  have hp (a : k × k) : f (a ^ p) = f a ^ p := by
    change l.symm (e (r (a ^ p))) = l.symm (e (r a)) ^ p
    rw [map_pow, he, map_pow]
  have hn (n : ℕ) (a : k × k) : f (a ^ p ^ n) = f a ^ p ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ p n, pow_mul, pow_mul, hp, ih]
  obtain ⟨n, _, hq⟩ := FiniteField.card k p
  obtain ⟨t, ht⟩ := frobeniusMoves k p
  obtain ⟨a, rfl⟩ := f.surjective t
  apply ht
  have ha : a ^ Fintype.card k = a := Prod.ext (FiniteField.pow_card a.1) (FiniteField.pow_card a.2)
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  change f a ^ Fintype.card k = f a
  rw [hq, ← hn, ← hq, ha]

private theorem envelopingEquiv (k : Type) [Field k] (A B : Type) [LieRing A] [LieRing B]
    [LieAlgebra k A] [LieAlgebra k B] (h : Nonempty (A ≃ₗ⁅k⁆ B)) :
    Nonempty (UniversalEnvelopingAlgebra k A ≃ₐ[k] UniversalEnvelopingAlgebra k B) := by
  obtain ⟨e⟩ := h
  letI : LieRing (UniversalEnvelopingAlgebra k A) := LieRing.ofAssociativeRing
  letI : LieRing (UniversalEnvelopingAlgebra k B) := LieRing.ofAssociativeRing
  let f := UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp e.toLieHom)
  let g := UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp e.symm.toLieHom)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change f (g ((UniversalEnvelopingAlgebra.ι k) x)) = _
    simp [f, g]
  · apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change g (f ((UniversalEnvelopingAlgebra.ι k) x)) = _
    simp [f, g]

end
end OMA.Mo458595

open OMA.Mo458595 in
theorem OMA.solution : type_of% @OMA.S_mo_458595.main := by
  constructor
  · intro k _ _ p _ _
    dsimp only
    exact ⟨splitUnitsIso k, extensionUnitsIso k p, hasTangentChart k (k × k),
      hasTangentChart k (FiniteField.Extension k p 2), ordinaryLieEquiv k p,
      noRestrictedEquiv k p⟩
  · intro k _ A B _ _ _ _ h
    exact envelopingEquiv k A B h
