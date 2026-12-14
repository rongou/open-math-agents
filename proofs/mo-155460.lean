import OMAStatements.S_mo_155460

/- Crux. Let F be any field of characteristic zero and let d : F satisfy
   ∀ s : F, s ^ 2 ≠ d. In the coordinate Hopf algebra F[x,y]/(x² - d y² - 1)
   of the norm-one torus, every group-like element over F is 1. -/

open OMA.S_mo_155460
open scoped TensorProduct
open Algebra.TensorProduct

namespace OMA.Mo155460

noncomputable section

universe v u

variable {F : Type u} [Field F] [Small.{v} F]

private abbrev relation (d : F) : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C d * MvPolynomial.X 1 ^ 2 - 1

private abbrev relIdeal (d : F) := Ideal.span {relation d}
private abbrev torusQuot (d : F) := MvPolynomial (Fin 2) F ⧸ relIdeal d

private instance smallTorusQuot (d : F) : Small.{v} (torusQuot d) := by
  haveI : Small.{v} (MvPolynomial (Fin 2) F) :=
    small_of_injective (β := (Fin 2 →₀ ℕ) → Shrink.{v} F)
      (f := fun p m => equivShrink F (MvPolynomial.coeff m p))
      (fun p q h => MvPolynomial.ext p q (fun m => (equivShrink F).injective (congrFun h m)))
  infer_instance

private def Torus.{w, z} {F : Type z} [Field F] [Small.{w} F] (d : F) : Type w :=
  Shrink.{w} (torusQuot d)

private instance torusRing (d : F) : CommRing (Torus.{v} d) :=
  inferInstanceAs (CommRing (Shrink.{v} (torusQuot d)))

private instance torusAlgebra (d : F) : Algebra F (Torus.{v} d) :=
  inferInstanceAs (Algebra F (Shrink.{v} (torusQuot d)))

private def torusEquiv (d : F) : Torus.{v} d ≃ₐ[F] torusQuot d :=
  Shrink.algEquiv F (torusQuot d)

private abbrev x (d : F) : Torus.{v} d := (torusEquiv d).symm (Ideal.Quotient.mk _ (MvPolynomial.X 0))
private abbrev y (d : F) : Torus.{v} d := (torusEquiv d).symm (Ideal.Quotient.mk _ (MvPolynomial.X 1))

private theorem norm_xy (d : F) :
    x d ^ 2 - algebraMap F (Torus.{v} d) d * y d ^ 2 = 1 := by
  apply (torusEquiv d).injective
  apply sub_eq_zero.mp
  have h : Ideal.Quotient.mk (relIdeal d) (relation d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (relation d)))
  have hd : algebraMap F (torusQuot d) d = Ideal.Quotient.mk (relIdeal d) (MvPolynomial.C d) := rfl
  simp only [x, y, map_sub, map_pow, map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply, map_one]
  rw [hd]
  simpa only [relation, map_sub, map_pow, map_mul, map_one] using h

private def torusHom {d : F} {B : Type*} [CommRing B] [Algebra F B]
    (a b : B) (h : a ^ 2 - algebraMap F B d * b ^ 2 = 1) : Torus.{v} d →ₐ[F] B :=
  (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![a,b]) (by
    intro p hp
    have hk : relIdeal d ≤ RingHom.ker (MvPolynomial.aeval ![a,b] : _ →ₐ[F] B).toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simpa [relation] using sub_eq_zero.mpr h
    exact hk hp)).comp (torusEquiv d).toAlgHom

@[simp] private theorem torusHom_x {d : F} {B : Type*} [CommRing B] [Algebra F B]
    (a b : B) (h) : torusHom a b h (x d) = a := by
  simp only [torusHom, x, AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply]
  change MvPolynomial.aeval ![a,b] (MvPolynomial.X (0 : Fin 2)) = _
  simp

@[simp] private theorem torusHom_y {d : F} {B : Type*} [CommRing B] [Algebra F B]
    (a b : B) (h) : torusHom a b h (y d) = b := by
  simp only [torusHom, y, AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply]
  change MvPolynomial.aeval ![a,b] (MvPolynomial.X (1 : Fin 2)) = _
  simp

private theorem torus_ext {d : F} {B : Type*} [CommRing B] [Algebra F B]
    {f g : Torus.{v} d →ₐ[F] B} (hx : f (x d) = g (x d)) (hy : f (y d) = g (y d)) :
    f = g := by
  have hh : f.comp (torusEquiv d).symm.toAlgHom = g.comp (torusEquiv d).symm.toAlgHom := by
    apply Ideal.Quotient.algHom_ext F
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    exact hx
    exact hy
  apply AlgHom.ext
  intro z
  simpa using DFunLike.congr_fun hh (torusEquiv d z)

private theorem torus_norm_mul {R : Type*} [CommRing R] (d a b c e : R) :
    (a * c + d * b * e) ^ 2 - d * (a * e + b * c) ^ 2 =
      (a ^ 2 - d * b ^ 2) * (c ^ 2 - d * e ^ 2) := by ring

private def torusComul (d : F) : Torus.{v} d →ₐ[F] Torus.{v} d ⊗[F] Torus.{v} d :=
  let l := includeLeft (R := F) (S := F) (A := Torus.{v} d) (B := Torus.{v} d)
  let r := includeRight (R := F) (A := Torus.{v} d) (B := Torus.{v} d)
  torusHom
    (l (x d) * r (x d) + algebraMap F _ d * l (y d) * r (y d))
    (l (x d) * r (y d) + l (y d) * r (x d)) (by
      erw [torus_norm_mul]
      have h₁ := congrArg l (norm_xy d)
      have h₂ := congrArg r (norm_xy d)
      simp only [map_sub, map_pow, map_mul, map_one, AlgHom.commutes] at h₁ h₂
      rw [h₁, h₂, mul_one])

private def torusCounit (d : F) : Torus.{v} d →ₐ[F] F :=
  torusHom 1 0 (by simp)

private def torusAntipode (d : F) : Torus.{v} d →ₐ[F] Torus.{v} d :=
  torusHom (x d) (-y d) (by rw [show (-y d) ^ 2 = y d ^ 2 by ring]; exact norm_xy d)

@[simp] private theorem torusComul_x (d : F) :
    torusComul d (x d) = x d ⊗ₜ[F] x d + d • (y d ⊗ₜ[F] y d) := by
  simp only [torusComul, torusHom_x, includeLeft_apply, includeRight_apply,
    mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact congrArg (fun z => x d ⊗ₜ[F] x d + z) (Algebra.smul_def _ _).symm

@[simp] private theorem torusComul_y (d : F) :
    torusComul d (y d) = x d ⊗ₜ[F] y d + y d ⊗ₜ[F] x d := by
  simp only [torusComul, torusHom_y, includeLeft_apply, includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

@[simp] private theorem torusCounit_x (d : F) : torusCounit d (x d) = 1 := by simp [torusCounit]
@[simp] private theorem torusCounit_y (d : F) : torusCounit d (y d) = 0 := by simp [torusCounit]

set_option maxHeartbeats 100000 in
private instance torusBialgebra (d : F) : Bialgebra F (Torus.{v} d) :=
  Bialgebra.ofAlgHom (torusComul d) (torusCounit d)
    (by
      refine torus_ext (d := d) (B := Torus.{v} d ⊗[F] (Torus.{v} d ⊗[F] Torus.{v} d)) ?_ ?_ <;>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom, torusComul_x, torusComul_y,
          map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, Algebra.TensorProduct.assoc_tmul, smul_add] <;> abel)
    (by
      refine torus_ext (d := d) (B := F ⊗[F] Torus.{v} d) ?_ ?_ <;>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom, torusComul_x, torusComul_y,
          map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          torusCounit_x, torusCounit_y, Algebra.TensorProduct.lid_symm_apply,
          TensorProduct.zero_tmul, smul_zero, add_zero, zero_add])
    (by
      refine torus_ext (d := d) (B := Torus.{v} d ⊗[F] F) ?_ ?_ <;>
        simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom, torusComul_x, torusComul_y,
          map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          torusCounit_x, torusCounit_y, Algebra.TensorProduct.rid_symm_apply,
          TensorProduct.tmul_zero, smul_zero, add_zero, zero_add])

@[simp] private theorem antipode_x (d : F) : torusAntipode d (x d) = x d := torusHom_x _ _ _
@[simp] private theorem antipode_y (d : F) : torusAntipode d (y d) = -y d := torusHom_y _ _ _

private theorem torusComul_eq (d : F) :
    Bialgebra.comulAlgHom F (Torus.{v} d) = torusComul d := rfl

private theorem torusCounit_eq (d : F) :
    Bialgebra.counitAlgHom F (Torus.{v} d) = torusCounit d := rfl

set_option maxHeartbeats 100000 in
private instance torusHopf (d : F) : HopfAlgebra F (Torus.{v} d) :=
  HopfAlgebra.ofAlgHom (torusAntipode d)
    (by
      let l : Torus.{v} d ⊗[F] Torus.{v} d →ₐ[F] Torus.{v} d :=
        Algebra.TensorProduct.lift (torusAntipode d) (.id F _) (fun _ _ => Commute.all _ _)
      change l.comp (torusComul d) = (Algebra.ofId F (Torus.{v} d)).comp (torusCounit d)
      refine torus_ext (d := d) (B := Torus.{v} d) ?_ ?_ <;>
      simp only [l, AlgHom.comp_apply, torusComul_x, torusComul_y, torusCounit_x, torusCounit_y,
        map_add, map_smul, Algebra.TensorProduct.lift_tmul, antipode_x, antipode_y,
        AlgHom.id_apply, Algebra.ofId_apply, map_one, map_zero]
      · have hh := norm_xy d
        simpa only [pow_two, Algebra.smul_def, sub_eq_add_neg, neg_mul, mul_neg, smul_neg]
          using hh
      · rw [neg_mul, mul_comm (x d) (y d), add_neg_cancel])
    (by
      rw [torusComul_eq, torusCounit_eq]
      refine torus_ext (d := d) (B := Torus.{v} d) ?_ ?_ <;>
      simp only [AlgHom.comp_apply, torusComul_x, torusComul_y, torusCounit_x, torusCounit_y,
        map_add, map_smul, Algebra.TensorProduct.lift_tmul, antipode_x, antipode_y,
        AlgHom.id_apply, Algebra.ofId_apply, map_one, map_zero]
      · have hh := norm_xy d
        simpa only [pow_two, Algebra.smul_def, sub_eq_add_neg, neg_mul, mul_neg, smul_neg]
          using hh
      · rw [mul_neg, mul_comm (x d) (y d), neg_add_cancel])


section Split

open LaurentPolynomial

variable {K : Type*} [Field K] [Algebra F K] [CharZero K]
variable {d : F} (s : K) (hs : s ^ 2 = algebraMap F K d)

private abbrev xB (K : Type*) [Field K] [Algebra F K] (d : F) : K ⊗[F] Torus.{v} d :=
  includeRight (x d)
private abbrev yB (K : Type*) [Field K] [Algebra F K] (d : F) : K ⊗[F] Torus.{v} d :=
  includeRight (y d)

include hs in
private theorem norm_xB_yB :
    xB K d ^ 2 - algebraMap K (K ⊗[F] Torus.{v} d) (s ^ 2) * yB K d ^ 2 = 1 := by
  rw [hs, ← IsScalarTower.algebraMap_apply F K (K ⊗[F] Torus.{v} d)]
  simpa only [map_sub, map_mul, map_pow, map_one, AlgHom.commutes] using
    congrArg (includeRight (R := F) (A := K)) (norm_xy d)

private def splitUnit : (K ⊗[F] Torus.{v} d)ˣ where
  val := xB K d + algebraMap K _ s * yB K d
  inv := xB K d - algebraMap K _ s * yB K d
  val_inv := by
    rw [← norm_xB_yB s hs, map_pow]
    ring
  inv_val := by
    rw [mul_comm, ← norm_xB_yB s hs, map_pow]
    ring

@[simp] private theorem splitUnit_val :
    (↑(splitUnit s hs) : K ⊗[F] Torus.{v} d) = xB K d + algebraMap K _ s * yB K d := rfl

@[simp] private theorem splitUnit_inv :
    (↑((splitUnit s hs)⁻¹) : K ⊗[F] Torus.{v} d) = xB K d - algebraMap K _ s * yB K d := rfl

private def evalLaurent {B : Type*} [CommRing B] [Algebra K B] (u : Bˣ) :
    LaurentPolynomial K →ₐ[K] B where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap K B) u
  commutes' r := LaurentPolynomial.eval₂_C _ _ r

@[simp] private theorem evalLaurent_T {B : Type*} [CommRing B] [Algebra K B]
    (u : Bˣ) (n : ℤ) : evalLaurent (K := K) u (T n) = ↑(u ^ n) :=
  LaurentPolynomial.eval₂_T _ _ _

private def laurUnit : (LaurentPolynomial K)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; norm_num
  inv_val := by rw [← T_add]; norm_num

private theorem laurUnit_zpow (n : ℤ) : (↑((laurUnit (K := K)) ^ n) : LaurentPolynomial K) = T n := by
  by_cases! hn : 0 ≤ n
  · lift n to ℕ using hn
    simp [zpow_natCast, laurUnit, T_pow]
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
    simp [zpow_neg, zpow_natCast, ← inv_pow, laurUnit, T_pow]

private theorem laur_ext {B : Type*} [CommRing B] [Algebra K B]
    {f g : LaurentPolynomial K →ₐ[K] B} (h : f (T 1) = g (T 1)) : f = g := by
  have hu : Units.map f.toMonoidHom (laurUnit (K := K)) =
      Units.map g.toMonoidHom (laurUnit (K := K)) := Units.ext h
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    change f (T n) = g (T n)
    have hm := congrArg (fun u : Bˣ => (↑(u ^ n) : B)) hu
    simp only [← map_zpow, Units.coe_map, laurUnit_zpow] at hm
    exact hm
  · ext

private abbrev laurHalf : LaurentPolynomial K := algebraMap K _ (2 : K)⁻¹
private abbrev laurInv (s : K) : LaurentPolynomial K := algebraMap K _ s⁻¹
private abbrev laurSc (s : K) : LaurentPolynomial K := algebraMap K _ s

private abbrev laurX : LaurentPolynomial K := laurHalf * (T 1 + T (-1))
private abbrev laurY (s : K) : LaurentPolynomial K := laurInv s * laurHalf * (T 1 - T (-1))

private theorem half_twice {B : Type*} [CommRing B] [Algebra K B] :
    algebraMap K B (2 : K)⁻¹ * (2 : B) = 1 := by
  rw [← map_ofNat (algebraMap K B) 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]

private theorem scalar_inv_mul {B : Type*} [CommRing B] [Algebra K B] {s : K} (hs₀ : s ≠ 0) :
    algebraMap K B s * algebraMap K B s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ hs₀, map_one]

private theorem laurX_add (hs₀ : s ≠ 0) : laurX + laurSc s * laurY s = T 1 := by
  linear_combination
    (T 1 : LaurentPolynomial K) * half_twice (K := K) (B := LaurentPolynomial K) +
      laurHalf * (T 1 - T (-1)) * scalar_inv_mul (B := LaurentPolynomial K) hs₀

private theorem laurX_sub (hs₀ : s ≠ 0) : laurX - laurSc s * laurY s = T (-1) := by
  linear_combination
    (T (-1) : LaurentPolynomial K) * half_twice (K := K) (B := LaurentPolynomial K) -
      laurHalf * (T 1 - T (-1)) * scalar_inv_mul (B := LaurentPolynomial K) hs₀

private def toLaurent (hs₀ : s ≠ 0) : Torus.{v} d →ₐ[F] LaurentPolynomial K :=
  torusHom laurX (laurY s) (by
    rw [IsScalarTower.algebraMap_apply F K (LaurentPolynomial K), ← hs, map_pow]
    calc
      _ = (laurX + laurSc s * laurY s) * (laurX - laurSc s * laurY s) := by ring
      _ = 1 := by rw [laurX_add s hs₀, laurX_sub s hs₀, ← T_add]; norm_num)

@[simp] private theorem toLaurent_x (hs₀ : s ≠ 0) : toLaurent s hs hs₀ (x d) = laurX := by
  simp [toLaurent]

@[simp] private theorem toLaurent_y (hs₀ : s ≠ 0) : toLaurent s hs hs₀ (y d) = laurY s := by
  simp [toLaurent]

private def splitMap (hs₀ : s ≠ 0) : K ⊗[F] Torus.{v} d →ₐ[K] LaurentPolynomial K :=
  liftEquivRight F K (Torus.{v} d) _ (toLaurent s hs hs₀)

@[simp] private theorem splitMap_right (hs₀ : s ≠ 0) (a : Torus.{v} d) :
    splitMap s hs hs₀ (includeRight a) = toLaurent s hs hs₀ a := by
  change Algebra.TensorProduct.lift (Algebra.ofId K _) (toLaurent s hs hs₀) (fun _ _ => Commute.all _ _)
    ((1 : K) ⊗ₜ[F] a) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private theorem base_ext {B : Type*} [CommRing B] [Algebra K B] [Algebra F B]
    [IsScalarTower F K B] {f g : K ⊗[F] Torus.{v} d →ₐ[K] B}
    (hx : f (xB K d) = g (xB K d)) (hy : f (yB K d) = g (yB K d)) : f = g := by
  apply (liftEquivRight F K (Torus.{v} d) B).symm.injective
  exact torus_ext (d := d) hx hy

private def splitEquiv (hs₀ : s ≠ 0) : (K ⊗[F] Torus.{v} d) ≃ₐ[K] LaurentPolynomial K :=
  AlgEquiv.ofAlgHom (splitMap s hs hs₀) (evalLaurent (splitUnit s hs))
    (by
      apply laur_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, evalLaurent_T, zpow_one, splitUnit,
        map_add, map_mul, AlgHom.commutes, xB, yB, splitMap_right, toLaurent_x, toLaurent_y]
      exact laurX_add s hs₀)
    (by
      apply base_ext (d := d) (K := K) (B := K ⊗[F] Torus.{v} d)
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, splitMap_right, toLaurent_x,
          map_mul, map_add, AlgHom.commutes, evalLaurent_T, zpow_one, zpow_neg, splitUnit_val, splitUnit_inv]
        linear_combination xB K d * half_twice (K := K) (B := K ⊗[F] Torus.{v} d)
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, splitMap_right, toLaurent_y,
          map_mul, map_sub, AlgHom.commutes, evalLaurent_T, zpow_one, zpow_neg, splitUnit_val, splitUnit_inv]
        linear_combination
          yB K d * (scalar_inv_mul (B := K ⊗[F] Torus.{v} d) hs₀) +
          algebraMap K (K ⊗[F] Torus.{v} d) s⁻¹ * algebraMap K (K ⊗[F] Torus.{v} d) s *
            yB K d * half_twice (K := K) (B := K ⊗[F] Torus.{v} d))

end Split

section Characters

open LaurentPolynomial

variable {K : Type*} [Field K] [Algebra F K] [CharZero K]
variable {d : F} (s : K) (hs : s ^ 2 = algebraMap F K d)

private theorem baseCounit (a : Torus.{v} d) :
    Coalgebra.counit (R := K) (includeRight (R := F) (A := K) a) =
      algebraMap F K (Coalgebra.counit (R := F) a) := by
  change Coalgebra.counit (R := K) ((1 : K) ⊗ₜ[F] a) = _
  rw [TensorProduct.counit_tmul, Bialgebra.counit_one, Algebra.smul_def, mul_one]

private theorem comul_xB :
    Coalgebra.comul (R := K) (xB K d) =
      xB K d ⊗ₜ[K] xB K d + (algebraMap F K d) • (yB K d ⊗ₜ[K] yB K d) := by
  change Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[F] x d) = _
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  change TensorProduct.AlgebraTensorModule.tensorTensorTensorComm F K F K _ _ _ _
    (((1 : K) ⊗ₜ[K] 1) ⊗ₜ[F] torusComul d (x d)) = _
  simp only [torusComul_x, TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
  rw [← IsScalarTower.algebraMap_smul K d, map_smul,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
  rfl

private theorem comul_yB :
    Coalgebra.comul (R := K) (yB K d) =
      xB K d ⊗ₜ[K] yB K d + yB K d ⊗ₜ[K] xB K d := by
  change Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[F] y d) = _
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  change TensorProduct.AlgebraTensorModule.tensorTensorTensorComm F K F K _ _ _ _
    (((1 : K) ⊗ₜ[K] 1) ⊗ₜ[F] torusComul d (y d)) = _
  simp only [torusComul_y, TensorProduct.tmul_add, map_add, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
  rfl

private theorem splitUnit_groupLike : IsGroupLikeElem K (↑(splitUnit s hs) : K ⊗[F] Torus.{v} d) := by
  change IsGroupLikeElem K (xB K d + algebraMap K _ s * yB K d)
  rw [← Algebra.smul_def]
  constructor
  · rw [map_add, map_smul, baseCounit, baseCounit]
    change algebraMap F K (torusCounit d (x d)) + s • algebraMap F K (torusCounit d (y d)) = 1
    simp
  · rw [map_add, map_smul, comul_xB, comul_yB, ← hs]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, pow_two, smul_add, mul_smul]
    abel

private def geometricCharacterEquiv (hs₀ : s ≠ 0) :
    LaurentPolynomial K ≃ₐc[K] (K ⊗[F] Torus.{v} d) :=
  BialgEquiv.ofAlgEquiv (splitEquiv s hs hs₀).symm
    (by
      apply laur_ext
      change Coalgebra.counit (R := K) (evalLaurent (splitUnit s hs) (T 1)) =
        Coalgebra.counit (R := K) (T 1 : LaurentPolynomial K)
      simp only [evalLaurent_T, zpow_one, LaurentPolynomial.counit_T]
      exact (splitUnit_groupLike s hs).counit_eq_one)
    (by
      apply laur_ext
      change Algebra.TensorProduct.map (evalLaurent (splitUnit s hs)) (evalLaurent (splitUnit s hs))
        (Coalgebra.comul (R := K) (T 1 : LaurentPolynomial K)) =
        Coalgebra.comul (R := K) (evalLaurent (splitUnit s hs) (T 1))
      simp only [LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul, evalLaurent_T, zpow_one]
      exact (splitUnit_groupLike s hs).comul_eq_tmul_self.symm)

private theorem baseGroupLike {a : Torus.{v} d} (ha : IsGroupLikeElem F a) :
    IsGroupLikeElem K (includeRight (R := F) (A := K) a) where
  counit_eq_one := by rw [baseCounit, ha.counit_eq_one, map_one]
  comul_eq_tmul_self := by
    change Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[F] a) = _
    rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      ha.comul_eq_tmul_self, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
    rfl

private theorem geometricPowers (hs₀ : s ≠ 0) (a : K ⊗[F] Torus.{v} d) (ha : IsGroupLikeElem K a) :
    ∃ n : ℤ, a = ↑((splitUnit s hs) ^ n) := by
  let e := geometricCharacterEquiv s hs hs₀
  have hb := ha.map e.symm
  change IsGroupLikeElem K (e.symm a : AddMonoidAlgebra K ℤ) at hb
  obtain ⟨n, hn⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_of.mp hb
  have hn' : T n = e.symm a := hn
  refine ⟨n, ?_⟩
  have h := congrArg e hn'
  rw [BialgEquiv.apply_symm_apply] at h
  change evalLaurent (splitUnit s hs) (T n) = a at h
  exact (evalLaurent_T _ _).symm.trans h |>.symm

end Characters

private theorem torus_groupLike_one [CharZero F] {d : F} (hd : ∀ z : F, z ^ 2 ≠ d)
    (a : Torus.{v} d) (ha : IsGroupLikeElem F a) : a = 1 := by
  let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C d
  letI : Fact (Irreducible p) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two hd⟩
  let K := AdjoinRoot p
  letI : Field K := AdjoinRoot.instField
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let s : K := AdjoinRoot.root p
  have hs : s ^ 2 = algebraMap F K d := by
    have hh := AdjoinRoot.eval₂_root p
    change (Polynomial.X ^ 2 - Polynomial.C d).eval₂ (algebraMap F K) s = 0 at hh
    apply sub_eq_zero.mp
    simpa using hh
  have hd₀ : d ≠ 0 := by simpa using (hd 0).symm
  have hs₀ : s ≠ 0 := by
    intro h
    exact hd₀ ((algebraMap F K).injective (by simpa [h] using hs.symm))
  let σ : K →ₐ[F] K := AdjoinRoot.liftAlgHom p (Algebra.ofId F K) (-s) (by
    change (Polynomial.X ^ 2 - Polynomial.C d).eval₂ (algebraMap F K) (-s) = 0
    simpa [hs])
  have hσ : σ s = -s := AdjoinRoot.liftAlgHom_root _ _ _ _
  let σB : K ⊗[F] Torus.{v} d →ₐ[F] K ⊗[F] Torus.{v} d := Algebra.TensorProduct.map σ (.id F _)
  have hfix (b : Torus.{v} d) : σB (includeRight b) = includeRight b := by
    simp [σB, Algebra.TensorProduct.map_tmul]
  let u := splitUnit s hs
  have hinv : Units.map σB.toMonoidHom u = u⁻¹ := by
    apply Units.ext
    change σB (xB K d + algebraMap K _ s * yB K d) = xB K d - algebraMap K _ s * yB K d
    have hc : σB (algebraMap K (K ⊗[F] Torus.{v} d) s) = -algebraMap K (K ⊗[F] Torus.{v} d) s := by
      change σB (s ⊗ₜ[F] (1 : Torus.{v} d)) = _
      rw [show σB (s ⊗ₜ[F] (1 : Torus.{v} d)) = σ s ⊗ₜ[F] (1 : Torus.{v} d) from rfl, hσ]
      simp only [TensorProduct.neg_tmul]
      rfl
    rw [map_add, map_mul, hc, hfix (x d), hfix (y d), neg_mul, sub_eq_add_neg]
  obtain ⟨n, hn⟩ := geometricPowers s hs hs₀ _ (baseGroupLike (K := K) ha)
  change includeRight (R := F) (A := K) a = (↑(u ^ n) : K ⊗[F] Torus.{v} d) at hn
  have hconj : includeRight (R := F) (A := K) a = (↑(u ^ (-n)) : K ⊗[F] Torus.{v} d) := by
    have h := congrArg σB hn
    rw [hfix] at h
    have hr : σB (↑(u ^ n)) = ↑((Units.map σB.toMonoidHom u) ^ n) := by
      rw [← map_zpow]
      rfl
    rw [hr, hinv, inv_zpow, ← zpow_neg] at h
    exact h
  have hT : LaurentPolynomial.T n = (LaurentPolynomial.T (-n) : LaurentPolynomial K) := by
    let e := splitEquiv s hs hs₀
    apply e.symm.injective
    change evalLaurent (K := K) u (LaurentPolynomial.T n) = evalLaurent (K := K) u (LaurentPolynomial.T (-n))
    rw [evalLaurent_T, evalLaurent_T, ← hn, ← hconj]
  have he : n = -n := by
    simpa only [LaurentPolynomial.degree_T, WithBot.coe_inj] using congrArg LaurentPolynomial.degree hT
  have hz : n = 0 := by omega
  apply Algebra.TensorProduct.includeRight_injective (R := F) (A := K) (algebraMap F K).injective
  simpa [hz, Algebra.TensorProduct.one_def] using hn

section Reductive

open LaurentPolynomial Set

variable {K : Type*} [Field K] [Algebra F K] [CharZero K]

private theorem laur_nonzero_value (f : LaurentPolynomial K) (hf : f ≠ 0) :
    ∃ u : Kˣ, evalLaurent u f ≠ 0 := by
  induction f using LaurentPolynomial.induction_on_mul_T with
  | mul_T p n =>
    have hp : p ≠ 0 := by
      intro hp
      subst p
      simp at hf
    obtain ⟨a, ha⟩ := ((Polynomial.finite_setOfPred_isRoot hp).union
      (Set.finite_singleton (0 : K))).exists_notMem
    have ha₀ : a ≠ 0 := fun h => ha (Or.inr h)
    have ha' : p.eval a ≠ 0 := fun h => ha (Or.inl h)
    refine ⟨Units.mk0 a ha₀, ?_⟩
    change LaurentPolynomial.eval₂ (algebraMap K K) (Units.mk0 a ha₀)
      (Polynomial.toLaurent p * T (-n)) ≠ 0
    rw [map_mul, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T]
    exact mul_ne_zero (by simpa using ha') (Units.ne_zero _)

private theorem zariski_connected (B : Type*) [CommRing B] [Algebra K B]
    (e : B ≃ₐ[K] LaurentPolynomial K) :
    @IsConnected (Points K B) (zariskiTopology K B) Set.univ := by
  letI := zariskiTopology K B
  let D (b : B) : Set (Points K B) := {g | g b ≠ 0}
  have hD (b : B) (hb : b ≠ 0) : (D b).Nonempty := by
    have hb' : e b ≠ 0 := fun h => hb (e.injective (h.trans (map_zero e).symm))
    obtain ⟨u, hu⟩ := laur_nonzero_value _ hb'
    exact ⟨WithConv.toConv ((evalLaurent u).comp e.toAlgHom), hu⟩
  have hd₁ : D 1 = Set.univ := by ext g; simp [D, show g (1 : B) = 1 from map_one g.ofConv]
  have hmul (a b : B) : D (a * b) = D a ∩ D b := by
    ext g
    change g.ofConv (a * b) ≠ 0 ↔ g.ofConv a ≠ 0 ∧ g.ofConv b ≠ 0
    rw [map_mul, mul_ne_zero_iff]
  have hBasis : TopologicalSpace.IsTopologicalBasis (Set.range D) := by
    have hgen : (inferInstance : TopologicalSpace (Points K B)) = TopologicalSpace.generateFrom
        (Set.range D) := by
      change TopologicalSpace.generateFrom _ = _
      congr 1
      ext s
      exact exists_congr (fun b => eq_comm)
    have hi := TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter hgen (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a * b, hmul a b⟩)
    simpa only [Set.insert_eq_of_mem (show Set.univ ∈ Set.range D from ⟨1, hd₁⟩)] using hi
  have hNZ (a b : B) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
    haveI : IsDomain (LaurentPolynomial K) := inferInstanceAs (IsDomain (AddMonoidAlgebra K ℤ))
    intro h
    have ha' : e a ≠ 0 := fun h => ha (e.injective (h.trans (map_zero e).symm))
    have hb' : e b ≠ 0 := fun h => hb (e.injective (h.trans (map_zero e).symm))
    exact mul_ne_zero ha' hb' (by rw [← map_mul, h, map_zero])
  apply IsIrreducible.isConnected
  constructor
  · rw [← hd₁]
    apply hD
    intro h
    exact (one_ne_zero : (1 : LaurentPolynomial K) ≠ 0) (by simpa using congrArg e h)
  · simp only [IsPreirreducible, Set.univ_inter]
    intro U V hU hV ⟨g, hg⟩ ⟨h, hh⟩
    obtain ⟨_, ⟨a, rfl⟩, hga, haU⟩ := hBasis.exists_subset_of_mem_open hg hU
    obtain ⟨_, ⟨b, rfl⟩, hhb, hbV⟩ := hBasis.exists_subset_of_mem_open hh hV
    have ha : a ≠ 0 := by rintro rfl; exact hga (map_zero g.ofConv)
    have hb : b ≠ 0 := by rintro rfl; exact hhb (map_zero h.ofConv)
    obtain ⟨q, hq⟩ := hD (a * b) (hNZ a b ha hb)
    rw [hmul] at hq
    exact ⟨q, haU hq.1, hbV hq.2⟩

private theorem torusReductive [CharZero F] (d : F) (hd : d ≠ 0) :
    IsReductive F (Torus.{v} d) := by
  let K := AlgebraicClosure F
  let B := K ⊗[F] Torus.{v} d
  letI := zariskiTopology K B
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K d) zero_lt_two
  have hs₀ : s ≠ 0 := by
    intro h
    exact hd ((algebraMap F K).injective (by simpa [h] using hs.symm))
  let e := splitEquiv s hs hs₀
  refine ⟨?_, zariski_connected B e, ?_⟩
  · haveI : Algebra.Smooth K (Polynomial K) := ⟨inferInstance, inferInstance⟩
    haveI : Algebra.Smooth (Polynomial K) (LaurentPolynomial K) :=
      Algebra.Smooth.of_isLocalization_Away Polynomial.X
    haveI : IsScalarTower K (Polynomial K) (LaurentPolynomial K) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        change LaurentPolynomial.C a = Polynomial.toLaurent (Polynomial.C a)
        rw [Polynomial.toLaurent_C]
    haveI : Algebra.Smooth K (LaurentPolynomial K) :=
      Algebra.Smooth.comp K (Polynomial K) (LaurentPolynomial K)
    haveI : Algebra.Smooth K (K ⊗[F] Torus.{v} d) := Algebra.Smooth.of_equiv e.symm
    exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K
  · let u : Bˣ := splitUnit s hs
    let sc := Matrix.GeneralLinearGroup.scalar (Fin 1) (R := K)
    let M := Matrix.GeneralLinearGroup.scalar (Fin 1) u
    let v (g : Points K B) : Kˣ := Units.map g.ofConv.toMonoidHom u
    have hρ (g : Points K B) : Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M = sc (v g) :=
      Matrix.GeneralLinearGroup.map_scalar _ _
    have hv : Function.Injective v := by
      intro g h hv
      have hcomp : g.ofConv.comp e.symm.toAlgHom = h.ofConv.comp e.symm.toAlgHom := by
        apply laur_ext
        change g.ofConv (evalLaurent (K := K) u (T 1)) = h.ofConv (evalLaurent (K := K) u (T 1))
        simp only [evalLaurent_T, zpow_one]
        exact congrArg Units.val hv
      apply WithConv.ext
      apply AlgHom.ext
      intro b
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply] using
        DFunLike.congr_fun hcomp (e b)
    have hsc : Function.Injective sc := by
      intro a b hab
      apply Units.ext
      have hh := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) K => g 0 0) hab
      simpa [sc, Matrix.scalar, Matrix.diagonal_apply] using hh
    have hvmul (g h : Points K B) : v (g * h) = v g * v h := by
      apply Units.ext
      change (g * h) (↑u : B) = g (↑u : B) * h (↑u : B)
      rw [AlgHom.convMul_apply, (splitUnit_groupLike s hs).comul_eq_tmul_self,
        Algebra.TensorProduct.lift_tmul]
    refine ⟨1, M, ?_, ?_, ?_⟩
    · intro g h hgh
      exact hv (hsc ((hρ g).symm.trans (hgh.trans (hρ h))))
    · intro g h
      change Matrix.GeneralLinearGroup.map (g * h).ofConv.toRingHom M =
        Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M *
          Matrix.GeneralLinearGroup.map h.ofConv.toRingHom M
      rw [hρ, hρ, hρ, hvmul, map_mul]
    · intro U _ _ _ hU
      apply le_antisymm _ bot_le
      intro g hg
      have hnil := hU g hg
      change IsNilpotent ((↑(Matrix.GeneralLinearGroup.map g.ofConv.toRingHom M) :
        Matrix (Fin 1) (Fin 1) K) - 1) at hnil
      rw [hρ] at hnil
      let sm := Matrix.scalarAlgHom (Fin 1) K (α := K)
      have hsm : Function.Injective sm := by
        intro a b hab
        simpa [sm, Matrix.scalar, Matrix.diagonal_apply] using congrFun (congrFun hab 0) 0
      change IsNilpotent (sm (v g : K) - 1) at hnil
      rw [← map_one sm, ← map_sub, IsNilpotent.map_iff hsm, isNilpotent_iff_eq_zero] at hnil
      have hv₁ : v (1 : Points K B) = 1 := by
        apply Units.ext
        change (1 : Points K B) (↑u : B) = 1
        rw [AlgHom.convOne_apply, (splitUnit_groupLike s hs).counit_eq_one, map_one]
      exact Subgroup.mem_bot.mpr (hv ((Units.ext (sub_eq_zero.mp hnil)).trans hv₁.symm))

end Reductive



section PadicCase

open scoped NNReal

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Q3 := ℚ_[3]

private theorem norm_three : ‖(3 : Q3)‖ = 1 / 3 := by
  convert Padic.norm_p (p := 3) using 1 <;> norm_num

private theorem val_three : Padic.valuation (3 : Q3) = 1 :=
  Padic.valuation_p (p := 3)

private theorem three_nonsquare : ∀ z : Q3, z ^ 2 ≠ 3 := by
  intro z h
  have hv := congrArg Padic.valuation h
  rw [Padic.valuation_pow, val_three] at hv
  norm_num at hv
  omega

private theorem norm_sq_ne (a b : Q3) (h : a^2 - 3 * b^2 = 1) :
    ‖a^2‖ ≠ ‖3 * b^2‖ := by
  intro hn
  by_cases ha : a = 0
  · have hb : (3 : Q3) * b^2 = 0 := norm_eq_zero.mp (by simpa [ha] using hn.symm)
    simp [ha, hb] at h
  have hb : b ≠ 0 := by
    intro hb
    exact pow_ne_zero 2 ha (norm_eq_zero.mp (by simpa [hb] using hn))
  rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero _ ha),
    Padic.norm_eq_zpow_neg_valuation (mul_ne_zero (by norm_num) (pow_ne_zero _ hb))] at hn
  norm_num only [Nat.cast_ofNat] at hn
  rw [zpow_right_inj₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1),
    neg_inj, Padic.valuation_mul (by norm_num) (pow_ne_zero _ hb),
    Padic.valuation_pow, Padic.valuation_pow, val_three] at hn
  norm_num at hn
  omega

private theorem norm_bounds (a b : Q3) (h : a^2 - 3 * b^2 = 1) :
    ‖a‖ = 1 ∧ ‖b‖ ≤ 1 := by
  have hmax : max ‖a^2‖ ‖3 * b^2‖ = 1 := by
    have hn := norm_sq_ne a b h
    have heq := IsUltrametricDist.dist_eq_max_of_dist_ne_dist
      (x := a^2) (y := (0 : Q3)) (z := 3 * b^2)
      (by simpa [dist_eq_norm, norm_neg] using hn)
    simpa [dist_eq_norm, norm_neg, h] using heq.symm
  have ha : ‖a^2‖ ≤ 1 := (le_max_left _ _).trans_eq hmax
  have hb : ‖3 * b^2‖ ≤ 1 := (le_max_right _ _).trans_eq hmax
  have hb' : ‖b‖ ≤ 1 := by
    by_contra! h'
    have hv : b.valuation < 0 := lt_of_not_ge (fun h'' =>
      (not_le_of_gt h') ((Padic.norm_le_one_iff_val_nonneg b).mpr h''))
    have hb₀ : b ≠ 0 := by rintro rfl; norm_num at h'
    have hp := Padic.norm_eq_zpow_neg_valuation hb₀
    have hlo : (3 : ℝ) ≤ ‖b‖ := by
      rw [hp, ← zpow_one (3 : ℝ)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [norm_mul, norm_three, norm_pow] at hb
    nlinarith [sq_nonneg (‖b‖ - 3)]
  have hlt : ‖3 * b^2‖ < 1 := by
    rw [norm_mul, norm_three, norm_pow]
    nlinarith [norm_nonneg b, mul_nonneg (norm_nonneg b) (sub_nonneg.mpr hb')]
  have hsq : ‖a^2‖ = 1 := by
    rcases max_cases ‖a^2‖ ‖3 * b^2‖ with ⟨h', _⟩ | ⟨h', _⟩
    · exact h'.symm.trans hmax
    · exact False.elim (hlt.ne (h'.symm.trans hmax))
  rw [norm_pow] at hsq
  exact ⟨by nlinarith [norm_nonneg a], hb'⟩

private abbrev F3 := ULift.{u} Q3

private instance : NormedField F3.{u} where
  toField := ULift.field
  toMetricSpace := inferInstance
  toNorm := ULift.norm
  dist_eq x y := NormedField.dist_eq x.down y.down
  norm_mul a b := norm_mul a.down b.down

private instance : IsUltrametricDist F3.{u} where
  dist_triangle_max x y z := dist_triangle_max x.down y.down z.down

private instance : CharZero F3.{u} :=
  ⟨fun a b e => Nat.cast_injective (congrArg ULift.down e)⟩

private instance liftRel : ValuativeRel F3.{u} :=
  .ofValuation (NormedField.valuation (K := F3.{u}))

private instance liftLocal : IsNonarchimedeanLocalField F3.{u} := by
  letI : Valued F3.{u} ℝ≥0 := NormedField.toValued
  letI : (NormedField.valuation (K := F3.{u})).Compatible := .ofValuation _
  refine { toIsValuativeTopology := ?_, toLocallyCompactSpace := ?_, toIsNontrivial := ?_ }
  · exact IsValuativeTopology.of_mem_nhds_zero_iff_vle
      (NormedField.valuation (K := F3.{u})) (fun {_} => Valued.mem_nhds_zero)
  · exact Homeomorph.ulift.locallyCompactSpace_iff.mpr inferInstance
  · apply (ValuativeRel.isNontrivial_iff_isNontrivial (NormedField.valuation (K := F3.{u}))).2
    constructor
    refine ⟨(3 : F3.{u}), by simp, ?_⟩
    intro h
    have h' := congrArg (fun v : ℝ≥0 => (v : ℝ)) h
    change ‖(3 : Q3)‖ = 1 at h'
    norm_num [norm_three] at h'

end PadicCase

section PointsCase

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev RationalTorus.{w, z} := Torus.{w} (3 : F3.{z})
private abbrev RationalPoints.{w,z} := Points F3.{z} RationalTorus.{w,z}

private abbrev rx (g : RationalPoints.{v,u}) : Q3 := (g (x.{v,u} (3 : F3.{u}))).down
private abbrev ry (g : RationalPoints.{v,u}) : Q3 := (g (y.{v,u} (3 : F3.{u}))).down

private theorem rat_norm (g : RationalPoints.{v,u}) : rx g ^ 2 - 3 * ry g ^ 2 = 1 := by
  have hh := congrArg g.ofConv (norm_xy.{v,u} (3 : F3.{u}))
  simp only [map_sub, map_pow, map_mul, map_one, AlgHom.commutes] at hh
  exact congrArg ULift.down hh

private theorem rat_xmul (g h : RationalPoints.{v,u}) :
    rx (g * h) = rx g * rx h + 3 * ry g * ry h := by
  have hmul : (g * h) (x.{v,u} (3 : F3.{u})) =
      g (x.{v,u} (3 : F3.{u})) * h (x.{v,u} (3 : F3.{u})) +
        3 * g (y.{v,u} (3 : F3.{u})) * h (y.{v,u} (3 : F3.{u})) := by
    rw [AlgHom.convMul_apply]
    change Algebra.TensorProduct.lift g.ofConv h.ofConv _
      (torusComul.{v,u} (3 : F3.{u}) (x.{v,u} (3 : F3.{u}))) = _
    simp only [torusComul_x, map_add, map_smul, Algebra.TensorProduct.lift_tmul, smul_eq_mul, mul_assoc]
  exact congrArg ULift.down hmul

private def xi (g : RationalPoints.{v,u}) : ℤ_[3] := ⟨rx g, (norm_bounds _ _ (rat_norm g)).1.le⟩
private def yi (g : RationalPoints.{v,u}) : ℤ_[3] := ⟨ry g, (norm_bounds _ _ (rat_norm g)).2⟩

private abbrev redx (g : RationalPoints.{v,u}) : ZMod 3 := PadicInt.toZMod (xi g)

private theorem toZMod_zero_iff (a : ℤ_[3]) : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

private theorem redx_ne_zero (g : RationalPoints.{v,u}) : redx g ≠ 0 := by
  intro h
  have hh := (toZMod_zero_iff (xi g)).mp h
  change ‖rx g‖ < 1 at hh
  rw [(norm_bounds _ _ (rat_norm g)).1] at hh
  exact (lt_irrefl 1) hh

private theorem redx_one_iff (g : RationalPoints.{v,u}) : redx g = 1 ↔ ‖rx g - 1‖ < 1 := by
  have hh := toZMod_zero_iff (xi g - 1)
  rw [map_sub, map_one, sub_eq_zero] at hh
  exact hh

private theorem redx_mul (g h : RationalPoints.{v,u}) : redx (g * h) = redx g * redx h := by
  have he : xi (g * h) = xi g * xi h + 3 * yi g * yi h := by
    apply Subtype.ext
    change rx (g * h) = rx g * rx h + 3 * ry g * ry h
    exact rat_xmul g h
  change PadicInt.toZMod (xi (g * h)) = _
  rw [he, map_add, map_mul, map_mul, map_mul]
  have h3 : (PadicInt.toZMod (3 : ℤ_[3]) : ZMod 3) = 0 := by
    change PadicInt.toZMod (↑(3 : ℕ) : ℤ_[3]) = 0
    rw [map_natCast]
    decide
  rw [h3, zero_mul, zero_mul, add_zero]

private def zsign (a : ZMod 3) : ℂˣ := if a = 1 then 1 else -1

private theorem zsign_mul (a b : ZMod 3) (ha : a ≠ 0) (hb : b ≠ 0) :
    zsign (a * b) = zsign a * zsign b := by
  have ht : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  rcases ht a with h | h | h
  · exact (ha h).elim
  · subst a
    simp [zsign]
  · subst a
    rcases ht b with h | h | h
    · exact (hb h).elim
    · subst b
      simp [zsign]
    · subst b
      have ht : (-1 : ZMod 3) ≠ 1 := by decide
      simp [zsign, ht]

private def ratCharacter : RationalPoints.{v,u} →* ℂˣ where
  toFun g := zsign (redx g)
  map_one' := by
    have hx : xi 1 = 1 := by
      apply Subtype.ext
      have h : (1 : RationalPoints.{v,u}) (x.{v,u} (3 : F3.{u})) = 1 := by
        rw [AlgHom.convOne_apply]
        change algebraMap F3.{u} F3.{u} (torusCounit.{v,u} (3 : F3.{u}) (x.{v,u} (3 : F3.{u}))) = 1
        simp
      exact congrArg ULift.down h
    change zsign (PadicInt.toZMod (xi 1)) = 1
    rw [hx, map_one]
    simp [zsign]
  map_mul' g h := by
    rw [redx_mul, zsign_mul _ _ (redx_ne_zero g) (redx_ne_zero h)]

private theorem continuous_rx : Continuous (rx.{v,u}) := by
  have hc : Continuous (fun g : RationalPoints.{v,u} => fun a : RationalTorus.{v,u} => g a) :=
    continuous_induced_dom
  exact Homeomorph.ulift.continuous.comp ((continuous_apply (x.{v,u} (3 : F3.{u}))).comp hc)

private theorem rat_compact : IsCompact (Set.univ : Set RationalPoints.{v,u}) := by
  let N : Set (ℤ_[3] × ℤ_[3]) := {p | (p.1 : Q3) ^ 2 - 3 * (p.2 : Q3) ^ 2 = 1}
  have hcont : Continuous (fun p : ℤ_[3] × ℤ_[3] => (p.1 : Q3) ^ 2 - 3 * (p.2 : Q3) ^ 2) :=
    ((continuous_subtype_val.comp continuous_fst).pow 2).sub
      ((continuous_const (y := (3 : Q3))).mul ((continuous_subtype_val.comp continuous_snd).pow 2))
  have hN : IsClosed N := isClosed_eq hcont continuous_const
  letI : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  let f (p : N) : RationalPoints.{v,u} := WithConv.toConv (torusHom.{v,u,u} (d := (3 : F3.{u}))
    (ULift.up (p.val.1 : Q3)) (ULift.up (p.val.2 : Q3)) (congrArg ULift.up p.property))
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro a
    obtain ⟨b, hb⟩ : ∃ b : MvPolynomial (Fin 2) F3.{u},
        Ideal.Quotient.mk (relIdeal (3 : F3.{u})) b = torusEquiv.{v,u} (3 : F3.{u}) a :=
      Ideal.Quotient.mk_surjective _
    have ha : (torusEquiv.{v,u} (3 : F3.{u})).symm (Ideal.Quotient.mk _ b) = a :=
      (congrArg (torusEquiv.{v,u} (3 : F3.{u})).symm hb).trans (AlgEquiv.symm_apply_apply _ _)
    rw [← ha]
    change Continuous (fun p : N => (f p).ofConv
      ((torusEquiv.{v,u} (3 : F3.{u})).symm (Ideal.Quotient.mk _ b)))
    simp only [f, torusHom, WithConv.ofConv_toConv, AlgHom.comp_apply,
      AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply]
    change Continuous (fun p : N => MvPolynomial.aeval
      ![ULift.up (p.val.1 : Q3), ULift.up (p.val.2 : Q3)] b)
    simp only [MvPolynomial.aeval_eq_eval]
    apply (MvPolynomial.continuous_eval b).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact Homeomorph.ulift.symm.continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    · exact Homeomorph.ulift.symm.continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hs : Function.Surjective f := by
    intro g
    refine ⟨⟨(xi g, yi g), rat_norm g⟩, ?_⟩
    apply WithConv.ext
    apply torus_ext
    · simp only [f, WithConv.ofConv_toConv, torusHom_x]
      rfl
    · simp only [f, WithConv.ofConv_toConv, torusHom_y]
      rfl
  simpa only [Set.image_univ, hs.range_eq] using isCompact_univ.image hf

private theorem rat_quasi : IsQuasiCharacter (ratCharacter.{v,u}) := by
  have hneg : (-1 : ℂˣ) ≠ 1 := by
    intro h
    have hh : (-1 : ℂ) = 1 := congrArg Units.val h
    norm_num at hh
  have hker : (ratCharacter.ker : Set RationalPoints.{v,u}) = {g | ‖rx g - 1‖ < 1} := by
    ext g
    change ratCharacter g = 1 ↔ ‖rx g - 1‖ < 1
    rw [← redx_one_iff]
    change (if redx g = 1 then (1 : ℂˣ) else -1) = 1 ↔ redx g = 1
    split_ifs <;> simp_all
  refine ⟨ratCharacter.ker, ?_, ?_, le_rfl⟩
  · rw [hker]
    exact isOpen_lt (continuous_rx.sub continuous_const).norm continuous_const
  · have hclosed : (ratCharacter.ker : Set RationalPoints.{v,u}) = {g | ‖rx g - 1‖ ≤ 1 / 3} := by
      rw [hker]
      ext g
      have hh := Padic.norm_le_pow_iff_norm_lt_pow_add_one (rx g - 1) (-1)
      simpa using hh.symm
    rw [hclosed]
    exact rat_compact.of_isClosed_subset (isClosed_le (continuous_rx.sub continuous_const).norm
      continuous_const) (Set.subset_univ _)

private def pointMinus : RationalPoints.{v,u} :=
  WithConv.toConv (torusHom.{v,u,u} (d := (3 : F3.{u})) (-1 : F3.{u}) 0 (by simp))

private theorem pointMinus_char : ratCharacter.{v,u} pointMinus.{v,u} = -1 := by
  have hh : xi pointMinus = -1 := by
    apply Subtype.ext
    have hm : pointMinus.ofConv (x.{v,u} (3 : F3.{u})) = -1 :=
      torusHom_x.{v,u,u} (-1 : F3.{u}) 0 (by simp)
    exact congrArg ULift.down hm
  change zsign (PadicInt.toZMod (xi pointMinus)) = _
  have hm : (-1 : ZMod 3) ≠ 1 := by decide
  rw [hh, map_neg, map_one]
  simp [zsign, hm]


private instance rationalCharSubsingleton :
    Subsingleton (Additive (GroupLike F3.{u} RationalTorus.{v,u})) := by
  change Subsingleton (GroupLike F3.{u} RationalTorus.{v,u})
  have hd : ∀ z : F3.{u}, z^2 ≠ 3 := fun z h => three_nonsquare z.down (congrArg ULift.down h)
  constructor
  intro a b
  apply GroupLike.val_injective
  exact (torus_groupLike_one hd a.val a.isGroupLikeElem_val).trans
    (torus_groupLike_one hd b.val b.isGroupLikeElem_val).symm

end PointsCase
end
end OMA.Mo155460

open OMA.Mo155460

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155460.main) := by
  intro h
  obtain ⟨_, _, hh⟩ := h F3 RationalTorus (torusReductive 3 (by norm_num)) 0
    (Module.Basis.empty _) ratCharacter rat_quasi
  have hn := hh pointMinus
  rw [pointMinus_char] at hn
  simp at hn
