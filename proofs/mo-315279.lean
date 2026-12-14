import OMAStatements.S_mo_315279

open OMA.S_mo_315279

namespace OMA.P_mo_315279

lemma product_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι)
    (x : G) (b : ι → Int) :
    s.prod (fun i => x ^ b i) = x ^ s.sum b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

variable {R : Type} [CommRing R] {n : Nat}

lemma pair_mul (x y : Fin n → Rˣ) (b : Fin n → Int) :
    residuePairing (fun i => x i * y i) b =
      residuePairing x b * residuePairing y b := by
  simp only [residuePairing, mul_zpow, Finset.prod_mul_distrib]

lemma pair_add (x : Fin n → Rˣ) (a b : Fin n → Int) :
    residuePairing x (fun i => a i + b i) =
      residuePairing x a * residuePairing x b := by
  simp only [residuePairing, zpow_add, Finset.prod_mul_distrib]

lemma pair_scale (c : Rˣ) (x : Fin n → Rˣ) (b : Fin n → Int)
    (hb : Finset.univ.sum b = 0) :
    residuePairing (fun i => c * x i) b = residuePairing x b := by
  rw [pair_mul]
  simp [residuePairing, product_zpow_sum, hb]

lemma pair_inv (x : Fin n → Rˣ) (b : Fin n → Int) :
    residuePairing (fun i => (x i)⁻¹) b = (residuePairing x b)⁻¹ := by
  simp only [residuePairing, inv_zpow, Finset.prod_inv_distrib]

lemma torus_scale (alpha : Rˣ) (f u : CuspidalData R n) :
    residuePairing (torusRep (scaleUnit alpha f)) u.ord =
      residuePairing (torusRep f) u.ord := by
  change residuePairing (fun i => (alpha * f.coeff i)⁻¹) u.ord =
    residuePairing (fun i => (f.coeff i)⁻¹) u.ord
  simp only [mul_inv]
  exact pair_scale alpha⁻¹ (fun i => (f.coeff i)⁻¹) u.ord u.sum_ord_zero

lemma torus_inv (f u : CuspidalData R n) :
    (residuePairing (torusRep f) u.ord)⁻¹ = residuePairing f.coeff u.ord := by
  unfold torusRep
  rw [pair_inv, inv_inv]

lemma zpow_rescale (x l : Rˣ) (a b : Int) :
    (x * l ^ (-a)) ^ b = x ^ b * l ^ (-(a * b)) := by
  rw [mul_zpow, ← zpow_mul, neg_mul]

lemma pair_rescale (lam x : Fin n → Rˣ) (a b : Fin n → Int) :
    residuePairing (fun i => x i * lam i ^ (-a i)) b =
      residuePairing x b * Finset.univ.prod (fun i => lam i ^ (-(a i * b i))) := by
  simp only [residuePairing, zpow_rescale, Finset.prod_mul_distrib]

lemma weil_factor (f u : CuspidalData R n) :
    weilProduct f u =
      reciprocitySign R f.ord u.ord * residuePairing u.coeff f.ord *
        residuePairing (torusRep f) u.ord := by
  change Finset.univ.prod (fun i => tameSymbol f u i) = _
  simp only [tameSymbol, reciprocitySign, residuePairing, torusRep,
    inv_zpow', Finset.prod_mul_distrib, product_zpow_sum]

lemma sign_sq (s : Int) : ((negOneUnit R) ^ s) ^ (2 : Nat) = 1 := by
  have h : (negOneUnit R) ^ (2 : Nat) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change (-1 : R) ^ (2 : Nat) = 1
    simp [pow_two]
  calc
    _ = negOneUnit R ^ (s * (2 : Int)) := by rw [zpow_mul, zpow_ofNat]
    _ = 1 := by rw [zpow_mul', zpow_ofNat, h, one_zpow]

end OMA.P_mo_315279

open OMA.P_mo_315279

theorem OMA.solution : type_of% @OMA.S_mo_315279.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n z1 z2 b1 b2
    exact ⟨pair_mul z1 z2 b1, pair_add z1 b1 b2⟩
  · intro R _ n alpha z b hb
    exact pair_scale alpha z b hb
  · intro R _ n lam f u i
    simp only [tameSymbol, rescaleUniformizers, zpow_rescale, mul_neg, neg_neg]
    rw [mul_comm (u.ord i) (f.ord i), zpow_neg]
    calc
      _ = ((negOneUnit R ^ (f.ord i * u.ord i)) * u.coeff i ^ f.ord i *
          f.coeff i ^ (-u.ord i)) *
          ((lam i ^ (f.ord i * u.ord i))⁻¹ * lam i ^ (f.ord i * u.ord i)) := by
            ac_rfl
      _ = _ := by simp
  · intro R _ n alpha beta f u
    rw [weil_factor, weil_factor]
    change reciprocitySign R f.ord u.ord *
      residuePairing (fun i => beta * u.coeff i) f.ord *
      residuePairing (torusRep (scaleUnit alpha f)) u.ord = _
    rw [pair_scale beta u.coeff f.ord f.sum_ord_zero, torus_scale]
  · intro R _ n m mVec f u hOrd hWeil
    have h : f.ord = fun i => m * mVec i := funext hOrd
    rw [weil_factor, h] at hWeil
    change reciprocitySign R (fun i => m * mVec i) u.ord * modularUnitProduct m mVec u *
      residuePairing (torusRep f) u.ord = 1 at hWeil
    have hInv := inv_eq_of_mul_eq_one_left hWeil
    refine ⟨hInv, ?_⟩
    rw [hInv, mul_pow]
    unfold reciprocitySign
    rw [sign_sq, one_mul]
  · intro R _ n m mVec lam f u hOrd
    have h : f.ord = fun i => m * mVec i := funext hOrd
    constructor
    · rw [torus_inv, torus_inv]
      change residuePairing (fun i => f.coeff i * lam i ^ (-f.ord i)) u.ord = _
      rw [pair_rescale, h]
    · change residuePairing (fun i => u.coeff i * lam i ^ (-u.ord i))
          (fun i => m * mVec i) = _
      rw [pair_rescale]
      unfold modularUnitProduct residuePairing
      simp only [mul_comm (u.ord _) (m * mVec _)]
  · intro R _ n m mVec alpha beta f u hSum
    constructor
    · exact torus_scale alpha f u
    · change residuePairing (fun i => beta * u.coeff i) (fun i => m * mVec i) =
        residuePairing u.coeff (fun i => m * mVec i)
      apply pair_scale
      rw [← Finset.mul_sum, hSum, mul_zero]
  · intro R _ n f u1 u2
    exact pair_add (torusRep f) u1.ord u2.ord
