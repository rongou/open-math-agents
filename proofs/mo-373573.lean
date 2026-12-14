import OMAStatements.S_mo_373573

open OMA.S_mo_373573
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Matrix

namespace OMA.P_mo_373573

def R (x y : Vec) : Mat := vecMulVec x (star y)
noncomputable def c (x y : Vec) : ℂ := (hermitian x y - hermitian y x) / 4
noncomputable def A (z v : Vec) : Mat := R z v - R v z + c z v • (1 + R z z)

@[simp] lemma hstar (x y : Vec) : star (hermitian x y) = hermitian y x := by
  exact (star_dotProduct y x).symm

@[simp] lemma hsmul (a : ℂ) (x y : Vec) : hermitian (a • x) y = star a * hermitian x y := by
  simp [hermitian, star_smul, smul_dotProduct, smul_eq_mul]

@[simp] lemma hsmul' (a : ℂ) (x y : Vec) : hermitian x (a • y) = a * hermitian x y := by
  simp [hermitian, dotProduct_smul, smul_eq_mul]

@[simp] lemma Rsmul (a : ℂ) (x y : Vec) : R (a • x) y = a • R x y := by
  simp [R, smul_vecMulVec]

@[simp] lemma Rsmul' (a : ℂ) (x y : Vec) : R x (a • y) = star a • R x y := by
  simp [R, star_smul, vecMulVec_smul]

@[simp] lemma Rmul (x y u v : Vec) : R x y * R u v = hermitian y u • R x v := by
  rw [R, R, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rfl

@[simp] lemma Rct (x y : Vec) : (R x y)ᴴ = R y x := by
  ext i j
  simp [R, conjTranspose_apply, vecMulVec_apply, star_mul, mul_comm]

@[simp] lemma Rmv (x y v : Vec) : R x y *ᵥ v = hermitian y v • x := by
  ext i
  simp [R, hermitian, vecMulVec_mulVec, mul_comm]

lemma cstar (x y : Vec) : star (c x y) = -c x y := by
  simp [c, star_div, star_sub]
  ring

lemma smoothA : ContDiff ℝ ∞ (Function.uncurry A) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Function.uncurry, A, R, c, hermitian, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, dotProduct, Pi.star_apply, smul_eq_mul]
  have hs : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  fun_prop

lemma lineD (z v : Vec) : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z

lemma rankD {f g : ℝ → Vec} {x y : Vec} (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0) :
    HasDerivAt (fun t => R (f t) (g t)) (R x (g 0) + R (f 0) y) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact ((hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg j).star)

lemma hermD {f g : ℝ → Vec} {x y : Vec} (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0) :
    HasDerivAt (fun t => hermitian (f t) (g t)) (hermitian x (g 0) + hermitian (f 0) y) 0 := by
  simp only [hermitian, dotProduct, Pi.star_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hf i).star.mul (hasDerivAt_pi.mp hg i)

lemma derivA (z v w : Vec) :
    deriv (fun t : ℝ => A (z + t • v) w) 0 =
      R v w - R w v + c z w • (R v z + R z v) + c v w • (1 + R z z) := by
  have hv := lineD z v
  have hw := hasDerivAt_const (0 : ℝ) w
  have h1 := rankD hv hw
  have h2 := rankD hw hv
  have h3 := rankD hv hv
  have h4 := ((hermD hv hw).sub (hermD hw hv)).div_const (4 : ℂ)
  have hd := (h1.sub h2).add (h4.smul (h3.const_add (1 : Mat)))
  have hr0 (x : Vec) : R x 0 = 0 := by ext i j; simp [R]
  have hl0 (x : Vec) : R 0 x = 0 := by ext i j; simp [R]
  have hh0 (x : Vec) : hermitian x 0 = 0 := by simp [hermitian]
  have hh0' (x : Vec) : hermitian 0 x = 0 := by simp [hermitian]
  have he := hd.deriv
  change deriv (fun t : ℝ => A (z + t • v) w) 0 = _ at he
  simpa only [Pi.sub_apply, c, zero_smul, add_zero, zero_add, hr0, hl0, hh0, hh0', add_assoc]
    using he

lemma horF (z x y : Vec) (hz : hermitian z z = 1)
    (hx : hermitian z x = 0) (hx' : hermitian x z = 0)
    (hy : hermitian z y = 0) (hy' : hermitian y z = 0) :
    curvature A z x y = R x y - R y x + ((hermitian x y - hermitian y x) / 2) • (1 - R z z) := by
  rw [curvature, derivA, derivA]
  simp only [A, c, hz, hx, hx', hy, hy', sub_zero, zero_div,
    zero_smul, add_zero, sub_mul, mul_sub, Rmul, one_smul, zero_sub]
  module

lemma reebF (z x : Vec) (hz : hermitian z z = 1)
    (hx : hermitian z x = 0) (hx' : hermitian x z = 0) :
    curvature A z (Complex.I • z) x = 0 := by
  rw [curvature, derivA, derivA]
  simp only [A, c, hsmul, hsmul', Rsmul, Rsmul', Complex.star_def,
    Complex.conj_I, hz, hx, hx', mul_zero, mul_one, sub_zero, zero_sub, zero_div,
    zero_smul, add_zero, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Rmul, one_smul, zero_mul, mul_one, one_mul]
  module

lemma hcol (U : Mat) (h : Uᴴ * U = 1) (i j : Fin 3) :
    hermitian (frameColumn U i) (frameColumn U j) = (1 : Mat) i j := by
  simpa [hermitian, frameColumn, mul_apply, dotProduct, conjTranspose_apply] using congr_fun (congr_fun h i) j

lemma sumRanks (U : Mat) (h : U * Uᴴ = 1) :
    R (frameColumn U 0) (frameColumn U 0) +
    R (frameColumn U 1) (frameColumn U 1) +
    R (frameColumn U 2) (frameColumn U 2) = 1 := by
  ext i j
  simpa [R, frameColumn, mul_apply, conjTranspose_apply, Fin.sum_univ_three, vecMulVec_apply]
    using (congr_fun (congr_fun h i) j)

end OMA.P_mo_373573

open OMA.P_mo_373573

theorem OMA.solution : type_of% @OMA.S_mo_373573.main := by
  refine ⟨A, smoothA, ?_, ?_, ?_, ?_⟩
  · intro z v w
    simp only [A, R, c, hermitian, star_add, dotProduct_add, add_dotProduct,
      vecMulVec_add, add_vecMulVec, add_sub_add_comm, add_div, add_smul]
    abel
  · intro z v r
    change A z ((r : ℂ) • v) = (r : ℂ) • A z v
    simp only [A, c, hsmul, hsmul', Rsmul, Rsmul', Complex.star_def, Complex.conj_ofReal]
    module
  · intro z v hz hv
    constructor
    · simp only [A, conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
        conjTranspose_one, Rct, cstar]
      module
    · have h : hermitian v z = -hermitian z v := by
        calc
          hermitian v z = star (hermitian z v) := (hstar z v).symm
          _ = -hermitian z v := by
            rw [Complex.star_def]
            apply Complex.ext <;> simp [hv]
      simp only [A, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, Rmv, hz, h, c, one_smul]
      module
  · intro U hU
    dsimp
    let z := frameColumn U 0
    let u := frameColumn U 1
    let v := frameColumn U 2
    have hzz : hermitian z z = 1 := by simpa [z] using hcol U hU 0 0
    have hzu : hermitian z u = 0 := by simpa [z, u] using hcol U hU 0 1
    have huz : hermitian u z = 0 := by simpa [z, u] using hcol U hU 1 0
    have hzv : hermitian z v = 0 := by simpa [z, v] using hcol U hU 0 2
    have hvz : hermitian v z = 0 := by simpa [z, v] using hcol U hU 2 0
    have huu : hermitian u u = 1 := by simpa [u] using hcol U hU 1 1
    have hvv : hermitian v v = 1 := by simpa [v] using hcol U hU 2 2
    have huv : hermitian u v = 0 := by simpa [u, v] using hcol U hU 1 2
    have hvu : hermitian v u = 0 := by simpa [u, v] using hcol U hU 2 1
    have hs := sumRanks U (mul_eq_one_comm.mp hU)
    change R z z + R u u + R v v = 1 at hs
    let r := Complex.I • z
    let a := Complex.I • u
    let b := Complex.I • v
    change curvature A z r u = 0 ∧ curvature A z r a = 0 ∧
      curvature A z r v = 0 ∧ curvature A z r b = 0 ∧
      curvature A z u a + curvature A z v b = 0 ∧
      curvature A z u v = curvature A z a b ∧
      curvature A z u b + curvature A z a v = 0
    have hza : hermitian z a = 0 := by simp [a, hzu]
    have haz : hermitian a z = 0 := by simp [a, huz]
    have hzb : hermitian z b = 0 := by simp [b, hzv]
    have hbz : hermitian b z = 0 := by simp [b, hvz]
    refine ⟨reebF z u hzz hzu huz, reebF z a hzz hza haz,
      reebF z v hzz hzv hvz, reebF z b hzz hzb hbz, ?_, ?_, ?_⟩
    · rw [horF z u a hzz hzu huz hza haz, horF z v b hzz hzv hvz hzb hbz]
      simp only [a, b, Rsmul, Rsmul', hsmul, hsmul', Complex.star_def,
        Complex.conj_I, huu, hvv, mul_one]
      rw [← hs]
      module
    · rw [horF z u v hzz hzu huz hzv hvz, horF z a b hzz hza haz hzb hbz]
      simp [a, b, Rsmul, Rsmul', hsmul, hsmul', Complex.star_def,
        Complex.conj_I, huv, hvu, smul_smul, Complex.I_mul_I]
    · rw [horF z u b hzz hzu huz hzb hbz, horF z a v hzz hza haz hzv hvz]
      simp only [a, b, Rsmul, Rsmul', hsmul, hsmul', Complex.star_def,
        Complex.conj_I, huv, hvu, mul_zero, sub_zero, zero_div, zero_smul, add_zero]
      module
