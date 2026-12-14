import OMAStatements.S_mo_294393
import Mathlib

namespace OMA.MO294393

open OMA.S_mo_294393

open OMA.S_mo_294393

theorem c01 {R : Type} [CommRing R] (a : SylvesterCoeffs R) (x y z w : R) :
    sylvesterCubic a x y z (-(x + y + z + w)) = sylvesterCubic (swap01 a) x y z w := by
  simp only [sylvesterCubic, swap01]
  ring

theorem c12 {R : Type} [CommRing R] (a : SylvesterCoeffs R) (x y z w : R) :
    sylvesterCubic a x y w z = sylvesterCubic (swap12 a) x y z w := by
  simp only [sylvesterCubic, swap12]
  ring

theorem c23 {R : Type} [CommRing R] (a : SylvesterCoeffs R) (x y z w : R) :
    sylvesterCubic a x z y w = sylvesterCubic (swap23 a) x y z w := by
  simp only [sylvesterCubic, swap23]
  ring

theorem c34 {R : Type} [CommRing R] (a : SylvesterCoeffs R) (x y z w : R) :
    sylvesterCubic a y x z w = sylvesterCubic (swap34 a) x y z w := by
  simp only [sylvesterCubic, swap34]
  ring

theorem s8 {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    I8 (SylvesterCoeffs.smul t a) = t ^ 8 * I8 a := by
  simp only [I8, sigma4, sigma3, sigma5, SylvesterCoeffs.smul]
  ring

theorem s16 {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    I16 (SylvesterCoeffs.smul t a) = t ^ 16 * I16 a := by
  simp only [I16, sigma1, sigma5, SylvesterCoeffs.smul]
  ring

theorem s24 {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    I24 (SylvesterCoeffs.smul t a) = t ^ 24 * I24 a := by
  simp only [I24, sigma4, sigma5, SylvesterCoeffs.smul]
  ring

theorem s32 {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    I32 (SylvesterCoeffs.smul t a) = t ^ 32 * I32 a := by
  simp only [I32, sigma2, sigma5, SylvesterCoeffs.smul]
  ring

theorem s40 {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    I40 (SylvesterCoeffs.smul t a) = t ^ 40 * I40 a := by
  simp only [I40, sigma5, SylvesterCoeffs.smul]
  ring

theorem s100 {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    I100 (SylvesterCoeffs.smul t a) = t ^ 100 * I100 a := by
  simp only [I100, sigma5, vandermonde5, SylvesterCoeffs.smul]
  ring

theorem skew_of {R : Type} [CommRing R] (τ : SylvesterCoeffs R → SylvesterCoeffs R)
    (h1 : ∀ a, sigma1 (τ a) = sigma1 a) (h2 : ∀ a, sigma2 (τ a) = sigma2 a)
    (h3 : ∀ a, sigma3 (τ a) = sigma3 a) (h4 : ∀ a, sigma4 (τ a) = sigma4 a)
    (h5 : ∀ a, sigma5 (τ a) = sigma5 a)
    (hv : ∀ a, vandermonde5 (τ a) = -vandermonde5 a) : IsPrimaryInvariantSkew100 τ := by
  intro a
  have e100 : I100 (τ a) = -I100 a := by
    simp only [I100, h5, hv]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, e100, ?_⟩
  · simp only [I8, h4, h3, h5]
  · simp only [I16, h1, h5]
  · simp only [I24, h4, h5]
  · simp only [I32, h2, h5]
  · simp only [I40, h5]
  · rw [e100]
    ring

theorem sw01 {R : Type} [CommRing R] : IsPrimaryInvariantSkew100 (R := R) swap01 := by
  apply skew_of
  · intro a
    simp only [sigma1, swap01]
    ring
  · intro a
    simp only [sigma2, swap01]
    ring
  · intro a
    simp only [sigma3, swap01]
    ring
  · intro a
    simp only [sigma4, swap01]
    ring
  · intro a
    simp only [sigma5, swap01]
    ring
  · intro a
    simp only [vandermonde5, swap01]
    ring

theorem sw12 {R : Type} [CommRing R] : IsPrimaryInvariantSkew100 (R := R) swap12 := by
  apply skew_of
  · intro a
    simp only [sigma1, swap12]
    ring
  · intro a
    simp only [sigma2, swap12]
    ring
  · intro a
    simp only [sigma3, swap12]
    ring
  · intro a
    simp only [sigma4, swap12]
    ring
  · intro a
    simp only [sigma5, swap12]
    ring
  · intro a
    simp only [vandermonde5, swap12]
    ring

theorem sw23 {R : Type} [CommRing R] : IsPrimaryInvariantSkew100 (R := R) swap23 := by
  apply skew_of
  · intro a
    simp only [sigma1, swap23]
    ring
  · intro a
    simp only [sigma2, swap23]
    ring
  · intro a
    simp only [sigma3, swap23]
    ring
  · intro a
    simp only [sigma4, swap23]
    ring
  · intro a
    simp only [sigma5, swap23]
    ring
  · intro a
    simp only [vandermonde5, swap23]
    ring

theorem sw34 {R : Type} [CommRing R] : IsPrimaryInvariantSkew100 (R := R) swap34 := by
  apply skew_of
  · intro a
    simp only [sigma1, swap34]
    ring
  · intro a
    simp only [sigma2, swap34]
    ring
  · intro a
    simp only [sigma3, swap34]
    ring
  · intro a
    simp only [sigma4, swap34]
    ring
  · intro a
    simp only [sigma5, swap34]
    ring
  · intro a
    simp only [vandermonde5, swap34]
    ring

theorem rel5 {R : Type} [CommRing R] (a : SylvesterCoeffs R) :
    4 * sigma3 a * sigma5 a ^ 9 = I24 a ^ 2 - I8 a * I40 a := by
  simp only [I24, I8, I40]
  ring

theorem tup5 {K : Type} (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : K) (h1 : a1 = b1) (h2 : a2 = b2)
    (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) :
    (a1, a2, a3, a4, a5) = (b1, b2, b3, b4, b5) := by
  rw [h1, h2, h3, h4, h5]

theorem p5 {K : Type} [Field K] (s i j v8 v16 v24 v32 : K) (hi : s * i = 1) (hj : 4 * j = 1) :
    ∃ q : K × K × K × K,
      salmonPrimary q.1 q.2.1 q.2.2.1 q.2.2.2 s = (v8, v16, v24, v32, s ^ 8) ∧
      ∀ q' : K × K × K × K,
        salmonPrimary q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 s = (v8, v16, v24, v32, s ^ 8) →
          q' = q := by
  have h3 : s ^ 3 * i ^ 3 = 1 := by rw [← mul_pow, hi, one_pow]
  have h4 : s ^ 4 * i ^ 4 = 1 := by rw [← mul_pow, hi, one_pow]
  have h6 : s ^ 6 * i ^ 6 = 1 := by rw [← mul_pow, hi, one_pow]
  refine ⟨(v16 * i ^ 3, v32 * i ^ 6, ((v24 * i ^ 4) ^ 2 - v8) * i * j, v24 * i ^ 4), ?_, ?_⟩
  · have c1 : (v24 * i ^ 4) ^ 2 - 4 * (((v24 * i ^ 4) ^ 2 - v8) * i * j) * s = v8 := by
      linear_combination (-(((v24 * i ^ 4) ^ 2 - v8) * (s * i))) * hj -
        ((v24 * i ^ 4) ^ 2 - v8) * hi
    have c2 : v16 * i ^ 3 * s ^ 3 = v16 := by linear_combination v16 * h3
    have c3 : v24 * i ^ 4 * s ^ 4 = v24 := by linear_combination v24 * h4
    have c4 : v32 * i ^ 6 * s ^ 6 = v32 := by linear_combination v32 * h6
    exact tup5 _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4 rfl
  · intro q' hq'
    obtain ⟨p1, p2, p3, p4⟩ := q'
    have g1 : p4 ^ 2 - 4 * p3 * s = v8 := congrArg Prod.fst hq'
    have g2 : p1 * s ^ 3 = v16 := congrArg (fun t : K × K × K × K × K => t.2.1) hq'
    have g3 : p4 * s ^ 4 = v24 := congrArg (fun t : K × K × K × K × K => t.2.2.1) hq'
    have g4 : p2 * s ^ 6 = v32 := congrArg (fun t : K × K × K × K × K => t.2.2.2.1) hq'
    have e1 : p1 = v16 * i ^ 3 := by linear_combination (i ^ 3) * g2 - p1 * h3
    have e2 : p2 = v32 * i ^ 6 := by linear_combination (i ^ 6) * g4 - p2 * h6
    have e4 : p4 = v24 * i ^ 4 := by linear_combination (i ^ 4) * g3 - p4 * h4
    have e3 : p3 = (p4 ^ 2 - v8) * i * j := by
      linear_combination (-(i * j)) * g1 - (p3 * (s * i)) * hj - p3 * hi
    rw [e4] at e3
    rw [e1, e2, e3, e4]

theorem vand_ne {K : Type} [Field K] (a : SylvesterCoeffs K) :
    vandermonde5 a ≠ 0 ↔ AllDistinct5 a := by
  simp only [vandermonde5, AllDistinct5, mul_ne_zero_iff, sub_ne_zero, and_assoc]

theorem p6 {K : Type} [Field K] (a : SylvesterCoeffs K) :
    I100 a ≠ 0 ↔ sigma5 a ≠ 0 ∧ AllDistinct5 a := by
  show sigma5 a ^ 18 * vandermonde5 a ≠ 0 ↔ sigma5 a ≠ 0 ∧ AllDistinct5 a
  rw [mul_ne_zero_iff, pow_ne_zero_iff (by norm_num : (18 : ℕ) ≠ 0), vand_ne]

theorem num1 {R : Type} [CommRing R] : I8 (⟨1, 1, 1, 1, 1⟩ : SylvesterCoeffs R) = -15 := by
  simp only [I8, sigma4, sigma3, sigma5]
  norm_num

theorem num2 {R : Type} [CommRing R] : I16 (⟨1, 1, 1, 1, 1⟩ : SylvesterCoeffs R) = 5 := by
  simp only [I16, sigma1, sigma5]
  norm_num

theorem num3 {R : Type} [CommRing R] : I24 (⟨1, 1, 1, 1, 1⟩ : SylvesterCoeffs R) = 5 := by
  simp only [I24, sigma4, sigma5]
  norm_num

theorem num4 {R : Type} [CommRing R] : I32 (⟨1, 1, 1, 1, 1⟩ : SylvesterCoeffs R) = 10 := by
  simp only [I32, sigma2, sigma5]
  norm_num

theorem num5 {R : Type} [CommRing R] : I40 (⟨1, 1, 1, 1, 1⟩ : SylvesterCoeffs R) = 1 := by
  simp only [I40, sigma5]
  norm_num

theorem num6 {R : Type} [CommRing R] : I100 (⟨1, 1, 1, 1, 1⟩ : SylvesterCoeffs R) = 0 := by
  simp only [I100, sigma5, vandermonde5]
  norm_num

theorem num7 {R : Type} [CommRing R] : I8 (⟨-2, -1, 1, 2, 3⟩ : SylvesterCoeffs R) = 736 := by
  simp only [I8, sigma4, sigma3, sigma5]
  norm_num

theorem num8 {R : Type} [CommRing R] :
    I40 (⟨-2, -1, 1, 2, 3⟩ : SylvesterCoeffs R) = 12 ^ 8 := by
  simp only [I40, sigma5]
  norm_num

theorem num9 {R : Type} [CommRing R] :
    I100 (⟨-2, -1, 1, 2, 3⟩ : SylvesterCoeffs R) = 12 ^ 18 * 2880 := by
  simp only [I100, sigma5, vandermonde5]
  norm_num

theorem main' : 
    (∀ (R : Type) [CommRing R] (a : SylvesterCoeffs R) (x y z w : R),
      sylvesterCubic a x y z (-(x + y + z + w)) = sylvesterCubic (swap01 a) x y z w ∧
      sylvesterCubic a x y w z = sylvesterCubic (swap12 a) x y z w ∧
      sylvesterCubic a x z y w = sylvesterCubic (swap23 a) x y z w ∧
      sylvesterCubic a y x z w = sylvesterCubic (swap34 a) x y z w) ∧
    (∀ (R : Type) [CommRing R] (t : R) (a : SylvesterCoeffs R),
      I8 (a.smul t) = t ^ 8 * I8 a ∧
      I16 (a.smul t) = t ^ 16 * I16 a ∧
      I24 (a.smul t) = t ^ 24 * I24 a ∧
      I32 (a.smul t) = t ^ 32 * I32 a ∧
      I40 (a.smul t) = t ^ 40 * I40 a ∧
      I100 (a.smul t) = t ^ 100 * I100 a) ∧
    (∀ (R : Type) [CommRing R],
      IsPrimaryInvariantSkew100 (R := R) swap01 ∧
      IsPrimaryInvariantSkew100 (R := R) swap12 ∧
      IsPrimaryInvariantSkew100 (R := R) swap23 ∧
      IsPrimaryInvariantSkew100 (R := R) swap34) ∧
    (∀ (R : Type) [CommRing R] (a : SylvesterCoeffs R),
      sigma5 a ^ 8 = I40 a ∧
      sigma1 a * sigma5 a ^ 3 = I16 a ∧
      sigma2 a * sigma5 a ^ 6 = I32 a ∧
      sigma4 a * sigma5 a ^ 4 = I24 a ∧
      4 * sigma3 a * sigma5 a ^ 9 = I24 a ^ 2 - I8 a * I40 a) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (s v8 v16 v24 v32 : K), s ≠ 0 →
        ∃ q : K × K × K × K,
          salmonPrimary q.1 q.2.1 q.2.2.1 q.2.2.2 s = (v8, v16, v24, v32, s ^ 8) ∧
          ∀ q' : K × K × K × K,
            salmonPrimary q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 s = (v8, v16, v24, v32, s ^ 8) →
              q' = q) ∧
    (∀ (K : Type) [Field K] (a : SylvesterCoeffs K),
      I100 a ≠ 0 ↔ sigma5 a ≠ 0 ∧ AllDistinct5 a) ∧
    (∀ (R : Type) [CommRing R],
      let clebsch : SylvesterCoeffs R := ⟨1, 1, 1, 1, 1⟩
      let generic : SylvesterCoeffs R := ⟨-2, -1, 1, 2, 3⟩
      I8 clebsch = -15 ∧ I16 clebsch = 5 ∧ I24 clebsch = 5 ∧
      I32 clebsch = 10 ∧ I40 clebsch = 1 ∧ I100 clebsch = 0 ∧
      I8 generic = 736 ∧ I40 generic = 12 ^ 8 ∧ I100 generic = 12 ^ 18 * 2880)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a x y z w
    exact ⟨c01 a x y z w, c12 a x y z w, c23 a x y z w, c34 a x y z w⟩
  · intro R _ t a
    exact ⟨s8 t a, s16 t a, s24 t a, s32 t a, s40 t a, s100 t a⟩
  · intro R _
    exact ⟨sw01, sw12, sw23, sw34⟩
  · intro R _ a
    exact ⟨rfl, rfl, rfl, rfl, rel5 a⟩
  · intro K _ h2 s v8 v16 v24 v32 hs
    have h4 : (4 : K) ≠ 0 := by
      have e : (4 : K) = 2 * 2 := by norm_num
      rw [e]
      exact mul_ne_zero h2 h2
    exact p5 s s⁻¹ 4⁻¹ v8 v16 v24 v32 (mul_inv_cancel₀ hs) (mul_inv_cancel₀ h4)
  · intro K _ a
    exact p6 a
  · intro R _
    exact ⟨num1, num2, num3, num4, num5, num6, num7, num8, num9⟩

end OMA.MO294393

theorem OMA.solution : type_of% @OMA.S_mo_294393.main := by
  exact OMA.MO294393.main'
