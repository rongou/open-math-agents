import OMAStatements.S_mo_188943
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Field.IsField

-- Crux: For every d : ℚ with no rational square root and every
-- T : PureQuat (QuadQ d) 1 1 → PureQuat (QuadQ d) 1 1, if for all u v
-- T (pqBracket u v) = pqBracket (T u) v and
-- T (pqBracket u v) = pqBracket u (T v), then there exists c : QuadQ d
-- such that for every u, T u has coordinates c * u.x, c * u.y, c * u.z.

open OMA.S_mo_188943
open Matrix

namespace OMA.Mo188943

private def pure {R : Type} [CommRing R] {a b : R} (x y z : R) : PureQuat R a b :=
  ⟨⟨0, x, y, z⟩, rfl⟩

@[simp] private theorem pure_x {R : Type} [CommRing R] {a b : R} (x y z : R) :
    (pure (a := a) (b := b) x y z).1.x = x := rfl

@[simp] private theorem pure_y {R : Type} [CommRing R] {a b : R} (x y z : R) :
    (pure (a := a) (b := b) x y z).1.y = y := rfl

@[simp] private theorem pure_z {R : Type} [CommRing R] {a b : R} (x y z : R) :
    (pure (a := a) (b := b) x y z).1.z = z := rfl

private theorem pure_ext {R : Type} [CommRing R] {a b : R} {u v : PureQuat R a b}
    (hx : u.1.x = v.1.x) (hy : u.1.y = v.1.y) (hz : u.1.z = v.1.z) : u = v := by
  have hw : u.1.w = v.1.w := u.2.trans v.2.symm
  apply Subtype.ext
  cases u with | mk u hu =>
  cases v with | mk v hv =>
  cases u
  cases v
  simp_all

private theorem bracket_coords {R : Type} [CommRing R] {a b : R}
    (u v : PureQuat R a b) :
    pqBracket u v =
      pure (2 * b * (u.1.z * v.1.y - u.1.y * v.1.z))
           (2 * a * (u.1.x * v.1.z - u.1.z * v.1.x))
           (2 * (u.1.x * v.1.y - u.1.y * v.1.x)) := by
  apply pure_ext <;> simp [pure, pqBracket, qSub, qMul, u.2, v.2] <;> ring

@[simp] private theorem bracket_x {R : Type} [CommRing R] {a b : R}
    (u v : PureQuat R a b) :
    (pqBracket u v).1.x = 2 * b * (u.1.z * v.1.y - u.1.y * v.1.z) := by
  rw [bracket_coords, pure_x]

@[simp] private theorem bracket_y {R : Type} [CommRing R] {a b : R}
    (u v : PureQuat R a b) :
    (pqBracket u v).1.y = 2 * a * (u.1.x * v.1.z - u.1.z * v.1.x) := by
  rw [bracket_coords, pure_y]

@[simp] private theorem bracket_z {R : Type} [CommRing R] {a b : R}
    (u v : PureQuat R a b) :
    (pqBracket u v).1.z = 2 * (u.1.x * v.1.y - u.1.y * v.1.x) := by
  rw [bracket_coords, pure_z]

private def pureScale {R : Type} [CommRing R] {a b : R} (c : R)
    (u : PureQuat R a b) : PureQuat R a b :=
  pure (c * u.1.x) (c * u.1.y) (c * u.1.z)

private theorem centroid {R : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    (T : PureQuat R (1 : R) 1 → PureQuat R (1 : R) 1)
    (h : ∀ u v, pqBracket (T u) v = pqBracket u (T v)) :
    ∃ c : R, ∀ u, T u = pureScale c u := by
  let E : PureQuat R (1 : R) 1 := pure 1 0 0
  let F : PureQuat R (1 : R) 1 := pure 0 1 0
  have cancel {x y : R} (e : 2 * x = 2 * y) : x = y :=
    mul_left_cancel₀ (NeZero.ne (2 : R)) e
  have ez : (T E).1.z = 0 := by
    have e := congrArg (fun u : PureQuat R (1 : R) 1 => u.1.y) (h E E)
    simp [E] at e
    have e' : 2 * (2 * (T E).1.z) = 2 * 0 := by linear_combination -e
    exact cancel (by simpa using (cancel e'))
  have ey : (T E).1.y = 0 := by
    have e := congrArg (fun u : PureQuat R (1 : R) 1 => u.1.z) (h E E)
    simp [E] at e
    have e' : 2 * (2 * (T E).1.y) = 2 * 0 := by linear_combination -e
    exact cancel (by simpa using (cancel e'))
  have fz : (T F).1.z = 0 := by
    have e := congrArg (fun u : PureQuat R (1 : R) 1 => u.1.x) (h F F)
    simp [F] at e
    have e' : 2 * (2 * (T F).1.z) = 2 * 0 := by linear_combination e
    exact cancel (by simpa using (cancel e'))
  have fx : (T F).1.x = 0 := by
    have e := congrArg (fun u : PureQuat R (1 : R) 1 => u.1.z) (h F F)
    simp [F] at e
    have e' : 2 * (2 * (T F).1.x) = 2 * 0 := by linear_combination e
    exact cancel (by simpa using (cancel e'))
  have ef : (T E).1.x = (T F).1.y := by
    apply cancel
    simpa [E, F] using congrArg (fun u : PureQuat R (1 : R) 1 => u.1.z) (h E F)
  refine ⟨(T E).1.x, fun u => pure_ext ?_ ?_ ?_⟩
  · apply cancel
    have e := congrArg (fun v : PureQuat R (1 : R) 1 => v.1.z) (h u F)
    simpa [F, pureScale, fx, ← ef, mul_comm] using e
  · apply cancel
    have e := congrArg (fun v : PureQuat R (1 : R) 1 => v.1.z) (h E u)
    simpa [E, pureScale, ey] using e.symm
  · apply cancel
    have e := congrArg (fun v : PureQuat R (1 : R) 1 => v.1.y) (h E u)
    simpa [E, pureScale, ez] using e.symm

private def mat {R : Type} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]

@[simp] private theorem mat00 {R : Type} (a b c d : R) : mat a b c d 0 0 = a := rfl
@[simp] private theorem mat01 {R : Type} (a b c d : R) : mat a b c d 0 1 = b := rfl
@[simp] private theorem mat10 {R : Type} (a b c d : R) : mat a b c d 1 0 = c := rfl
@[simp] private theorem mat11 {R : Type} (a b c d : R) : mat a b c d 1 1 = d := rfl

private theorem mat_ext {R : Type} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private def quatMat {K : Type} [Field K] {a b : K} (r : K) (q : Quat K a b) :
    Matrix (Fin 2) (Fin 2) K :=
  mat (q.w + r * q.x) (b * (q.y + r * q.z)) (q.y - r * q.z) (q.w - r * q.x)

private theorem quatMat_det {K : Type} [Field K] {a b r : K}
    (hr : r ^ 2 = a) (q : Quat K a b) : (quatMat r q).det = qNrd q := by
  simp [Matrix.det_fin_two, quatMat, qNrd]
  linear_combination (b * q.z ^ 2 - q.x ^ 2) * hr

private theorem quatMat_mul {K : Type} [Field K] {a b r : K} (hr : r ^ 2 = a)
    (p q : Quat K a b) : quatMat r (qMul p q) = quatMat r p * quatMat r q := by
  apply mat_ext <;> simp [quatMat, qMul, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (b * p.z * q.z - p.x * q.x) * hr
  · linear_combination (b * (p.z * q.x - p.x * q.z)) * hr
  · linear_combination (p.z * q.x - p.x * q.z) * hr
  · linear_combination (b * p.z * q.z - p.x * q.x) * hr

private def matQuat {K : Type} [Field K] (a b r : K) (A : Matrix (Fin 2) (Fin 2) K) :
    Quat K a b :=
  ⟨(A 0 0 + A 1 1) / 2, (A 0 0 - A 1 1) / (2 * r),
   (A 0 1 / b + A 1 0) / 2, (A 0 1 / b - A 1 0) / (2 * r)⟩

private theorem matQuat_left {K : Type} [Field K] [CharZero K] {a b r : K}
    (hb : b ≠ 0) (hr : r ≠ 0) (q : Quat K a b) :
    matQuat a b r (quatMat r q) = q := by
  cases q
  simp [matQuat, quatMat]
  repeat' constructor
  all_goals field_simp [hb, hr] <;> ring

private theorem matQuat_right {K : Type} [Field K] [CharZero K] {a b r : K}
    (hb : b ≠ 0) (hr : r ≠ 0) (A : Matrix (Fin 2) (Fin 2) K) :
    quatMat r (matQuat a b r A) = A := by
  apply mat_ext <;> simp [matQuat, quatMat] <;> field_simp <;> ring

private theorem splitQuat {K : Type} [Field K] [CharZero K] {a b r : K}
    (hb : b ≠ 0) (hr : r ^ 2 = a) (ha : a ≠ 0) :
    ∃ f : SL1Quat K a b → SL2 K, Function.Bijective f ∧
      ∀ p q, (f (sl1Mul p q)).1 = (f p).1 * (f q).1 := by
  have hr0 : r ≠ 0 := by
    intro e
    apply ha
    simp [← hr, e]
  let f (q : SL1Quat K a b) : SL2 K := ⟨quatMat r q.1, (quatMat_det hr _).trans q.2⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro p q h
    apply Subtype.ext
    simpa [f, matQuat_left hb hr0] using congrArg (fun u : SL2 K => matQuat a b r u.1) h
  · intro A
    have he := matQuat_right (a := a) hb hr0 A.1
    refine ⟨⟨matQuat a b r A.1, ?_⟩, Subtype.ext he⟩
    rw [← quatMat_det hr, he]
    exact A.2
  · intro p q
    exact quatMat_mul hr p.1 q.1

private theorem splitComplex {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : SL1Quat ℂ a b → SL2 ℂ, Function.Bijective f ∧
      ∀ p q, (f (sl1Mul p q)).1 = (f p).1 * (f q).1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
  exact splitQuat hb hr ha

private theorem splitPair {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ f : (SL1Quat ℂ a b × SL1Quat ℂ c d) → (SL2 ℂ × SL2 ℂ), Function.Bijective f ∧
      ∀ p q, (f (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).1.1 = (f p).1.1 * (f q).1.1 ∧
             (f (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).2.1 = (f p).2.1 * (f q).2.1 := by
  obtain ⟨f, hf, fm⟩ := splitComplex ha hb
  obtain ⟨g, hg, gm⟩ := splitComplex hc hd
  exact ⟨Prod.map f g, hf.prodMap hg, fun p q => ⟨fm p.1 q.1, gm p.2 q.2⟩⟩

private def qr {d : ℚ} (x : ℚ) : QuadQ d := ⟨x, 0⟩

private theorem quad_ext {d : ℚ} {x y : QuadQ d} (hr : x.re = y.re) (hi : x.im = y.im) :
    x = y := by cases x; cases y; simp_all

@[simp] private theorem quad_re_zero (d : ℚ) : (0 : QuadQ d).re = 0 := rfl
@[simp] private theorem quad_im_zero (d : ℚ) : (0 : QuadQ d).im = 0 := rfl
@[simp] private theorem quad_re_one (d : ℚ) : (1 : QuadQ d).re = 1 := rfl
@[simp] private theorem quad_im_one (d : ℚ) : (1 : QuadQ d).im = 0 := rfl

@[simp] private theorem quad_re_add {d : ℚ} (x y : QuadQ d) :
    (x + y).re = x.re + y.re := rfl

@[simp] private theorem quad_im_add {d : ℚ} (x y : QuadQ d) :
    (x + y).im = x.im + y.im := rfl

@[simp] private theorem quad_re_mul {d : ℚ} (x y : QuadQ d) :
    (x * y).re = x.re * y.re + d * x.im * y.im := rfl

@[simp] private theorem quad_im_mul {d : ℚ} (x y : QuadQ d) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

private theorem quad_field {d : ℚ} (hd : ¬ ∃ r : ℚ, r ^ 2 = d) : IsField (QuadQ d) := by
  refine ⟨⟨0, 1, ?_⟩, mul_comm, ?_⟩
  · intro eq
    have := congrArg QuadQ.re eq
    norm_num at this
  · intro x hx
    let n := x.re ^ 2 - d * x.im ^ 2
    have hn : n ≠ 0 := by
      intro h
      by_cases hi : x.im = 0
      · have hz : x.re = 0 := by
          have hh : x.re * x.re = 0 := by simpa [n, hi, pow_two] using h
          exact (mul_eq_zero.mp hh).elim id id
        exact hx (quad_ext hz hi)
      · apply hd
        refine ⟨x.re / x.im, ?_⟩
        field_simp [hi]
        dsimp [n] at h
        linear_combination h
    refine ⟨⟨x.re / n, -x.im / n⟩, quad_ext ?_ ?_⟩
    · simp
      field_simp [hn]
      dsimp [n]
      ring
    · simp
      field_simp [hn]
      ring

private theorem quad_two (d : ℚ) : (2 : QuadQ d) = qr 2 := by
  rw [← one_add_one_eq_two]
  apply quad_ext <;> simp only [quad_re_add, quad_im_add, quad_re_one, quad_im_one, qr] <;> norm_num

private theorem quad_two_ne (d : ℚ) : (2 : QuadQ d) ≠ 0 := by
  rw [quad_two]
  intro h
  have e := congrArg QuadQ.re h
  norm_num [qr] at e

private theorem quad_eval_ne {d : ℚ} (hd : ¬ ∃ r : ℚ, r ^ 2 = d)
    {s : ℂ} (hs : s ^ 2 = (d : ℂ)) {z : QuadQ d} (hz : z ≠ 0) :
    (z.re : ℂ) + (z.im : ℂ) * s ≠ 0 := by
  intro e
  by_cases hi : z.im = 0
  · apply hz
    apply quad_ext _ hi
    have h : (z.re : ℂ) = 0 := by simpa [hi] using e
    exact_mod_cast h
  · apply hd
    refine ⟨-z.re / z.im, ?_⟩
    have hiC : (z.im : ℂ) ≠ 0 := by exact_mod_cast hi
    have he : ((-z.re / z.im : ℚ) : ℂ) = s := by
      push_cast
      apply (div_eq_iff hiC).2
      linear_combination -e
    have h : (((-z.re / z.im : ℚ) : ℂ)) ^ 2 = (d : ℂ) := by rw [he, hs]
    exact_mod_cast h

private theorem quad_splitPair {d : ℚ} (hd : ¬ ∃ r : ℚ, r ^ 2 = d)
    {a b : QuadQ d} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s : ℂ, s ^ 2 = (d : ℂ) ∧
      let ePlus : QuadQ d → ℂ := fun z => (z.re : ℂ) + (z.im : ℂ) * s
      let eMinus : QuadQ d → ℂ := fun z => (z.re : ℂ) - (z.im : ℂ) * s
      ∃ Φ : (SL1Quat ℂ (ePlus a) (ePlus b) × SL1Quat ℂ (eMinus a) (eMinus b)) →
        (SL2 ℂ × SL2 ℂ),
        Function.Bijective Φ ∧
        ∀ p q, (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).1.1 = (Φ p).1.1 * (Φ q).1.1 ∧
               (Φ (sl1Mul p.1 q.1, sl1Mul p.2 q.2)).2.1 = (Φ p).2.1 * (Φ q).2.1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (d : ℂ) (n := 2) (by decide)
  have hn : (-s) ^ 2 = (d : ℂ) := by simpa using hs
  exact ⟨s, hs, splitPair (quad_eval_ne hd hs ha) (quad_eval_ne hd hs hb)
    (by simpa [sub_eq_add_neg] using quad_eval_ne hd hn ha)
    (by simpa [sub_eq_add_neg] using quad_eval_ne hd hn hb)⟩

private theorem scale_bracket_left {R : Type} [CommRing R] {a b c : R} (u v : PureQuat R a b) :
    pureScale c (pqBracket u v) = pqBracket (pureScale c u) v := by
  apply pure_ext <;> simp [pureScale] <;> ring

private theorem scale_bracket_right {R : Type} [CommRing R] {a b c : R} (u v : PureQuat R a b) :
    pureScale c (pqBracket u v) = pqBracket u (pureScale c v) := by
  apply pure_ext <;> simp [pureScale] <;> ring

private theorem scale_comp {R : Type} [CommRing R] {a b c e : R} (u : PureQuat R a b) :
    pureScale c (pureScale e u) = pureScale (c * e) u := by
  apply pure_ext <;> simp [pureScale, mul_assoc]

private theorem quad_iso_forward {d₁ d₂ : ℚ} (hd₁ : ¬ ∃ r : ℚ, r ^ 2 = d₁)
    (hd₂ : ¬ ∃ r : ℚ, r ^ 2 = d₂)
    {φ : PureQuat (QuadQ d₁) 1 1 → PureQuat (QuadQ d₂) 1 1}
    (hφ : IsResQLieIso φ) : ∃ c : ℚ, c ≠ 0 ∧ d₂ = c ^ 2 * d₁ := by
  letI : Field (QuadQ d₂) := (quad_field hd₂).toField
  letI : NeZero (2 : QuadQ d₂) := ⟨quad_two_ne d₂⟩
  let e := Equiv.ofBijective φ hφ.1
  let s : QuadQ d₁ := ⟨0, 1⟩
  let T (u : PureQuat (QuadQ d₂) 1 1) := e (pureScale s (e.symm u))
  have hT (u : PureQuat (QuadQ d₁) 1 1) : T (φ u) = φ (pureScale s u) := by
    change e (pureScale s (e.symm (e u))) = _
    rw [e.symm_apply_apply]
    rfl
  have hcent (u v : PureQuat (QuadQ d₂) 1 1) :
      pqBracket (T u) v = pqBracket u (T v) := by
    obtain ⟨x, rfl⟩ := hφ.1.2 u
    obtain ⟨y, rfl⟩ := hφ.1.2 v
    rw [hT, hT, ← hφ.2.2.2, ← hφ.2.2.2, ← scale_bracket_left, ← scale_bracket_right]
  obtain ⟨k, hk⟩ := centroid T hcent
  have hsq (u : PureQuat (QuadQ d₂) 1 1) : T (T u) = pureScale (qr d₁) u := by
    obtain ⟨v, rfl⟩ := hφ.1.2 u
    rw [hT, hT, scale_comp]
    have hs : s * s = qr d₁ := by apply quad_ext <;> simp [s, qr]
    rw [hs]
    exact hφ.2.2.1 d₁ v
  have hkk : k * k = qr d₁ := by
    let u : PureQuat (QuadQ d₂) 1 1 := pure 1 0 0
    have hh := hsq u
    rw [hk (T u), hk u, scale_comp] at hh
    simpa [u, pureScale] using congrArg (fun v : PureQuat (QuadQ d₂) 1 1 => v.1.x) hh
  have hkr : k.re * k.re + d₂ * k.im * k.im = d₁ := by
    simpa [qr] using congrArg QuadQ.re hkk
  have hki : k.re * k.im + k.im * k.re = 0 := by
    simpa [qr] using congrArg QuadQ.im hkk
  have him : k.im ≠ 0 := by
    intro hz
    apply hd₁
    exact ⟨k.re, by simpa [hz, pow_two] using hkr⟩
  have hre : k.re = 0 := by
    have hh : (2 : ℚ) * k.im * k.re = 0 := by linear_combination hki
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) him)
  refine ⟨k.im⁻¹, inv_ne_zero him, ?_⟩
  field_simp
  simp [hre] at hkr
  linear_combination hkr

private def quadChange {d₁ d₂ : ℚ} (c : ℚ) (hc : c ≠ 0) (h : d₂ = c ^ 2 * d₁) :
    QuadQ d₁ ≃+* QuadQ d₂ where
  toFun x := ⟨x.re, x.im / c⟩
  invFun x := ⟨x.re, x.im * c⟩
  left_inv x := quad_ext rfl (by field_simp)
  right_inv x := quad_ext rfl (by field_simp)
  map_add' x y := quad_ext rfl (by change (x.im + y.im) / c = _; exact add_div _ _ _)
  map_mul' x y := by
    apply quad_ext
    · change x.re * y.re + d₁ * x.im * y.im =
        x.re * y.re + d₂ * (x.im / c) * (y.im / c)
      rw [h]
      field_simp <;> ring
    · change (x.re * y.im + x.im * y.re) / c =
        x.re * (y.im / c) + (x.im / c) * y.re
      ring

private theorem quad_iso_backward {d₁ d₂ : ℚ} {c : ℚ} (hc : c ≠ 0)
    (h : d₂ = c ^ 2 * d₁) :
    ∃ φ, IsResQLieIso (d₁ := d₁) (d₂ := d₂) (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 1) φ := by
  let e := quadChange c hc h
  let f (u : PureQuat (QuadQ d₁) 1 1) : PureQuat (QuadQ d₂) 1 1 :=
    pure (e u.1.x) (e u.1.y) (e u.1.z)
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u v he
    refine pure_ext (e.injective ?_) (e.injective ?_) (e.injective ?_)
    · exact congrArg (fun w : PureQuat (QuadQ d₂) 1 1 => w.1.x) he
    · exact congrArg (fun w : PureQuat (QuadQ d₂) 1 1 => w.1.y) he
    · exact congrArg (fun w : PureQuat (QuadQ d₂) 1 1 => w.1.z) he
  · intro u
    refine ⟨pure (e.symm u.1.x) (e.symm u.1.y) (e.symm u.1.z), ?_⟩
    apply pure_ext <;> simp [f]
  · intro u v
    apply pure_ext <;> simp [f, pqAdd, qAdd]
  · intro r u
    have hr : e (qr r) = qr r := quad_ext rfl (show (0 : ℚ) / c = 0 from zero_div c)
    change f (pureScale (qr r) u) = pureScale (qr r) (f u)
    apply pure_ext <;> simp [f, pureScale, hr]
  · intro u v
    have htwo : e (2 : QuadQ d₁) = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    apply pure_ext <;> simp [f, htwo]

private theorem pure_simple {K : Type} [Field K] [NeZero (2 : K)] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (I : Set (PureQuat K a b))
    (haI : ∀ u ∈ I, ∀ v ∈ I, pqAdd u v ∈ I)
    (hbI : ∀ u ∈ I, ∀ v, pqBracket u v ∈ I) :
    (∀ u ∈ I, u = pqZero) ∨ (∀ u, u ∈ I) := by
  classical
  by_contra! h
  obtain ⟨u, hu, hnu⟩ := h.1
  let X (t : K) : PureQuat K a b := pure t 0 0
  let Y (t : K) : PureQuat K a b := pure 0 t 0
  let Z (t : K) : PureQuat K a b := pure 0 0 t
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero two_ne_zero two_ne_zero
  have fromY (w : PureQuat K a b) (hw : w ∈ I) (hyw : w.1.y ≠ 0) : X 1 ∈ I := by
    let t := - (4 * b * w.1.y)⁻¹
    have ht : 4 * b * w.1.y ≠ 0 := mul_ne_zero (mul_ne_zero h4 hb) hyw
    have hh := hbI _ (hbI w hw (X 1)) (Y t)
    have e : pqBracket (pqBracket w (X 1)) (Y t) = X 1 := by
      apply pure_ext <;> simp [X, Y, t]
      field_simp <;> ring
    exact e ▸ hh
  have hX : X 1 ∈ I := by
    by_cases hy : u.1.y = 0
    · by_cases hz : u.1.z = 0
      · have hx : u.1.x ≠ 0 := fun e => hnu (pure_ext e hy hz)
        let w := pqBracket u (Y 1)
        apply fromY (pqBracket w (X 1)) (hbI _ (hbI u hu (Y 1)) (X 1))
        simp only [w, bracket_y, bracket_z, pure_x, pure_y, Y, X]
        simp [hx, ha, two_ne_zero, sub_eq_add_neg]
      · let t := (4 * a * b * u.1.z)⁻¹
        have ht : 4 * a * b * u.1.z ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h4 ha) hb) hz
        have hh := hbI _ (hbI u hu (X 1)) (Z t)
        have e : pqBracket (pqBracket u (X 1)) (Z t) = X 1 := by
          apply pure_ext <;> simp [X, Z, t]
          calc
            _ = (4 * a * b * u.1.z) * (4 * a * b * u.1.z)⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ ht
        exact e ▸ hh
    · exact fromY u hu hy
  have hY (t : K) : Y t ∈ I := by
    have hh := hbI _ hX (Z (t / (2 * a)))
    have e : pqBracket (X 1) (Z (t / (2 * a))) = Y t := by
      apply pure_ext <;> simp [X, Y, Z]
      exact mul_div_cancel₀ t (mul_ne_zero two_ne_zero ha)
    exact e ▸ hh
  have hZ (t : K) : Z t ∈ I := by
    have hh := hbI _ hX (Y (t / 2))
    have e : pqBracket (X 1) (Y (t / 2)) = Z t := by
      apply pure_ext <;> simp [X, Y, Z]
      exact mul_div_cancel₀ t two_ne_zero
    exact e ▸ hh
  have hX' (t : K) : X t ∈ I := by
    have hh := hbI _ (hY 1) (Z (-t / (2 * b)))
    have e : pqBracket (Y 1) (Z (-t / (2 * b))) = X t := by
      apply pure_ext <;> simp [X, Y, Z]
      calc
        _ = (2 * b) * (t / (2 * b)) := by ring
        _ = t := mul_div_cancel₀ t (mul_ne_zero two_ne_zero hb)
    exact e ▸ hh
  obtain ⟨v, hv⟩ := h.2
  apply hv
  have e : pqAdd (pqAdd (X v.1.x) (Y v.1.y)) (Z v.1.z) = v := by
    apply pure_ext <;> simp [X, Y, Z, pure, pqAdd, qAdd]
  exact e ▸ haI _ (haI _ (hX' _) _ (hY _)) _ (hZ _)

private theorem res_simple {d : ℚ} (hd : ¬ ∃ r : ℚ, r ^ 2 = d)
    {a b : QuadQ d} (ha : a ≠ 0) (hb : b ≠ 0)
    (I : Set (PureQuat (QuadQ d) a b)) (hI : IsResQLieIdeal I) :
    (∀ u ∈ I, u = pqZero) ∨ (∀ u, u ∈ I) := by
  letI : Field (QuadQ d) := (quad_field hd).toField
  letI : NeZero (2 : QuadQ d) := ⟨quad_two_ne d⟩
  exact pure_simple ha hb I hI.2.1 hI.2.2.2

private theorem bracket_self {R : Type} [CommRing R] {a b : R} (u : PureQuat R a b) :
    pqBracket u u = pqZero := by
  apply pure_ext <;> simp [pqZero, mul_comm]

private theorem bracket_zero_left {R : Type} [CommRing R] {a b : R} (u : PureQuat R a b) :
    pqBracket pqZero u = pqZero := by
  rw [bracket_coords]
  apply pure_ext <;> simp [pqZero]

private theorem res_not_prod {d : ℚ} (hd : ¬ ∃ r : ℚ, r ^ 2 = d)
    {a b : QuadQ d} (ha : a ≠ 0) (hb : b ≠ 0) (a₁ b₁ a₂ b₂ : ℚ) :
    ¬ ∃ φ, IsTypeIItoTypeIIso (d := d) (a := a) (b := b)
      (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) φ := by
  rintro ⟨φ, hφ⟩
  let I : Set (PureQuat (QuadQ d) a b) := {u | (φ u).2 = pqZero}
  have h0 : (φ pqZero).2 = pqZero := by
    have e := congrArg Prod.snd (hφ.2.2.2 pqZero pqZero)
    simpa only [bracket_self] using e
  have hI : IsResQLieIdeal I := by
    refine ⟨h0, ?_, ?_, ?_⟩
    · intro u hu v hv
      change (φ u).2 = pqZero at hu
      change (φ v).2 = pqZero at hv
      change (φ (pqAdd u v)).2 = pqZero
      rw [hφ.2.1, Prod.snd, hu, hv]
      apply pure_ext <;> simp [pqAdd, pqZero, qAdd]
    · intro c u hu
      change (φ u).2 = pqZero at hu
      change (φ (pqQuadSmul c u)).2 = pqZero
      rw [hφ.2.2.1, Prod.snd, hu]
      apply pure_ext <;> simp [pqQSmul, pqZero]
    · intro u hu v
      change (φ u).2 = pqZero at hu
      change (φ (pqBracket u v)).2 = pqZero
      rw [hφ.2.2.2, Prod.snd, hu, bracket_zero_left]
  let E₁ : PureQuat ℚ a₁ b₁ := pure 1 0 0
  let E₂ : PureQuat ℚ a₂ b₂ := pure 1 0 0
  have hn₁ : E₁ ≠ pqZero := by
    intro e
    have hh := congrArg (fun u : PureQuat ℚ a₁ b₁ => u.1.x) e
    norm_num [E₁, pqZero] at hh
  have hn₂ : E₂ ≠ pqZero := by
    intro e
    have hh := congrArg (fun u : PureQuat ℚ a₂ b₂ => u.1.x) e
    norm_num [E₂, pqZero] at hh
  rcases res_simple hd ha hb I hI with h | h
  · obtain ⟨u, hu⟩ := hφ.1.2 (E₁, pqZero)
    have hm : u ∈ I := by change (φ u).2 = pqZero; rw [hu]
    have hu0 := h u hm
    have e : pqZero = (φ pqZero).1 := by
      have eb := congrArg Prod.fst (hφ.2.2.2 pqZero pqZero)
      simpa only [bracket_self] using eb.symm
    apply hn₁
    rw [e, ← hu0]
    exact (congrArg Prod.fst hu).symm
  · obtain ⟨u, hu⟩ := hφ.1.2 (pqZero, E₂)
    have hm : (φ u).2 = pqZero := h u
    rw [hu] at hm
    exact hn₂ hm

private theorem hamilton_elliptic (u : PureQuat ℚ (-1) (-1))
    (h : ∀ v, pqBracket u (pqBracket u (pqBracket u v)) = pqZero) : u = pqZero := by
  by_contra hu
  let n := u.1.x ^ 2 + u.1.y ^ 2 + u.1.z ^ 2
  have hn : n ≠ 0 := by
    intro e
    dsimp [n] at e
    have hx : u.1.x = 0 := by nlinarith [sq_nonneg u.1.y, sq_nonneg u.1.z]
    have hy : u.1.y = 0 := by nlinarith [sq_nonneg u.1.z]
    have hz : u.1.z = 0 := by nlinarith
    exact hu (pure_ext hx hy hz)
  have hb (v : PureQuat ℚ (-1) (-1)) : pqBracket u v = pqZero := by
    have e : pqBracket u (pqBracket u (pqBracket u v)) =
        pureScale (-4 * n) (pqBracket u v) := by
      apply pure_ext <;> simp [pureScale, n] <;> ring
    rw [h, pureScale] at e
    have hc : -4 * n ≠ 0 := mul_ne_zero (by norm_num) hn
    apply pure_ext
    · exact (mul_eq_zero.mp (congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.x) e).symm).resolve_left hc
    · exact (mul_eq_zero.mp (congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.y) e).symm).resolve_left hc
    · exact (mul_eq_zero.mp (congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.z) e).symm).resolve_left hc
  apply hu
  have ex := congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.z) (hb (pure 0 1 0))
  have ey := congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.z) (hb (pure 1 0 0))
  have ez := congrArg (fun p : PureQuat ℚ (-1) (-1) => p.1.y) (hb (pure 1 0 0))
  simp [pqZero] at ex ey ez
  exact pure_ext ex ey ez

private def slM {K : Type} [CommRing K] (x y z : K) : sl2 K :=
  ⟨mat x y z (-x), by simp⟩

private def slZ {K : Type} [CommRing K] : sl2 K := slM 0 0 0
private def slH {K : Type} [CommRing K] : sl2 K := slM 1 0 0
private def slE {K : Type} [CommRing K] : sl2 K := slM 0 1 0
private def slF {K : Type} [CommRing K] : sl2 K := slM 0 0 1

private theorem sl_ext {K : Type} [CommRing K] {X Y : sl2 K}
    (h0 : X.1 0 0 = Y.1 0 0) (h1 : X.1 0 1 = Y.1 0 1) (h2 : X.1 1 0 = Y.1 1 0) :
    X = Y := by
  apply Subtype.ext
  apply mat_ext h0 h1 h2
  exact (eq_neg_of_add_eq_zero_right X.2).trans (by rw [h0]; exact (eq_neg_of_add_eq_zero_right Y.2).symm)

private def slAdd {K : Type} [CommRing K] (X Y : sl2 K) : sl2 K :=
  ⟨X.1 + Y.1, by
    change X.1 0 0 + Y.1 0 0 + (X.1 1 1 + Y.1 1 1) = _
    rw [add_add_add_comm, X.2, Y.2, add_zero]⟩

private def slScale {K : Type} [CommRing K] (c : K) (X : sl2 K) : sl2 K :=
  ⟨c • X.1, by
    change c * X.1 0 0 + c * X.1 1 1 = _
    rw [← mul_add, X.2, mul_zero]⟩

@[simp] private theorem slAdd_zero {K : Type} [CommRing K] (X : sl2 K) :
    slAdd X slZ = X := by
  apply sl_ext <;> simp [slAdd, slZ, slM]

@[simp] private theorem slAdd_zero_left {K : Type} [CommRing K] (X : sl2 K) :
    slAdd slZ X = X := by
  apply sl_ext <;> simp [slAdd, slZ, slM]

private theorem slScale_zero {K : Type} [CommRing K] (X : sl2 K) :
    slScale 0 X = slZ := by apply sl_ext <;> simp [slScale, slZ, slM]

@[simp] private theorem slScale_zero_arg {K : Type} [CommRing K] (c : K) :
    slScale c slZ = slZ := by apply sl_ext <;> simp [slScale, slZ, slM]

private theorem sl_decompose {K : Type} [CommRing K] (X : sl2 K) :
    slAdd (slAdd (slScale (X.1 0 0) slH) (slScale (X.1 0 1) slE))
      (slScale (X.1 1 0) slF) = X := by
  apply sl_ext <;> simp [slAdd, slScale, slH, slE, slF, slM]

private theorem sl_bracket {K : Type} [CommRing K] (X Y : sl2 K) :
    sl2Bracket X Y =
      slM (X.1 0 1 * Y.1 1 0 - Y.1 0 1 * X.1 1 0)
          (2 * (X.1 0 0 * Y.1 0 1 - X.1 0 1 * Y.1 0 0))
          (2 * (X.1 1 0 * Y.1 0 0 - X.1 0 0 * Y.1 1 0)) := by
  have hx := eq_neg_of_add_eq_zero_right X.2
  have hy := eq_neg_of_add_eq_zero_right Y.2
  apply sl_ext <;> simp [slM, sl2Bracket, Matrix.mul_apply, Fin.sum_univ_two, hx, hy] <;> ring

@[simp] private theorem sl_bracket_zero {K : Type} [CommRing K] (X : sl2 K) :
    sl2Bracket X slZ = slZ := by rw [sl_bracket]; apply sl_ext <;> simp [slZ, slM]

@[simp] private theorem sl_bracket_zero_left {K : Type} [CommRing K] (X : sl2 K) :
    sl2Bracket slZ X = slZ := by rw [sl_bracket]; apply sl_ext <;> simp [slZ, slM]

private theorem sl_he {K : Type} [CommRing K] :
    sl2Bracket (slH : sl2 K) slE = slScale 2 slE := by
  rw [sl_bracket]
  apply sl_ext <;> simp [slH, slE, slM, slScale]

private theorem sl_hf {K : Type} [CommRing K] :
    sl2Bracket (slH : sl2 K) slF = slScale (-2) slF := by
  rw [sl_bracket]
  apply sl_ext <;> simp [slH, slF, slM, slScale]

private theorem sl_ef {K : Type} [CommRing K] :
    sl2Bracket (slE : sl2 K) slF = slH := by
  rw [sl_bracket]
  apply sl_ext <;> simp [slH, slE, slF, slM]

private theorem sl_e_ne {K : Type} [CommRing K] [Nontrivial K] : (slE : sl2 K) ≠ slZ := by
  intro h
  have e := congrArg (fun X : sl2 K => X.1 0 1) h
  exact one_ne_zero e

private theorem sl_nilpotent :
    ∃ X : sl2 ℚ, X.1 ≠ 0 ∧
      ∀ Y, sl2Bracket X (sl2Bracket X (sl2Bracket X Y)) = ⟨0, by simp⟩ := by
  refine ⟨slE, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A 0 1) h)
  · intro Y
    rw [sl_bracket, sl_bracket, sl_bracket]
    apply sl_ext <;> simp [slE, slM]

private theorem sl_square {K : Type} [CommRing K] (A : sl2 K) :
    A.1 * A.1 = (A.1 0 0 ^ 2 + A.1 0 1 * A.1 1 0) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have ha := eq_neg_of_add_eq_zero_right A.2
  apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha] <;> ring

private theorem ad_matrix (g : GL2C) (X : sl2 ℂ) :
    (adGL2C g X).1 = g.1 * X.1 * g.1⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, mul_smul_comm]
  rfl

private theorem ad_intertwine (g : GL2C) (X Y : sl2 ℂ) :
    adGL2C g X = Y ↔ Y.1 * g.1 = g.1 * X.1 := by
  have hg := isUnit_iff_ne_zero.mpr g.2
  constructor
  · intro h
    rw [← h, ad_matrix, mul_assoc (g.1 * X.1), Matrix.nonsing_inv_mul _ hg, mul_one]
  · intro h
    apply Subtype.ext
    rw [ad_matrix, ← h, mul_assoc, Matrix.mul_nonsing_inv _ hg, mul_one]

private theorem ad_add (g : GL2C) (X Y : sl2 ℂ) :
    adGL2C g (slAdd X Y) = slAdd (adGL2C g X) (adGL2C g Y) := by
  apply Subtype.ext
  change (adGL2C g (slAdd X Y)).1 = (adGL2C g X).1 + (adGL2C g Y).1
  rw [ad_matrix, ad_matrix, ad_matrix]
  change g.1 * (X.1 + Y.1) * g.1⁻¹ = _
  rw [mul_add, add_mul]

private theorem ad_scale (g : GL2C) (c : ℂ) (X : sl2 ℂ) :
    adGL2C g (slScale c X) = slScale c (adGL2C g X) := by
  apply Subtype.ext
  change (adGL2C g (slScale c X)).1 = c • (adGL2C g X).1
  rw [ad_matrix, ad_matrix]
  change g.1 * (c • X.1) * g.1⁻¹ = _
  rw [mul_smul_comm, smul_mul_assoc]

private theorem ad_unique (g₁ g₂ : GL2C) :
    (∀ X, adGL2C g₁ X = adGL2C g₂ X) ↔ ∃ c : ℂ, c ≠ 0 ∧ g₁.1 = c • g₂.1 := by
  constructor
  · intro h
    let M := g₂.1⁻¹ * g₁.1
    have h₂i := Matrix.nonsing_inv_mul g₂.1 (isUnit_iff_ne_zero.mpr g₂.2)
    have h₂r := Matrix.mul_nonsing_inv g₂.1 (isUnit_iff_ne_zero.mpr g₂.2)
    have h₁i := Matrix.nonsing_inv_mul g₁.1 (isUnit_iff_ne_zero.mpr g₁.2)
    have comm (X : sl2 ℂ) : X.1 * M = M * X.1 := by
      have e := congrArg (fun Y : sl2 ℂ => g₂.1⁻¹ * Y.1 * g₁.1) (h X)
      change g₂.1⁻¹ * (adGL2C g₁ X).1 * g₁.1 =
        g₂.1⁻¹ * (adGL2C g₂ X).1 * g₁.1 at e
      rw [ad_matrix, ad_matrix] at e
      calc
        X.1 * M = g₂.1⁻¹ * (g₂.1 * X.1 * g₂.1⁻¹) * g₁.1 := by
          simp only [M, ← mul_assoc, h₂i, one_mul]
        _ = g₂.1⁻¹ * (g₁.1 * X.1 * g₁.1⁻¹) * g₁.1 := e.symm
        _ = M * X.1 := by simp only [M, mul_assoc, h₁i, mul_one]
    have hE := comm slE
    have hF := comm slF
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hE
    have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hE
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) hF
    simp [slE, slF, slM, Matrix.mul_apply, Fin.sum_univ_two] at h10 h11 h01
    have hM : M = (M 0 0) • 1 := by
      apply mat_ext <;> simp [h10, h01, h11]
    have hg : g₁.1 = (M 0 0) • g₂.1 := by
      calc
        g₁.1 = g₂.1 * M := by simp [M, ← mul_assoc, h₂r]
        _ = g₂.1 * ((M 0 0) • 1) := congrArg (g₂.1 * ·) hM
        _ = (M 0 0) • g₂.1 := by rw [mul_smul_comm, mul_one]
    refine ⟨M 0 0, ?_, hg⟩
    intro e
    apply g₁.2
    simp [hg, e]
  · rintro ⟨c, _, hg⟩ X
    apply (ad_intertwine g₁ X _).2
    rw [hg, mul_smul_comm, smul_mul_assoc]
    exact congrArg (c • ·) ((ad_intertwine g₂ X _).1 rfl)

private structure SlHom (f : sl2 ℂ → sl2 ℂ) : Prop where
  add : ∀ X Y, f (slAdd X Y) = slAdd (f X) (f Y)
  scale : ∀ c X, f (slScale c X) = slScale c (f X)
  bracket : ∀ X Y, f (sl2Bracket X Y) = sl2Bracket (f X) (f Y)

private theorem slZ_val : (slZ : sl2 ℂ).1 = 0 := by
  apply mat_ext <;> simp [slZ, slM]

private theorem hom_zero_of_e_zero {f : sl2 ℂ → sl2 ℂ} (hf : SlHom f)
    (hE : f slE = slZ) : ∀ X, f X = slZ := by
  have hH : f slH = slZ := by simpa only [sl_ef, hE, sl_bracket_zero_left] using hf.bracket slE slF
  have hF : f slF = slZ := by
    have h := hf.bracket slH slF
    rw [sl_hf, hf.scale, hH, sl_bracket_zero_left] at h
    apply Subtype.ext
    have he : (-2 : ℂ) • (f slF).1 = 0 := (congrArg Subtype.val h).trans slZ_val
    rw [slZ_val]
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  intro X
  rw [← sl_decompose X, hf.add, hf.add, hf.scale, hf.scale, hf.scale, hH, hE, hF]
  simp

private theorem commutator_eigen (A B : sl2 ℂ) {c : ℂ} (hc : c ≠ 0)
    (h : A.1 * B.1 - B.1 * A.1 = c • B.1) :
    A.1 * B.1 = (c / 2) • B.1 ∧ B.1 * A.1 = -((c / 2) • B.1) := by
  have eq0 : A.1 * B.1 + B.1 * A.1 = 0 := by
    apply (smul_eq_zero.mp ?_).resolve_left hc
    calc
      c • (A.1 * B.1 + B.1 * A.1) = A.1 * (c • B.1) + (c • B.1) * A.1 := by
        rw [smul_add, mul_smul_comm, smul_mul_assoc]
      _ = (A.1 * A.1) * B.1 - B.1 * (A.1 * A.1) := by rw [← h]; noncomm_ring
      _ = 0 := by rw [sl_square, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  have hneg := eq_neg_of_add_eq_zero_right eq0
  have hp : A.1 * B.1 = (c / 2) • B.1 := by
    apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
    change (2 : ℂ) • (A.1 * B.1) = (2 : ℂ) • ((c / 2) • B.1)
    rw [smul_smul, show (2 : ℂ) * (c / 2) = c by ring, two_smul]
    simpa only [hneg, sub_neg_eq_add] using h
  exact ⟨hp, hneg.trans (congrArg Neg.neg hp)⟩

private theorem eq_zero_of_eq_neg {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A = -A) : A = 0 := by
  have hh : (2 : ℂ) • A = 0 := by
    rw [two_smul]
    exact (congrArg (· + A) h).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hh).resolve_left two_ne_zero

private def cols (A B : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  mat (A 0 j) (B 0 j) (A 1 j) (B 1 j)

private theorem mul_cols (A B C : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    A * cols B C j = cols (A * B) (A * C) j := by
  apply mat_ext <;> simp [cols, Matrix.mul_apply, Fin.sum_univ_two]

private theorem cols_det_ne {B W : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin 2}
    (hB : B i j ≠ 0) (hBW : B * W = B) (hBB : B * B = 0) :
    (cols B W j).det ≠ 0 := by
  intro hd
  have e0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i j) hBB
  have e1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i j) hBW
  apply hB
  have hh : B i j * B i j = 0 := by
    simp only [cols, Matrix.det_fin_two, mat00, mat01, mat10, mat11] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e0 e1
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · linear_combination B 0 1 * hd - B 0 j * e1 + W 0 j * e0
    · linear_combination -(B 1 0) * hd - B 1 j * e1 + W 1 j * e0
  exact (mul_eq_zero.mp hh).elim id id

private theorem hom_inner {f : sl2 ℂ → sl2 ℂ} (hf : SlHom f) (hE : f slE ≠ slZ) :
    ∃ g : GL2C, ∀ X, f X = adGL2C g X := by
  let A := (f slH).1
  let B := (f slE).1
  let C := (f slF).1
  have hAB : A * B - B * A = (2 : ℂ) • B := by
    have h := hf.bracket slH slE
    rw [sl_he, hf.scale] at h
    exact (congrArg Subtype.val h).symm
  have hAC : A * C - C * A = (-2 : ℂ) • C := by
    have h := hf.bracket slH slF
    rw [sl_hf, hf.scale] at h
    exact (congrArg Subtype.val h).symm
  have hBC : B * C - C * B = A := by
    have h := hf.bracket slE slF
    rw [sl_ef] at h
    exact (congrArg Subtype.val h).symm
  have hab' := commutator_eigen (f slH) (f slE) two_ne_zero hAB
  have hac' := commutator_eigen (f slH) (f slF) (by norm_num) hAC
  change A * B = ((2 : ℂ) / 2) • B ∧ B * A = -(((2 : ℂ) / 2) • B) at hab'
  change A * C = ((-2 : ℂ) / 2) • C ∧ C * A = -(((-2 : ℂ) / 2) • C) at hac'
  obtain ⟨hab, hba⟩ : A * B = B ∧ B * A = -B := by simpa using hab'
  obtain ⟨hac, hca⟩ : A * C = -C ∧ C * A = C := by
    simpa [show (-2 : ℂ) / 2 = -1 by norm_num] using hac'
  have hBB : B * B = 0 := by
    have e := (mul_assoc B A B).symm
    rw [hab, hba, neg_mul] at e
    exact eq_zero_of_eq_neg e
  have hCC : C * C = 0 := by
    have e := mul_assoc C A C
    rw [hca, hac, mul_neg] at e
    exact eq_zero_of_eq_neg e
  have hBW : B * (C * B) = B := by
    calc
      B * (C * B) = (B * C - C * B) * B + C * (B * B) := by noncomm_ring
      _ = B := by rw [hBC, hBB, mul_zero, add_zero, hab]
  have hBN : ∃ i j, B i j ≠ 0 := by
    by_contra! h
    apply hE
    apply Subtype.ext
    rw [slZ_val]
    exact Matrix.ext h
  obtain ⟨i, j, hij⟩ := hBN
  let G := cols B (C * B) j
  let g : GL2C := ⟨G, cols_det_ne hij hBW hBB⟩
  have gH : f slH = adGL2C g slH := by
    symm
    apply (ad_intertwine g _ _).2
    change A * cols B (C * B) j = G * (slH : sl2 ℂ).1
    rw [mul_cols, hab, ← mul_assoc A C B, hac, neg_mul]
    apply mat_ext <;> simp [G, cols, slH, slM, Matrix.mul_apply, Fin.sum_univ_two]
  have gE : f slE = adGL2C g slE := by
    symm
    apply (ad_intertwine g _ _).2
    change B * cols B (C * B) j = G * (slE : sl2 ℂ).1
    rw [mul_cols, hBB, hBW]
    apply mat_ext <;> simp [G, cols, slE, slM, Matrix.mul_apply, Fin.sum_univ_two]
  have gF : f slF = adGL2C g slF := by
    symm
    apply (ad_intertwine g _ _).2
    change C * cols B (C * B) j = G * (slF : sl2 ℂ).1
    rw [mul_cols, ← mul_assoc C C B, hCC, zero_mul]
    apply mat_ext <;> simp [G, cols, slF, slM, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨g, fun X => ?_⟩
  rw [← sl_decompose X, hf.add, hf.add, hf.scale, hf.scale, hf.scale, gH, gE, gF,
    ad_add, ad_add, ad_scale, ad_scale, ad_scale]

private theorem centralizer_zero (X : sl2 ℂ)
    (hE : sl2Bracket slE X = slZ) (hF : sl2Bracket slF X = slZ) : X = slZ := by
  rw [sl_bracket] at hE hF
  have ha := congrArg (fun Y : sl2 ℂ => Y.1 0 1) hE
  have hb := congrArg (fun Y : sl2 ℂ => Y.1 0 0) hF
  have hc := congrArg (fun Y : sl2 ℂ => Y.1 0 0) hE
  simp [slE, slF, slM, slZ] at ha hb hc
  apply sl_ext
  · exact ha
  · exact hb
  · exact hc

private theorem ad_surjective (g : GL2C) : Function.Surjective (adGL2C g) := by
  have hg := isUnit_iff_ne_zero.mpr g.2
  have hL := Matrix.mul_nonsing_inv g.1 hg
  have hR := Matrix.nonsing_inv_mul g.1 hg
  have hgi : g.1⁻¹.det ≠ 0 := by
    intro h
    have e := congrArg Matrix.det hL
    simp [Matrix.det_mul, h] at e
  let gi : GL2C := ⟨g.1⁻¹, hgi⟩
  intro Y
  refine ⟨adGL2C gi Y, (ad_intertwine g _ _).2 ?_⟩
  have he := (ad_intertwine gi Y (adGL2C gi Y)).1 rfl
  change (adGL2C gi Y).1 * g.1⁻¹ = g.1⁻¹ * Y.1 at he
  calc
    Y.1 * g.1 = g.1 * (g.1⁻¹ * Y.1) * g.1 := by simp only [← mul_assoc, hL, one_mul]
    _ = g.1 * ((adGL2C gi Y).1 * g.1⁻¹) * g.1 := by rw [he]
    _ = g.1 * (adGL2C gi Y).1 := by simp only [mul_assoc, hR, mul_one]

private theorem output_form {f g : sl2 ℂ → sl2 ℂ} (hf : SlHom f) (hg : SlHom g)
    (hc : ∀ X Y, sl2Bracket (f X) (g Y) = slZ)
    (hn : ¬ ((∀ X, f X = slZ) ∧ (∀ Y, g Y = slZ))) :
    (∃ a : GL2C, (∀ X, f X = adGL2C a X) ∧ (∀ Y, g Y = slZ)) ∨
    (∃ b : GL2C, (∀ X, f X = slZ) ∧ (∀ Y, g Y = adGL2C b Y)) := by
  by_cases h : f slE = slZ
  · have hz := hom_zero_of_e_zero hf h
    have he : g slE ≠ slZ := fun h => hn ⟨hz, hom_zero_of_e_zero hg h⟩
    obtain ⟨b, hb⟩ := hom_inner hg he
    exact Or.inr ⟨b, hz, hb⟩
  · obtain ⟨a, ha⟩ := hom_inner hf h
    have fsurj : Function.Surjective f := by
      intro X
      obtain ⟨Y, hY⟩ := ad_surjective a X
      exact ⟨Y, (ha Y).trans hY⟩
    obtain ⟨e, he⟩ := fsurj slE
    obtain ⟨w, hw⟩ := fsurj slF
    refine Or.inl ⟨a, ha, fun Y => centralizer_zero (g Y) ?_ ?_⟩
    · rw [← he]
      exact hc e Y
    · rw [← hw]
      exact hc w Y

private theorem prod_aut {φ : sl2 ℂ × sl2 ℂ → sl2 ℂ × sl2 ℂ} (hφ : IsSl2ProdAut φ) :
    (∃ g₁ g₂ : GL2C, ∀ X Y, φ (X, Y) = (adGL2C g₁ X, adGL2C g₂ Y)) ∨
    (∃ g₁ g₂ : GL2C, ∀ X Y, φ (X, Y) = (adGL2C g₂ Y, adGL2C g₁ X)) := by
  have ha (x y : sl2 ℂ × sl2 ℂ) :
      φ (slAdd x.1 y.1, slAdd x.2 y.2) =
        (slAdd (φ x).1 (φ y).1, slAdd (φ x).2 (φ y).2) :=
    Prod.ext (Subtype.ext (hφ.2.1 x y).1) (Subtype.ext (hφ.2.1 x y).2)
  have hs (c : ℂ) (x : sl2 ℂ × sl2 ℂ) :
      φ (slScale c x.1, slScale c x.2) =
        (slScale c (φ x).1, slScale c (φ x).2) :=
    Prod.ext (Subtype.ext (hφ.2.2.1 c x).1) (Subtype.ext (hφ.2.2.1 c x).2)
  have h0 : φ (slZ, slZ) = (slZ, slZ) := by
    simpa only [slScale_zero] using hs 0 (slZ, slZ)
  let f (X : sl2 ℂ) := (φ (X, slZ)).1
  let g (X : sl2 ℂ) := (φ (slZ, X)).1
  let h (X : sl2 ℂ) := (φ (X, slZ)).2
  let k (X : sl2 ℂ) := (φ (slZ, X)).2
  have hLadd (X Y : sl2 ℂ) := ha (X, slZ) (Y, slZ)
  have hRadd (X Y : sl2 ℂ) := ha (slZ, X) (slZ, Y)
  have hLscale (c : ℂ) (X : sl2 ℂ) := hs c (X, slZ)
  have hRscale (c : ℂ) (X : sl2 ℂ) := hs c (slZ, X)
  have hLbracket (X Y : sl2 ℂ) := hφ.2.2.2 (X, slZ) (Y, slZ)
  have hRbracket (X Y : sl2 ℂ) := hφ.2.2.2 (slZ, X) (slZ, Y)
  have hf : SlHom f := by
    constructor
    · intro X Y
      simpa only [Prod.fst, Prod.snd, slAdd_zero] using congrArg Prod.fst (hLadd X Y)
    · intro c X
      simpa only [Prod.fst, Prod.snd, slScale_zero_arg] using congrArg Prod.fst (hLscale c X)
    · intro X Y
      simpa only [Prod.fst, Prod.snd, sl_bracket_zero] using congrArg Prod.fst (hLbracket X Y)
  have hg : SlHom g := by
    constructor
    · intro X Y
      simpa only [Prod.fst, Prod.snd, slAdd_zero] using congrArg Prod.fst (hRadd X Y)
    · intro c X
      simpa only [Prod.fst, Prod.snd, slScale_zero_arg] using congrArg Prod.fst (hRscale c X)
    · intro X Y
      simpa only [Prod.fst, Prod.snd, sl_bracket_zero] using congrArg Prod.fst (hRbracket X Y)
  have hh : SlHom h := by
    constructor
    · intro X Y
      simpa only [Prod.fst, Prod.snd, slAdd_zero] using congrArg Prod.snd (hLadd X Y)
    · intro c X
      simpa only [Prod.fst, Prod.snd, slScale_zero_arg] using congrArg Prod.snd (hLscale c X)
    · intro X Y
      simpa only [Prod.fst, Prod.snd, sl_bracket_zero] using congrArg Prod.snd (hLbracket X Y)
  have hk : SlHom k := by
    constructor
    · intro X Y
      simpa only [Prod.fst, Prod.snd, slAdd_zero] using congrArg Prod.snd (hRadd X Y)
    · intro c X
      simpa only [Prod.fst, Prod.snd, slScale_zero_arg] using congrArg Prod.snd (hRscale c X)
    · intro X Y
      simpa only [Prod.fst, Prod.snd, sl_bracket_zero] using congrArg Prod.snd (hRbracket X Y)
  have hcross (X Y : sl2 ℂ) :
      (sl2Bracket (f X) (g Y), sl2Bracket (h X) (k Y)) = (slZ, slZ) := by
    simpa only [Prod.fst, Prod.snd, sl_bracket_zero, sl_bracket_zero_left, h0] using
      (hφ.2.2.2 (X, slZ) (slZ, Y)).symm
  have hsplit (X Y : sl2 ℂ) :
      φ (X, Y) = (slAdd (f X) (g Y), slAdd (h X) (k Y)) := by
    simpa only [Prod.fst, Prod.snd, slAdd_zero, slAdd_zero_left] using ha (X, slZ) (slZ, Y)
  have hn₁ : ¬ ((∀ X, f X = slZ) ∧ (∀ Y, g Y = slZ)) := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨⟨X, Y⟩, e⟩ := hφ.1.2 (slE, slZ)
    rw [hsplit, h₁ X, h₂ Y, slAdd_zero] at e
    exact sl_e_ne (congrArg Prod.fst e).symm
  have hn₂ : ¬ ((∀ X, h X = slZ) ∧ (∀ Y, k Y = slZ)) := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨⟨X, Y⟩, e⟩ := hφ.1.2 (slZ, slE)
    rw [hsplit, h₁ X, h₂ Y, slAdd_zero] at e
    exact sl_e_ne (congrArg Prod.snd e).symm
  rcases output_form hf hg (fun X Y => congrArg Prod.fst (hcross X Y)) hn₁ with
    ⟨a, ha', g0⟩ | ⟨a, f0, ha'⟩ <;>
    rcases output_form hh hk (fun X Y => congrArg Prod.snd (hcross X Y)) hn₂ with
      ⟨b, hb', k0⟩ | ⟨b, h0', hb'⟩
  · have he : φ (slZ, slE) = φ (slZ, slZ) := by simp [hsplit, g0, k0]
    exact (sl_e_ne (congrArg Prod.snd (hφ.1.1 he))).elim
  · exact Or.inl ⟨a, b, fun X Y => by simp [hsplit, ha', g0, h0', hb']⟩
  · exact Or.inr ⟨b, a, fun X Y => by simp [hsplit, f0, ha', hb', k0]⟩
  · have he : φ (slE, slZ) = φ (slZ, slZ) := by simp [hsplit, f0, h0']
    exact (sl_e_ne (congrArg Prod.fst (hφ.1.1 he))).elim

end OMA.Mo188943

open OMA.Mo188943 in
theorem OMA.solution : type_of% @OMA.S_mo_188943.main := by
  refine ⟨?_, ⟨?_, ?_, hamilton_elliptic, sl_nilpotent⟩, ?_, ?_⟩
  · exact ⟨fun _ h => prod_aut h, ad_unique⟩
  · intro a b c d ha hb hc hd
    exact splitPair (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hc) (by exact_mod_cast hd)
  · exact splitQuat one_ne_zero (one_pow _) one_ne_zero
  · intro d hd a b ha hb
    exact ⟨quad_splitPair hd ha hb, fun I hI => res_simple hd ha hb I hI,
      res_not_prod hd ha hb⟩
  · intro d₁ d₂ hd₁ hd₂
    constructor
    · rintro ⟨φ, hφ⟩
      exact quad_iso_forward hd₁ hd₂ hφ
    · rintro ⟨c, hc, h⟩
      exact quad_iso_backward hc h
