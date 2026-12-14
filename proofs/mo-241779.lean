import OMAStatements.S_mo_241779
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Crux: For every characteristic-zero field F, every i : F with i*i = -1,
-- and all x y l : F, let A = 4 - 8*i. If x ≠ 0 and y*y = x^3 + A*x,
-- l*l = x and 2*l*x = (1-i)*y, then either x = 2*i and y = 4 or -4,
-- or x = -(2*i) and y = 4*i or -(4*i). These exhaust the possible
-- nonzero points killed by [2] plus (x,y) ↦ (-x,i*y) on this model.

open OMA.S_mo_241779
open WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.Projective.Point (toAffine)

private theorem torsionCoordinates {F : Type*} [Field F] [CharZero F]
    (i x y l : F) (hi : i * i = -1) (hx : x ≠ 0)
    (hE : y ^ 2 = x ^ 3 + (4 - 8 * i) * x)
    (hX : l ^ 2 = x) (hY : 2 * l * x = (1 - i) * y) :
    (x = 2 * i ∧ (y = 4 ∨ y = -4)) ∨
    (x = -(2 * i) ∧ (y = 4 * i ∨ y = -(4 * i))) := by
  have hys : y ^ 2 = 2 * i * x ^ 3 := by
    have h := congrArg (fun z : F => z ^ 2) hY
    linear_combination -i / 2 * h + 2 * i * x ^ 2 * hX - (i / 2 - 1) * y ^ 2 * hi
  have hxs : (2 * i - 1) * (x ^ 2 - (2 * i) ^ 2) = 0 := by
    apply (mul_eq_zero.mp (show x * ((2 * i - 1) * (x ^ 2 - (2 * i) ^ 2)) = 0 by
      linear_combination hE - hys + (4 - 8 * i) * x * hi)).resolve_left hx
  have hn : 2 * i - 1 ≠ 0 := by
    intro hn
    have hf : (5 : F) = 0 := by linear_combination -(2 * i + 1) * hn + 4 * hi
    norm_num at hf
  have hx2 : x ^ 2 = (2 * i) ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hxs).resolve_left hn)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with h | h
  · left
    refine ⟨h, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [h] at hys
    linear_combination hys + (16 * i ^ 2 - 16) * hi
  · right
    refine ⟨h, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [h] at hys
    linear_combination hys - 16 * i ^ 2 * hi

private def short {R : Type*} [CommRing R] (a : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, 0⟩

private theorem mapShort {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (a : R) : (short a).map f = short (f a) := by
  simp [short, WeierstrassCurve.map]

private theorem shortEquation {F : Type*} [Field F] {a x y : F} :
    (short a).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x := by
  simp [Affine.equation_iff, short, WeierstrassCurve.toAffine]

private theorem shortNonsingular {F : Type*} [Field F] {a x y : F} :
    (short a).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + a * x ∧ (3 * x ^ 2 + a ≠ 0 ∨ y ≠ -y) := by
  rw [Affine.nonsingular_iff, shortEquation]
  simp [short, WeierstrassCurve.toAffine, ne_comm]

private theorem shortNegY {F : Type*} [Field F] {a : F} (x y : F) :
    (short a).toAffine.negY x y = -y := by
  simp [Affine.negY, short, WeierstrassCurve.toAffine]

private theorem rotateNonsingular {F : Type*} [Field F] {a i x y : F}
    (hi : i * i = -1) (h : (short a).toAffine.Nonsingular x y) :
    (short a).toAffine.Nonsingular (-x) (i * y) := by
  rw [shortNonsingular] at h ⊢
  refine ⟨?_, ?_⟩
  · linear_combination i ^ 2 * h.1 + (x ^ 3 + a * x) * hi
  · refine h.2.imp (by simpa) ?_
    intro hne he
    apply hne
    have hiz : i ≠ 0 := by
      intro hz
      simp [hz] at hi
    exact mul_left_cancel₀ hiz (by simpa only [mul_neg] using he)

private def rotateFun {F : Type*} [Field F] {a i : F} (hi : i * i = -1) :
    (short a).toAffine.Point → (short a).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (rotateNonsingular hi h)

private theorem rotateSlope {F : Type*} [Field F] [DecidableEq F] {a i x X y Y : F}
    (hi : i * i = -1) :
    (short a).toAffine.slope (-x) (-X) (i * y) (i * Y) =
      -i * (short a).toAffine.slope x X y Y := by
  have hiz : i ≠ 0 := by
    intro hz
    simp [hz] at hi
  by_cases hx : x = X
  · subst X
    by_cases hy : y = -Y
    · have hy' : i * y = (short a).toAffine.negY (-x) (i * Y) := by
        rw [shortNegY, hy, mul_neg]
      rw [Affine.slope_of_Y_eq rfl hy', Affine.slope_of_Y_eq rfl (show y = (short a).toAffine.negY x Y by rwa [shortNegY])]
      simp
    · have hy' : i * y ≠ (short a).toAffine.negY (-x) (i * Y) := by
        intro h
        rw [shortNegY, ← mul_neg] at h
        exact hy (mul_left_cancel₀ hiz h)
      rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl
        (show y ≠ (short a).toAffine.negY x Y by rwa [shortNegY])]
      simp only [shortNegY]
      change (3 * (-x) ^ 2 + 2 * 0 * (-x) + a - 0 * (i * y)) / (i * y - -(i * y)) =
        -i * ((3 * x ^ 2 + 2 * 0 * x + a - 0 * y) / (y - -y))
      simp only [neg_sq, mul_zero, zero_mul, add_zero, sub_zero, ← mul_neg, ← mul_sub]
      rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ i]
      have hinv : i⁻¹ = -i := by
        calc
          i⁻¹ = i⁻¹ * (i * -i) := by rw [mul_neg, hi, neg_neg, mul_one]
          _ = -i := by rw [← mul_assoc, inv_mul_cancel₀ hiz, one_mul]
      rw [hinv, mul_comm]
  · rw [Affine.slope_of_X_ne (show -x ≠ -X from fun h => hx (neg_inj.mp h)), Affine.slope_of_X_ne hx]
    rw [← mul_sub, neg_sub_neg, ← neg_sub x X, div_neg, mul_div_assoc, neg_mul]

private def rotate {F : Type*} [Field F] [DecidableEq F] {a i : F} (hi : i * i = -1) :
    AddMonoid.End (short a).toAffine.Point where
  toFun := rotateFun hi
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨X, Y, H⟩)
    · rfl
    · rfl
    · rfl
    · have hiz : i ≠ 0 := by
        intro hz
        simp [hz] at hi
      have he : (-x = -X ∧ i * y = (short a).toAffine.negY (-X) (i * Y)) ↔
          (x = X ∧ y = (short a).toAffine.negY X Y) := by
        simp only [shortNegY, ← mul_neg, neg_inj, mul_right_inj' hiz]
      by_cases hz : x = X ∧ y = (short a).toAffine.negY X Y
      · rw [Point.add_of_Y_eq hz.1 hz.2]
        change 0 = Point.some (-x) (i * y) (rotateNonsingular hi h) +
          Point.some (-X) (i * Y) (rotateNonsingular hi H)
        rw [Point.add_of_Y_eq (he.mpr hz).1 (he.mpr hz).2]
      · rw [Point.add_some hz]
        simp only [rotateFun]
        rw [Point.add_some (fun hz' => hz (he.mp hz'))]
        rw [Point.some.injEq]
        simp only [Affine.addY, shortNegY, Affine.negAddY, Affine.addX, rotateSlope hi]
        generalize (short a).toAffine.slope x X y Y = l
        change -(l ^ 2 + 0 * l - 0 - x - X) =
            (-i * l) ^ 2 + 0 * (-i * l) - 0 - (-x) - (-X) ∧
          i * -(l * (l ^ 2 + 0 * l - 0 - x - X - x) + y) =
            -((-i * l) * ((-i * l) ^ 2 + 0 * (-i * l) - 0 - (-x) - (-X) - (-x)) + i * y)
        constructor
        · linear_combination -l ^ 2 * hi
        · linear_combination -i * l ^ 3 * hi

private theorem shortSlopeSelf {F : Type*} [Field F] [DecidableEq F] {a x y : F}
    (hy : y ≠ -y) :
    (short a).toAffine.slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl (show y ≠ (short a).toAffine.negY x y by rwa [shortNegY]),
    shortNegY]
  change (3 * x ^ 2 + 2 * 0 * x + a - 0 * y) / (y - -y) = _
  simp [two_mul]

private theorem coordinateOfKilled {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {i x y : F} (hi : i * i = -1)
    (h : (short (4 - 8 * i)).toAffine.Nonsingular x y)
    (hk : Point.some x y h + Point.some x y h + rotate hi (Point.some x y h) = 0) :
    (x = 2 * i ∧ (y = 4 ∨ y = -4)) ∨
    (x = -(2 * i) ∧ (y = 4 * i ∨ y = -(4 * i))) := by
  let a := 4 - 8 * i
  have hy : y ≠ -y := by
    intro hy
    have hd := Point.add_self_of_Y_eq (h₁ := h)
      (show y = (short a).toAffine.negY x y by rwa [shortNegY])
    rw [hd, zero_add] at hk
    exact Point.some_ne_zero (rotateNonsingular hi h) hk
  have hx : x ≠ 0 := by
    intro hx
    have he := (shortEquation.mp h.1)
    simp [hx] at he
    exact hy (by simp [he])
  have hh := eq_neg_of_add_eq_zero_left hk
  rw [Point.add_self_of_Y_ne (show y ≠ (short a).toAffine.negY x y by rwa [shortNegY])] at hh
  change Point.some _ _ _ = -Point.some (-x) (i * y) (rotateNonsingular hi h) at hh
  rw [Point.neg_some, Point.some.injEq] at hh
  let l := (short a).toAffine.slope x x y y
  have hhx : l ^ 2 - x - x = -x := by
    simpa [Affine.addX, short, WeierstrassCurve.toAffine, l] using hh.1
  have hhy : -(l * (l ^ 2 - x - x - x) + y) = -(i * y) := by
    simpa [Affine.addY, Affine.negAddY, Affine.addX, shortNegY, short,
      WeierstrassCurve.toAffine, l] using hh.2
  exact torsionCoordinates i x y l hi hx (shortEquation.mp h.1)
    (by linear_combination hhx) (by rw [hhx] at hhy; linear_combination hhy)

private theorem doublingSurj {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [DecidableEq F] {a : F} (ha : a ≠ 0) :
    Function.Surjective (fun P : (short a).toAffine.Point => P + P) := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, add_zero _⟩
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 + a) zero_lt_two
    let t := 2 * (x + b)
    have ht : t ^ 2 - 4 * x * t - 4 * a = 0 := by
      dsimp [t]
      linear_combination 4 * hb
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * a) zero_lt_two
    let u := (t + c) / 2
    have hu : u ^ 2 - t * u + a = 0 := by
      dsimp [u]
      linear_combination hc / 4
    have huz : u ≠ 0 := fun hz => ha (by simpa [hz] using hu)
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 3 + a * u) zero_lt_two
    have hquart : (u ^ 2 - a) ^ 2 = 4 * x * (u ^ 3 + a * u) := by
      linear_combination (u ^ 2 + a + t * u - 4 * x * u) * hu + u ^ 2 * ht
    have hvz : v ≠ 0 := by
      intro hz
      have he : u ^ 2 + a = 0 := (mul_eq_zero.mp (show u * (u ^ 2 + a) = 0 by
        rw [hz] at hv
        linear_combination -hv)).resolve_left huz
      have hsq : (u ^ 2 - a) ^ 2 = 0 := by
        rw [← hv, hz] at hquart
        simpa using hquart
      have hsub := (eq_zero_of_pow_eq_zero hsq : u ^ 2 - a = 0)
      have ha' : (2 : F) * a = 0 := by linear_combination he - hsub
      exact (mul_ne_zero (by norm_num) ha) ha'
    have hvs : v ≠ -v := by
      intro hh
      apply mul_ne_zero (show (2 : F) ≠ 0 by norm_num) hvz
      linear_combination hh
    let Q : (short a).toAffine.Point := Point.some u v (shortNonsingular.mpr ⟨hv, Or.inr hvs⟩)
    let l := (short a).toAffine.slope u u v v
    have hl : 2 * v * l = 3 * u ^ 2 + a := by
      dsimp [l]
      rw [shortSlopeSelf hvs, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hvz)]
    have hx2 : (short a).toAffine.addX u u l = x := by
      change l ^ 2 + 0 * l - 0 - u - u = x
      apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (show (2 : F) ≠ 0 by norm_num) hvz))
      linear_combination congrArg (fun z : F => z ^ 2) hl + hquart - 4 * (2 * u + x) * hv
    have hrep : (Q + Q).xRep = (Point.some x y h).xRep := by
      dsimp only [Q]
      rw [Point.add_self_of_Y_ne
        (show v ≠ (short a).toAffine.negY u v by rwa [shortNegY]),
        Point.xRep_some, Point.xRep_some, hx2]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hrep with hh | hh
    · exact ⟨Q, hh⟩
    · exact ⟨-Q, by change -Q + -Q = _; rw [← neg_add, hh, neg_neg]⟩

private theorem integerEndFaithful {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [DecidableEq F] {a : F} (ha : a ≠ 0) {n : ℤ}
    (h : (n : AddMonoid.End (short a).toAffine.Point) = 0) : n = 0 := by
  let T : (short a).toAffine.Point := Point.some 0 0 (shortNonsingular.mpr
    ⟨by simp, Or.inl (by simpa using ha)⟩)
  have hT : T ≠ 0 := Point.some_ne_zero _
  have hTT : T + T = 0 :=
    Point.add_self_of_Y_eq (by rw [shortNegY, neg_zero])
  have hn : ∀ k : ℕ, (∀ P : (short a).toAffine.Point, k • P = 0) → k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_contra hkz
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm' : m < k := by omega
        have hz := ih m hm' (fun P => by
          obtain ⟨Q, hQ⟩ := doublingSurj ha P
          change Q + Q = P at hQ
          rw [← hQ, ← two_nsmul, smul_smul, show m * 2 = k by omega]
          exact hk Q)
        omega
      · apply hT
        have hh := hk T
        rw [hm, add_nsmul, mul_nsmul, two_nsmul,
          hTT, nsmul_zero, one_nsmul, zero_add] at hh
        exact hh
  have h0 : ∀ P : (short a).toAffine.Point, n • P = 0 := by
    intro P
    simpa only [AddMonoid.End.intCast_apply, AddMonoid.End.zero_apply] using
      congrArg (fun u : AddMonoid.End (short a).toAffine.Point => u P) h
  cases n with
  | ofNat k =>
    exact congrArg Int.ofNat (hn k (fun P => by simpa using h0 P))
  | negSucc k =>
    have hh := hn (k + 1) (fun P => by simpa using h0 P)
    omega

private theorem rotateSq {F : Type*} [Field F] [DecidableEq F] {a i : F}
    (hi : i * i = -1) : (rotate (a := a) hi) * rotate hi = -1 := by
  apply AddMonoidHom.ext
  rintro (_ | ⟨x, y, h⟩)
  · rfl
  · change rotateFun hi (rotateFun hi (Point.some x y h)) = -(Point.some x y h)
    simp only [rotateFun, Point.neg_some, shortNegY, neg_neg, ← mul_assoc, hi, neg_one_mul]

private theorem rotateMinus {F : Type*} [Field F] [DecidableEq F] {a i : F}
    (hi : i * i = -1) :
    rotate (a := a) (show (-i) * (-i) = -1 by rwa [neg_mul_neg]) = -rotate hi := by
  apply AddMonoidHom.ext
  rintro (_ | ⟨x, y, h⟩)
  · rfl
  · change rotateFun (show (-i) * (-i) = -1 by rwa [neg_mul_neg]) (Point.some x y h) = -rotateFun hi (Point.some x y h)
    simp only [rotateFun, Point.neg_some, shortNegY, neg_mul]

private abbrev actSubring {S : Type*} [Ring S] (J : S) := Subring.closure {J}

private theorem actSubringComm {S : Type*} [Ring S] (J : S) :
    ∀ x ∈ ({J} : Set S), ∀ y ∈ ({J} : Set S), x * y = y * x := by
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]

private noncomputable def gaussAct {S : Type*} [Ring S] (J : S) (hJ : J * J = -1) :
    GaussianInt →+* S :=
  letI : CommRing (actSubring J) := Subring.closureCommRingOfComm (actSubringComm J)
  let j : actSubring J := ⟨J, Subring.subset_closure (Set.mem_singleton J)⟩
  (actSubring J).subtype.comp (Zsqrtd.lift ⟨j, by
    apply Subtype.ext
    change J * J = (((-1 : ℤ) : S))
    simpa using hJ⟩)

private theorem gaussAct_i {S : Type*} [Ring S] (J : S) (hJ : J * J = -1) :
    gaussAct J hJ (Zsqrtd.sqrtd : GaussianInt) = J := by
  letI : CommRing (actSubring J) := Subring.closureCommRingOfComm (actSubringComm J)
  change ((Zsqrtd.lift _ (Zsqrtd.sqrtd : GaussianInt) : actSubring J) : S) = J
  rw [Zsqrtd.lift_apply_apply]
  change ((↑(0 : ℤ) + ↑(1 : ℤ) * J : S)) = J
  simp

private theorem gaussActInj {S : Type*} [Ring S] [CharZero S] (J : S) (hJ : J * J = -1) :
    Function.Injective (gaussAct J hJ) := by
  apply (injective_iff_map_eq_zero (gaussAct J hJ)).mpr
  intro z hz
  have hn : gaussAct J hJ (z.norm : GaussianInt) = 0 := by
    rw [Zsqrtd.norm_eq_mul_conj, map_mul, hz, zero_mul]
  rw [map_intCast] at hn
  have hz' : z.norm = 0 := by exact_mod_cast hn
  apply (Zsqrtd.norm_eq_zero_iff (d := -1) (by decide) z).mp
  exact hz'

private theorem endCharZero {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [DecidableEq F] {a : F} (ha : a ≠ 0) :
    CharZero (AddMonoid.End (short a).toAffine.Point) := by
  constructor
  intro m n h
  have hh : ↑((m : ℤ) - (n : ℤ)) = (0 : AddMonoid.End (short a).toAffine.Point) := by
    push_cast
    exact sub_eq_zero.mpr h
  exact_mod_cast sub_eq_zero.mp (integerEndFaithful ha hh)

open OMA.S_mo_241779
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

private abbrev G := QuadraticAlgebra ℚ (-1) 0

private instance : Fact (∀ x : ℚ, x ^ 2 ≠ -1 + 0 * x) :=
  ⟨fun x h => by nlinarith [sq_nonneg x]⟩

private instance : NumberField G := ⟨⟩

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev gi : G := ⟨0, 1⟩
private abbrev zi : GaussianInt := Zsqrtd.sqrtd

private theorem gi_sq : gi * gi = -1 := by
  ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> rfl

private theorem zi_sq : zi * zi = -1 := by
  ext <;> decide

private instance : IsTotallyComplex G := by
  constructor
  intro w
  refine NumberField.InfinitePlace.not_isReal_iff_isComplex.mp ?_
  intro hw
  let e := NumberField.InfinitePlace.embedding_of_isReal hw
  have h := congrArg e gi_sq
  simp only [map_mul, map_neg, map_one] at h
  nlinarith [mul_self_nonneg (e gi)]

private theorem gDim : Module.finrank ℚ G = 2 :=
  QuadraticAlgebra.finrank_eq_two _ _

private def includeG : GaussianInt →+* G :=
  Zsqrtd.lift ⟨gi, by simpa using gi_sq⟩

private instance : Algebra GaussianInt G := includeG.toAlgebra

private theorem includeG_inj : Function.Injective includeG :=
  Zsqrtd.lift_injective _ (fun n h => by nlinarith [mul_self_nonneg n])

private theorem includeG_def (z : GaussianInt) :
    includeG z = (⟨z.re, z.im⟩ : G) := by
  ext <;> simp [includeG, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private theorem includeG_algebraMap (z : GaussianInt) :
    algebraMap GaussianInt G z = includeG z := rfl

private theorem ratDen (z : ℚ) : z * z.den = z.num := by
  have h : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  exact (eq_div_iff h).mp (Rat.num_div_den z).symm

private instance : IsFractionRing GaussianInt G := by
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro z
    apply (isUnit_iff_ne_zero).2
    rw [includeG_algebraMap, ← map_zero includeG]
    exact includeG_inj.ne (nonZeroDivisors.ne_zero z.prop)
  · intro z
    let d : ℕ := z.re.den * z.im.den
    let n : GaussianInt := ⟨z.re.num * z.im.den, z.im.num * z.re.den⟩
    have hd : (d : GaussianInt) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero z.re.den_nz z.im.den_nz
    refine ⟨⟨n, ⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩⟩, ?_⟩
    change z * includeG (d : GaussianInt) = includeG n
    rw [includeG_def, includeG_def]
    ext
    · simp [n, d, QuadraticAlgebra.re_mul, ← mul_assoc, ratDen]
    · simp [n, d, QuadraticAlgebra.im_mul]
      rw [mul_comm (z.re.den : ℚ) (z.im.den : ℚ), ← mul_assoc, ratDen]
  · intro x y h
    exact ⟨1, by simpa using includeG_inj h⟩

private instance : IsScalarTower ℤ GaussianInt G :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)

private instance : Algebra.IsIntegral ℤ GaussianInt := by
  constructor
  intro z
  have hzi : IsIntegral ℤ zi := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [pow_two, zi_sq]
    exact isIntegral_algebraMap (x := (-1 : ℤ))
  rcases z with ⟨x, y⟩
  rw [Zsqrtd.decompose]
  exact isIntegral_algebraMap.add (hzi.mul isIntegral_algebraMap)

private noncomputable def intEquiv : 𝓞 G ≃+* GaussianInt :=
  (IsIntegralClosure.equiv ℤ (𝓞 G) G GaussianInt).toRingEquiv

private theorem intEquiv_map (z : 𝓞 G) :
    includeG (intEquiv z) = algebraMap (𝓞 G) G z :=
  IsIntegralClosure.algebraMap_equiv ℤ (𝓞 G) G GaussianInt z

private def eval5 : GaussianInt →+* ZMod 5 :=
  Zsqrtd.lift ⟨2, by decide⟩

private theorem eval5_zi : eval5 zi = 2 := by decide

private theorem eval5_surj : Function.Surjective eval5 := by
  intro a
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
  exact ⟨n, map_natCast _ _⟩

private theorem eval5_ker : RingHom.ker eval5 = Ideal.span {2 - zi} := by
  apply le_antisymm
  · intro z hz
    rw [RingHom.mem_ker, show eval5 z = ((z.re + 2 * z.im : ℤ) : ZMod 5) by
      simp [eval5]; ring, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    rcases hz with ⟨k, hk⟩
    have h5 : (5 : GaussianInt) ∈ Ideal.span {2 - zi} := by
      have hprod : (2 - zi) * (2 + zi) = (5 : GaussianInt) := by
        linear_combination -zi_sq
      rw [← hprod, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hz0 : z = (k : GaussianInt) * 5 - (z.im : GaussianInt) * (2 - zi) := by
      obtain ⟨a, b⟩ := z
      change (⟨a, b⟩ : GaussianInt) = (k : GaussianInt) * 5 - (b : GaussianInt) * (2 - zi)
      rw [Zsqrtd.decompose]
      change a + 2 * b = (5 : ℤ) * k at hk
      have hh := congrArg (fun x : ℤ => (x : GaussianInt)) hk
      push_cast at hh
      linear_combination hh
    rw [hz0]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h5)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
  · rw [Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    change eval5 (2 - zi) = 0
    rw [map_sub, eval5_zi, map_ofNat, sub_self]


universe u v w

private abbrev GU := ULift.{u} G

private instance : CharZero GU.{u} :=
  ⟨fun m n h => Nat.cast_inj.mp (show (m : G) = (n : G) from congrArg ULift.down h)⟩

private theorem guDim : Module.finrank ℚ GU.{u} = 2 :=
  (finrank_ulift (R := ℚ) (M := G)).trans gDim

private instance : NumberField GU.{u} := by
  have : Module.Finite ℚ GU.{u} := Module.finite_of_finrank_pos (by rw [guDim]; decide)
  exact ⟨⟩

private abbrev gui : GU.{u} := ULift.up gi

private theorem gui_sq : gui.{u} * gui.{u} = -1 := ULift.ext _ _ gi_sq

private instance : IsTotallyComplex GU.{u} := by
  constructor
  intro w
  refine NumberField.InfinitePlace.not_isReal_iff_isComplex.mp ?_
  intro hw
  let e := NumberField.InfinitePlace.embedding_of_isReal hw
  have h := congrArg e gui_sq
  simp only [map_mul, map_neg, map_one] at h
  nlinarith [mul_self_nonneg (e gui)]

private noncomputable def intEquivU : 𝓞 GU.{u} ≃+* GaussianInt :=
  (RingOfIntegers.mapRingEquiv ULift.ringEquiv).trans intEquiv

private theorem intEquivU_map (z : 𝓞 GU.{u}) :
    includeG (intEquivU z) = (algebraMap (𝓞 GU.{u}) GU.{u} z).down :=
  intEquiv_map _

private instance (priority := 1100) : Algebra GU.{v} GU.{w} :=
  ULift.algebra' G GU.{w}

private theorem algDown (x : GU.{v}) : (algebraMap GU.{v} GU.{w} x).down = x.down := rfl

private theorem intAlg (x : 𝓞 GU.{v}) :
    intEquivU (algebraMap (𝓞 GU.{v}) (𝓞 GU.{w}) x) = intEquivU x := by
  apply includeG_inj
  rw [intEquivU_map, intEquivU_map]
  rfl

private noncomputable def evalO : 𝓞 GU.{u} →+* ZMod 5 :=
  eval5.comp intEquivU.toRingHom

private noncomputable def qIdeal : Ideal (𝓞 GU.{u}) := RingHom.ker evalO

private theorem qPrime : qIdeal.{u}.IsPrime :=
  RingHom.ker_isPrime evalO

private theorem qNeBot : qIdeal.{u} ≠ ⊥ := by
  intro h
  have hmem : (5 : 𝓞 GU.{u}) ∈ qIdeal := by
    change evalO 5 = 0
    rw [map_ofNat]
    decide
  rw [h, Ideal.mem_bot] at hmem
  exact (by norm_num : (5 : 𝓞 GU.{u}) ≠ 0) hmem

private noncomputable def qp : HeightOneSpectrum (𝓞 GU.{u}) := ⟨qIdeal, qPrime, qNeBot⟩

private noncomputable abbrev oi : 𝓞 GU.{u} := intEquivU.symm zi

private theorem oi_sq : oi.{u} * oi.{u} = -1 := by
  apply intEquivU.injective
  simpa only [map_mul, map_neg, map_one, RingEquiv.apply_symm_apply] using zi_sq

private theorem oi_alg : algebraMap (𝓞 GU.{v}) (𝓞 GU.{w}) oi.{v} = oi.{w} := by
  apply intEquivU.injective
  rw [intAlg, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

private theorem oi_toG : algebraMap (𝓞 GU.{u}) GU.{u} oi = gui := by
  apply ULift.down_injective
  rw [← intEquivU_map, RingEquiv.apply_symm_apply, includeG_def]
  rfl

private theorem qSpan : qp.{u}.asIdeal = Ideal.span {2 - oi} := by
  change (RingHom.ker eval5).comap intEquivU.toRingHom = _
  calc
    _ = (RingHom.ker eval5).map intEquivU.symm.toRingHom :=
      (Ideal.map_comap_of_equiv intEquivU.symm).symm
    _ = _ := by
      rw [eval5_ker, Ideal.map_span, Set.image_singleton]
      change Ideal.span {intEquivU.symm (2 - zi)} = _
      rw [map_sub, map_ofNat]

private noncomputable abbrev Oq := LocalIntegers qp.{u}

private noncomputable abbrev il : Oq.{u} := algebraMap (𝓞 GU.{u}) Oq.{u} oi

private theorem il_sq : il.{u} * il.{u} = -1 := by
  simpa only [map_mul, map_neg, map_one] using
    congrArg (algebraMap (𝓞 GU.{u}) Oq.{u}) oi_sq

private theorem generic_il : genericMap qp.{u} il = gui := by
  unfold genericMap
  rw [IsLocalization.lift_eq, oi_toG]

private theorem qAbove : qp.{v}.asIdeal.comap (algebraMap ℤ (𝓞 GU.{v})) =
    qp.{u}.asIdeal.comap (algebraMap ℤ (𝓞 GU.{u})) := by
  ext x
  change evalO (algebraMap ℤ (𝓞 GU.{v}) x) = 0 ↔
    evalO (algebraMap ℤ (𝓞 GU.{u}) x) = 0
  simp only [eq_intCast, map_intCast]

private theorem qHr : qp.{v}.asIdeal = qp.{w}.asIdeal.comap (algebraMap (𝓞 GU.{v}) (𝓞 GU.{w})) := by
  ext x
  change eval5 (intEquivU x) = 0 ↔ eval5 (intEquivU (algebraMap _ (𝓞 GU.{w}) x)) = 0
  rw [intAlg]

private noncomputable abbrev rs : Oq.{u} →+* IsLocalRing.ResidueField Oq.{u} := IsLocalRing.residue _
private noncomputable abbrev rj := residueEmbedding qp.{v} qp.{w} qHr
private noncomputable abbrev rt := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField Oq.{w}))).comp rs.{w}

private theorem residue_il : rj.{v,w} (rs.{v} il) = rt.{w} il := by
  let f := Localization.localRingHom qp.{v}.asIdeal qp.{w}.asIdeal
    (algebraMap (𝓞 GU.{v}) (𝓞 GU.{w})) qHr
  change algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField Oq.{w}))
    (IsLocalRing.ResidueField.map f (IsLocalRing.residue Oq.{v} il)) = _
  rw [IsLocalRing.ResidueField.map_residue]
  change algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField Oq.{w}))
    (rs (Localization.localRingHom _ _ _ qHr (algebraMap (𝓞 GU.{v}) Oq.{v} oi))) = _
  rw [Localization.localRingHom_to_map, oi_alg]
  rfl

private theorem unitTwo : IsUnit (2 : Oq.{u}) := by
  have h : (2 : 𝓞 GU.{u}) ∈ qp.asIdeal.primeCompl := by
    change ¬ evalO 2 = 0
    rw [map_ofNat]
    decide
  simpa only [map_ofNat] using IsLocalization.map_units Oq.{u} ⟨(2 : 𝓞 GU.{u}), h⟩

private theorem unitA : IsUnit (4 - 8 * il : Oq.{u}) := by
  let a : 𝓞 GU.{u} := 4 - 8 * oi
  have h : a ∈ qp.asIdeal.primeCompl := by
    change eval5 (intEquivU a) ≠ 0
    simp only [a, map_sub, map_mul, map_ofNat, RingEquiv.apply_symm_apply, eval5_zi]
    decide
  simpa only [a, map_sub, map_mul, map_ofNat] using
    IsLocalization.map_units Oq.{u} ⟨a, h⟩

open MvPolynomial
open scoped WeierstrassCurve.Projective
open WeierstrassCurve.Projective.Point (toAffine_smul toAffine_zero toAffine_of_Z_eq_zero toAffine_of_Z_ne_zero toAffine_add toAffine_some)

private def rotVec {R : Type*} [CommRing R] (i : R) (v : Fin 3 → R) : Fin 3 → R :=
  ![-v 0, i * v 1, v 2]

private theorem rotProjective {F : Type*} [Field F] {a i : F} (hi : i * i = -1)
    {v : Fin 3 → F} (hv : (short a).toProjective.Nonsingular v) :
    (short a).toProjective.Nonsingular (rotVec i v) ∧
      toAffine (short a) (rotVec i v) = rotateFun hi (toAffine (short a) v) := by
  have hiz : i ≠ 0 := by rintro rfl; simp at hi
  by_cases hz : v 2 = 0
  · have hx : v 0 = 0 := Projective.X_eq_zero_of_Z_eq_zero hv.1 hz
    have hh : rotVec i v = (i * v 1) • ![0, 1, 0] := by
      ext j
      fin_cases j <;> simp [rotVec, hx, hz]
    have hu := (mul_ne_zero hiz (Projective.Y_ne_zero_of_Z_eq_zero hv hz)).isUnit
    rw [hh, Projective.nonsingular_smul _ hu, toAffine_smul _ hu, toAffine_zero,
      toAffine_of_Z_eq_zero hz]
    exact ⟨Projective.nonsingular_zero, rfl⟩
  · have hz' : rotVec i v 2 ≠ 0 := hz
    have hp := (Projective.nonsingular_of_Z_ne_zero hz).mp hv
    have hq : (short a).toProjective.Nonsingular (rotVec i v) := by
      apply (Projective.nonsingular_of_Z_ne_zero hz').mpr
      change (short a).toAffine.Nonsingular (-v 0 / v 2) ((i * v 1) / v 2)
      rw [neg_div, mul_div_assoc]
      exact rotateNonsingular hi hp
    refine ⟨hq, ?_⟩
    rw [toAffine_of_Z_ne_zero hq hz', toAffine_of_Z_ne_zero hv hz]
    simp only [rotateFun, Point.some.injEq]
    exact ⟨neg_div _ _, mul_div_assoc _ _ _⟩

private theorem evalRotVec {R F : Type*} [CommRing R] [Field F] (f : R →+* F)
    (i : R) (v : Fin 3 → F) :
    (eval₂Hom f v) ∘ rotVec (C i) (X (R := R)) = rotVec (f i) v := by
  funext j
  fin_cases j <;> simp [rotVec]

private theorem rotHom {R : Type*} [CommRing R] (i : R) (j : Fin 3) :
    (rotVec (C i) (X (R := R)) j).IsHomogeneous 1 := by
  fin_cases j
  · exact (isHomogeneous_X _ _).neg
  · exact isHomogeneous_C_mul_X _ _
  · exact isHomogeneous_X _ _

private noncomputable def rotChart {R : Type*} [CommRing R] (i : R) : ProjectiveChart R :=
  ⟨rotVec (C i) X, 1, rotHom i⟩

private theorem rotateRegular {F : Type*} [Field F] [DecidableEq F] {a i : F}
    (hi : i * i = -1) : IsRegular (short a) (rotate hi) := by
  have he (v : Fin 3 → F) : (rotChart i).eval (RingHom.id F) v = rotVec i v :=
    evalRotVec (RingHom.id F) i v
  refine fun v hv => ⟨rotChart i, ?_, ?_⟩
  · rw [he]
    intro hn
    have hz : v 2 = 0 := congrFun hn 2
    have hy := Projective.Y_ne_zero_of_Z_eq_zero hv hz
    have hi' : i ≠ 0 := by rintro rfl; simp at hi
    exact mul_ne_zero hi' hy (congrFun hn 1)
  · intro w hw _
    rw [he]
    exact rotProjective hi hw

private theorem shortDblVec {R : Type*} [CommRing R] (a : R) (v : Fin 3 → R) :
    (short a).toProjective.dblXYZ v =
      ![2 * v 0 * v 1 ^ 3 - 6 * a * v 0 ^ 2 * v 1 * v 2 + 2 * a ^ 2 * v 1 * v 2 ^ 3,
        v 1 ^ 4 + 3 * a * v 0 * v 1 ^ 2 * v 2 - 9 * a ^ 2 * v 0 ^ 2 * v 2 ^ 2 - a ^ 3 * v 2 ^ 4,
        v 2 * (v 1 + v 1) ^ 3] := by
  funext j
  fin_cases j <;>
    simp [short, WeierstrassCurve.toProjective, Projective.dblXYZ, Projective.dblX, Projective.dblY,
      Projective.dblZ, Projective.negDblY, Projective.negY] <;> ring

private theorem shortAddVec {R : Type*} [CommRing R] (a : R) (P Q : Fin 3 → R) :
    (short a).toProjective.addXYZ P Q =
      ![-P 0 * Q 1 ^ 2 * P 2 + Q 0 * P 1 ^ 2 * Q 2
          - 2 * P 0 * P 1 * Q 1 * Q 2 + 2 * Q 0 * P 1 * Q 1 * P 2
          + a * P 0 ^ 2 * Q 2 ^ 2 - a * Q 0 ^ 2 * P 2 ^ 2,
        -(-3 * P 0 ^ 2 * Q 0 * Q 1 + 3 * P 0 * Q 0 ^ 2 * P 1
          - P 1 ^ 2 * Q 1 * Q 2 + P 1 * Q 1 ^ 2 * P 2
          + a * P 0 * P 1 * Q 2 ^ 2 - 2 * a * P 0 * Q 1 * P 2 * Q 2
          + 2 * a * Q 0 * P 1 * P 2 * Q 2 - a * Q 0 * Q 1 * P 2 ^ 2),
        -3 * P 0 ^ 2 * Q 0 * Q 2 + 3 * P 0 * Q 0 ^ 2 * P 2 + P 1 ^ 2 * Q 2 ^ 2
          - Q 1 ^ 2 * P 2 ^ 2 - a * P 0 * P 2 * Q 2 ^ 2 + a * Q 0 * P 2 ^ 2 * Q 2] := by
  funext j
  fin_cases j <;>
    simp [short, WeierstrassCurve.toProjective, Projective.addXYZ, Projective.addX, Projective.addY,
      Projective.addZ, Projective.negAddY, Projective.negY] <;> ring

private theorem homNat {R : Type*} [CommRing R] (k : ℕ) :
    ((k : MvPolynomial (Fin 3) R)).IsHomogeneous 0 := by
  rw [← map_natCast (C : R →+* MvPolynomial (Fin 3) R) k]
  exact isHomogeneous_C _ _

private theorem dblHom {R : Type*} [CommRing R] (a : R) (j : Fin 3) :
    ((short (C a)).toProjective.dblXYZ (X (R := R)) j).IsHomogeneous 4 := by
  rw [shortDblVec]
  have x := isHomogeneous_X R (0 : Fin 3)
  have y := isHomogeneous_X R (1 : Fin 3)
  have z := isHomogeneous_X R (2 : Fin 3)
  have b := isHomogeneous_C (Fin 3) a
  fin_cases j
  · exact (((homNat 2).mul x).mul (y.pow 3)).sub
      (((((homNat 6).mul b).mul (x.pow 2)).mul y).mul z) |>.add
      ((((homNat 2).mul (b.pow 2)).mul y).mul (z.pow 3))
  · exact (y.pow 4).add (((((homNat 3).mul b).mul x).mul (y.pow 2)).mul z) |>.sub
      ((((homNat 9).mul (b.pow 2)).mul (x.pow 2)).mul (z.pow 2)) |>.sub
      ((b.pow 3).mul (z.pow 4))
  · exact z.mul ((y.add y).pow 3)

private theorem addHom {R : Type*} [CommRing R] (a : R)
    (P Q : Fin 3 → MvPolynomial (Fin 3) R)
    (hp : ∀ j, (P j).IsHomogeneous 4) (hq : ∀ j, (Q j).IsHomogeneous 1) (j : Fin 3) :
    ((short (C a)).toProjective.addXYZ P Q j).IsHomogeneous 10 := by
  rw [shortAddVec]
  have px := hp 0
  have py := hp 1
  have pz := hp 2
  have qx := hq 0
  have qy := hq 1
  have qz := hq 2
  have b := isHomogeneous_C (Fin 3) a
  fin_cases j
  · exact ((px.neg.mul (qy.pow 2)).mul pz).add ((qx.mul (py.pow 2)).mul qz)
      |>.sub (((((homNat 2).mul px).mul py).mul qy).mul qz)
      |>.add (((((homNat 2).mul qx).mul py).mul qy).mul pz)
      |>.add ((b.mul (px.pow 2)).mul (qz.pow 2))
      |>.sub ((b.mul (qx.pow 2)).mul (pz.pow 2))
  · exact (((((homNat 3).neg.mul (px.pow 2)).mul qx).mul qy).add
      ((((homNat 3).mul px).mul (qx.pow 2)).mul py)
      |>.sub (((py.pow 2).mul qy).mul qz)
      |>.add ((py.mul (qy.pow 2)).mul pz)
      |>.add (((b.mul px).mul py).mul (qz.pow 2))
      |>.sub ((((((homNat 2).mul b).mul px).mul qy).mul pz).mul qz)
      |>.add ((((((homNat 2).mul b).mul qx).mul py).mul pz).mul qz)
      |>.sub (((b.mul qx).mul qy).mul (pz.pow 2))).neg
  · exact ((((homNat 3).neg.mul (px.pow 2)).mul qx).mul qz).add
      ((((homNat 3).mul px).mul (qx.pow 2)).mul pz)
      |>.add ((py.pow 2).mul (qz.pow 2))
      |>.sub ((qy.pow 2).mul (pz.pow 2))
      |>.sub (((b.mul px).mul pz).mul (qz.pow 2))
      |>.add (((b.mul qx).mul (pz.pow 2)).mul qz)

private noncomputable def killChart {R : Type*} [CommRing R] (a i : R) : ProjectiveChart R where
  coordinates := (short (C a)).toProjective.addXYZ
    ((short (C a)).toProjective.dblXYZ X) (rotVec (C i) X)
  degree := 10
  homogeneous := addHom a _ _ (dblHom a) (rotHom i)

private theorem killChartEval {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (a i : R) (v : Fin 3 → F) :
    (killChart a i).eval f v =
      (short (f a)).toProjective.addXYZ
        ((short (f a)).toProjective.dblXYZ v) (rotVec (f i) v) := by
  let ev := eval₂Hom f v
  have hm : ((short (C a)).toProjective.map ev) = (short (f a)).toProjective := by
    change ((short (C a)).map ev).toProjective = _
    rw [mapShort]
    simp [ev]
  have hv : ev ∘ X = v := funext fun j => eval₂_X f v j
  change ev ∘ (short (C a)).toProjective.addXYZ _ _ = _
  rw [← Projective.map_addXYZ, hm, evalRotVec, ← Projective.map_dblXYZ, hm, hv]

private theorem addXYZ_nonzero_of_notEq {F : Type*} [Field F] {W : WeierstrassCurve F}
    {P Q : Fin 3 → F} (h : W.toProjective.addXYZ P Q ≠ 0) : ¬ P ≈ Q := by
  rintro ⟨u, rfl⟩
  apply h
  calc
    _ = W.toProjective.addXYZ ((u : F) • Q) ((1 : F) • Q) := by
      change W.toProjective.addXYZ ((u : F) • Q) Q = _
      rw [one_smul]
    _ = 0 := by
      rw [Projective.addXYZ_smul, Projective.addXYZ_self]
      funext j
      fin_cases j <;> simp

private theorem killChartAgrees {R F : Type*} [CommRing R] [Field F] [DecidableEq F]
    (f : R →+* F) (a i : R) (hi : f i * f i = -1) :
    (killChart a i).agrees f (short (f a))
      (fun P => P + P + rotate hi P) := by
  intro v hv hn
  rw [killChartEval] at hn ⊢
  have hd : (short (f a)).toProjective.Nonsingular
      ((short (f a)).toProjective.dblXYZ v) := by
    rw [← Projective.add_self]
    exact Projective.nonsingular_add hv hv
  have hr := rotProjective hi hv
  rw [← Projective.add_of_not_equiv (addXYZ_nonzero_of_notEq hn)]
  refine ⟨Projective.nonsingular_add hd hr.1, ?_⟩
  rw [toAffine_add hd hr.1, hr.2, ← Projective.add_self, toAffine_add hv hv]
  rfl

private theorem shortDelta {R : Type*} [CommRing R] (a : R) :
    (short a).Δ = -(2 : R) ^ 6 * a ^ 3 := by
  simp [short, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private noncomputable abbrev modl := short (4 - 8 * il : Oq.{u})

private instance : modl.{u}.IsElliptic := by
  constructor
  rw [shortDelta]
  exact (unitTwo.pow 6).neg.mul (unitA.pow 3)

private theorem sampleNonsingular {F : Type*} [Field F] {i : F}
    (hi : i * i = -1) (h2 : (2 : F) ≠ 0) :
    (short (4 - 8 * i)).toAffine.Nonsingular (2 * i) (-4) := by
  apply shortNonsingular.mpr
  constructor
  · linear_combination (16 - 8 * i) * hi
  · right
    intro h
    apply pow_ne_zero 3 h2
    linear_combination -h

private theorem sampleDbl {F : Type*} [Field F] {i : F} (hi : i * i = -1) :
    (short (4 - 8 * i)).toProjective.dblXYZ ![2 * i, -4, 1] =
      (-512 : F) • ![-2 * i, 4 * i, 1] := by
  rw [shortDblVec]
  funext j
  fin_cases j
  · change 2 * (2 * i) * (-4) ^ 3 - 6 * (4 - 8 * i) * (2 * i) ^ 2 * (-4) * 1 +
      2 * (4 - 8 * i) ^ 2 * (-4) * 1 ^ 3 = -512 * (-2 * i)
    linear_combination (-768 * i - 128) * hi
  · change (-4 : F) ^ 4 + 3 * (4 - 8 * i) * (2 * i) * (-4) ^ 2 * 1 -
      9 * (4 - 8 * i) ^ 2 * (2 * i) ^ 2 * 1 ^ 2 - (4 - 8 * i) ^ 3 * 1 ^ 4 = -512 * (4 * i)
    linear_combination (192 + 2816 * i - 2304 * i ^ 2) * hi
  · change (1 : F) * (-4 + -4) ^ 3 = -512 * 1
    ring

private theorem sampleKill {F : Type*} [Field F] {i : F}
    (hi : i * i = -1) (h2 : (2 : F) ≠ 0) :
    let E := short (4 - 8 * i)
    let v := ![2 * i, -4, 1]
    let w := E.toProjective.addXYZ (E.toProjective.dblXYZ v) (rotVec i v)
    E.toProjective.Nonsingular w ∧ toAffine E w = 0 := by
  dsimp only
  let E := short (4 - 8 * i)
  let Q : Fin 3 → F := ![-2 * i, 4 * i, 1]
  have hq : E.toProjective.Equation Q := by
    apply (Projective.equation_some _ _).mpr
    apply shortEquation.mpr
    linear_combination 8 * i * hi
  have hrot : rotVec i ![2 * i, -4, 1] = E.toProjective.neg Q := by
    funext j
    fin_cases j <;> simp [rotVec, E, Q, Projective.neg, Projective.negY, short] <;> ring
  have hz : E.toProjective.dblZ Q = (8 * i) ^ 3 := by
    simp [Projective.dblZ, Projective.negY, E, Q, short]
    ring
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have hu : IsUnit (((-512 : F) ^ 2) * -(E.toProjective.dblZ Q)) := by
    rw [hz, isUnit_iff_ne_zero]
    have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero _ h2
    have h512 : (512 : F) ≠ 0 := by rw [show (512 : F) = 2 ^ 9 by ring]; exact pow_ne_zero _ h2
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h512))
      (neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero h8 hi0)))
  rw [sampleDbl hi, hrot]
  change E.toProjective.Nonsingular (E.toProjective.addXYZ ((-512 : F) • Q) (E.toProjective.neg Q)) ∧ _
  have hh : E.toProjective.addXYZ ((-512 : F) • Q) (E.toProjective.neg Q) =
      (((-512 : F) ^ 2) * -(E.toProjective.dblZ Q)) • ![0, 1, 0] := by
    calc
      _ = E.toProjective.addXYZ ((-512 : F) • Q) ((1 : F) • E.toProjective.neg Q) := by simp
      _ = _ := by simp only [Projective.addXYZ_smul, Projective.addXYZ_neg hq, smul_smul, mul_one]
  change _ ∧ toAffine E (E.toProjective.addXYZ ((-512 : F) • Q) (E.toProjective.neg Q)) = 0
  rw [hh, Projective.nonsingular_smul _ hu, toAffine_smul _ hu, toAffine_zero]
  exact ⟨Projective.nonsingular_zero, rfl⟩

private theorem liftZero {L F : Type*} [Field L] [Field F] (f : L →+* F) (a : L) :
    toAffine (short (f a)) (f ∘ pointCoordinates (0 : (short a).toAffine.Point)) = 0 := by
  change toAffine (short (f a)) (f ∘ ![0, 1, 0]) = 0
  rw [Projective.comp_fin3, map_zero, map_one, toAffine_zero]

private theorem liftSome {L F : Type*} [Field L] [Field F] (f : L →+* F)
    (a x y : L) (hh : (short (f a)).toAffine.Nonsingular (f x) (f y)) :
    ∃ Q : (short a).toAffine.Point,
      toAffine (short (f a)) (f ∘ pointCoordinates Q) = Point.some (f x) (f y) hh := by
  have h : (short a).toAffine.Nonsingular x y := by
    apply (Affine.map_nonsingular (W := (short a).toAffine) f.injective x y).mp
    change ((short a).map f).toAffine.Nonsingular _ _
    simpa only [mapShort] using hh
  refine ⟨Point.some x y h, ?_⟩
  change toAffine (short (f a)) (f ∘ ![x, y, 1]) = _
  rw [Projective.comp_fin3, map_one, toAffine_some ((Projective.nonsingular_some _ _).mpr hh)]

private theorem liftWithCoords {L F : Type*} [Field L] [Field F]
    (f : L →+* F) {a : L} {b x y : F} (ha : f a = b)
    (h : (short b).toAffine.Nonsingular x y) (u v : L)
    (hx : f u = x) (hy : f v = y) :
    ∃ Q : (short a).toAffine.Point,
      toAffine (short b) (f ∘ pointCoordinates Q) = Point.some x y h := by
  subst b x y
  exact liftSome f a u v h

private theorem allLift {L F : Type*} [Field L] [Field F] [CharZero F] [DecidableEq F]
    (f : L →+* F) (i : L) (hi : f i * f i = -1) (P : (short (4 - 8 * f i)).toAffine.Point)
    (hk : P + P + rotate hi P = 0) :
    ∃ Q : (short (4 - 8 * i)).toAffine.Point,
      toAffine (short (4 - 8 * f i)) (f ∘ pointCoordinates Q) = P := by
  have ha : f (4 - 8 * i) = 4 - 8 * f i := by simp only [map_sub, map_mul, map_ofNat]
  cases P with
  | zero =>
    refine ⟨0, ?_⟩
    change toAffine (short (4 - 8 * f i)) (f ∘ ![0, 1, 0]) = 0
    rw [Projective.comp_fin3, map_zero, map_one, toAffine_zero]
  | some x y h =>
    rcases coordinateOfKilled hi h hk with ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩
    · exact liftWithCoords f ha h (2 * i) 4 (by rw [map_mul, map_ofNat, hx])
        (by rw [map_ofNat, hy])
    · exact liftWithCoords f ha h (2 * i) (-4) (by rw [map_mul, map_ofNat, hx])
        (by rw [map_neg, map_ofNat, hy])
    · exact liftWithCoords f ha h (-(2 * i)) (4 * i) (by rw [map_neg, map_mul, map_ofNat, hx])
        (by rw [map_mul, map_ofNat, hy])
    · exact liftWithCoords f ha h (-(2 * i)) (-(4 * i)) (by rw [map_neg, map_mul, map_ofNat, hx])
        (by rw [map_neg, map_mul, map_ofNat, hy])

private theorem closureOi : Subring.closure ({oi} : Set (𝓞 GU.{u})) = ⊤ := by
  apply top_unique
  intro z _
  have hz : z = (intEquivU z).re + oi * (intEquivU z).im := by
    apply intEquivU.injective
    rw [map_add, map_mul, map_intCast, map_intCast, RingEquiv.apply_symm_apply]
    exact Zsqrtd.decompose
  rw [hz]
  exact Subring.add_mem _ (intCast_mem _ _) (Subring.mul_mem _
    (Subring.subset_closure (Set.mem_singleton _)) (intCast_mem _ _))

private theorem sampleSpecializes {R F U : Type*} [CommRing R] [Field F] [Field U]
    [DecidableEq F] (f : R →+* F) (s : R →+* U) (i : R)
    (hif : f i * f i = -1) (his : s i * s i = -1) (h2 : (2 : U) ≠ 0) :
    SpecializesToZero f s (short (4 - 8 * f i)) (short (4 - 8 * s i))
      (fun P => P + P + rotate hif P) ![2 * s i, -4, 1] := by
  have hf : f (4 - 8 * i) = 4 - 8 * f i := by simp only [map_sub, map_mul, map_ofNat]
  have hs : s (4 - 8 * i) = 4 - 8 * s i := by simp only [map_sub, map_mul, map_ofNat]
  refine ⟨killChart (4 - 8 * i) i, ?_, ?_⟩
  · have he := killChartAgrees f (4 - 8 * i) i hif
    generalize f (4 - 8 * i) = b at he hf
    subst b
    exact he
  · rw [killChartEval, hs]
    exact sampleKill his h2

private noncomputable abbrev inc : GU.{v} →+* AlgebraicClosure GU.{w} :=
  (algebraMap GU.{w} (AlgebraicClosure GU.{w})).comp (algebraMap GU.{v} GU.{w})

private noncomputable abbrev gf : Oq.{v} →+* AlgebraicClosure GU.{w} :=
  inc.comp (genericMap qp.{v})

private noncomputable abbrev gg : Oq.{w} →+* AlgebraicClosure GU.{w} :=
  (algebraMap GU.{w} (AlgebraicClosure GU.{w})).comp (genericMap qp.{w})

private theorem rootImage {F : Type*} [Field F] (f : Oq.{u} →+* F) :
    f il * f il = -1 := by
  simpa only [map_mul, map_neg, map_one] using congrArg f il_sq

private theorem gf_il : gf.{v,w} il = inc.{v,w} gui.{v} := by
  change inc.{v,w} (genericMap qp.{v} il) = inc.{v,w} gui.{v}
  rw [generic_il]

private theorem gg_il : gg.{w} il = gf.{v,w} il := by
  rw [gf_il]
  change algebraMap GU.{w} (AlgebraicClosure GU.{w}) (genericMap qp.{w} il) = _
  rw [generic_il]
  rfl

private theorem gaussGenerator {F : Type*} [Field F] [DecidableEq F] {a i : F}
    (hi : i * i = -1) :
    let J := rotate (a := a) (show (-i) * (-i) = -1 by rwa [neg_mul_neg])
    let cm := (gaussAct J (rotateSq _)).comp intEquivU.{u}.toRingHom
    cm oi = J ∧ ∀ P, cm (2 - oi) P = P + P + rotate hi P := by
  dsimp only
  let J := rotate (a := a) (show (-i) * (-i) = -1 by rwa [neg_mul_neg])
  let cm := (gaussAct J (rotateSq _)).comp intEquivU.{u}.toRingHom
  have h : cm oi = J := by
    change gaussAct J (rotateSq _) (intEquivU.{u} oi.{u}) = J
    rw [RingEquiv.apply_symm_apply, gaussAct_i]
  refine ⟨h, fun P => ?_⟩
  change cm (2 - oi) P = _
  rw [map_sub, map_ofNat, h, show J = -rotate (a := a) hi from rotateMinus hi, sub_neg_eq_add]
  rw [show (2 : AddMonoid.End (short a).toAffine.Point) = 1 + 1 by norm_num]
  rfl

private theorem specializeWithImage {R F U : Type*} [CommRing R] [Field F] [Field U]
    [DecidableEq F] (f : R →+* F) (s : R →+* U) (i : R) {x : F}
    (he : f i = x) (hx : x * x = -1) (hs : s i * s i = -1) (h2 : (2 : U) ≠ 0) :
    SpecializesToZero f s (short (4 - 8 * x)) (short (4 - 8 * s i))
      (fun P => P + P + rotate hx P) ![2 * s i, -4, 1] := by
  subst x
  exact sampleSpecializes f s i hx hs h2

private theorem liftWithImage {L F : Type*} [Field L] [Field F] [CharZero F] [DecidableEq F]
    (f : L →+* F) (i : L) {x : F} (he : f i = x) (hx : x * x = -1)
    (P : (short (4 - 8 * x)).toAffine.Point) (hk : P + P + rotate hx P = 0) :
    ∃ Q : (short (4 - 8 * i)).toAffine.Point,
      toAffine (short (4 - 8 * x)) (f ∘ pointCoordinates Q) = P := by
  subst x
  exact allLift f i hx P hk

set_option maxHeartbeats 1400000 in
private theorem contradictSample
    (hh :
      letI : DecidableEq (AlgebraicClosure GU.{w}) := Classical.decEq _
      let E := short (4 - 8 * gf.{v,w} il)
      let Ebar := short (4 - 8 * rs.{v} il)
      ∀ (cm : 𝓞 GU.{u} →+* AddMonoid.End E.toAffine.Point),
        Function.Injective cm →
        (∃ generators : Set (𝓞 GU.{u}), Subring.closure generators = ⊤ ∧
          ∀ b ∈ generators, IsRegular E (cm b)) →
        (∀ P : E.toAffine.Point, (∀ b ∈ qp.{u}.asIdeal, cm b P = 0) →
          ∃ Q : (short (4 - 8 * genericMap qp.{v} il)).toAffine.Point,
            toAffine E (inc.{v,w} ∘ pointCoordinates Q) = P) →
        ∀ P : Ebar.toAffine.Point,
          (∃ generators : Set (𝓞 GU.{u}), Ideal.span generators = qp.{u}.asIdeal ∧
            ∀ b ∈ generators, SpecializesToZero gg.{w} rt.{w}
              E (short (4 - 8 * rt.{w} il)) (cm b) (rj.{v,w} ∘ pointCoordinates P)) →
          P = 0) : False := by
  classical
  let a : AlgebraicClosure GU.{w} := 4 - 8 * gf.{v,w} il
  let i : AlgebraicClosure GU.{w} := gf.{v,w} il
  have hi : i * i = -1 := rootImage gf.{v,w}
  have hj : (-i) * (-i) = -1 := by rwa [neg_mul_neg]
  let J := rotate (a := a) hj
  let cm := (gaussAct J (rotateSq hj)).comp intEquivU.{u}.toRingHom
  have hm : cm oi = J ∧ (∀ P, cm (2 - oi) P = P + P + rotate hi P) :=
    gaussGenerator.{u,w} (a := a) hi
  have ha : a ≠ 0 := by
    have hhf := (unitA.map gf.{v,w}).ne_zero
    simpa only [a, map_sub, map_mul, map_ofNat] using hhf
  letI : CharZero (AddMonoid.End (short a).toAffine.Point) := endCharZero ha
  have hc : Function.Injective cm := (gaussActInj J (rotateSq hj)).comp intEquivU.injective
  have hreg : ∃ generators : Set (𝓞 GU.{u}), Subring.closure generators = ⊤ ∧
      ∀ b ∈ generators, IsRegular (short a) (cm b) := by
    refine ⟨{oi}, closureOi, ?_⟩
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    rw [hb, hm.1]
    exact rotateRegular hj
  have hlift : ∀ P : (short a).toAffine.Point, (∀ b ∈ qp.{u}.asIdeal, cm b P = 0) →
      ∃ Q : (short (4 - 8 * genericMap qp.{v} il)).toAffine.Point,
        toAffine (short a) (inc.{v,w} ∘ pointCoordinates Q) = P := by
    intro P hP
    have hb : 2 - oi ∈ qp.{u}.asIdeal := by
      rw [qSpan]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hk := hP (2 - oi) hb
    rw [hm.2] at hk
    exact liftWithImage inc.{v,w} (genericMap qp.{v} il) rfl hi P hk
  have h2 : (2 : IsLocalRing.ResidueField Oq.{v}) ≠ 0 := by
    simpa only [map_ofNat] using (unitTwo.map rs.{v}).ne_zero
  let P : (short (4 - 8 * rs.{v} il)).toAffine.Point :=
    Point.some _ _ (sampleNonsingular (rootImage rs.{v}) h2)
  have hp : P ≠ 0 := Point.some_ne_zero _
  apply hp
  apply hh cm hc hreg hlift P
  refine ⟨{2 - oi}, qSpan.symm, ?_⟩
  intro b hb
  rw [Set.mem_singleton_iff] at hb
  subst b
  have hcoord : rj.{v,w} ∘ pointCoordinates P = ![2 * rt.{w} il, -4, 1] := by
    change rj.{v,w} ∘ ![2 * rs.{v} il, -4, 1] = _
    rw [Projective.comp_fin3, map_mul, map_ofNat, map_neg, map_ofNat, map_one, residue_il]
  have hfun : (cm (2 - oi) : (short a).toAffine.Point → (short a).toAffine.Point) =
      (fun P => P + P + rotate hi P) := funext hm.2
  rw [hcoord, hfun]
  exact specializeWithImage gg.{w} rt.{w} il gg_il hi (rootImage rt.{w}) (by
    simpa only [map_ofNat] using (unitTwo.map rt.{w}).ne_zero)

private theorem modelMap {F : Type*} [Field F] (f : Oq.{u} →+* F) :
    modl.map f = short (4 - 8 * f il) := by
  rw [modl, mapShort, map_sub, map_mul, map_ofNat, map_ofNat]

set_option maxHeartbeats 1400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241779.main) := by
  intro bad
  have h := bad GU GU GU guDim qp qp qAbove qp qHr modl
  dsimp only at h
  repeat rw [modelMap] at h
  simp only [RingHom.comp_apply, residue_il] at h
  exact contradictSample h
