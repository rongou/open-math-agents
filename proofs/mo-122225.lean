import OMAStatements.S_mo_122225
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_122225.Pf

open PowerSeries

variable {R : Type}

theorem mul_zero' (r : CommRingData R) (a : R) : r.mul a r.zero = r.zero := by
  have h1 : r.mul a r.zero = r.add (r.mul a r.zero) (r.mul a r.zero) := by
    rw [← r.left_distrib, r.zero_add]
  have h2 : ∀ x : R, x = r.add x x → x = r.zero := by
    intro x hx
    have : r.add (r.neg x) x = r.add (r.neg x) (r.add x x) := by rw [← hx]
    rw [← r.add_assoc, r.add_left_neg, r.zero_add] at this
    exact this.symm
  exact h2 _ h1

/-- the commutative ring structure induced by the data -/
def CR (r : CommRingData R) : CommRing R where
  zero := r.zero
  one := r.one
  add := r.add
  neg := r.neg
  mul := r.mul
  sub := fun a b => r.add a (r.neg b)
  add_assoc := r.add_assoc
  zero_add := r.zero_add
  add_zero := fun a => by
    change r.add a r.zero = a
    rw [r.add_comm, r.zero_add]
  add_comm := r.add_comm
  neg_add_cancel := r.add_left_neg
  mul_assoc := r.mul_assoc
  one_mul := r.one_mul
  mul_one := fun a => by
    change r.mul a r.one = a
    rw [r.mul_comm, r.one_mul]
  zero_mul := fun a => by
    change r.mul r.zero a = r.zero
    rw [r.mul_comm, mul_zero']
  mul_zero := mul_zero' r
  left_distrib := r.left_distrib
  right_distrib := fun a b c => by
    change r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c)
    rw [r.mul_comm, r.left_distrib, r.mul_comm c a, r.mul_comm c b]
  mul_comm := r.mul_comm
  nsmul := @nsmulRec R ⟨r.zero⟩ ⟨r.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec R ⟨r.zero⟩ ⟨r.add⟩ ⟨r.neg⟩ (@nsmulRec R ⟨r.zero⟩ ⟨r.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

theorem pow_eq (r : CommRingData R) (x : R) (n : ℕ) :
    r.pow x n = (letI := CR r; x ^ n) := by
  letI := CR r
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change r.mul x (r.pow x n) = x * x ^ n
    rw [ih]; rfl

theorem natSum_eq (r : CommRingData R) (n : ℕ) (f : ℕ → R) :
    natSum r n f = (letI := CR r; ∑ i ∈ Finset.range n, f i) := by
  letI := CR r
  induction n with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change r.add (natSum r n f) (f n) = _
    rw [ih]; rfl


theorem part1 :
    (∀ d : Int,
      h1Line d = h0Line (-2 - d) ∧
      (h0Line d : Int) - (h1Line d : Int) = d + 1) ∧
    (∀ g : Nat,
      (cy3NormalDeg g = -2 ↔ g = 0) ∧
      (g ≥ 1 → cy3NormalDeg g ≥ 0)) ∧
    (∀ a b : Int, a + b = -2 →
      h0Split a b = h1Split a b ∧
      (h0Split a b = 0 ↔ a = -1 ∧ b = -1) ∧
      (a ≥ 0 → h0Split a b = (a + 1).toNat ∧ h1Split a b = (a + 1).toNat)) ∧
    (h0Split 0 (-2) = 1 ∧ h1Split 0 (-2) = 1 ∧
     h0Split 1 (-3) = 2 ∧ h1Split 1 (-3) = 2) := by
  refine ⟨fun d => ?_, fun g => ?_, fun a b h => ?_, ?_⟩
  · unfold h1Line h0Line
    constructor <;> split_ifs <;> omega
  · unfold cy3NormalDeg
    constructor
    · constructor <;> intro <;> omega
    · intro; omega
  · unfold h0Split h1Split h0Line h1Line
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> constructor <;> intro <;> omega
    · intro ha; split_ifs <;> constructor <;> omega
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem part2 : ∀ (R : Type) (r : CommRingData R) (k : Nat), k ≥ 1 →
      (∀ p : ChartPoint R,
        let q := piPlus0 r k p
        OnPagodaHypersurface r k q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ p : ChartPoint R,
        let q := piPlusInf r k p
        OnPagodaHypersurface r k q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ p : ChartPoint R,
        let q := piMinus0 r k p
        OnPagodaHypersurface r k q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ p : ChartPoint R,
        let q := piMinusInf r k p
        OnPagodaHypersurface r k q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ (p : ChartPoint R) (t : R), r.mul p.c1 t = r.one →
        transPlusInfTo0 r k p.c1 (transPlus0ToInf r k t p) = p ∧
        piPlusInf r k (transPlus0ToInf r k t p) = piPlus0 r k p ∧
        transMinusInfTo0 r k p.c1 (transMinus0ToInf r k t p) = p ∧
        piMinusInf r k (transMinus0ToInf r k t p) = piMinus0 r k p) ∧
      (∀ (q : ChartPoint R) (s : R), r.mul s q.c1 = r.one →
        transPlus0ToInf r k q.c1 (transPlusInfTo0 r k s q) = q ∧
        transMinus0ToInf r k q.c1 (transMinusInfTo0 r k s q) = q) ∧
      (∀ p : ChartPoint R,
        (piPlus0 r k p = (r.zero, r.zero, r.zero, r.zero) ↔ p.c2 = r.zero ∧ p.c3 = r.zero) ∧
        (piPlusInf r k p = (r.zero, r.zero, r.zero, r.zero) ↔ p.c2 = r.zero ∧ p.c3 = r.zero) ∧
        (piMinus0 r k p = (r.zero, r.zero, r.zero, r.zero) ↔ p.c2 = r.zero ∧ p.c3 = r.zero) ∧
        (piMinusInf r k p = (r.zero, r.zero, r.zero, r.zero) ↔ p.c2 = r.zero ∧ p.c3 = r.zero)) ∧
      (∀ u v z w uInv : R, OnPagodaHypersurface r k u v z w → r.mul u uInv = r.one →
        (∃ p : ChartPoint R, piPlus0 r k p = (u, v, z, w) ∧
          ∀ p' : ChartPoint R, piPlus0 r k p' = (u, v, z, w) → p' = p) ∧
        (∃ q : ChartPoint R, piMinus0 r k q = (u, v, z, w) ∧
          ∀ q' : ChartPoint R, piMinus0 r k q' = (u, v, z, w) → q' = q)) ∧
      (∀ u v z w vInv : R, OnPagodaHypersurface r k u v z w → r.mul v vInv = r.one →
        ∃ q : ChartPoint R, piPlusInf r k q = (u, v, z, w) ∧
          ∀ q' : ChartPoint R, piPlusInf r k q' = (u, v, z, w) → q' = q) ∧
      (∀ (p : ChartPoint R) (uInv : R), r.mul p.c2 uInv = r.one →
        piMinus0 r k (flopMap0 r k uInv p) = piPlus0 r k p ∧
        flopMap0Inv r k uInv (flopMap0 r k uInv p) = p ∧
        flopMap0 r k uInv (flopMap0Inv r k uInv p) = p) := by
  intro R r k hk
  letI := CR r
  have e1 : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have e3 : ∀ a b : R, r.sub a b = a - b := fun _ _ => rfl
  have e5 : r.zero = 0 := rfl
  have e6 : r.one = 1 := rfl
  have e7 : ∀ (x : R) n, r.pow x n = x ^ n := pow_eq r
  have hk0 : k ≠ 0 := by omega
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p t h => ?_, fun q s h => ?_,
    fun p => ?_, fun u v z w uInv h hu => ?_, fun u v z w vInv h hv => ?_, fun p uInv h => ?_⟩
  · simp only [OnPagodaHypersurface, piPlus0, e1, e2, e7]; ring
  · simp only [OnPagodaHypersurface, piPlusInf, e1, e2, e3, e7]; ring
  · simp only [OnPagodaHypersurface, piMinus0, e1, e2, e3, e7]; ring
  · simp only [OnPagodaHypersurface, piMinusInf, e1, e2, e7]; ring
  · obtain ⟨s, u, w⟩ := p
    simp only [e2, e6] at h
    simp only [transPlusInfTo0, transPlus0ToInf, transMinusInfTo0, transMinus0ToInf, piPlusInf,
      piPlus0, piMinusInf, piMinus0, e1, e2, e3, e7, ChartPoint.mk.injEq, Prod.mk.injEq,
      true_and, and_true]
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination (s * t + 1) * u * h + t * w ^ k * h
    · linear_combination (s * t + 1) * u * h + t * w ^ k * h
    · linear_combination s * u * h + w ^ k * h
    · linear_combination (s * t + 1) * u * h - t * w ^ k * h
    · linear_combination (s * t + 1) * u * h - t * w ^ k * h
    · linear_combination s * u * h - w ^ k * h
  · obtain ⟨t, v, w⟩ := q
    simp only [e2, e6] at h
    simp only [transPlusInfTo0, transPlus0ToInf, transMinusInfTo0, transMinus0ToInf,
      e1, e2, e3, e7, ChartPoint.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · linear_combination (s * t + 1) * v * h - s * w ^ k * h
    · linear_combination (s * t + 1) * v * h + s * w ^ k * h
  · obtain ⟨s, u, w⟩ := p
    simp only [piPlus0, piPlusInf, piMinus0, piMinusInf, e1, e2, e3, e5, e7, Prod.mk.injEq]
    refine ⟨⟨fun h => ⟨h.1, h.2.2.2⟩, ?_⟩, ⟨fun h => ⟨h.2.1, h.2.2.2⟩, ?_⟩,
      ⟨fun h => ⟨h.1, h.2.2.2⟩, ?_⟩, ⟨fun h => ⟨h.2.1, h.2.2.2⟩, ?_⟩⟩ <;>
    · rintro ⟨rfl, rfl⟩
      simp [zero_pow hk0]
  · simp only [OnPagodaHypersurface, e1, e2, e7] at h
    simp only [e2, e6] at hu
    refine ⟨⟨⟨z * uInv, u, w⟩, ?_, ?_⟩, ⟨⟨(z + w ^ k) * uInv, u, w⟩, ?_, ?_⟩⟩
    · simp only [piPlus0, e1, e2, e7, Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · linear_combination (z ^ 2 * uInv + v) * hu - uInv * h
      · linear_combination z * hu
    · rintro ⟨s', u', w'⟩ hp
      simp only [piPlus0, e1, e2, e7, Prod.mk.injEq] at hp
      obtain ⟨rfl, -, e3', rfl⟩ := hp
      simp only [ChartPoint.mk.injEq, and_true]
      linear_combination uInv * e3' - s' * hu
    · simp only [piMinus0, e1, e2, e3, e7, Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · linear_combination (v + (z + w ^ k) * uInv * (z + w ^ k)) * hu - uInv * h
      · linear_combination (z + w ^ k) * hu
    · rintro ⟨s', u', w'⟩ hp
      simp only [piMinus0, e1, e2, e3, e7, Prod.mk.injEq] at hp
      obtain ⟨rfl, -, e3', rfl⟩ := hp
      simp only [ChartPoint.mk.injEq, and_true]
      linear_combination uInv * e3' - s' * hu
  · simp only [OnPagodaHypersurface, e1, e2, e7] at h
    simp only [e2, e6] at hv
    refine ⟨⟨(z + w ^ k) * vInv, v, w⟩, ?_, ?_⟩
    · simp only [piPlusInf, e1, e2, e3, e7, Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · linear_combination (u + (z + w ^ k) * vInv * (z + w ^ k)) * hv - vInv * h
      · linear_combination (z + w ^ k) * hv
    · rintro ⟨t', v', w'⟩ hp
      simp only [piPlusInf, e1, e2, e3, e7, Prod.mk.injEq] at hp
      obtain ⟨-, rfl, e3', rfl⟩ := hp
      simp only [ChartPoint.mk.injEq, and_true]
      linear_combination vInv * e3' - t' * hv
  · obtain ⟨s, u, w⟩ := p
    simp only [e2, e6] at h
    simp only [piMinus0, piPlus0, flopMap0, flopMap0Inv, e1, e2, e3, e7, Prod.mk.injEq,
      ChartPoint.mk.injEq, true_and, and_true]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination (2 * s * w ^ k + w ^ k * uInv * w ^ k) * h
    · linear_combination w ^ k * h
    · ring
    · ring


theorem mk_inj (r : CommRingData R) (f g : ℕ → R)
    (h : (letI := CR r; PowerSeries.mk f) = (letI := CR r; PowerSeries.mk g)) : f = g := by
  letI := CR r
  funext n
  have := congrArg (coeff n) h
  simpa using this

theorem mk_mul (r : CommRingData R) (f g : ℕ → R) :
    (letI := CR r; PowerSeries.mk (polyMul r f g)) =
      (letI := CR r; PowerSeries.mk f * PowerSeries.mk g) := by
  letI := CR r
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold polyMul
  rw [natSum_eq]
  simp only [coeff_mk]
  rfl

theorem mk_add (r : CommRingData R) (f g : ℕ → R) :
    (letI := CR r; PowerSeries.mk (polyAdd r f g)) =
      (letI := CR r; PowerSeries.mk f + PowerSeries.mk g) := by
  letI := CR r
  ext n
  simp only [coeff_mk, map_add]
  rfl

theorem mk_one (r : CommRingData R) :
    (letI := CR r; PowerSeries.mk (polyOne r)) = (letI := CR r; 1) := by
  letI := CR r
  ext n
  rw [coeff_mk, coeff_one]
  cases n <;> rfl

theorem mk_zero (r : CommRingData R) :
    (letI := CR r; PowerSeries.mk (polyZero r)) = (letI := CR r; 0) := by
  letI := CR r
  ext n
  rw [coeff_mk, map_zero]
  rfl

theorem mk_pow (r : CommRingData R) (f : ℕ → R) (n : ℕ) :
    (letI := CR r; PowerSeries.mk (polyPow r f n)) = (letI := CR r; PowerSeries.mk f ^ n) := by
  letI := CR r
  induction n with
  | zero => rw [pow_zero]; exact mk_one r
  | succ n ih =>
    rw [pow_succ']
    change PowerSeries.mk (polyMul r f (polyPow r f n)) = _
    rw [mk_mul, ih]

theorem mk_const (r : CommRingData R) (c : R) :
    (letI := CR r; PowerSeries.mk (constPoly r c)) = (letI := CR r; PowerSeries.C c) := by
  letI := CR r
  ext n
  rw [coeff_mk, coeff_C]
  cases n <;> rfl

/-- the variable -/
def Xs (r : CommRingData R) : ℕ → R := fun n => if n = 1 then r.one else r.zero

/-- minus the variable -/
def NXs (r : CommRingData R) : ℕ → R := fun n => if n = 1 then r.neg r.one else r.zero

theorem mk_X (r : CommRingData R) :
    (letI := CR r; PowerSeries.mk (Xs r)) = (letI := CR r; PowerSeries.X) := by
  letI := CR r
  ext n
  rw [coeff_mk, coeff_X]
  rfl

theorem mk_NX (r : CommRingData R) :
    (letI := CR r; PowerSeries.mk (NXs r)) = (letI := CR r; -PowerSeries.X) := by
  letI := CR r
  ext n
  rw [coeff_mk, map_neg, coeff_X]
  unfold NXs
  split_ifs
  · rfl
  · exact neg_zero.symm

theorem mk_negone (r : CommRingData R) :
    (letI := CR r; PowerSeries.mk (constPoly r (r.neg r.one))) = (letI := CR r; -1) := by
  letI := CR r
  rw [mk_const]
  change PowerSeries.C (-1 : R) = -1
  simp

theorem constPoly_eq (r : CommRingData R) (c : R) (n : ℕ) :
    constPoly r c n = if n = 0 then c else r.zero := by
  cases n <;> rfl

theorem polyOne_eq (r : CommRingData R) : polyOne r = constPoly r r.one := by
  funext n; cases n <;> rfl

theorem part3 : ∀ (R : Type) (r : CommRingData R),
      PagodaNormalEquivAtiyah r 1 ∧
      (r.one ≠ r.zero → ∀ k : Nat, k ≥ 2 → ¬ PagodaNormalEquivAtiyah r k) := by
  intro R r
  letI := CR r
  have e1 : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have e3 : ∀ a : R, r.neg a = -a := fun _ => rfl
  have e5 : r.zero = 0 := rfl
  have e6 : r.one = 1 := rfl
  refine ⟨?_, ?_⟩
  · refine ⟨⟨polyZero r, constPoly r (r.neg r.one), polyOne r, Xs r⟩,
      ⟨polyOne r, polyZero r, Xs r, polyOne r⟩, ?_, ?_, ?_⟩
    · refine ⟨⟨Xs r, polyOne r, constPoly r (r.neg r.one), polyZero r⟩, ?_, ?_⟩ <;>
      · simp only [mat2PolyMul, mat2PolyOne, Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · apply mk_inj r
          simp only [mk_add, mk_mul, mk_one, mk_zero, mk_X, mk_negone]
          ring
    · refine ⟨⟨polyOne r, polyZero r, NXs r, polyOne r⟩, ?_, ?_⟩ <;>
      · simp only [mat2PolyMul, mat2PolyOne, Mat2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · apply mk_inj r
          simp only [mk_add, mk_mul, mk_one, mk_zero, mk_X, mk_NX]
          ring
    · intro m
      simp only [if_true, coeffPos, coeffNeg, polyOne_eq, constPoly_eq, polyZero, Xs, e1, e3,
        e5, e6]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> (try omega) <;> simp
  · intro hne k hk ⟨P0, Q, ⟨B, hPB, _⟩, _, h⟩
    have hk1 : k ≠ 1 := by omega
    have z1 : P0.a11 = polyZero r := by
      funext n
      have := (h ((n : ℤ) + 2)).1
      rw [if_neg hk1] at this
      unfold coeffPos coeffNeg at this
      rw [if_pos (by omega), if_neg (by omega), show ((n : ℤ) + 2 - 2).toNat = n by omega] at this
      exact this
    have z2 : P0.a12 = polyZero r := by
      funext n
      have := (h ((n : ℤ) + 2)).2.1
      rw [if_neg hk1] at this
      unfold coeffPos coeffNeg at this
      rw [if_pos (by omega), if_neg (by omega), show ((n : ℤ) + 2 - 2).toNat = n by omega] at this
      exact this
    have := congrArg PowerSeries.mk (congrArg Mat2.a11 hPB)
    simp only [mat2PolyMul, mat2PolyOne, z1, z2] at this
    rw [mk_add, mk_mul, mk_mul, mk_zero, mk_one] at this
    have h0 := congrArg (coeff 0) this
    simp at h0
    exact hne (by rw [e6, e5]; exact h0.symm)


theorem classify (r : CommRingData R) (k : ℕ) (hk : k ≥ 1) (sec : PagodaSection r k) :
    sec.u = polyZero r ∧ sec.v = polyZero r ∧
    sec.w = constPoly r (sec.w 0) ∧ sec.wTilde = constPoly r (sec.w 0) ∧
    r.pow (sec.w 0) k = r.zero := by
  letI := CR r
  have e1 : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have e5 : r.zero = 0 := rfl
  have hw : ∀ n : ℕ, sec.w (n + 1) = r.zero := fun n => by
    have := sec.w_match ((n : ℤ) + 1)
    unfold coeffPos coeffNeg at this
    rw [if_pos (by omega), if_neg (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega] at this
    exact this
  have hwt : ∀ n : ℕ, sec.wTilde (n + 1) = r.zero := fun n => by
    have := sec.w_match (-((n : ℤ) + 1))
    unfold coeffPos coeffNeg at this
    rw [if_neg (by omega), if_pos (by omega), show (-(-((n : ℤ) + 1))).toNat = n + 1 by omega]
      at this
    exact this.symm
  have hw0 : sec.wTilde 0 = sec.w 0 := by
    have := sec.w_match 0
    unfold coeffPos coeffNeg at this
    rw [if_pos (by omega), if_pos (by omega)] at this
    exact this.symm
  set w0 := sec.w 0 with hw0def
  have hwc : sec.w = constPoly r w0 := by
    funext n
    cases n with
    | zero => rfl
    | succ n => rw [hw]; rfl
  have hwtc : sec.wTilde = constPoly r w0 := by
    funext n
    cases n with
    | zero => exact hw0
    | succ n => rw [hwt]; rfl
  have hP : ∀ j, polyPow r sec.w k j = if j = 0 then w0 ^ k else 0 := by
    intro j
    have := congrArg (coeff j) (mk_pow r sec.w k)
    rw [coeff_mk] at this
    rw [this, hwc, mk_const, ← map_pow, coeff_C]
  have hvm := sec.v_match
  refine ⟨?_, ?_, hwc, hwtc, ?_⟩
  · funext n
    have := hvm ((n : ℤ) + 2)
    unfold coeffPos coeffNeg at this
    rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), hP,
      show ((n : ℤ) + 2 - 2).toNat = n by omega, show ((n : ℤ) + 2 - 1).toNat = n + 1 by omega,
      if_neg (by omega), e1, e5, add_zero] at this
    exact this.symm
  · funext n
    have := hvm (-(n : ℤ))
    unfold coeffPos coeffNeg at this
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
      show (-(-(n : ℤ))).toNat = n by omega, e1, e5, add_zero] at this
    exact this
  · have := hvm 1
    unfold coeffPos coeffNeg at this
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hP,
      show ((1 : ℤ) - 1).toNat = 0 by omega, if_pos rfl, e1, e5, zero_add] at this
    rw [pow_eq]
    exact this.symm

theorem exists_sec (r : CommRingData R) (k : ℕ) (w0 : R) (h : r.pow w0 k = r.zero) :
    ∃ sec : PagodaSection r k, sec.w 0 = w0 := by
  letI := CR r
  have e1 : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have e5 : r.zero = 0 := rfl
  have hP : polyPow r (constPoly r w0) k = polyZero r := by
    apply mk_inj r
    rw [mk_pow, mk_const, mk_zero, ← map_pow, ← pow_eq, h]
    exact map_zero _
  refine ⟨⟨polyZero r, polyZero r, constPoly r w0, constPoly r w0, ?_, ?_⟩, rfl⟩
  · intro m
    unfold coeffPos coeffNeg
    simp only [constPoly_eq]
    split_ifs <;> first | rfl | omega
  · intro m
    unfold coeffPos coeffNeg
    rw [hP]
    simp only [polyZero, ite_self, e1, e5, add_zero]

theorem part4a : ∀ (R : Type) (r : CommRingData R) (k : Nat), k ≥ 1 →
      (∀ sec : PagodaSection r k,
        sec.u = polyZero r ∧ sec.v = polyZero r ∧
        sec.w = constPoly r (sec.w 0) ∧ sec.wTilde = constPoly r (sec.w 0) ∧
        r.pow (sec.w 0) k = r.zero) ∧
      (∀ w0 : R, r.pow w0 k = r.zero →
        ∃ sec : PagodaSection r k, sec.w 0 = w0) ∧
      (r.IsReduced → ∀ sec : PagodaSection r k,
        sec.u = polyZero r ∧ sec.v = polyZero r ∧
        sec.w = polyZero r ∧ sec.wTilde = polyZero r) := by
  intro R r k hk
  refine ⟨classify r k hk, fun w0 h => exists_sec r k w0 h, fun hred sec => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := classify r k hk sec
  have h0 : sec.w 0 = r.zero := hred _ k hk h5
  have hc : constPoly r r.zero = polyZero r := by funext n; cases n <;> rfl
  rw [h0, hc] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- embedding of truncated polynomials -/
def Φ (r : CommRingData R) (m : ℕ) (f : Fin m → R) : ℕ → R :=
  fun n => if h : n < m then f ⟨n, h⟩ else r.zero

/-- agreement below degree m -/
def Eqv (r : CommRingData R) (m : ℕ) (P Q : PowerSeries R) : Prop :=
  letI := CR r; ∀ i < m, coeff i P = coeff i Q

theorem Eqv_mul (r : CommRingData R) (m : ℕ) (P P' Q Q' : PowerSeries R)
    (h1 : Eqv r m P P') (h2 : Eqv r m Q Q') :
    Eqv r m (letI := CR r; P * Q) (letI := CR r; P' * Q') := by
  letI := CR r
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

theorem coeff_Φ (r : CommRingData R) (m : ℕ) (f : Fin m → R) (i : ℕ) (hi : i < m) :
    (letI := CR r; coeff i (PowerSeries.mk (Φ r m f))) = f ⟨i, hi⟩ := by
  letI := CR r
  rw [coeff_mk]
  unfold Φ
  rw [dif_pos hi]

theorem Φ_inj (r : CommRingData R) (m : ℕ) (f g : Fin m → R)
    (h : Eqv r m (letI := CR r; PowerSeries.mk (Φ r m f))
      (letI := CR r; PowerSeries.mk (Φ r m g))) : f = g := by
  funext ⟨i, hi⟩
  have := h i hi
  rwa [coeff_Φ, coeff_Φ] at this

theorem Φ_mul (r : CommRingData R) (m : ℕ) (f g : Fin m → R) :
    Eqv r m (letI := CR r; PowerSeries.mk (Φ r m (truncMul r m f g)))
      (letI := CR r; PowerSeries.mk (Φ r m f) * PowerSeries.mk (Φ r m g)) := by
  letI := CR r
  intro i hi
  rw [coeff_Φ r m _ i hi, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold truncMul
  rw [natSum_eq]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  simp only [Fin.val_mk] at hj
  rw [dif_pos (by omega), coeff_Φ r m f j (by omega),
    coeff_Φ r m g (i - j) (by omega)]
  rfl

theorem Φ_add (r : CommRingData R) (m : ℕ) (f g : Fin m → R) :
    (letI := CR r; PowerSeries.mk (Φ r m (truncAdd r m f g))) =
      (letI := CR r; PowerSeries.mk (Φ r m f) + PowerSeries.mk (Φ r m g)) := by
  letI := CR r
  ext n
  rw [map_add, coeff_mk, coeff_mk, coeff_mk]
  unfold Φ truncAdd
  split_ifs
  · rfl
  · exact (add_zero (0 : R)).symm

theorem Φ_one (r : CommRingData R) (m : ℕ) :
    Eqv r m (letI := CR r; PowerSeries.mk (Φ r m (truncOne r m))) (letI := CR r; 1) := by
  letI := CR r
  intro i hi
  rw [coeff_Φ r m _ i hi, coeff_one]
  rfl

theorem Φ_zero (r : CommRingData R) (m : ℕ) :
    (letI := CR r; PowerSeries.mk (Φ r m (truncZero r m))) = (letI := CR r; 0) := by
  letI := CR r
  ext n
  rw [coeff_mk, map_zero]
  unfold Φ truncZero
  split_ifs <;> rfl

theorem Eqv_trans (r : CommRingData R) (m : ℕ) {P Q T : PowerSeries R}
    (h1 : Eqv r m P Q) (h2 : Eqv r m Q T) : Eqv r m P T :=
  fun i hi => (h1 i hi).trans (h2 i hi)

theorem Eqv_refl (r : CommRingData R) (m : ℕ) (P : PowerSeries R) : Eqv r m P P :=
  fun _ _ => rfl

theorem Eqv_symm (r : CommRingData R) (m : ℕ) {P Q : PowerSeries R}
    (h1 : Eqv r m P Q) : Eqv r m Q P :=
  fun i hi => (h1 i hi).symm

/-- the truncated polynomial ring -/
def TR (r : CommRingData R) (m : ℕ) : CommRingData (Fin m → R) where
  zero := truncZero r m
  one := truncOne r m
  add := truncAdd r m
  neg := truncNeg r m
  mul := truncMul r m
  add_assoc := fun a b c => funext fun i => r.add_assoc _ _ _
  add_comm := fun a b => funext fun i => r.add_comm _ _
  zero_add := fun a => funext fun i => r.zero_add _
  add_left_neg := fun a => funext fun i => r.add_left_neg _
  mul_assoc := fun a b c => by
    letI := CR r
    apply Φ_inj r m
    refine Eqv_trans r m (Φ_mul r m _ _) ?_
    refine Eqv_trans r m (Eqv_mul r m _ _ _ _ (Φ_mul r m a b) (Eqv_refl r m _)) ?_
    refine Eqv_symm r m (Eqv_trans r m (Φ_mul r m _ _) ?_)
    refine Eqv_trans r m (Eqv_mul r m _ _ _ _ (Eqv_refl r m _) (Φ_mul r m b c)) ?_
    rw [mul_assoc]
    exact Eqv_refl r m _
  mul_comm := fun a b => by
    letI := CR r
    apply Φ_inj r m
    refine Eqv_trans r m (Φ_mul r m _ _) ?_
    refine Eqv_symm r m (Eqv_trans r m (Φ_mul r m _ _) ?_)
    rw [mul_comm]
    exact Eqv_refl r m _
  one_mul := fun a => by
    letI := CR r
    apply Φ_inj r m
    refine Eqv_trans r m (Φ_mul r m _ _) ?_
    refine Eqv_trans r m (Eqv_mul r m _ _ _ _ (Φ_one r m) (Eqv_refl r m _)) ?_
    rw [one_mul]
    exact Eqv_refl r m _
  left_distrib := fun a b c => by
    letI := CR r
    apply Φ_inj r m
    refine Eqv_trans r m (Φ_mul r m _ _) ?_
    rw [Φ_add, Φ_add, mul_add]
    intro i hi
    rw [map_add, map_add, Φ_mul r m a b i hi, Φ_mul r m a c i hi]

theorem tr_pow (r : CommRingData R) (m : ℕ) (tr : CommRingData (Fin m → R))
    (htr : IsTruncPolyRing r m tr) (x : Fin m → R) (n : ℕ) :
    Eqv r m (letI := CR r; PowerSeries.mk (Φ r m (tr.pow x n)))
      (letI := CR r; PowerSeries.mk (Φ r m x) ^ n) := by
  letI := CR r
  induction n with
  | zero =>
    rw [pow_zero]
    change Eqv r m (PowerSeries.mk (Φ r m tr.one)) 1
    rw [htr.2.1]
    exact Φ_one r m
  | succ n ih =>
    rw [pow_succ']
    change Eqv r m (PowerSeries.mk (Φ r m (tr.mul x (tr.pow x n)))) _
    rw [htr.2.2.2.2]
    exact Eqv_trans r m (Φ_mul r m _ _) (Eqv_mul r m _ _ _ _ (Eqv_refl r m _) ih)


theorem part4c : ∀ (R : Type) (r : CommRingData R),
      (∀ m : Nat, ∃ tr : CommRingData (Fin m → R), IsTruncPolyRing r m tr) ∧
      (r.one ≠ r.zero →
        (∀ tr2 : CommRingData (Fin 2 → R), IsTruncPolyRing r 2 tr2 →
          ∀ sec : PagodaSection tr2 1, sec.w 0 = tr2.zero) ∧
        (∀ (k : Nat) (hk : k ≥ 2),
          (∀ tr2 : CommRingData (Fin 2 → R), IsTruncPolyRing r 2 tr2 →
            ∃ sec : PagodaSection tr2 k, sec.w 0 = truncEps r 2 ∧ sec.w 0 ≠ tr2.zero) ∧
          (∀ trk : CommRingData (Fin (k + 1) → R), IsTruncPolyRing r (k + 1) trk →
            ¬ ∃ sec : PagodaSection trk k,
              (sec.w 0) ⟨0, Nat.zero_lt_succ k⟩ = r.zero ∧
              (sec.w 0) ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
                (Nat.le_trans (Nat.le_succ 1) hk))⟩ = r.one))) := by
  intro R r
  letI := CR r
  refine ⟨fun m => ⟨TR r m, rfl, rfl, rfl, rfl, rfl⟩, fun hne => ⟨?_, fun k hk => ⟨?_, ?_⟩⟩⟩
  · intro tr2 _ sec
    have := (classify tr2 1 le_rfl sec).2.2.2.2
    rw [show tr2.pow (sec.w 0) 1 = sec.w 0 from by
      change tr2.mul _ tr2.one = _
      rw [tr2.mul_comm, tr2.one_mul]] at this
    exact this
  · intro tr2 htr
    have hX : PowerSeries.mk (Φ r 2 (truncEps r 2)) = PowerSeries.X := by
      ext n
      rw [coeff_mk, coeff_X]
      simp only [Φ, truncEps]
      split_ifs <;> first | rfl | omega
    have hp : tr2.pow (truncEps r 2) k = tr2.zero := by
      rw [htr.1]
      apply Φ_inj r 2
      refine Eqv_trans r 2 (tr_pow r 2 tr2 htr _ k) ?_
      rw [Φ_zero, hX]
      intro i hi
      rw [coeff_X_pow, map_zero, if_neg (by omega)]
    obtain ⟨sec, hs⟩ := exists_sec tr2 k _ hp
    refine ⟨sec, hs, ?_⟩
    rw [hs, htr.1]
    intro h
    have := congrFun h 1
    exact hne this
  · intro trk htr ⟨sec, h0, h1⟩
    have hz := (classify trk k (by omega) sec).2.2.2.2
    have E := tr_pow r (k + 1) trk htr (sec.w 0) k
    rw [hz, htr.1, Φ_zero] at E
    have E' := E k (by omega)
    obtain ⟨Q, hQ⟩ := (PowerSeries.X_dvd_iff (φ := PowerSeries.mk (Φ r (k + 1) (sec.w 0)))).mpr
      (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_Φ r _ _ 0 (by omega)]; exact h0)
    have hc1 : coeff 0 Q = 1 := by
      have := coeff_Φ r (k + 1) (sec.w 0) 1 (by omega)
      rw [hQ] at this
      rw [← coeff_succ_X_mul]
      exact this.trans h1
    rw [hQ, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, hc1,
      one_pow, map_zero] at E'
    exact hne E'.symm

end OMA.S_mo_122225.Pf

theorem OMA.solution : type_of% @OMA.S_mo_122225.main :=
  ⟨OMA.S_mo_122225.Pf.part1.1, OMA.S_mo_122225.Pf.part1.2.1, OMA.S_mo_122225.Pf.part1.2.2.1,
    OMA.S_mo_122225.Pf.part1.2.2.2, OMA.S_mo_122225.Pf.part2, OMA.S_mo_122225.Pf.part3,
    OMA.S_mo_122225.Pf.part4a, OMA.S_mo_122225.Pf.part4c⟩
