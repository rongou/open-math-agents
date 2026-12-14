import OMAStatements.S_mo_387194
import Mathlib
-- Credit: @pankajarm
namespace OMA.X387194

open OMA.S_mo_387194

theorem cr_self_add {R : Type} (cR : CRing R) (x : R) (h : cR.add x x = x) : x = cR.zero := by
  have h1 : cR.add (cR.add x x) (cR.neg x) = cR.add x (cR.neg x) := by rw [h]
  rw [cR.add_assoc, cR.add_neg, cR.add_comm, cR.zero_add] at h1
  exact h1

theorem cr_zero_mul {R : Type} (cR : CRing R) (a : R) : cR.mul cR.zero a = cR.zero := by
  apply cr_self_add
  rw [cR.mul_comm, ← cR.left_distrib, cR.zero_add]

abbrev toCommRing {R : Type} (cR : CRing R) : CommRing R where
  zero := cR.zero
  one := cR.one
  add := cR.add
  mul := cR.mul
  neg := cR.neg
  add_assoc := cR.add_assoc
  zero_add := cR.zero_add
  add_zero a := (cR.add_comm a cR.zero).trans (cR.zero_add a)
  nsmul := @nsmulRec R ⟨cR.zero⟩ ⟨cR.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec R ⟨cR.zero⟩ ⟨cR.add⟩ ⟨cR.neg⟩ (@nsmulRec R ⟨cR.zero⟩ ⟨cR.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := (cR.add_comm (cR.neg a) a).trans (cR.add_neg a)
  add_comm := cR.add_comm
  mul_assoc := cR.mul_assoc
  one_mul := cR.one_mul
  mul_one a := (cR.mul_comm a cR.one).trans (cR.one_mul a)
  left_distrib := cR.left_distrib
  right_distrib a b c := by
    change cR.mul (cR.add a b) c = cR.add (cR.mul a c) (cR.mul b c)
    rw [cR.mul_comm, cR.left_distrib, cR.mul_comm c, cR.mul_comm c]
  zero_mul a := cr_zero_mul cR a
  mul_zero a := (cR.mul_comm a cR.zero).trans (cr_zero_mul cR a)
  mul_comm := cR.mul_comm

structure Compat {R : Type} [CommRing R] (cR : CRing R) : Prop where
  zero : cR.zero = 0
  one : cR.one = 1
  add : ∀ a b, cR.add a b = a + b
  mul : ∀ a b, cR.mul a b = a * b

theorem compat_toCommRing {R : Type} (cR : CRing R) :
    @Compat R (toCommRing cR) cR :=
  @Compat.mk R (toCommRing cR) cR rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem compat_int : Compat intRing := ⟨rfl, rfl, fun _ _ => by rfl, fun _ _ => by rfl⟩

section
variable {R : Type} [CommRing R] {cR : CRing R} (hc : Compat cR)
include hc

theorem finSum_eq {n : Nat} (f : Fin n → R) : finSum cR f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum, hc.zero]
  | succ n ih =>
    show cR.add (finSum cR fun i => f i.castSucc) (f (Fin.last n)) = _
    rw [hc.add, ih, Fin.sum_univ_castSucc]

theorem matMul_apply {n : Nat} (A B : Mat n R) (i j : Fin n) :
    matMul cR A B i j = ∑ k, A i k * B k j := by
  simp [matMul, finSum_eq hc, hc.mul]

theorem matVec_apply {n : Nat} (A : Mat n R) (v : Fin n → R) (i : Fin n) :
    matVec cR A v i = ∑ k, A i k * v k := by
  simp [matVec, finSum_eq hc, hc.mul]

theorem matFinSum_apply {m n : Nat} (F : Fin m → Mat n R) (i j : Fin n) :
    matFinSum cR F i j = ∑ k, F k i j := by
  simp [matFinSum, finSum_eq hc]

theorem matAdd_apply {n : Nat} (A B : Mat n R) (i j : Fin n) :
    matAdd cR A B i j = A i j + B i j := hc.add _ _

theorem vecAdd_apply {n : Nat} (u v : Fin n → R) (i : Fin n) :
    vecAdd cR u v i = u i + v i := hc.add _ _

theorem matScale_apply {n : Nat} (c : R) (A : Mat n R) (i j : Fin n) :
    matScale cR c A i j = c * A i j := hc.mul _ _

theorem matOne_apply {n : Nat} (i j : Fin n) :
    matOne cR i j = if i = j then 1 else 0 := by
  simp [matOne, hc.one, hc.zero]

theorem matZero_apply {n : Nat} (i j : Fin n) :
    matZero cR i j = (0 : R) := hc.zero

theorem matE_apply {n : Nat} (p q i j : Fin n) :
    matE cR p q i j = if i = p ∧ j = q then 1 else 0 := by
  simp [matE, hc.one, hc.zero]

theorem one_matMul {n : Nat} (A : Mat n R) : matMul cR (matOne cR) A = A := by
  funext i j; simp [matMul_apply hc, matOne_apply hc]

theorem matMul_one {n : Nat} (A : Mat n R) : matMul cR A (matOne cR) = A := by
  funext i j; simp [matMul_apply hc, matOne_apply hc]

theorem zero_matMul {n : Nat} (A : Mat n R) : matMul cR (matZero cR) A = matZero cR := by
  funext i j; simp [matMul_apply hc, matZero_apply hc]

theorem matMul_zero {n : Nat} (A : Mat n R) : matMul cR A (matZero cR) = matZero cR := by
  funext i j; simp [matMul_apply hc, matZero_apply hc]

theorem matAdd_zero {n : Nat} (A : Mat n R) : matAdd cR A (matZero cR) = A := by
  funext i j; simp [matAdd_apply hc, matZero_apply hc]

theorem zero_matAdd {n : Nat} (A : Mat n R) : matAdd cR (matZero cR) A = A := by
  funext i j; simp [matAdd_apply hc, matZero_apply hc]

theorem matVec_matMul {n : Nat} (A B : Mat n R) (v : Fin n → R) :
    matVec cR (matMul cR A B) v = matVec cR A (matVec cR B v) := by
  funext i
  simp only [matVec_apply hc, matMul_apply hc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem matVec_vecAdd {n : Nat} (A : Mat n R) (u v : Fin n → R) :
    matVec cR A (vecAdd cR u v) = vecAdd cR (matVec cR A u) (matVec cR A v) := by
  funext i
  simp [matVec_apply hc, vecAdd_apply hc, mul_add, Finset.sum_add_distrib]

theorem matVec_one {n : Nat} (v : Fin n → R) : matVec cR (matOne cR) v = v := by
  funext i; simp [matVec_apply hc, matOne_apply hc]

theorem isInv_one {n : Nat} : IsMatInv cR (matOne cR : Mat n R) (matOne cR) :=
  ⟨one_matMul hc _, one_matMul hc _⟩

theorem dualInv_one {n : Nat} (X : Mat n R) : IsDualMatInv cR ⟨matOne cR, X⟩ :=
  ⟨matOne cR, isInv_one hc⟩

variable {n d : Nat} (rho : GLRep cR n d)

theorem val_one (X : Mat n R) : (rho.mapDual ⟨matOne cR, X⟩).val = matOne cR := by
  rw [rho.mapDual_val _ (dualInv_one hc X)]; exact rho.map0_one

theorem dRep_add (X Y : Mat n R) :
    dRep rho (matAdd cR X Y) = matAdd cR (dRep rho X) (dRep rho Y) := by
  have h := rho.mapDual_mul ⟨matOne cR, Y⟩ ⟨matOne cR, X⟩ (dualInv_one hc Y) (dualInv_one hc X)
  have e : dualMatMul cR ⟨matOne cR, Y⟩ ⟨matOne cR, X⟩ = ⟨matOne cR, matAdd cR X Y⟩ := by
    simp only [dualMatMul, one_matMul hc, matMul_one hc]
  rw [e] at h
  unfold dRep
  rw [h]
  simp only [dualMatMul, val_one hc rho, one_matMul hc, matMul_one hc]

theorem dRep_scale (c : R) (X : Mat n R) :
    dRep rho (matScale cR c X) = matScale cR c (dRep rho X) := by
  have h := rho.mapDual_scale c ⟨matOne cR, X⟩ (dualInv_one hc X)
  unfold dRep
  exact congrArg DualMat.eps h

theorem dRep_zero : dRep rho (matZero cR) = matZero cR := by
  have h := dRep_add hc rho (matZero cR) (matZero cR)
  rw [zero_matAdd hc] at h
  funext i j
  have h2 := congrFun (congrFun h i) j
  rw [matAdd_apply hc] at h2
  rw [matZero_apply hc]
  have : dRep rho (matZero cR) i j + dRep rho (matZero cR) i j - dRep rho (matZero cR) i j =
      dRep rho (matZero cR) i j - dRep rho (matZero cR) i j := by rw [← h2]
  simpa using this

theorem dRep_finSum : ∀ {m : Nat} (F : Fin m → Mat n R),
    dRep rho (matFinSum cR F) = matFinSum cR (fun l => dRep rho (F l))
  | 0, F => by
    have e : ∀ (G : Fin 0 → Mat n R) (k : Nat) (M : Mat k R), matFinSum cR (fun l => (G l)) = matZero cR := by
      intro G k M; rfl
    have e1 : matFinSum cR F = matZero cR := rfl
    have e2 : matFinSum cR (fun l => dRep rho (F l)) = matZero cR := rfl
    rw [e1, e2, dRep_zero hc rho]
  | m + 1, F => by
    have e1 : matFinSum cR F = matAdd cR (matFinSum cR (fun l => F l.castSucc)) (F (Fin.last m)) := rfl
    have e2 : matFinSum cR (fun l => dRep rho (F l)) =
        matAdd cR (matFinSum cR (fun l => dRep rho (F l.castSucc))) (dRep rho (F (Fin.last m))) := rfl
    rw [e1, e2, dRep_add hc rho, dRep_finSum (fun l => F l.castSucc)]

theorem left_formula (g0 g1 s0 : Mat n R) (h : IsMatInv cR g0 s0) :
    matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, g1⟩).eps = dRep rho (matMul cR s0 g1) := by
  have h1 := rho.mapDual_mul ⟨s0, matZero cR⟩ ⟨g0, g1⟩ ⟨g0, h.2, h.1⟩ ⟨s0, h⟩
  have e : dualMatMul cR ⟨s0, matZero cR⟩ ⟨g0, g1⟩ = ⟨matOne cR, matMul cR s0 g1⟩ := by
    simp only [dualMatMul, h.2, zero_matMul hc, matAdd_zero hc]
  rw [e, rho.mapDual_const s0 ⟨g0, h.2, h.1⟩] at h1
  unfold dRep
  rw [h1]
  simp only [dualMatMul, zero_matMul hc, matAdd_zero hc]

theorem right_formula (g0 g1 s0 : Mat n R) (h : IsMatInv cR g0 s0) :
    matMul cR (rho.mapDual ⟨g0, g1⟩).eps (rho.map0 s0) = dRep rho (matMul cR g1 s0) := by
  have h1 := rho.mapDual_mul ⟨g0, g1⟩ ⟨s0, matZero cR⟩ ⟨s0, h⟩ ⟨g0, h.2, h.1⟩
  have e : dualMatMul cR ⟨g0, g1⟩ ⟨s0, matZero cR⟩ = ⟨matOne cR, matMul cR g1 s0⟩ := by
    simp only [dualMatMul, h.1, matMul_zero hc, zero_matAdd hc]
  rw [e, rho.mapDual_const s0 ⟨g0, h.2, h.1⟩] at h1
  unfold dRep
  rw [h1]
  simp only [dualMatMul, matMul_zero hc, zero_matAdd hc]

omit [CommRing R] hc in
theorem map0_cancel (g0 s0 : Mat n R) (h : IsMatInv cR g0 s0) :
    matMul cR (rho.map0 s0) (rho.map0 g0) = matOne cR := by
  rw [← rho.map0_mul s0 g0 ⟨g0, h.2, h.1⟩ ⟨s0, h⟩, h.2, rho.map0_one]

theorem maass_formula (g0 g1 s0 : Mat n R) (h : IsMatInv cR g0 s0) (f0 f1 : Fin d → R) :
    maassShimura rho g0 g1 s0 f0 f1 =
      vecAdd cR f1 (matVec cR (dRep rho (matMul cR s0 g1)) f0) := by
  unfold maassShimura
  simp only
  rw [matVec_vecAdd hc, ← matVec_matMul hc, ← matVec_matMul hc, left_formula hc rho g0 g1 s0 h,
    rho.mapDual_val _ ⟨s0, h⟩]
  dsimp only
  rw [map0_cancel rho g0 s0 h, matVec_one hc]

end

theorem sum_ite_l {R : Type} [CommRing R] {n : Nat} (i : Fin n) (P : Prop) [Decidable P]
    (f : Fin n → R) : (∑ x, if x = i ∧ P then f x else 0) = if P then f i else 0 := by
  by_cases hP : P <;> simp [hP]

theorem sum_ite_l' {R : Type} [CommRing R] {n : Nat} (i : Fin n) (P : Prop) [Decidable P]
    (f : Fin n → R) : (∑ x, if i = x ∧ P then f x else 0) = if P then f i else 0 := by
  by_cases hP : P <;> simp [hP]

theorem sum_ite_r {R : Type} [CommRing R] {n : Nat} (i : Fin n) (P : Prop) [Decidable P]
    (f : Fin n → R) : (∑ x, if P ∧ x = i then f x else 0) = if P then f i else 0 := by
  by_cases hP : P <;> simp [hP]

theorem sum_ite_r' {R : Type} [CommRing R] {n : Nat} (i : Fin n) (P : Prop) [Decidable P]
    (f : Fin n → R) : (∑ x, if P ∧ i = x then f x else 0) = if P then f i else 0 := by
  by_cases hP : P <;> simp [hP]

section
variable {R : Type} [CommRing R] {cR : CRing R} (hc : Compat cR)
include hc

theorem expand_left {n : Nat} (s0 : Mat n R) (i j : Fin n) :
    matMul cR s0 (matE cR i j) = matFinSum cR (fun l => matScale cR (s0 l i) (matE cR l j)) := by
  funext a b
  simp [matMul_apply hc, matFinSum_apply hc, matScale_apply hc, matE_apply hc]
  rw [sum_ite_l, sum_ite_l']

theorem expand_sym {n : Nat} (s0 : Mat n R) (i j : Fin n) :
    matMul cR s0 (matAdd cR (matE cR i j) (matE cR j i)) =
      matFinSum cR (fun l => matAdd cR (matScale cR (s0 l i) (matE cR l j))
        (matScale cR (s0 l j) (matE cR l i))) := by
  funext a b
  simp [matMul_apply hc, matFinSum_apply hc, matScale_apply hc, matE_apply hc, matAdd_apply hc,
    mul_add, Finset.sum_add_distrib]
  rw [sum_ite_l, sum_ite_l', sum_ite_l, sum_ite_l']

theorem expand_right_sym {n : Nat} (s0 : Mat n R) (hs : ∀ p q : Fin n, s0 p q = s0 q p)
    (i j : Fin n) :
    matMul cR (matAdd cR (matE cR i j) (matE cR j i)) s0 =
      matFinSum cR (fun l => matAdd cR (matScale cR (s0 l j) (matE cR i l))
        (matScale cR (s0 l i) (matE cR j l))) := by
  funext a b
  simp [matMul_apply hc, matFinSum_apply hc, matScale_apply hc, matE_apply hc, matAdd_apply hc,
    add_mul, Finset.sum_add_distrib]
  rw [sum_ite_r, sum_ite_r', sum_ite_r, sum_ite_r', hs i b, hs j b]

theorem part2 {n d : Nat} (rho : GLRep cR n d) (g0 s0 : Mat n R) (h : IsMatInv cR g0 s0) :
      (∀ i j : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i j⟩).eps =
          matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l j)))) ∧
      (∀ i : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i i⟩).eps =
          matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l i)))) ∧
      (∀ i j : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matAdd cR (matE cR i j) (matE cR j i)⟩).eps =
          matFinSum cR (fun l : Fin n =>
            matAdd cR (matScale cR (s0 l i) (dRep rho (matE cR l j)))
                      (matScale cR (s0 l j) (dRep rho (matE cR l i))))) ∧
      ((∀ p q : Fin n, s0 p q = s0 q p) →
        ∀ i j : Fin n,
          matMul cR (rho.mapDual ⟨g0, matAdd cR (matE cR i j) (matE cR j i)⟩).eps (rho.map0 s0) =
            matFinSum cR (fun l : Fin n =>
              matAdd cR (matScale cR (s0 l j) (dRep rho (matE cR i l)))
                        (matScale cR (s0 l i) (dRep rho (matE cR j l))))) := by
  have p1 : ∀ i j : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i j⟩).eps =
          matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l j))) := by
    intro i j
    rw [left_formula hc rho g0 _ s0 h, expand_left hc, dRep_finSum hc]
    congr 1; funext l; rw [dRep_scale hc]
  refine ⟨p1, fun i => p1 i i, ?_, ?_⟩
  · intro i j
    rw [left_formula hc rho g0 _ s0 h, expand_sym hc, dRep_finSum hc]
    congr 1; funext l; rw [dRep_add hc, dRep_scale hc, dRep_scale hc]
  · intro hs i j
    rw [right_formula hc rho g0 _ s0 h, expand_right_sym hc s0 hs, dRep_finSum hc]
    congr 1; funext l; rw [dRep_add hc, dRep_scale hc, dRep_scale hc]

theorem kron_mixed {d1 d2 : Nat} (A : Mat d1 R) (B : Mat d2 R) (X : DualMat d1 R)
    (Y : DualMat d2 R) :
    kronMul cR (kronMat cR A B) (kronDualEps cR X Y) =
      kronAdd cR (kronMat cR (matMul cR A X.eps) (matMul cR B Y.val))
        (kronMat cR (matMul cR A X.val) (matMul cR B Y.eps)) := by
  funext p q
  simp only [kronMul, kronMat, kronAdd, kronDualEps, finSum_eq hc, hc.add, hc.mul,
    matMul_apply hc, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

theorem part3 {m n d1 d2 : Nat}
        (rho1 : GLRep cR m d1) (rho2 : GLRep cR n d2)
        (g1 g1' s1 : Mat m R) (g2 g2' s2 : Mat n R)
      (h1 : IsMatInv cR g1 s1) (h2 : IsMatInv cR g2 s2) :
      kronMul cR (kronMat cR (rho1.map0 s1) (rho2.map0 s2))
        (kronDualEps cR (rho1.mapDual ⟨g1, g1'⟩) (rho2.mapDual ⟨g2, g2'⟩)) =
      kronAdd cR
        (kronMat cR (dRep rho1 (matMul cR s1 g1')) (matOne cR))
        (kronMat cR (matOne cR) (dRep rho2 (matMul cR s2 g2'))) := by
  rw [kron_mixed hc, left_formula hc rho1 g1 g1' s1 h1, left_formula hc rho2 g2 g2' s2 h2,
    rho1.mapDual_val _ ⟨s1, h1⟩, rho2.mapDual_val _ ⟨s2, h2⟩]
  dsimp only
  rw [map0_cancel rho1 g1 s1 h1, map0_cancel rho2 g2 s2 h2]

end

theorem natPow_one (m : Nat) : natPow intRing 1 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => show natPow intRing 1 m * 1 = 1; rw [ih]; rfl

theorem dRep_weight (k : Nat) (X : Mat 1 Int) :
    dRep (weightKRep k) X 0 0 = Int.ofNat k * X 0 0 := by
  cases k with
  | zero => show (0 : Int) = Int.ofNat 0 * X 0 0; simp
  | succ m =>
    show Int.ofNat (m + 1) * natPow intRing (matOne intRing (0 : Fin 1) 0) m * X 0 0 = Int.ofNat (m + 1) * X 0 0
    have : matOne intRing (0 : Fin 1) 0 = 1 := rfl
    rw [this, natPow_one, Int.mul_one]

theorem part4 :
    ((∀ (k : Nat) (X : Mat 1 Int),
        dRep (weightKRep k) X 0 0 = Int.ofNat k * X 0 0) ∧
      (∀ (k : Nat) (g0 s0 : Mat 1 Int) (f0 f1 : Fin 1 → Int),
        IsMatInv intRing g0 s0 →
        maassShimura (weightKRep k) g0 (matOne intRing) s0 f0 f1 0 =
          f1 0 + Int.ofNat k * s0 0 0 * f0 0) ∧
      IsMatInv intRing witnessG0 witnessS0 ∧
      matMul intRing ((stdRep intRing 2).map0 witnessS0)
        ((stdRep intRing 2).mapDual ⟨witnessG0, matE intRing 1 0⟩).eps ≠
      matMul intRing ((stdRep intRing 2).mapDual ⟨witnessG0, matE intRing 1 0⟩).eps
        ((stdRep intRing 2).map0 witnessS0)) := by
  refine ⟨dRep_weight, ?_, ?_, ?_⟩
  · intro k g0 s0 f0 f1 h
    rw [maass_formula compat_int (weightKRep k) g0 _ s0 h, vecAdd_apply compat_int,
      matVec_apply compat_int, Fin.sum_univ_one, dRep_weight, matMul_one compat_int]
  · constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;> decide
  · intro h
    have := congrFun (congrFun h 0) 0
    revert this
    decide

end OMA.X387194

theorem OMA.solution : type_of% @OMA.S_mo_387194.main :=
  ⟨fun R cR n d rho =>
    letI := OMA.X387194.toCommRing cR
    ⟨OMA.X387194.dRep_add (OMA.X387194.compat_toCommRing cR) rho,
     OMA.X387194.dRep_scale (OMA.X387194.compat_toCommRing cR) rho,
     fun g0 g1 s0 h => ⟨OMA.X387194.left_formula (OMA.X387194.compat_toCommRing cR) rho g0 g1 s0 h,
       OMA.X387194.right_formula (OMA.X387194.compat_toCommRing cR) rho g0 g1 s0 h,
       OMA.X387194.maass_formula (OMA.X387194.compat_toCommRing cR) rho g0 g1 s0 h⟩⟩,
   fun R cR n d rho g0 s0 h =>
    letI := OMA.X387194.toCommRing cR
    OMA.X387194.part2 (OMA.X387194.compat_toCommRing cR) rho g0 s0 h,
   fun R cR m n d1 d2 rho1 rho2 g1 g1' s1 g2 g2' s2 h1 h2 =>
    letI := OMA.X387194.toCommRing cR
    OMA.X387194.part3 (OMA.X387194.compat_toCommRing cR) rho1 rho2 g1 g1' s1 g2 g2' s2 h1 h2,
   OMA.X387194.part4⟩
