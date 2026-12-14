import OMAStatements.S_mo_330836
import Mathlib.Logic.Basic

namespace OMA.S_mo_330836

-- ============================================================================
-- 1. Basic Vector Space, Linear Map, Tensor, and Graded Tensor Lemmas
-- ============================================================================

private lemma lm_ext {K : FieldStruct} {U V : VecSpace K} {f g : LinearMap K U V}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [LinearMap.mk.injEq]; exact funext h

private lemma vs_add_zero {K : FieldStruct} (V : VecSpace K) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma vs_add_right_cancel {K : FieldStruct} (V : VecSpace K) {p q z : V.Carrier}
    (h : V.add p z = V.add q z) : p = q := by
  have h1 := congrArg (fun t => V.add t (V.neg z)) h
  rw [V.add_assoc, V.add_neg_cancel, vs_add_zero,
      V.add_assoc, V.add_neg_cancel, vs_add_zero] at h1
  exact h1

private lemma vs_neg_add_cancel {K : FieldStruct} (V : VecSpace K) (x : V.Carrier) :
    V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg_cancel]

private lemma vs_neg_add {K : FieldStruct} (V : VecSpace K) (u v : V.Carrier) :
    V.neg (V.add u v) = V.add (V.neg u) (V.neg v) := by
  apply vs_add_right_cancel V (z := V.add u v)
  rw [vs_neg_add_cancel, V.add_assoc (V.neg u) (V.neg v),
      ← V.add_assoc (V.neg v) u v, V.add_comm (V.neg v) u, V.add_assoc u (V.neg v) v,
      vs_neg_add_cancel, vs_add_zero, vs_neg_add_cancel]

private lemma vs_smul_zero {K : FieldStruct} (V : VecSpace K) (r : K.Carrier) :
    V.smul r V.zero = V.zero := by
  apply vs_add_right_cancel V (z := V.smul r V.zero)
  rw [← V.smul_add, V.zero_add, V.zero_add]

private lemma vs_zero_smul {K : FieldStruct} (V : VecSpace K) (x : V.Carrier) :
    V.smul K.zero x = V.zero := by
  apply vs_add_right_cancel V (z := V.smul K.zero x)
  rw [← V.add_smul, K.zero_add, V.zero_add]

private lemma vs_neg_zero {K : FieldStruct} (V : VecSpace K) :
    V.neg V.zero = V.zero := by
  apply vs_add_right_cancel V (z := V.zero)
  rw [vs_neg_add_cancel, V.zero_add]

private lemma vs_neg_smul_one {K : FieldStruct} (V : VecSpace K) (x : V.Carrier) :
    V.smul (K.neg K.one) x = V.neg x := by
  apply vs_add_right_cancel V (z := x)
  rw [vs_neg_add_cancel]
  have h1 : V.add (V.smul (K.neg K.one) x) (V.smul K.one x) =
      V.smul (K.add (K.neg K.one) K.one) x := (V.add_smul _ _ _).symm
  rw [V.one_smul, K.add_comm, K.add_neg_cancel, vs_zero_smul] at h1
  exact h1


private def zeroLM (K : FieldStruct) (U V : VecSpace K) : LinearMap K U V where
  toFun := fun _ => V.zero
  map_add := fun _ _ => (V.zero_add V.zero).symm
  map_smul := fun r _ => (vs_smul_zero V r).symm

private lemma lm_map_zero {K : FieldStruct} {U V : VecSpace K} (f : LinearMap K U V) :
    f.toFun U.zero = V.zero := by
  apply vs_add_right_cancel V (z := f.toFun U.zero)
  rw [← f.map_add, U.zero_add, V.zero_add]

private lemma lm_map_neg {K : FieldStruct} {U V : VecSpace K} (f : LinearMap K U V) (x : U.Carrier) :
    f.toFun (U.neg x) = V.neg (f.toFun x) := by
  apply vs_add_right_cancel V (z := f.toFun x)
  rw [← f.map_add, vs_neg_add_cancel, lm_map_zero, vs_neg_add_cancel]

private lemma tensor_hom_ext {K : FieldStruct} {V W U : VecSpace K}
    {f g : LinearMap K (tensorVecSpace K V W) U}
    (h : ∀ v w, f.toFun (tPure v w) = g.toFun (tPure v w)) : f = g := by
  apply lm_ext
  intro x
  induction x using Quot.ind with | _ p =>
  induction p with
  | zero => exact Eq.trans (lm_map_zero f) (lm_map_zero g).symm
  | pure v w => exact h v w
  | add a b iha ihb =>
    change f.toFun ((tensorVecSpace K V W).add (Quot.mk _ a) (Quot.mk _ b)) =
      g.toFun ((tensorVecSpace K V W).add (Quot.mk _ a) (Quot.mk _ b))
    rw [f.map_add, g.map_add, iha, ihb]
  | neg a iha =>
    change f.toFun ((tensorVecSpace K V W).neg (Quot.mk _ a)) =
      g.toFun ((tensorVecSpace K V W).neg (Quot.mk _ a))
    rw [lm_map_neg, lm_map_neg, iha]
  | smul c a iha =>
    change f.toFun ((tensorVecSpace K V W).smul c (Quot.mk _ a)) =
      g.toFun ((tensorVecSpace K V W).smul c (Quot.mk _ a))
    rw [f.map_smul, g.map_smul, iha]

private lemma grTensor_hom_ext {K : FieldStruct} {A B : GrVecSpace K} {n : Int} {U : VecSpace K}
    {f g : LinearMap K (grTensorVecSpace K A B n) U}
    (h : ∀ i j (hij : i + j = n) a b, f.toFun (gtPure i j hij a b) = g.toFun (gtPure i j hij a b)) :
    f = g := by
  apply lm_ext
  intro x
  induction x using Quot.ind with | _ p =>
  induction p with
  | zero => exact Eq.trans (lm_map_zero f) (lm_map_zero g).symm
  | pure i j hij a b => exact h i j hij a b
  | add a b iha ihb =>
    change f.toFun ((grTensorVecSpace K A B n).add (Quot.mk _ a) (Quot.mk _ b)) =
      g.toFun ((grTensorVecSpace K A B n).add (Quot.mk _ a) (Quot.mk _ b))
    rw [f.map_add, g.map_add, iha, ihb]
  | neg a iha =>
    change f.toFun ((grTensorVecSpace K A B n).neg (Quot.mk _ a)) =
      g.toFun ((grTensorVecSpace K A B n).neg (Quot.mk _ a))
    rw [lm_map_neg, lm_map_neg, iha]
  | smul c a iha =>
    change f.toFun ((grTensorVecSpace K A B n).smul c (Quot.mk _ a)) =
      g.toFun ((grTensorVecSpace K A B n).smul c (Quot.mk _ a))
    rw [f.map_smul, g.map_smul, iha]

private lemma gtPure_zero_left {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (b : (B j).Carrier) :
    gtPure (A := A) (B := B) (n := n) i j h (A i).zero b =
      (grTensorVecSpace K A B n).zero := by
  have h1 : ((gtPureLM (A := A) (B := B) i j h).toFun (A i).zero).toFun b =
      (grTensorVecSpace K A B n).zero := by
    have hz : (gtPureLM (A := A) (B := B) i j h).toFun (A i).zero =
        (linearMapVecSpace K (B j) (grTensorVecSpace K A B n)).zero :=
      lm_map_zero (gtPureLM i j h)
    rw [hz]; rfl
  exact h1

private lemma gtPure_zero_right {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (a : (A i).Carrier) :
    gtPure (A := A) (B := B) (n := n) i j h a (B j).zero =
      (grTensorVecSpace K A B n).zero :=
  lm_map_zero ((gtPureLM (A := A) (B := B) i j h).toFun a)

private lemma gtPure_add_left {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (a1 a2 : (A i).Carrier) (b : (B j).Carrier) :
    gtPure i j h ((A i).add a1 a2) b =
      (grTensorVecSpace K A B n).add (gtPure i j h a1 b) (gtPure i j h a2 b) :=
  congrArg (fun g => g.toFun b) ((gtPureLM i j h).map_add a1 a2)

private lemma gtPure_add_right {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (a : (A i).Carrier) (b1 b2 : (B j).Carrier) :
    gtPure i j h a ((B j).add b1 b2) =
      (grTensorVecSpace K A B n).add (gtPure i j h a b1) (gtPure i j h a b2) :=
  ((gtPureLM i j h).toFun a).map_add b1 b2

private lemma gtPure_smul_left {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (r : K.Carrier) (a : (A i).Carrier) (b : (B j).Carrier) :
    gtPure i j h ((A i).smul r a) b =
      (grTensorVecSpace K A B n).smul r (gtPure i j h a b) :=
  congrArg (fun g => g.toFun b) ((gtPureLM i j h).map_smul r a)

private lemma gtPure_smul_right {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (r : K.Carrier) (a : (A i).Carrier) (b : (B j).Carrier) :
    gtPure i j h a ((B j).smul r b) =
      (grTensorVecSpace K A B n).smul r (gtPure i j h a b) :=
  ((gtPureLM i j h).toFun a).map_smul r b

private lemma gtPure_neg_left {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (a : (A i).Carrier) (b : (B j).Carrier) :
    gtPure i j h ((A i).neg a) b =
      (grTensorVecSpace K A B n).neg (gtPure i j h a b) :=
  congrArg (fun g => g.toFun b) (lm_map_neg (gtPureLM i j h) a)

private lemma gtPure_neg_right {K : FieldStruct} {A B : GrVecSpace K} {n : Int}
    (i j : Int) (h : i + j = n) (a : (A i).Carrier) (b : (B j).Carrier) :
    gtPure i j h a ((B j).neg b) =
      (grTensorVecSpace K A B n).neg (gtPure i j h a b) :=
  lm_map_neg ((gtPureLM i j h).toFun a) b

private lemma koszulSign_zero_left (K : FieldStruct) (j : Int) :
    koszulSign K 0 j = K.one := by
  simp [koszulSign]

private lemma koszulSign_zero_right (K : FieldStruct) (i : Int) :
    koszulSign K i 0 = K.one := by
  simp [koszulSign]

private lemma koszulSign_odd {i j : Int} (h : (i * j) % 2 ≠ 0) :
    koszulSign F3 i j = F3.neg F3.one := by
  unfold koszulSign
  rw [if_neg (by omega)]

private lemma vs_neg_neg {K : FieldStruct} {V : VecSpace K} (v : V.Carrier) :
    V.neg (V.neg v) = v := by
  have h1 : V.add (V.neg (V.neg v)) (V.neg v) = V.zero := by
    rw [V.add_comm]; exact V.add_neg_cancel (V.neg v)
  have h2 := congrArg (fun x => V.add x v) h1
  rw [V.add_assoc, V.add_comm (V.neg v) v, V.add_neg_cancel, vs_add_zero, V.zero_add] at h2
  exact h2

private lemma vs_neg_one_smul {K : FieldStruct} {V : VecSpace K} (v : V.Carrier) :
    V.smul (K.neg K.one) v = V.neg v := by
  have h1 : V.add (V.smul (K.neg K.one) v) v = V.zero := by
    calc V.add (V.smul (K.neg K.one) v) v
        = V.add (V.smul (K.neg K.one) v) (V.smul K.one v) := congrArg (V.add _) (V.one_smul v).symm
      _ = V.smul (K.add (K.neg K.one) K.one) v := (V.add_smul (K.neg K.one) K.one v).symm
      _ = V.smul K.zero v := by rw [K.add_comm, K.add_neg_cancel]
      _ = V.zero := vs_zero_smul V v
  have h2 := congrArg (fun x => V.add x (V.neg v)) h1
  rw [V.add_assoc, V.add_neg_cancel, vs_add_zero, V.zero_add] at h2
  exact h2

-- ============================================================================
-- 2. Part 1: Degree-0 Classical Hopf Algebra Theorem
-- ============================================================================

private def mkIota0 (K : FieldStruct) (A B : GrVecSpace K) :
    LinearMap K (tensorVecSpace K (A 0) (B 0)) (grTensorVecSpace K A B 0) :=
  tensorLift (fun a b => gtPure (n := 0) 0 0 rfl a b)
    (fun a1 a2 b => gtPure_add_left 0 0 rfl a1 a2 b)
    (fun a b1 b2 => gtPure_add_right 0 0 rfl a b1 b2)
    (fun r a b => gtPure_smul_left 0 0 rfl r a b)
    (fun r a b => gtPure_smul_right 0 0 rfl r a b)

private def mkPi0 (K : FieldStruct) (A B : GrVecSpace K) :
    LinearMap K (grTensorVecSpace K A B 0) (tensorVecSpace K (A 0) (B 0)) :=
  grTensorLift
    (fun i j _ a b =>
      if hi : i = 0 then
        if hj : j = 0 then
          tPure (cast (congrArg (fun m => (A m).Carrier) hi) a)
                (cast (congrArg (fun m => (B m).Carrier) hj) b)
        else (tensorVecSpace K (A 0) (B 0)).zero
      else (tensorVecSpace K (A 0) (B 0)).zero)
    (fun i j _ a1 a2 b => by
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          exact Quot.sound (TensorRel.pure_add_left a1 a2 b)
        · simp only [hj, ↓reduceDIte]; exact (vs_add_zero (tensorVecSpace K (A 0) (B 0)) _).symm
      · simp only [hi, ↓reduceDIte]; exact (vs_add_zero (tensorVecSpace K (A 0) (B 0)) _).symm)
    (fun i j _ a b1 b2 => by
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          exact Quot.sound (TensorRel.pure_add_right a b1 b2)
        · simp only [hj, ↓reduceDIte]; exact (vs_add_zero (tensorVecSpace K (A 0) (B 0)) _).symm
      · simp only [hi, ↓reduceDIte]; exact (vs_add_zero (tensorVecSpace K (A 0) (B 0)) _).symm)
    (fun i j _ r a b => by
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          exact Quot.sound (TensorRel.pure_smul_left r a b)
        · simp only [hj, ↓reduceDIte]; exact (vs_smul_zero (tensorVecSpace K (A 0) (B 0)) r).symm
      · simp only [hi, ↓reduceDIte]; exact (vs_smul_zero (tensorVecSpace K (A 0) (B 0)) r).symm)
    (fun i j _ r a b => by
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          exact Quot.sound (TensorRel.pure_smul_right r a b)
        · simp only [hj, ↓reduceDIte]; exact (vs_smul_zero (tensorVecSpace K (A 0) (B 0)) r).symm
      · simp only [hi, ↓reduceDIte]; exact (vs_smul_zero (tensorVecSpace K (A 0) (B 0)) r).symm)

private lemma pi0_iota0 (K : FieldStruct) (A B : GrVecSpace K) :
    compLM (mkPi0 K A B) (mkIota0 K A B) = idLM K (tensorVecSpace K (A 0) (B 0)) := by
  apply tensor_hom_ext
  intro a b
  rfl

private lemma iota0_pi0 (K : FieldStruct) (A : GrVecSpace K)
    (hconc : IsNonNegConcentrated K A ∨ IsNonPosConcentrated K A) :
    compLM (mkIota0 K A A) (mkPi0 K A A) = idLM K (grTensorVecSpace K A A 0) := by
  apply grTensor_hom_ext
  intro i j hij a b
  by_cases hi : i = 0
  · subst hi
    have hj : j = 0 := by omega
    subst hj
    rfl
  · have hpi : (mkPi0 K A A).toFun (gtPure i j hij a b) =
        (tensorVecSpace K (A 0) (A 0)).zero := by
      change (if hi' : i = 0 then _ else _) = _
      simp [hi]
    change (mkIota0 K A A).toFun ((mkPi0 K A A).toFun (gtPure i j hij a b)) =
      gtPure i j hij a b
    rw [hpi, lm_map_zero]
    rcases hconc with hnn | hnp
    · have hor : i < 0 ∨ j < 0 := by omega
      rcases hor with hlt | hlt
      · rw [hnn i hlt a, gtPure_zero_left]
      · rw [hnn j hlt b, gtPure_zero_right]
    · have hor : i > 0 ∨ j > 0 := by omega
      rcases hor with hgt | hgt
      · rw [hnp i hgt a, gtPure_zero_left]
      · rw [hnp j hgt b, gtPure_zero_right]

private def mkIota3L (K : FieldStruct) (A : GrVecSpace K) :
    LinearMap K (tensorVecSpace K (tensorVecSpace K (A 0) (A 0)) (A 0))
      (grTensorVecSpace K (grTensorVecSpace K A A) A 0) :=
  compLM (mkIota0 K (grTensorVecSpace K A A) A)
    (tMap (mkIota0 K A A) (idLM K (A 0)))

private def mkIota3R (K : FieldStruct) (A : GrVecSpace K) :
    LinearMap K (tensorVecSpace K (A 0) (tensorVecSpace K (A 0) (A 0)))
      (grTensorVecSpace K A (grTensorVecSpace K A A) 0) :=
  compLM (mkIota0 K A (grTensorVecSpace K A A))
    (tMap (idLM K (A 0)) (mkIota0 K A A))

private def mkPi3R (K : FieldStruct) (A : GrVecSpace K) :
    LinearMap K (grTensorVecSpace K A (grTensorVecSpace K A A) 0)
      (tensorVecSpace K (A 0) (tensorVecSpace K (A 0) (A 0))) :=
  compLM (tMap (idLM K (A 0)) (mkPi0 K A A))
    (mkPi0 K A (grTensorVecSpace K A A))

private lemma pi3R_iota3R (K : FieldStruct) (A : GrVecSpace K) :
    compLM (mkPi3R K A) (mkIota3R K A) =
      idLM K (tensorVecSpace K (A 0) (tensorVecSpace K (A 0) (A 0))) := by
  apply tensor_hom_ext
  intro a bc
  change (tMap (idLM K (A 0)) (mkPi0 K A A)).toFun
    ((mkPi0 K A (grTensorVecSpace K A A)).toFun
      ((mkIota0 K A (grTensorVecSpace K A A)).toFun
        (tPure a ((mkIota0 K A A).toFun bc)))) = tPure a bc
  have h1 := congrArg (fun g => g.toFun (tPure a ((mkIota0 K A A).toFun bc)))
    (pi0_iota0 K A (grTensorVecSpace K A A))
  change (mkPi0 K A (grTensorVecSpace K A A)).toFun
    ((mkIota0 K A (grTensorVecSpace K A A)).toFun (tPure a ((mkIota0 K A A).toFun bc))) =
    tPure a ((mkIota0 K A A).toFun bc) at h1
  rw [h1]
  change tPure a ((mkPi0 K A A).toFun ((mkIota0 K A A).toFun bc)) = tPure a bc
  have h2 := congrArg (fun g => g.toFun bc) (pi0_iota0 K A A)
  change (mkPi0 K A A).toFun ((mkIota0 K A A).toFun bc) = bc at h2
  rw [h2]

private lemma gtAssoc_iota3L (K : FieldStruct) (A : GrVecSpace K) :
    compLM (gtAssoc A A A 0) (mkIota3L K A) =
      compLM (mkIota3R K A) (tAssoc (A 0) (A 0) (A 0)) := by
  apply tensor_hom_ext
  intro ab c
  let hlin : LinearMap K (tensorVecSpace K (A 0) (A 0))
      (grTensorVecSpace K A (grTensorVecSpace K A A) 0) :=
    compLM (compLM (gtAssoc A A A 0) (mkIota3L K A))
      { toFun := fun x => tPure x c
        map_add := fun x1 x2 => Quot.sound (TensorRel.pure_add_left x1 x2 c)
        map_smul := fun r x => Quot.sound (TensorRel.pure_smul_left r x c) }
  let hlin2 : LinearMap K (tensorVecSpace K (A 0) (A 0))
      (grTensorVecSpace K A (grTensorVecSpace K A A) 0) :=
    compLM (compLM (mkIota3R K A) (tAssoc (A 0) (A 0) (A 0)))
      { toFun := fun x => tPure x c
        map_add := fun x1 x2 => Quot.sound (TensorRel.pure_add_left x1 x2 c)
        map_smul := fun r x => Quot.sound (TensorRel.pure_smul_left r x c) }
  have heq : hlin = hlin2 := by
    apply tensor_hom_ext
    intro a b
    rfl
  exact congrArg (fun g => g.toFun ab) heq

private def mkIota4 (K : FieldStruct) (A : GrVecSpace K) :
    LinearMap K
      (tensorVecSpace K (tensorVecSpace K (A 0) (A 0)) (tensorVecSpace K (A 0) (A 0)))
      (grTensorVecSpace K (grTensorVecSpace K A A) (grTensorVecSpace K A A) 0) :=
  compLM (mkIota0 K (grTensorVecSpace K A A) (grTensorVecSpace K A A))
    (tMap (mkIota0 K A A) (mkIota0 K A A))

private lemma gtMiddleSwap_iota4 (K : FieldStruct) (A : GrVecSpace K) :
    compLM (gtMiddleSwap A A A A 0) (mkIota4 K A) =
      compLM (mkIota4 K A) (tMiddleSwap (A 0) (A 0) (A 0) (A 0)) := by
  apply tensor_hom_ext
  intro ab cd
  let h1 : LinearMap K (tensorVecSpace K (A 0) (A 0))
      (grTensorVecSpace K (grTensorVecSpace K A A) (grTensorVecSpace K A A) 0) :=
    compLM (compLM (gtMiddleSwap A A A A 0) (mkIota4 K A))
      { toFun := fun x => tPure x cd
        map_add := fun x1 x2 => Quot.sound (TensorRel.pure_add_left x1 x2 cd)
        map_smul := fun r x => Quot.sound (TensorRel.pure_smul_left r x cd) }
  let h2 : LinearMap K (tensorVecSpace K (A 0) (A 0))
      (grTensorVecSpace K (grTensorVecSpace K A A) (grTensorVecSpace K A A) 0) :=
    compLM (compLM (mkIota4 K A) (tMiddleSwap (A 0) (A 0) (A 0) (A 0)))
      { toFun := fun x => tPure x cd
        map_add := fun x1 x2 => Quot.sound (TensorRel.pure_add_left x1 x2 cd)
        map_smul := fun r x => Quot.sound (TensorRel.pure_smul_left r x cd) }
  have heq : h1 = h2 := by
    apply tensor_hom_ext
    intro a b
    let g1 : LinearMap K (tensorVecSpace K (A 0) (A 0))
        (grTensorVecSpace K (grTensorVecSpace K A A) (grTensorVecSpace K A A) 0) :=
      compLM (compLM (gtMiddleSwap A A A A 0) (mkIota4 K A))
        ((tPureLM K (tensorVecSpace K (A 0) (A 0)) (tensorVecSpace K (A 0) (A 0))).toFun (tPure a b))
    let g2 : LinearMap K (tensorVecSpace K (A 0) (A 0))
        (grTensorVecSpace K (grTensorVecSpace K A A) (grTensorVecSpace K A A) 0) :=
      compLM (compLM (mkIota4 K A) (tMiddleSwap (A 0) (A 0) (A 0) (A 0)))
        ((tPureLM K (tensorVecSpace K (A 0) (A 0)) (tensorVecSpace K (A 0) (A 0))).toFun (tPure a b))
    have hge : g1 = g2 := by
      apply tensor_hom_ext
      intro c d
      change (grTensorVecSpace K (grTensorVecSpace K A A) (grTensorVecSpace K A A) 0).smul
        (koszulSign K 0 0)
        (gtPure 0 0 rfl (gtPure 0 0 rfl a c) (gtPure 0 0 rfl b d)) =
        gtPure 0 0 rfl (gtPure 0 0 rfl a c) (gtPure 0 0 rfl b d)
      rw [koszulSign_zero_left,
          (grTensorVecSpace K (grTensorVecSpace K A A) (grTensorVecSpace K A A) 0).one_smul]
      rfl
    exact congrArg (fun g => g.toFun cd) hge
  exact congrArg (fun g => g.toFun ab) heq

lemma deg0_hopf_theorem (K : FieldStruct) (A : GrVecSpace K) (H : GradedHopfAlgebra K A)
    (hconc : IsNonNegConcentrated K A ∨ IsNonPosConcentrated K A) :
    ∃ (ι0 : LinearMap K (tensorVecSpace K (A 0) (A 0)) (grTensorVecSpace K A A 0))
      (π0 : LinearMap K (grTensorVecSpace K A A 0) (tensorVecSpace K (A 0) (A 0))),
      (∀ a b, ι0.toFun (tPure a b) = gtPure (n := 0) 0 0 rfl a b) ∧
      (∀ x, π0.toFun (ι0.toFun x) = x) ∧
      (∀ y, ι0.toFun (π0.toFun y) = y) ∧
      ∃ H0 : ClassicalHopfAlgebra K (A 0),
        (∀ x, H0.m.toFun x = (H.m 0).toFun (ι0.toFun x)) ∧
        (∀ c, H0.u.toFun c = (H.u 0).toFun c) ∧
        (∀ a, H0.Δ.toFun a = π0.toFun ((H.Δ 0).toFun a)) ∧
        (∀ a, H0.ε.toFun a = (H.ε 0).toFun a) ∧
        (∀ a, H0.S.toFun a = (H.S 0).toFun a) := by
  let ι0 := mkIota0 K A A
  let π0 := mkPi0 K A A
  have hpi : ∀ x, π0.toFun (ι0.toFun x) = x := fun x =>
    congrArg (fun g => g.toFun x) (pi0_iota0 K A A)
  have hip : ∀ y, ι0.toFun (π0.toFun y) = y := fun y =>
    congrArg (fun g => g.toFun y) (iota0_pi0 K A hconc)
  let m0 := compLM (H.m 0) ι0
  let u0 := H.u 0
  let Δ0 := compLM π0 (H.Δ 0)
  let ε0 := H.ε 0
  let S0 := H.S 0
  have hgtMap_m_id : compLM (gtMap H.m (fun n => idLM K (A n)) 0) (mkIota3L K A) =
      compLM ι0 (tMap m0 (idLM K (A 0))) := by
    apply tensor_hom_ext
    intro ab c
    rfl
  have hgtMap_id_m : compLM (gtMap (fun n => idLM K (A n)) H.m 0) (mkIota3R K A) =
      compLM ι0 (tMap (idLM K (A 0)) m0) := by
    apply tensor_hom_ext
    intro a bc
    rfl
  have hgtMap_Δ_id : compLM (gtMap H.Δ (fun n => idLM K (A n)) 0) ι0 =
      compLM (mkIota3L K A) (tMap Δ0 (idLM K (A 0))) := by
    apply tensor_hom_ext
    intro a b
    change gtPure 0 0 rfl ((H.Δ 0).toFun a) b =
      gtPure 0 0 rfl (ι0.toFun (π0.toFun ((H.Δ 0).toFun a))) b
    rw [hip]
  have hgtMap_id_Δ : compLM (gtMap (fun n => idLM K (A n)) H.Δ 0) ι0 =
      compLM (mkIota3R K A) (tMap (idLM K (A 0)) Δ0) := by
    apply tensor_hom_ext
    intro a b
    change gtPure 0 0 rfl a ((H.Δ 0).toFun b) =
      gtPure 0 0 rfl a (ι0.toFun (π0.toFun ((H.Δ 0).toFun b)))
    rw [hip]
  have hgtMap_Δ_Δ : compLM (gtMap H.Δ H.Δ 0) ι0 =
      compLM (mkIota4 K A) (tMap Δ0 Δ0) := by
    apply tensor_hom_ext
    intro a b
    change gtPure 0 0 rfl ((H.Δ 0).toFun a) ((H.Δ 0).toFun b) =
      gtPure 0 0 rfl (ι0.toFun (π0.toFun ((H.Δ 0).toFun a)))
        (ι0.toFun (π0.toFun ((H.Δ 0).toFun b)))
    rw [hip, hip]
  have hgtMap_m_m : compLM (gtMap H.m H.m 0) (mkIota4 K A) =
      compLM ι0 (tMap m0 m0) := by
    apply tensor_hom_ext
    intro ab cd
    rfl
  let H0 : ClassicalHopfAlgebra K (A 0) := {
    m := m0
    u := u0
    Δ := Δ0
    ε := ε0
    S := S0
    mul_assoc := by
      apply lm_ext
      intro x
      have h1 := congrArg (fun g => g.toFun ((mkIota3L K A).toFun x)) (H.mul_assoc 0)
      have hL := congrArg (fun g => g.toFun x) hgtMap_m_id
      have hA := congrArg (fun g => g.toFun x) (gtAssoc_iota3L K A)
      have hR := congrArg (fun g => g.toFun ((tAssoc (A 0) (A 0) (A 0)).toFun x)) hgtMap_id_m
      change (H.m 0).toFun ((gtMap H.m (fun n => idLM K (A n)) 0).toFun ((mkIota3L K A).toFun x)) =
        (H.m 0).toFun ((gtMap (fun n => idLM K (A n)) H.m 0).toFun ((gtAssoc A A A 0).toFun ((mkIota3L K A).toFun x))) at h1
      change (gtMap H.m (fun n => idLM K (A n)) 0).toFun ((mkIota3L K A).toFun x) =
        ι0.toFun ((tMap m0 (idLM K (A 0))).toFun x) at hL
      change (gtAssoc A A A 0).toFun ((mkIota3L K A).toFun x) =
        (mkIota3R K A).toFun ((tAssoc (A 0) (A 0) (A 0)).toFun x) at hA
      change (gtMap (fun n => idLM K (A n)) H.m 0).toFun ((mkIota3R K A).toFun ((tAssoc (A 0) (A 0) (A 0)).toFun x)) =
        ι0.toFun ((tMap (idLM K (A 0)) m0).toFun ((tAssoc (A 0) (A 0) (A 0)).toFun x)) at hR
      rw [hL, hA, hR] at h1
      exact h1
    one_mul := by
      apply tensor_hom_ext
      intro c a
      exact congrArg (fun g => g.toFun (gtPure (A := kGrVec K) (B := A) (n := 0) 0 0 rfl c a))
        (H.one_mul 0)
    mul_one := by
      apply tensor_hom_ext
      intro a c
      exact congrArg (fun g => g.toFun (gtPure (A := A) (B := kGrVec K) (n := 0) 0 0 rfl a c))
        (H.mul_one 0)
    coassoc := by
      apply lm_ext
      intro a
      have h1 := congrArg (fun g => (mkPi3R K A).toFun (g.toFun a)) (H.coassoc 0)
      change (mkPi3R K A).toFun ((gtAssoc A A A 0).toFun
          ((gtMap H.Δ (fun n => idLM K (A n)) 0).toFun ((H.Δ 0).toFun a))) =
        (mkPi3R K A).toFun ((gtMap (fun n => idLM K (A n)) H.Δ 0).toFun ((H.Δ 0).toFun a)) at h1
      rw [← hip ((H.Δ 0).toFun a)] at h1
      change (mkPi3R K A).toFun ((gtAssoc A A A 0).toFun
          ((gtMap H.Δ (fun n => idLM K (A n)) 0).toFun (ι0.toFun (Δ0.toFun a)))) =
        (mkPi3R K A).toFun ((gtMap (fun n => idLM K (A n)) H.Δ 0).toFun (ι0.toFun (Δ0.toFun a))) at h1
      have hL := congrArg (fun g => g.toFun (Δ0.toFun a)) hgtMap_Δ_id
      have hR := congrArg (fun g => g.toFun (Δ0.toFun a)) hgtMap_id_Δ
      change (gtMap H.Δ (fun n => idLM K (A n)) 0).toFun (ι0.toFun (Δ0.toFun a)) =
        (mkIota3L K A).toFun ((tMap Δ0 (idLM K (A 0))).toFun (Δ0.toFun a)) at hL
      change (gtMap (fun n => idLM K (A n)) H.Δ 0).toFun (ι0.toFun (Δ0.toFun a)) =
        (mkIota3R K A).toFun ((tMap (idLM K (A 0)) Δ0).toFun (Δ0.toFun a)) at hR
      have hA := congrArg (fun g => g.toFun ((tMap Δ0 (idLM K (A 0))).toFun (Δ0.toFun a)))
        (gtAssoc_iota3L K A)
      change (gtAssoc A A A 0).toFun ((mkIota3L K A).toFun ((tMap Δ0 (idLM K (A 0))).toFun (Δ0.toFun a))) =
        (mkIota3R K A).toFun ((tAssoc (A 0) (A 0) (A 0)).toFun ((tMap Δ0 (idLM K (A 0))).toFun (Δ0.toFun a))) at hA
      rw [hL, hA, hR] at h1
      have hpL := congrArg (fun g => g.toFun ((tAssoc (A 0) (A 0) (A 0)).toFun ((tMap Δ0 (idLM K (A 0))).toFun (Δ0.toFun a))))
        (pi3R_iota3R K A)
      have hpR := congrArg (fun g => g.toFun ((tMap (idLM K (A 0)) Δ0).toFun (Δ0.toFun a)))
        (pi3R_iota3R K A)
      exact Eq.trans hpL.symm (Eq.trans h1 hpR)
    counit_left := by
      have hnat : compLM (tLUnit K (A 0)) (tMap ε0 (idLM K (A 0))) =
          compLM (gtLUnit K A 0) (compLM (gtMap H.ε (fun n => idLM K (A n)) 0) ι0) := by
        apply tensor_hom_ext
        intro a b
        rfl
      apply lm_ext
      intro a
      have h1 := congrArg (fun g => g.toFun a) (H.counit_left 0)
      change (gtLUnit K A 0).toFun ((gtMap H.ε (fun n => idLM K (A n)) 0).toFun ((H.Δ 0).toFun a)) = a at h1
      rw [← hip ((H.Δ 0).toFun a)] at h1
      exact Eq.trans (congrArg (fun g => g.toFun (Δ0.toFun a)) hnat) h1
    counit_right := by
      have hnat : compLM (tRUnit K (A 0)) (tMap (idLM K (A 0)) ε0) =
          compLM (gtRUnit K A 0) (compLM (gtMap (fun n => idLM K (A n)) H.ε 0) ι0) := by
        apply tensor_hom_ext
        intro a b
        rfl
      apply lm_ext
      intro a
      have h1 := congrArg (fun g => g.toFun a) (H.counit_right 0)
      change (gtRUnit K A 0).toFun ((gtMap (fun n => idLM K (A n)) H.ε 0).toFun ((H.Δ 0).toFun a)) = a at h1
      rw [← hip ((H.Δ 0).toFun a)] at h1
      exact Eq.trans (congrArg (fun g => g.toFun (Δ0.toFun a)) hnat) h1
    bialgebra_mul := by
      apply lm_ext
      intro x
      have h1 := congrArg (fun g => π0.toFun (g.toFun (ι0.toFun x))) (H.bialgebra_mul 0)
      change π0.toFun ((H.Δ 0).toFun ((H.m 0).toFun (ι0.toFun x))) =
        π0.toFun ((gtMap H.m H.m 0).toFun ((gtMiddleSwap A A A A 0).toFun
          ((gtMap H.Δ H.Δ 0).toFun (ι0.toFun x)))) at h1
      have hD := congrArg (fun g => g.toFun x) hgtMap_Δ_Δ
      have hM := congrArg (fun g => g.toFun ((tMap Δ0 Δ0).toFun x)) (gtMiddleSwap_iota4 K A)
      have hP := congrArg (fun g => g.toFun ((tMiddleSwap (A 0) (A 0) (A 0) (A 0)).toFun ((tMap Δ0 Δ0).toFun x))) hgtMap_m_m
      change (gtMap H.Δ H.Δ 0).toFun (ι0.toFun x) = (mkIota4 K A).toFun ((tMap Δ0 Δ0).toFun x) at hD
      change (gtMiddleSwap A A A A 0).toFun ((mkIota4 K A).toFun ((tMap Δ0 Δ0).toFun x)) =
        (mkIota4 K A).toFun ((tMiddleSwap (A 0) (A 0) (A 0) (A 0)).toFun ((tMap Δ0 Δ0).toFun x)) at hM
      change (gtMap H.m H.m 0).toFun ((mkIota4 K A).toFun ((tMiddleSwap (A 0) (A 0) (A 0) (A 0)).toFun ((tMap Δ0 Δ0).toFun x))) =
        ι0.toFun ((tMap m0 m0).toFun ((tMiddleSwap (A 0) (A 0) (A 0) (A 0)).toFun ((tMap Δ0 Δ0).toFun x))) at hP
      rw [hD, hM, hP, hpi] at h1
      exact h1
    bialgebra_one := by
      have h1 := congrArg π0.toFun H.bialgebra_one
      exact h1
    counit_mul := fun x y => H.counit_mul 0 0 0 rfl x y
    counit_one := H.counit_one
    antipode_left := by
      have hnat : compLM (gtMap H.S (fun n => idLM K (A n)) 0) ι0 =
          compLM ι0 (tMap S0 (idLM K (A 0))) := by
        apply tensor_hom_ext
        intro a b
        rfl
      apply lm_ext
      intro a
      have h1 := congrArg (fun g => g.toFun a) (H.antipode_left 0)
      change (H.m 0).toFun ((gtMap H.S (fun n => idLM K (A n)) 0).toFun ((H.Δ 0).toFun a)) =
        (H.u 0).toFun ((H.ε 0).toFun a) at h1
      rw [← hip ((H.Δ 0).toFun a)] at h1
      have hn := congrArg (fun g => (H.m 0).toFun (g.toFun (Δ0.toFun a))) hnat
      exact Eq.trans hn.symm h1
    antipode_right := by
      have hnat : compLM (gtMap (fun n => idLM K (A n)) H.S 0) ι0 =
          compLM ι0 (tMap (idLM K (A 0)) S0) := by
        apply tensor_hom_ext
        intro a b
        rfl
      apply lm_ext
      intro a
      have h1 := congrArg (fun g => g.toFun a) (H.antipode_right 0)
      change (H.m 0).toFun ((gtMap (fun n => idLM K (A n)) H.S 0).toFun ((H.Δ 0).toFun a)) =
        (H.u 0).toFun ((H.ε 0).toFun a) at h1
      rw [← hip ((H.Δ 0).toFun a)] at h1
      have hn := congrArg (fun g => (H.m 0).toFun (g.toFun (Δ0.toFun a))) hnat
      exact Eq.trans hn.symm h1
  }
  exact ⟨ι0, π0, fun _ _ => rfl, hpi, hip, H0,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

-- ============================================================================
-- 3. Part 2: Cochain Complex and Kunneth Bridge (d = 0)
-- ============================================================================

private lemma cast_obj_zero {K : FieldStruct} (D : CochainComplex K) {m n : Int} (h : m = n) :
    cast (congrArg (fun k => (D.obj k).Carrier) h) (D.obj m).zero = (D.obj n).zero := by
  subst h; rfl

private def cohomToObj {K : FieldStruct} (D : CochainComplex K)
    (hd : ∀ n x, (D.d n).toFun x = (D.obj (n + 1)).zero) (n : Int) :
    Cohom K D n → (D.obj n).Carrier :=
  Quot.lift (fun u => u.1) (by
    intro u v h
    rcases h with ⟨w, hw⟩
    rw [hd (n - 1) w, cast_obj_zero D (Int.sub_add_cancel n 1)] at hw
    have h1 := congrArg (fun t => (D.obj n).add t v.1) hw
    rw [(D.obj n).add_assoc, vs_neg_add_cancel, vs_add_zero, (D.obj n).zero_add] at h1
    exact h1)

private def objToCohom {K : FieldStruct} (D : CochainComplex K)
    (hd : ∀ n x, (D.d n).toFun x = (D.obj (n + 1)).zero) (n : Int)
    (x : (D.obj n).Carrier) : Cohom K D n :=
  cohomMk ⟨x, hd n x⟩

private lemma cohomToObj_objToCohom {K : FieldStruct} (D : CochainComplex K)
    (hd : ∀ n x, (D.d n).toFun x = (D.obj (n + 1)).zero) (n : Int) (x : (D.obj n).Carrier) :
    cohomToObj D hd n (objToCohom D hd n x) = x := rfl

private lemma objToCohom_cohomToObj {K : FieldStruct} (D : CochainComplex K)
    (hd : ∀ n x, (D.d n).toFun x = (D.obj (n + 1)).zero) (n : Int) (c : Cohom K D n) :
    objToCohom D hd n (cohomToObj D hd n c) = c := by
  induction c using Quot.ind with | _ u =>
  cases u
  rfl

private def cohVecSpace {K : FieldStruct} (D : CochainComplex K)
    (hd : ∀ n x, (D.d n).toFun x = (D.obj (n + 1)).zero) (n : Int) : VecSpace K where
  Carrier := Cohom K D n
  zero := objToCohom D hd n (D.obj n).zero
  add := fun x y => objToCohom D hd n ((D.obj n).add (cohomToObj D hd n x) (cohomToObj D hd n y))
  neg := fun x => objToCohom D hd n ((D.obj n).neg (cohomToObj D hd n x))
  smul := fun r x => objToCohom D hd n ((D.obj n).smul r (cohomToObj D hd n x))
  add_assoc := fun x y z => congrArg (objToCohom D hd n) ((D.obj n).add_assoc _ _ _)
  add_comm := fun x y => congrArg (objToCohom D hd n) ((D.obj n).add_comm _ _)
  zero_add := fun x => by
    change objToCohom D hd n ((D.obj n).add (D.obj n).zero (cohomToObj D hd n x)) = x
    rw [(D.obj n).zero_add, objToCohom_cohomToObj]
  add_neg_cancel := fun x => congrArg (objToCohom D hd n) ((D.obj n).add_neg_cancel _)
  smul_add := fun r x y => congrArg (objToCohom D hd n) ((D.obj n).smul_add r _ _)
  add_smul := fun r s x => congrArg (objToCohom D hd n) ((D.obj n).add_smul r s _)
  mul_smul := fun r s x => congrArg (objToCohom D hd n) ((D.obj n).mul_smul r s _)
  one_smul := fun x => by
    rw [(D.obj n).one_smul, objToCohom_cohomToObj]

private def cohomToObjLM {K : FieldStruct} (D : CochainComplex K)
    (hd : ∀ n x, (D.d n).toFun x = (D.obj (n + 1)).zero) (n : Int) :
    LinearMap K (cohVecSpace D hd n) (D.obj n) where
  toFun := cohomToObj D hd n
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def objToCohomLM {K : FieldStruct} (D : CochainComplex K)
    (hd : ∀ n x, (D.d n).toFun x = (D.obj (n + 1)).zero) (n : Int) :
    LinearMap K (D.obj n) (cohVecSpace D hd n) where
  toFun := objToCohom D hd n
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

lemma kunneth_zero_diff_theorem (K : FieldStruct) (C : CochainComplex K)
    (hd : ∀ n x, (C.d n).toFun x = (C.obj (n + 1)).zero) :
    ∃ (CD : CochainComplex K)
      (cohC : GrVecSpace K)
      (cohCD : GrVecSpace K)
      (hCD_obj : ∀ n, CD.obj n = grTensorVecSpace K C.obj C.obj n)
      (hC : ∀ n, (cohC n).Carrier = Cohom K C n)
      (hCD : ∀ n, (cohCD n).Carrier = Cohom K CD n)
      (κ : ∀ n, LinearMap K (grTensorVecSpace K cohC cohC n) (cohCD n)),
      (∀ n x, (CD.d n).toFun x = (CD.obj (n + 1)).zero) ∧
      (∀ n i j (h : i + j = n) (a : Cocycle K C i) (b : Cocycle K C j)
        (hab : (CD.d n).toFun (cast (congrArg VecSpace.Carrier (hCD_obj n).symm)
          (gtPure i j h a.1 b.1)) = (CD.obj (n + 1)).zero),
        cast (hCD n) ((κ n).toFun (gtPure i j h
          (cast (hC i).symm (cohomMk a)) (cast (hC j).symm (cohomMk b)))) =
        cohomMk ⟨cast (congrArg VecSpace.Carrier (hCD_obj n).symm) (gtPure i j h a.1 b.1), hab⟩) ∧
      (∀ n, (∀ x y, (κ n).toFun x = (κ n).toFun y → x = y) ∧
        (∀ y, ∃ x, (κ n).toFun x = y)) := by
  let CD : CochainComplex K := {
    obj := fun n => grTensorVecSpace K C.obj C.obj n
    d := fun n => zeroLM K (grTensorVecSpace K C.obj C.obj n) (grTensorVecSpace K C.obj C.obj (n + 1))
    d_comp := fun _ _ => rfl
  }
  have hdCD : ∀ n x, (CD.d n).toFun x = (CD.obj (n + 1)).zero := fun _ _ => rfl
  let cohC : GrVecSpace K := fun n => cohVecSpace C hd n
  let cohCD : GrVecSpace K := fun n => cohVecSpace CD hdCD n
  let κ : ∀ n, LinearMap K (grTensorVecSpace K cohC cohC n) (cohCD n) := fun n =>
    compLM (objToCohomLM CD hdCD n) (gtMap (cohomToObjLM C hd) (cohomToObjLM C hd) n)
  let κInv : ∀ n, LinearMap K (cohCD n) (grTensorVecSpace K cohC cohC n) := fun n =>
    compLM (gtMap (objToCohomLM C hd) (objToCohomLM C hd) n) (cohomToObjLM CD hdCD n)
  have hleft : ∀ n x, (κInv n).toFun ((κ n).toFun x) = x := fun n x => by
    have hlin : compLM (κInv n) (κ n) = idLM K (grTensorVecSpace K cohC cohC n) := by
      apply grTensor_hom_ext
      intro i j hij a b
      exact congrArg₂ (gtPure (A := cohC) (B := cohC) i j hij)
        (objToCohom_cohomToObj C hd i a) (objToCohom_cohomToObj C hd j b)
    exact congrArg (fun g => g.toFun x) hlin
  have hright : ∀ n y, (κ n).toFun ((κInv n).toFun y) = y := fun n y => by
    have hgt : compLM (gtMap (cohomToObjLM C hd) (cohomToObjLM C hd) n)
        (gtMap (objToCohomLM C hd) (objToCohomLM C hd) n) =
        idLM K (grTensorVecSpace K C.obj C.obj n) := by
      apply grTensor_hom_ext
      intro i j hij a b
      rfl
    change objToCohom CD hdCD n
      ((gtMap (cohomToObjLM C hd) (cohomToObjLM C hd) n).toFun
        ((gtMap (objToCohomLM C hd) (objToCohomLM C hd) n).toFun
          (cohomToObj CD hdCD n y))) = y
    have h2 := congrArg (fun g => g.toFun (cohomToObj CD hdCD n y)) hgt
    change (gtMap (cohomToObjLM C hd) (cohomToObjLM C hd) n).toFun
      ((gtMap (objToCohomLM C hd) (objToCohomLM C hd) n).toFun (cohomToObj CD hdCD n y)) =
      cohomToObj CD hdCD n y at h2
    rw [h2]
    exact objToCohom_cohomToObj CD hdCD n y
  refine ⟨CD, cohC, cohCD, fun _ => rfl, fun _ => rfl, fun _ => rfl, κ, hdCD, ?_, ?_⟩
  · intro n i j h a b hab
    rfl
  · intro n
    refine ⟨fun x y hxy => ?_, fun y => ⟨(κInv n).toFun y, hright n y⟩⟩
    have h1 := congrArg (κInv n).toFun hxy
    rw [hleft, hleft] at h1
    exact h1

-- ============================================================================
-- 4. Part 3a: Concrete Negative Witness over F_3 (Lambda(x, y), deg x = 1, deg y = -1)
-- ============================================================================

private abbrev F3 := f3Field
private abbrev f0 : F3.Carrier := F3.zero
private abbrev f1 : F3.Carrier := F3.one
private abbrev f2 : F3.Carrier := ⟨2, by omega⟩

private lemma f3_ext {a b : F3.Carrier} (h : a.1 = b.1) : a = b := Fin.ext h

private lemma f3_mul_zero (a : F3.Carrier) : F3.mul a f0 = f0 := by
  rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp [F3, f3Field, f0, f1]

private lemma f3_zero_mul (a : F3.Carrier) : F3.mul f0 a = f0 := by
  rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp [F3, f3Field, f0, f1]; omega

private lemma f3_mul_one (a : F3.Carrier) : F3.mul a f1 = a := by
  rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp [F3, f3Field, f0, f1]; omega

private lemma f3_one_mul (a : F3.Carrier) : F3.mul f1 a = a := by
  rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp [F3, f3Field, f0, f1]; omega

private lemma f3_add_zero (a : F3.Carrier) : F3.add a f0 = a := by
  rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp [F3, f3Field, f0, f1]; omega

private lemma f3_zero_add (a : F3.Carrier) : F3.add f0 a = a := by
  rcases a with ⟨a, ha⟩; apply Fin.ext; dsimp [F3, f3Field, f0, f1]; omega

private lemma f3_neg_zero : F3.neg f0 = f0 := rfl

private lemma f3_neg_add (a b : F3.Carrier) :
    F3.neg (F3.add a b) = F3.add (F3.neg a) (F3.neg b) := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; apply Fin.ext; dsimp [F3, f3Field, f0, f1]; omega

private lemma f3_neg_mul_left (a b : F3.Carrier) :
    F3.mul (F3.neg a) b = F3.neg (F3.mul a b) := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; apply Fin.ext; dsimp [F3, f3Field]
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ‹a = 0 ∨ a = 1 ∨ a = 2› with rfl | rfl | rfl <;>
  rcases ‹b = 0 ∨ b = 1 ∨ b = 2› with rfl | rfl | rfl <;> rfl

private lemma f3_neg_mul_right (a b : F3.Carrier) :
    F3.mul a (F3.neg b) = F3.neg (F3.mul a b) := by
  rw [F3.mul_comm, f3_neg_mul_left, F3.mul_comm]

private lemma f3_right_distrib (a b c : F3.Carrier) :
    F3.mul (F3.add a b) c = F3.add (F3.mul a c) (F3.mul b c) := by
  rw [F3.mul_comm, F3.left_distrib, F3.mul_comm c a, F3.mul_comm c b]

private lemma f3_bilin_add_l (a1 a2 b1 b2 c1 c2 : F3.Carrier) :
    F3.add (F3.mul (F3.add a1 a2) c2) (F3.mul (F3.add b1 b2) c1) =
    F3.add (F3.add (F3.mul a1 c2) (F3.mul b1 c1)) (F3.add (F3.mul a2 c2) (F3.mul b2 c1)) := by
  rw [f3_right_distrib, f3_right_distrib, F3.add_assoc, ← F3.add_assoc (F3.mul a2 c2),
      F3.add_comm (F3.mul a2 c2), F3.add_assoc, ← F3.add_assoc]

private lemma f3_bilin_add_r (a b c1 c2 d1 d2 : F3.Carrier) :
    F3.add (F3.mul a (F3.add d1 d2)) (F3.mul b (F3.add c1 c2)) =
    F3.add (F3.add (F3.mul a d1) (F3.mul b c1)) (F3.add (F3.mul a d2) (F3.mul b c2)) := by
  rw [F3.left_distrib, F3.left_distrib, F3.add_assoc, ← F3.add_assoc (F3.mul a d2),
      F3.add_comm (F3.mul a d2), F3.add_assoc, ← F3.add_assoc]

private lemma f3_bilin_smul_l (r a b c d : F3.Carrier) :
    F3.add (F3.mul (F3.mul r a) d) (F3.mul (F3.mul r b) c) =
    F3.mul r (F3.add (F3.mul a d) (F3.mul b c)) := by
  rw [F3.mul_assoc, F3.mul_assoc, ← F3.left_distrib]

private lemma f3_bilin_smul_r (r a b c d : F3.Carrier) :
    F3.add (F3.mul a (F3.mul r d)) (F3.mul b (F3.mul r c)) =
    F3.mul r (F3.add (F3.mul a d) (F3.mul b c)) := by
  have h1 : F3.mul a (F3.mul r d) = F3.mul r (F3.mul a d) := by
    rw [← F3.mul_assoc, F3.mul_comm a r, F3.mul_assoc]
  have h2 : F3.mul b (F3.mul r c) = F3.mul r (F3.mul b c) := by
    rw [← F3.mul_assoc, F3.mul_comm b r, F3.mul_assoc]
  rw [h1, h2, ← F3.left_distrib]

private lemma f3_mul_smul_r (r a b : F3.Carrier) :
    F3.mul a (F3.mul r b) = F3.mul r (F3.mul a b) := by
  rw [← F3.mul_assoc, F3.mul_comm a r, F3.mul_assoc]

private lemma f3_neg_mul_add_l (a1 a2 b : F3.Carrier) :
    F3.neg (F3.mul (F3.add a1 a2) b) = F3.add (F3.neg (F3.mul a1 b)) (F3.neg (F3.mul a2 b)) := by
  rw [f3_right_distrib, f3_neg_add]

private lemma f3_neg_mul_add_r (a b1 b2 : F3.Carrier) :
    F3.neg (F3.mul a (F3.add b1 b2)) = F3.add (F3.neg (F3.mul a b1)) (F3.neg (F3.mul a b2)) := by
  rw [F3.left_distrib, f3_neg_add]

private lemma f3_neg_mul_smul_l (r a b : F3.Carrier) :
    F3.neg (F3.mul (F3.mul r a) b) = F3.mul r (F3.neg (F3.mul a b)) := by
  rw [F3.mul_assoc, f3_neg_mul_right]

private lemma f3_neg_mul_smul_r (r a b : F3.Carrier) :
    F3.neg (F3.mul a (F3.mul r b)) = F3.mul r (F3.neg (F3.mul a b)) := by
  rw [← F3.mul_assoc, F3.mul_comm a r, F3.mul_assoc, f3_neg_mul_right]

private lemma f3_pair_decomp (a b : F3.Carrier) :
    (a, b) = (F3.add (F3.mul a f1) (F3.mul b f0), F3.add (F3.mul a f0) (F3.mul b f1)) := by
  apply Prod.ext
  · dsimp only; rw [f3_mul_one, f3_mul_zero, f3_add_zero]
  · dsimp only; rw [f3_mul_zero, f3_mul_one, f3_zero_add]

private lemma vs_lin_comb_add {K : FieldStruct} (T : VecSpace K)
    (a1 a2 b1 b2 : K.Carrier) (u v : T.Carrier) :
    T.add (T.smul (K.add a1 a2) u) (T.smul (K.add b1 b2) v) =
    T.add (T.add (T.smul a1 u) (T.smul b1 v)) (T.add (T.smul a2 u) (T.smul b2 v)) := by
  rw [T.add_smul, T.add_smul, T.add_assoc, ← T.add_assoc (T.smul a2 u),
      T.add_comm (T.smul a2 u), T.add_assoc, ← T.add_assoc]

private lemma vs_lin_comb_smul {K : FieldStruct} (T : VecSpace K)
    (r a b : K.Carrier) (u v : T.Carrier) :
    T.add (T.smul (K.mul r a) u) (T.smul (K.mul r b) v) =
    T.smul r (T.add (T.smul a u) (T.smul b v)) := by
  rw [T.smul_add, T.mul_smul, T.mul_smul]

private lemma gt_prim_add {K : FieldStruct} {A : GrVecSpace K} {n : Int}
    (h1 : n + 0 = n) (h2 : 0 + n = n) (e : (A 0).Carrier) (a1 a2 : (A n).Carrier) :
    let T := grTensorVecSpace K A A n
    T.add (gtPure n 0 h1 ((A n).add a1 a2) e) (gtPure 0 n h2 e ((A n).add a1 a2)) =
    T.add (T.add (gtPure n 0 h1 a1 e) (gtPure 0 n h2 e a1))
          (T.add (gtPure n 0 h1 a2 e) (gtPure 0 n h2 e a2)) := by
  intro T
  rw [gtPure_add_left, gtPure_add_right, T.add_assoc,
      ← T.add_assoc (gtPure n 0 h1 a2 e), T.add_comm (gtPure n 0 h1 a2 e),
      T.add_assoc, ← T.add_assoc]

private lemma gt_prim_smul {K : FieldStruct} {A : GrVecSpace K} {n : Int}
    (h1 : n + 0 = n) (h2 : 0 + n = n) (e : (A 0).Carrier) (r : K.Carrier) (a : (A n).Carrier) :
    let T := grTensorVecSpace K A A n
    T.add (gtPure n 0 h1 ((A n).smul r a) e) (gtPure 0 n h2 e ((A n).smul r a)) =
    T.smul r (T.add (gtPure n 0 h1 a e) (gtPure 0 n h2 e a)) := by
  intro T
  rw [gtPure_smul_left, gtPure_smul_right, T.smul_add]

private abbrev ESp : GrVecSpace F3 := extCounterexampleSpace

private def eMul0 : LinearMap F3 (grTensorVecSpace F3 ESp ESp 0) (ESp 0) :=
  grTensorLift
    (fun i j _ =>
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 =>
        fun a b => (F3.mul a.1 b.1, F3.add (F3.mul a.1 b.2) (F3.mul a.2 b.1))
      | Int.ofNat 1, Int.negSucc 0 => fun a b => (f0, F3.mul a b)
      | Int.negSucc 0, Int.ofNat 1 => fun a b => (f0, F3.neg (F3.mul a b))
      | _, _ => fun _ _ => (f0, f0))
    (fun i j _ a1 a2 b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 =>
        apply Prod.ext
        · exact f3_right_distrib a1.1 a2.1 b.1
        · exact f3_bilin_add_l a1.1 a2.1 a1.2 a2.2 b.1 b.2
      | Int.ofNat 1, Int.negSucc 0 =>
        apply Prod.ext; · rfl
        · exact f3_right_distrib a1 a2 b
      | Int.negSucc 0, Int.ofNat 1 =>
        apply Prod.ext; · rfl
        · exact f3_neg_mul_add_l a1 a2 b
      | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
      | Int.ofNat 0, Int.negSucc _ => rfl
      | Int.ofNat 1, Int.ofNat _ => rfl
      | Int.ofNat 1, Int.negSucc (_ + 1) => rfl
      | Int.ofNat (_ + 2), _ => rfl
      | Int.negSucc 0, Int.ofNat 0 => rfl
      | Int.negSucc 0, Int.ofNat (_ + 2) => rfl
      | Int.negSucc 0, Int.negSucc _ => rfl
      | Int.negSucc (_ + 1), _ => rfl)
    (fun i j _ a b1 b2 => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 =>
        apply Prod.ext
        · exact F3.left_distrib a.1 b1.1 b2.1
        · exact f3_bilin_add_r a.1 a.2 b1.1 b2.1 b1.2 b2.2
      | Int.ofNat 1, Int.negSucc 0 =>
        apply Prod.ext; · rfl
        · exact F3.left_distrib a b1 b2
      | Int.negSucc 0, Int.ofNat 1 =>
        apply Prod.ext; · rfl
        · exact f3_neg_mul_add_r a b1 b2
      | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
      | Int.ofNat 0, Int.negSucc _ => rfl
      | Int.ofNat 1, Int.ofNat _ => rfl
      | Int.ofNat 1, Int.negSucc (_ + 1) => rfl
      | Int.ofNat (_ + 2), _ => rfl
      | Int.negSucc 0, Int.ofNat 0 => rfl
      | Int.negSucc 0, Int.ofNat (_ + 2) => rfl
      | Int.negSucc 0, Int.negSucc _ => rfl
      | Int.negSucc (_ + 1), _ => rfl)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 =>
        apply Prod.ext
        · exact F3.mul_assoc r a.1 b.1
        · exact f3_bilin_smul_l r a.1 a.2 b.1 b.2
      | Int.ofNat 1, Int.negSucc 0 =>
        apply Prod.ext
        · exact (f3_mul_zero r).symm
        · exact F3.mul_assoc r a b
      | Int.negSucc 0, Int.ofNat 1 =>
        apply Prod.ext
        · exact (f3_mul_zero r).symm
        · exact f3_neg_mul_smul_l r a b
      | Int.ofNat 0, Int.ofNat (_ + 1) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 1, Int.ofNat _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 1, Int.negSucc (_ + 1) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat (_ + 2), _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc 0, Int.ofNat 0 => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc 0, Int.ofNat (_ + 2) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc 0, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc (_ + 1), _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 =>
        apply Prod.ext
        · exact f3_mul_smul_r r a.1 b.1
        · exact f3_bilin_smul_r r a.1 a.2 b.1 b.2
      | Int.ofNat 1, Int.negSucc 0 =>
        apply Prod.ext
        · exact (f3_mul_zero r).symm
        · exact f3_mul_smul_r r a b
      | Int.negSucc 0, Int.ofNat 1 =>
        apply Prod.ext
        · exact (f3_mul_zero r).symm
        · exact f3_neg_mul_smul_r r a b
      | Int.ofNat 0, Int.ofNat (_ + 1) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 1, Int.ofNat _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 1, Int.negSucc (_ + 1) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat (_ + 2), _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc 0, Int.ofNat 0 => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc 0, Int.ofNat (_ + 2) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc 0, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc (_ + 1), _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm)

private def eMul1 : LinearMap F3 (grTensorVecSpace F3 ESp ESp 1) (ESp 1) :=
  grTensorLift
    (fun i j _ =>
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => fun a b => F3.mul a.1 b
      | Int.ofNat 1, Int.ofNat 0 => fun a b => F3.mul a b.1
      | _, _ => fun _ _ => f0)
    (fun i j _ a1 a2 b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => exact f3_right_distrib a1.1 a2.1 b
      | Int.ofNat 1, Int.ofNat 0 => exact f3_right_distrib a1 a2 b.1
      | Int.ofNat 0, Int.ofNat 0 => rfl
      | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
      | Int.ofNat 0, Int.negSucc _ => rfl
      | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
      | Int.ofNat 1, Int.negSucc _ => rfl
      | Int.ofNat (_ + 2), _ => rfl
      | Int.negSucc _, _ => rfl)
    (fun i j _ a b1 b2 => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => exact F3.left_distrib a.1 b1 b2
      | Int.ofNat 1, Int.ofNat 0 => exact F3.left_distrib a b1.1 b2.1
      | Int.ofNat 0, Int.ofNat 0 => rfl
      | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
      | Int.ofNat 0, Int.negSucc _ => rfl
      | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
      | Int.ofNat 1, Int.negSucc _ => rfl
      | Int.ofNat (_ + 2), _ => rfl
      | Int.negSucc _, _ => rfl)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => exact F3.mul_assoc r a.1 b
      | Int.ofNat 1, Int.ofNat 0 => exact F3.mul_assoc r a b.1
      | Int.ofNat 0, Int.ofNat 0 => exact (f3_mul_zero r).symm
      | Int.ofNat 0, Int.ofNat (_ + 2) => exact (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc _ => exact (f3_mul_zero r).symm
      | Int.ofNat 1, Int.ofNat (_ + 1) => exact (f3_mul_zero r).symm
      | Int.ofNat 1, Int.negSucc _ => exact (f3_mul_zero r).symm
      | Int.ofNat (_ + 2), _ => exact (f3_mul_zero r).symm
      | Int.negSucc _, _ => exact (f3_mul_zero r).symm)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 =>
        exact f3_mul_smul_r r a.1 b
      | Int.ofNat 1, Int.ofNat 0 =>
        exact f3_mul_smul_r r a b.1
      | Int.ofNat 0, Int.ofNat 0 => exact (f3_mul_zero r).symm
      | Int.ofNat 0, Int.ofNat (_ + 2) => exact (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc _ => exact (f3_mul_zero r).symm
      | Int.ofNat 1, Int.ofNat (_ + 1) => exact (f3_mul_zero r).symm
      | Int.ofNat 1, Int.negSucc _ => exact (f3_mul_zero r).symm
      | Int.ofNat (_ + 2), _ => exact (f3_mul_zero r).symm
      | Int.negSucc _, _ => exact (f3_mul_zero r).symm)

private def eMulNeg1 : LinearMap F3 (grTensorVecSpace F3 ESp ESp (-1)) (ESp (-1)) :=
  grTensorLift
    (fun i j _ =>
      match i, j with
      | Int.ofNat 0, Int.negSucc 0 => fun a b => F3.mul a.1 b
      | Int.negSucc 0, Int.ofNat 0 => fun a b => F3.mul a b.1
      | _, _ => fun _ _ => f0)
    (fun i j _ a1 a2 b => by
      match i, j with
      | Int.ofNat 0, Int.negSucc 0 => exact f3_right_distrib a1.1 a2.1 b
      | Int.negSucc 0, Int.ofNat 0 => exact f3_right_distrib a1 a2 b.1
      | Int.ofNat 0, Int.ofNat _ => rfl
      | Int.ofNat 0, Int.negSucc (_ + 1) => rfl
      | Int.ofNat (_ + 1), _ => rfl
      | Int.negSucc 0, Int.ofNat (_ + 1) => rfl
      | Int.negSucc 0, Int.negSucc _ => rfl
      | Int.negSucc (_ + 1), _ => rfl)
    (fun i j _ a b1 b2 => by
      match i, j with
      | Int.ofNat 0, Int.negSucc 0 => exact F3.left_distrib a.1 b1 b2
      | Int.negSucc 0, Int.ofNat 0 => exact F3.left_distrib a b1.1 b2.1
      | Int.ofNat 0, Int.ofNat _ => rfl
      | Int.ofNat 0, Int.negSucc (_ + 1) => rfl
      | Int.ofNat (_ + 1), _ => rfl
      | Int.negSucc 0, Int.ofNat (_ + 1) => rfl
      | Int.negSucc 0, Int.negSucc _ => rfl
      | Int.negSucc (_ + 1), _ => rfl)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.negSucc 0 => exact F3.mul_assoc r a.1 b
      | Int.negSucc 0, Int.ofNat 0 => exact F3.mul_assoc r a b.1
      | Int.ofNat 0, Int.ofNat _ => exact (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc (_ + 1) => exact (f3_mul_zero r).symm
      | Int.ofNat (_ + 1), _ => exact (f3_mul_zero r).symm
      | Int.negSucc 0, Int.ofNat (_ + 1) => exact (f3_mul_zero r).symm
      | Int.negSucc 0, Int.negSucc _ => exact (f3_mul_zero r).symm
      | Int.negSucc (_ + 1), _ => exact (f3_mul_zero r).symm)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.negSucc 0 =>
        exact f3_mul_smul_r r a.1 b
      | Int.negSucc 0, Int.ofNat 0 =>
        exact f3_mul_smul_r r a b.1
      | Int.ofNat 0, Int.ofNat _ => exact (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc (_ + 1) => exact (f3_mul_zero r).symm
      | Int.ofNat (_ + 1), _ => exact (f3_mul_zero r).symm
      | Int.negSucc 0, Int.ofNat (_ + 1) => exact (f3_mul_zero r).symm
      | Int.negSucc 0, Int.negSucc _ => exact (f3_mul_zero r).symm
      | Int.negSucc (_ + 1), _ => exact (f3_mul_zero r).symm)

private def eMul : ∀ n, LinearMap F3 (grTensorVecSpace F3 ESp ESp n) (ESp n)
  | Int.ofNat 0 => eMul0
  | Int.ofNat 1 => eMul1
  | Int.negSucc 0 => eMulNeg1
  | _ => zeroLM F3 _ _

private def eUnit : ∀ n, LinearMap F3 (kGrVec F3 n) (ESp n)
  | Int.ofNat 0 =>
    { toFun := fun c => (c, f0)
      map_add := fun _ _ => rfl
      map_smul := fun r _ => Prod.ext rfl (f3_mul_zero r).symm }
  | _ => zeroLM F3 _ _

private def eDelta1Val : (grTensorVecSpace F3 ESp ESp 0).Carrier :=
  gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f1, f0)

private def eDeltaZVal : (grTensorVecSpace F3 ESp ESp 0).Carrier :=
  let T := grTensorVecSpace F3 ESp ESp 0
  T.add
    (T.add (gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0))
           (gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)))
    (T.add (gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1)
           (T.neg (gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1)))

private def eComul : ∀ n, LinearMap F3 (ESp n) (grTensorVecSpace F3 ESp ESp n)
  | Int.ofNat 0 =>
    let T := grTensorVecSpace F3 ESp ESp 0
    { toFun := fun p => T.add (T.smul p.1 eDelta1Val) (T.smul p.2 eDeltaZVal)
      map_add := fun p q => vs_lin_comb_add T p.1 q.1 p.2 q.2 eDelta1Val eDeltaZVal
      map_smul := fun r p => vs_lin_comb_smul T r p.1 p.2 eDelta1Val eDeltaZVal }
  | Int.ofNat 1 =>
    let T := grTensorVecSpace F3 ESp ESp 1
    { toFun := fun a =>
        T.add (gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl a (f1, f0))
              (gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0) a)
      map_add := fun a1 a2 => gt_prim_add (A := ESp) (n := 1) rfl rfl (f1, f0) a1 a2
      map_smul := fun r a => gt_prim_smul (A := ESp) (n := 1) rfl rfl (f1, f0) r a }
  | Int.negSucc 0 =>
    let T := grTensorVecSpace F3 ESp ESp (Int.negSucc 0)
    { toFun := fun b =>
        T.add (gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl b (f1, f0))
              (gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0) b)
      map_add := fun b1 b2 => gt_prim_add (A := ESp) (n := Int.negSucc 0) rfl rfl (f1, f0) b1 b2
      map_smul := fun r b => gt_prim_smul (A := ESp) (n := Int.negSucc 0) rfl rfl (f1, f0) r b }
  | _ => zeroLM F3 _ _

private lemma eDeltaZVal_eq :
    eDeltaZVal =
      (grTensorVecSpace F3 ESp ESp 0).add
        ((grTensorVecSpace F3 ESp ESp 0).add
          (gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0))
          (gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)))
        ((grTensorVecSpace F3 ESp ESp 0).add
          (gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1)
          ((grTensorVecSpace F3 ESp ESp 0).neg
            (gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1))) := rfl

private lemma eComul_1_one :
    (eComul 1).toFun f1 =
      (grTensorVecSpace F3 ESp ESp 1).add
        (gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl f1 (f1, f0))
        (gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0) f1) := rfl

private lemma eComul_m1_one :
    (eComul (Int.negSucc 0)).toFun f1 =
      (grTensorVecSpace F3 ESp ESp (Int.negSucc 0)).add
        (gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl f1 (f1, f0))
        (gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0) f1) := rfl

private lemma gtMiddleSwap_pure {K : FieldStruct} {A B C D : GrVecSpace K}
    {n i j p q r s : Int} (hij : i + j = n) (hpq : p + q = i) (hrs : r + s = j)
    (a : (A p).Carrier) (b : (B q).Carrier) (c : (C r).Carrier) (d : (D s).Carrier) :
    (gtMiddleSwap A B C D n).toFun (gtPure i j hij (gtPure p q hpq a b) (gtPure r s hrs c d)) =
    (grTensorVecSpace K (grTensorVecSpace K A C) (grTensorVecSpace K B D) n).smul
      (koszulSign K q r)
      (gtPure (p + r) (q + s) (by omega)
        (gtPure p r rfl a c) (gtPure q s rfl b d)) := rfl

private lemma gtLUnit_zero {K : FieldStruct} {A : GrVecSpace K} {n : Int}
    (h : 0 + n = n) (c : K.Carrier) (a : (A n).Carrier) :
    (gtLUnit K A n).toFun (gtPure (A := kGrVec K) (B := A) 0 n h c a) = (A n).smul c a := by
  change (if hj : n = n then (A n).smul (kGrEval K 0 c) (hj ▸ a) else (A n).zero) = (A n).smul c a
  rw [dif_pos rfl]; rfl

private lemma gtLUnit_ne {K : FieldStruct} {A : GrVecSpace K} {n i j : Int}
    (h : i + j = n) (hne : j ≠ n) (c : (kGrVec K i).Carrier) (a : (A j).Carrier) :
    (gtLUnit K A n).toFun (gtPure (A := kGrVec K) (B := A) i j h c a) = (A n).zero := by
  change (if hj : j = n then (A n).smul (kGrEval K i c) (hj ▸ a) else (A n).zero) = (A n).zero
  rw [dif_neg hne]

private lemma gtRUnit_zero {K : FieldStruct} {A : GrVecSpace K} {n : Int}
    (h : n + 0 = n) (a : (A n).Carrier) (c : K.Carrier) :
    (gtRUnit K A n).toFun (gtPure (A := A) (B := kGrVec K) n 0 h a c) = (A n).smul c a := by
  change (if hi : n = n then (A n).smul (kGrEval K 0 c) (hi ▸ a) else (A n).zero) = (A n).smul c a
  rw [dif_pos rfl]; rfl

private lemma gtRUnit_ne {K : FieldStruct} {A : GrVecSpace K} {n i j : Int}
    (h : i + j = n) (hne : i ≠ n) (a : (A i).Carrier) (c : (kGrVec K j).Carrier) :
    (gtRUnit K A n).toFun (gtPure (A := A) (B := kGrVec K) i j h a c) = (A n).zero := by
  change (if hi : i = n then (A n).smul (kGrEval K j c) (hi ▸ a) else (A n).zero) = (A n).zero
  rw [dif_neg hne]

private lemma f3_assoc_01m1 (a1 a2 b c : F3.Carrier) :
    F3.mul (F3.mul a1 b) c = F3.add (F3.mul a1 (F3.mul b c)) (F3.mul a2 f0) := by
  rw [f3_mul_zero, f3_add_zero, F3.mul_assoc]

private lemma f3_assoc_0m11_full (a1 a2 b c : F3.Carrier) :
    F3.neg (F3.mul (F3.mul a1 b) c) = F3.add (F3.mul a1 (F3.neg (F3.mul b c))) (F3.mul a2 f0) := by
  rw [f3_mul_zero, f3_add_zero, F3.mul_assoc, f3_neg_mul_right]

private def eCounit : ∀ n, LinearMap F3 (ESp n) (kGrVec F3 n)
  | Int.ofNat 0 =>
    { toFun := fun p => p.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  | _ => zeroLM F3 _ _

private def eAntipode : ∀ n, LinearMap F3 (ESp n) (ESp n)
  | Int.ofNat 0 => idLM F3 (ESp 0)
  | Int.ofNat 1 =>
    { toFun := F3.neg
      map_add := f3_neg_add
      map_smul := fun r a => (f3_neg_mul_right r a).symm }
  | Int.negSucc 0 =>
    { toFun := F3.neg
      map_add := f3_neg_add
      map_smul := fun r b => (f3_neg_mul_right r b).symm }
  | _ => zeroLM F3 _ _

-- Helper to prove equality of linear maps out of ESp 0 by checking (1, 0) and (0, 1)
private lemma esp0_hom_ext {U : VecSpace F3} {f g : LinearMap F3 (ESp 0) U}
    (h1 : f.toFun (f1, f0) = g.toFun (f1, f0))
    (hz : f.toFun (f0, f1) = g.toFun (f0, f1)) : f = g := by
  apply lm_ext
  intro p
  have hp : p = (ESp 0).add ((ESp 0).smul p.1 (f1, f0)) ((ESp 0).smul p.2 (f0, f1)) :=
    f3_pair_decomp p.1 p.2
  calc f.toFun p
      = f.toFun ((ESp 0).add ((ESp 0).smul p.1 (f1, f0)) ((ESp 0).smul p.2 (f0, f1))) := congrArg f.toFun hp
    _ = U.add (f.toFun ((ESp 0).smul p.1 (f1, f0))) (f.toFun ((ESp 0).smul p.2 (f0, f1))) := f.map_add _ _
    _ = U.add (U.smul p.1 (f.toFun (f1, f0))) (U.smul p.2 (f.toFun (f0, f1))) := congrArg₂ U.add (f.map_smul _ _) (f.map_smul _ _)
    _ = U.add (U.smul p.1 (g.toFun (f1, f0))) (U.smul p.2 (g.toFun (f0, f1))) := by rw [h1, hz]
    _ = U.add (g.toFun ((ESp 0).smul p.1 (f1, f0))) (g.toFun ((ESp 0).smul p.2 (f0, f1))) := (congrArg₂ U.add (g.map_smul _ _) (g.map_smul _ _)).symm
    _ = g.toFun ((ESp 0).add ((ESp 0).smul p.1 (f1, f0)) ((ESp 0).smul p.2 (f0, f1))) := (g.map_add _ _).symm
    _ = g.toFun p := congrArg g.toFun hp.symm

private lemma esp1_hom_ext {U : VecSpace F3} {f g : LinearMap F3 (ESp 1) U}
    (h1 : f.toFun f1 = g.toFun f1) : f = g := by
  apply lm_ext
  intro a
  have ha : a = (ESp 1).smul a f1 := (f3_mul_one a).symm
  calc f.toFun a = f.toFun ((ESp 1).smul a f1) := congrArg f.toFun ha
    _ = U.smul a (f.toFun f1) := f.map_smul a f1
    _ = U.smul a (g.toFun f1) := congrArg (U.smul a) h1
    _ = g.toFun ((ESp 1).smul a f1) := (g.map_smul a f1).symm
    _ = g.toFun a := congrArg g.toFun ha.symm

private lemma espNeg1_hom_ext {U : VecSpace F3} {f g : LinearMap F3 (ESp (Int.negSucc 0)) U}
    (h1 : f.toFun f1 = g.toFun f1) : f = g := by
  apply lm_ext
  intro b
  have hb : b = (ESp (Int.negSucc 0)).smul b f1 := (f3_mul_one b).symm
  calc f.toFun b = f.toFun ((ESp (Int.negSucc 0)).smul b f1) := congrArg f.toFun hb
    _ = U.smul b (f.toFun f1) := f.map_smul b f1
    _ = U.smul b (g.toFun f1) := congrArg (U.smul b) h1
    _ = g.toFun ((ESp (Int.negSucc 0)).smul b f1) := (g.map_smul b f1).symm
    _ = g.toFun b := congrArg g.toFun hb.symm

private lemma esp_other_zero {n : Int} (h0 : n ≠ 0) (h1 : n ≠ 1) (hm1 : n ≠ -1)
    (x : (ESp n).Carrier) : x = (ESp n).zero := by
  match n with
  | Int.ofNat 0 => exact False.elim (h0 rfl)
  | Int.ofNat 1 => exact False.elim (h1 rfl)
  | Int.negSucc 0 => exact False.elim (hm1 rfl)
  | Int.ofNat (_ + 2) => cases x; rfl
  | Int.negSucc (_ + 1) => cases x; rfl

private lemma grTensor3L_hom_ext {K : FieldStruct} {A B C : GrVecSpace K} {n : Int} {U : VecSpace K}
    {f g : LinearMap K (grTensorVecSpace K (grTensorVecSpace K A B) C n) U}
    (h : ∀ k l (hkl : k + l = n) i j (hij : i + j = k) a b c,
      f.toFun (gtPure k l hkl (gtPure i j hij a b) c) =
      g.toFun (gtPure k l hkl (gtPure i j hij a b) c)) : f = g := by
  apply grTensor_hom_ext
  intro k l hkl ab c
  let f1 : LinearMap K (grTensorVecSpace K A B k) U :=
    compLM f { toFun := fun x => gtPure k l hkl x c
               map_add := fun x1 x2 => gtPure_add_left k l hkl x1 x2 c
               map_smul := fun r x => gtPure_smul_left k l hkl r x c }
  let g1 : LinearMap K (grTensorVecSpace K A B k) U :=
    compLM g { toFun := fun x => gtPure k l hkl x c
               map_add := fun x1 x2 => gtPure_add_left k l hkl x1 x2 c
               map_smul := fun r x => gtPure_smul_left k l hkl r x c }
  have hfg : f1 = g1 := grTensor_hom_ext (fun i j hij a b => h k l hkl i j hij a b c)
  exact congrArg (fun φ => φ.toFun ab) hfg

-- Helper to rearrange sums in any VecSpace K
private lemma vs_add_4 {K : FieldStruct} (V : VecSpace K) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private lemma f3_assoc_000 (a1 a2 b1 b2 c1 c2 : F3.Carrier) :
    F3.add (F3.mul (F3.mul a1 b1) c2) (F3.mul (F3.add (F3.mul a1 b2) (F3.mul a2 b1)) c1) =
    F3.add (F3.mul a1 (F3.add (F3.mul b1 c2) (F3.mul b2 c1))) (F3.mul a2 (F3.mul b1 c1)) := by
  rw [f3_right_distrib, F3.left_distrib, F3.mul_assoc, F3.mul_assoc, F3.mul_assoc, F3.add_assoc]

private lemma f3_assoc_0m11 (a b c : F3.Carrier) :
    F3.neg (F3.mul (F3.mul a b) c) = F3.mul a (F3.neg (F3.mul b c)) := by
  rw [F3.mul_assoc, f3_neg_mul_right]

private lemma f3_assoc_1m10 (a b c1 c2 : F3.Carrier) :
    F3.add (F3.mul f0 c2) (F3.mul (F3.mul a b) c1) = F3.mul a (F3.mul b c1) := by
  rw [f3_zero_mul, f3_zero_add, F3.mul_assoc]

private lemma f3_assoc_m110 (a b c1 c2 : F3.Carrier) :
    F3.add (F3.mul f0 c2) (F3.mul (F3.neg (F3.mul a b)) c1) = F3.neg (F3.mul a (F3.mul b c1)) := by
  rw [f3_zero_mul, f3_zero_add, f3_neg_mul_left, F3.mul_assoc]

private lemma eHopf_mul_assoc (n : Int) :
    compLM (eMul n) (gtMap eMul (fun m => idLM F3 (ESp m)) n) =
    compLM (eMul n) (compLM (gtMap (fun m => idLM F3 (ESp m)) eMul n) (gtAssoc ESp ESp ESp n)) := by
  apply grTensor3L_hom_ext
  intro k l hkl i j hij a b c
  subst hij
  match n with
  | Int.ofNat 0 =>
    by_cases hi : i = Int.ofNat 0 ∨ i = Int.ofNat 1 ∨ i = Int.negSucc 0
    · by_cases hj : j = Int.ofNat 0 ∨ j = Int.ofNat 1 ∨ j = Int.negSucc 0
      · by_cases hl : l = Int.ofNat 0 ∨ l = Int.ofNat 1 ∨ l = Int.negSucc 0
        · rcases hi with rfl | rfl | rfl <;>
          rcases hj with rfl | rfl | rfl <;>
          rcases hl with rfl | rfl | rfl <;>
          (try (exfalso; exact absurd hkl (by decide)))
          · exact Prod.ext (F3.mul_assoc a.1 b.1 c.1) (f3_assoc_000 a.1 a.2 b.1 b.2 c.1 c.2)
          · exact Prod.ext (f3_mul_zero a.1).symm (f3_assoc_01m1 a.1 a.2 b c)
          · exact Prod.ext (f3_mul_zero a.1).symm (f3_assoc_0m11_full a.1 a.2 b c)
          · exact Prod.ext rfl (F3.mul_assoc a b.1 c)
          · exact Prod.ext (f3_zero_mul c.1) (f3_assoc_1m10 a b c.1 c.2)
          · exact Prod.ext rfl (congrArg F3.neg (F3.mul_assoc a b.1 c))
          · exact Prod.ext (f3_zero_mul c.1) (f3_assoc_m110 a b c.1 c.2)
        · have hc : c = (ESp l).zero := esp_other_zero (fun h => hl (Or.inl h))
            (fun h => hl (Or.inr (Or.inl h))) (fun h => hl (Or.inr (Or.inr h))) c
          rw [hc, gtPure_zero_right, lm_map_zero, lm_map_zero]
      · have hb : b = (ESp j).zero := esp_other_zero (fun h => hj (Or.inl h))
          (fun h => hj (Or.inr (Or.inl h))) (fun h => hj (Or.inr (Or.inr h))) b
        rw [hb, gtPure_zero_right, gtPure_zero_left, lm_map_zero, lm_map_zero]
    · have ha : a = (ESp i).zero := esp_other_zero (fun h => hi (Or.inl h))
        (fun h => hi (Or.inr (Or.inl h))) (fun h => hi (Or.inr (Or.inr h))) a
      rw [ha, gtPure_zero_left, gtPure_zero_left, lm_map_zero, lm_map_zero]
  | Int.ofNat 1 =>
    by_cases hi : i = Int.ofNat 0 ∨ i = Int.ofNat 1 ∨ i = Int.negSucc 0
    · by_cases hj : j = Int.ofNat 0 ∨ j = Int.ofNat 1 ∨ j = Int.negSucc 0
      · by_cases hl : l = Int.ofNat 0 ∨ l = Int.ofNat 1 ∨ l = Int.negSucc 0
        · rcases hi with rfl | rfl | rfl <;>
          rcases hj with rfl | rfl | rfl <;>
          rcases hl with rfl | rfl | rfl <;>
          (try (exfalso; exact absurd hkl (by decide)))
          · exact F3.mul_assoc a.1 b.1 c
          · exact F3.mul_assoc a.1 b c.1
          · exact F3.mul_assoc a b.1 c.1
          · exact (f3_mul_zero a).symm
          · exact f3_zero_mul c
          · exact f3_zero_mul c
        · have hc : c = (ESp l).zero := esp_other_zero (fun h => hl (Or.inl h))
            (fun h => hl (Or.inr (Or.inl h))) (fun h => hl (Or.inr (Or.inr h))) c
          rw [hc, gtPure_zero_right, lm_map_zero, lm_map_zero]
      · have hb : b = (ESp j).zero := esp_other_zero (fun h => hj (Or.inl h))
          (fun h => hj (Or.inr (Or.inl h))) (fun h => hj (Or.inr (Or.inr h))) b
        rw [hb, gtPure_zero_right, gtPure_zero_left, lm_map_zero, lm_map_zero]
    · have ha : a = (ESp i).zero := esp_other_zero (fun h => hi (Or.inl h))
        (fun h => hi (Or.inr (Or.inl h))) (fun h => hi (Or.inr (Or.inr h))) a
      rw [ha, gtPure_zero_left, gtPure_zero_left, lm_map_zero, lm_map_zero]
  | Int.negSucc 0 =>
    by_cases hi : i = Int.ofNat 0 ∨ i = Int.ofNat 1 ∨ i = Int.negSucc 0
    · by_cases hj : j = Int.ofNat 0 ∨ j = Int.ofNat 1 ∨ j = Int.negSucc 0
      · by_cases hl : l = Int.ofNat 0 ∨ l = Int.ofNat 1 ∨ l = Int.negSucc 0
        · rcases hi with rfl | rfl | rfl <;>
          rcases hj with rfl | rfl | rfl <;>
          rcases hl with rfl | rfl | rfl <;>
          (try (exfalso; exact absurd hkl (by decide)))
          · exact F3.mul_assoc a.1 b.1 c
          · exact F3.mul_assoc a.1 b c.1
          · exact f3_zero_mul c
          · exact F3.mul_assoc a b.1 c.1
          · exact f3_zero_mul c
          · exact (f3_mul_zero a).symm
        · have hc : c = (ESp l).zero := esp_other_zero (fun h => hl (Or.inl h))
            (fun h => hl (Or.inr (Or.inl h))) (fun h => hl (Or.inr (Or.inr h))) c
          rw [hc, gtPure_zero_right, lm_map_zero, lm_map_zero]
      · have hb : b = (ESp j).zero := esp_other_zero (fun h => hj (Or.inl h))
          (fun h => hj (Or.inr (Or.inl h))) (fun h => hj (Or.inr (Or.inr h))) b
        rw [hb, gtPure_zero_right, gtPure_zero_left, lm_map_zero, lm_map_zero]
    · have ha : a = (ESp i).zero := esp_other_zero (fun h => hi (Or.inl h))
        (fun h => hi (Or.inr (Or.inl h))) (fun h => hi (Or.inr (Or.inr h))) a
      rw [ha, gtPure_zero_left, gtPure_zero_left, lm_map_zero, lm_map_zero]
  | Int.ofNat (_ + 2) => rfl
  | Int.negSucc (_ + 1) => rfl

private lemma f3_lunit_0 (c a2 : F3.Carrier) :
    F3.add (F3.mul c a2) (F3.mul f0 a2) = F3.mul c a2 := by
  rw [f3_zero_mul, f3_add_zero]

private lemma f3_lunit_0_pair (c a1 a2 : F3.Carrier) :
    F3.add (F3.mul c a2) (F3.mul f0 a1) = F3.mul c a2 := by
  rw [f3_zero_mul, f3_add_zero]

private lemma f3_runit_0_pair (a1 a2 c : F3.Carrier) :
    F3.add (F3.mul a1 f0) (F3.mul a2 c) = F3.mul c a2 := by
  rw [f3_mul_zero, f3_zero_add, F3.mul_comm]

private lemma eHopf_mul_left_unit (n : Int) :
    compLM (eMul n) (gtMap eUnit (fun m => idLM F3 (ESp m)) n) = gtLUnit F3 ESp n := by
  apply grTensor_hom_ext
  intro i j hij c a
  match i with
  | Int.ofNat 0 =>
    have hj : j = n := by change 0 + j = n at hij; omega
    subst hj
    match j with
    | Int.ofNat 0 => exact Prod.ext rfl (f3_lunit_0_pair c a.1 a.2)
    | Int.ofNat 1 => rfl
    | Int.negSucc 0 => rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc (_ + 1) => rfl
  | Int.ofNat (k + 1) =>
    cases c
    have hne : j ≠ n := by change (k + 1 : Int) + j = n at hij; omega
    rw [gtLUnit_ne hij hne PUnit.unit a]
    change (eMul n).toFun (gtPure (Int.ofNat (k + 1)) j hij (ESp (Int.ofNat (k + 1))).zero a) = (ESp n).zero
    rw [gtPure_zero_left, lm_map_zero]
  | Int.negSucc k =>
    cases c
    have hne : j ≠ n := by omega
    rw [gtLUnit_ne hij hne PUnit.unit a]
    change (eMul n).toFun (gtPure (Int.negSucc k) j hij (ESp (Int.negSucc k)).zero a) = (ESp n).zero
    rw [gtPure_zero_left, lm_map_zero]

private lemma eHopf_mul_right_unit (n : Int) :
    compLM (eMul n) (gtMap (fun m => idLM F3 (ESp m)) eUnit n) = gtRUnit F3 ESp n := by
  apply grTensor_hom_ext
  intro i j hij a c
  match j with
  | Int.ofNat 0 =>
    have hi : i = n := by change i + 0 = n at hij; omega
    subst hi
    match i with
    | Int.ofNat 0 => exact Prod.ext (F3.mul_comm a.1 c) (f3_runit_0_pair a.1 a.2 c)
    | Int.ofNat 1 => exact F3.mul_comm a c
    | Int.negSucc 0 => exact F3.mul_comm a c
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc (_ + 1) => rfl
  | Int.ofNat (k + 1) =>
    cases c
    have hne : i ≠ n := by change i + (k + 1 : Int) = n at hij; omega
    rw [gtRUnit_ne hij hne a PUnit.unit]
    change (eMul n).toFun (gtPure i (Int.ofNat (k + 1)) hij a (ESp (Int.ofNat (k + 1))).zero) = (ESp n).zero
    rw [gtPure_zero_right, lm_map_zero]
  | Int.negSucc k =>
    cases c
    have hne : i ≠ n := by omega
    rw [gtRUnit_ne hij hne a PUnit.unit]
    change (eMul n).toFun (gtPure i (Int.negSucc k) hij a (ESp (Int.negSucc k)).zero) = (ESp n).zero
    rw [gtPure_zero_right, lm_map_zero]

private lemma eComul_0_one : (eComul 0).toFun (f1, f0) = eDelta1Val := by
  let T0 := grTensorVecSpace F3 ESp ESp 0
  change T0.add (T0.smul f1 eDelta1Val) (T0.smul f0 eDeltaZVal) = eDelta1Val
  rw [T0.one_smul, vs_zero_smul, vs_add_zero]

private lemma eComul_0_z : (eComul 0).toFun (f0, f1) = eDeltaZVal := by
  let T0 := grTensorVecSpace F3 ESp ESp 0
  change T0.add (T0.smul f0 eDelta1Val) (T0.smul f1 eDeltaZVal) = eDeltaZVal
  rw [vs_zero_smul, T0.zero_add, T0.one_smul]

private lemma eHopf_coassoc (n : Int) :
    compLM (gtAssoc ESp ESp ESp n) (compLM (gtMap eComul (fun m => idLM F3 (ESp m)) n) (eComul n)) =
    compLM (gtMap (fun m => idLM F3 (ESp m)) eComul n) (eComul n) := by
  match n with
  | Int.ofNat 0 =>
    apply esp0_hom_ext
    · change (gtAssoc ESp ESp ESp 0).toFun
          ((gtMap eComul (fun m => idLM F3 (ESp m)) 0).toFun ((eComul 0).toFun (f1, f0))) =
        (gtMap (fun m => idLM F3 (ESp m)) eComul 0).toFun ((eComul 0).toFun (f1, f0))
      rw [eComul_0_one]
      change (gtAssoc ESp ESp ESp 0).toFun (gtPure 0 0 rfl ((eComul 0).toFun (f1, f0)) (f1, f0)) =
        gtPure 0 0 rfl (f1, f0) ((eComul 0).toFun (f1, f0))
      rw [eComul_0_one]; rfl
    · let T := grTensorVecSpace F3 ESp (grTensorVecSpace F3 ESp ESp) 0
      let gL := compLM (gtAssoc ESp ESp ESp 0) (gtMap eComul (fun m => idLM F3 (ESp m)) 0)
      let gR := gtMap (fun m => idLM F3 (ESp m)) eComul 0
      change gL.toFun ((eComul 0).toFun (f0, f1)) = gR.toFun ((eComul 0).toFun (f0, f1))
      rw [eComul_0_z, eDeltaZVal_eq,
          gL.map_add, gL.map_add, gL.map_add, lm_map_neg gL,
          gR.map_add, gR.map_add, gR.map_add, lm_map_neg gR]
      have ht1 : gL.toFun (gtPure 0 0 rfl (f0, f1) (f1, f0)) =
          T.add
            (T.add (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f0, f1) (gtPure 0 0 rfl (f1, f0) (f1, f0)))
                   (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 0 0 rfl (f0, f1) (f1, f0))))
            (T.add (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0)))
                   (T.neg (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 (gtPure 1 0 rfl f1 (f1, f0))))) := by
        change (gtAssoc ESp ESp ESp 0).toFun (gtPure (A := grTensorVecSpace F3 ESp ESp) (B := ESp) 0 0 rfl ((eComul 0).toFun (f0, f1)) (f1, f0)) = _
        rw [eComul_0_z, eDeltaZVal_eq]
        erw [gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), gtPure_neg_left (A := grTensorVecSpace F3 ESp ESp),
            (gtAssoc ESp ESp ESp 0).map_add, (gtAssoc ESp ESp ESp 0).map_add,
            (gtAssoc ESp ESp ESp 0).map_add, lm_map_neg]
        rfl
      have ht2 : gL.toFun (gtPure 0 0 rfl (f1, f0) (f0, f1)) =
          gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 0 0 rfl (f1, f0) (f0, f1)) := by
        change (gtAssoc ESp ESp ESp 0).toFun (gtPure 0 0 rfl ((eComul 0).toFun (f1, f0)) (f0, f1)) = _
        rw [eComul_0_one]; rfl
      have ht3 : gL.toFun (gtPure 1 (Int.negSucc 0) rfl f1 f1) =
          T.add (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1))
                (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 1 (Int.negSucc 0) rfl f1 f1)) := by
        change (gtAssoc ESp ESp ESp 0).toFun (gtPure (A := grTensorVecSpace F3 ESp ESp) (B := ESp) 1 (Int.negSucc 0) rfl ((eComul 1).toFun f1) f1) = _
        erw [eComul_1_one, gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), (gtAssoc ESp ESp ESp 0).map_add]; rfl
      have ht4 : gL.toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) =
          T.add (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 (gtPure 0 1 rfl (f1, f0) f1))
                (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure (Int.negSucc 0) 1 rfl f1 f1)) := by
        change (gtAssoc ESp ESp ESp 0).toFun (gtPure (A := grTensorVecSpace F3 ESp ESp) (B := ESp) (Int.negSucc 0) 1 rfl ((eComul (Int.negSucc 0)).toFun f1) f1) = _
        erw [eComul_m1_one, gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), (gtAssoc ESp ESp ESp 0).map_add]; rfl
      have hr1 : gR.toFun (gtPure 0 0 rfl (f0, f1) (f1, f0)) =
          gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f0, f1) (gtPure 0 0 rfl (f1, f0) (f1, f0)) := by
        change gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f0, f1) ((eComul 0).toFun (f1, f0)) = _
        rw [eComul_0_one]; rfl
      have hr2 : gR.toFun (gtPure 0 0 rfl (f1, f0) (f0, f1)) =
          T.add
            (T.add (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 0 0 rfl (f0, f1) (f1, f0)))
                   (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 0 0 rfl (f1, f0) (f0, f1))))
            (T.add (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 1 (Int.negSucc 0) rfl f1 f1))
                   (T.neg (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure (Int.negSucc 0) 1 rfl f1 f1)))) := by
        change gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) 0 0 rfl (f1, f0) ((eComul 0).toFun (f0, f1)) = _
        erw [eComul_0_z, eDeltaZVal_eq, gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), gtPure_neg_right (B := grTensorVecSpace F3 ESp ESp)]; rfl
      have hr3 : gR.toFun (gtPure 1 (Int.negSucc 0) rfl f1 f1) =
          T.add (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0)))
                (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1)) := by
        change gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) 1 (Int.negSucc 0) rfl f1 ((eComul (Int.negSucc 0)).toFun f1) = _
        erw [eComul_m1_one, gtPure_add_right (B := grTensorVecSpace F3 ESp ESp)]; rfl
      have hr4 : gR.toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) =
          T.add (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 (gtPure 1 0 rfl f1 (f1, f0)))
                (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 (gtPure 0 1 rfl (f1, f0) f1)) := by
        change gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (Int.negSucc 0) 1 rfl f1 ((eComul 1).toFun f1) = _
        erw [eComul_1_one, gtPure_add_right (B := grTensorVecSpace F3 ESp ESp)]; rfl
      rw [ht1, ht2, ht3, ht4, hr1, hr2, hr3, hr4, vs_neg_add, vs_neg_add]
      let tA := gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f0, f1) (gtPure 0 0 rfl (f1, f0) (f1, f0))
      let tB := gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 0 0 rfl (f0, f1) (f1, f0))
      let tC := gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0))
      let tD := T.neg (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 (gtPure 1 0 rfl f1 (f1, f0)))
      let tE := gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 0 0 rfl (f1, f0) (f0, f1))
      let tF := gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1)
      let tG := gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure 1 (Int.negSucc 0) rfl f1 f1)
      let tH := T.neg (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 (gtPure 0 1 rfl (f1, f0) f1))
      let tI := T.neg (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (n := 0) 0 0 rfl (f1, f0) (gtPure (Int.negSucc 0) 1 rfl f1 f1))
      change T.add (T.add (T.add (T.add tA tB) (T.add tC tD)) tE) (T.add (T.add tF tG) (T.add tH tI)) =
             T.add (T.add tA (T.add (T.add tB tE) (T.add tG tI))) (T.add (T.add tC tF) (T.add tD tH))
      rw [vs_add_4 T tF tG tH tI,
          T.add_assoc (T.add tA tB) (T.add tC tD) tE,
          T.add_comm (T.add tC tD) tE,
          ← T.add_assoc (T.add tA tB) tE (T.add tC tD),
          T.add_comm (T.add tF tH) (T.add tG tI),
          vs_add_4 T (T.add (T.add tA tB) tE) (T.add tC tD) (T.add tG tI) (T.add tF tH),
          T.add_assoc tA tB tE,
          T.add_assoc tA (T.add tB tE) (T.add tG tI),
          vs_add_4 T tC tD tF tH]
  | Int.ofNat 1 =>
    apply esp1_hom_ext
    let T := grTensorVecSpace F3 ESp (grTensorVecSpace F3 ESp ESp) 1
    change T.add
      ((gtAssoc ESp ESp ESp 1).toFun (gtPure (A := grTensorVecSpace F3 ESp ESp) (B := ESp) 1 0 rfl ((eComul 1).toFun f1) (f1, f0)))
      ((gtAssoc ESp ESp ESp 1).toFun (gtPure (A := grTensorVecSpace F3 ESp ESp) (B := ESp) 0 1 rfl ((eComul 0).toFun (f1, f0)) f1)) =
      T.add
      (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) 1 0 rfl f1 ((eComul 0).toFun (f1, f0)))
      (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) 0 1 rfl (f1, f0) ((eComul 1).toFun f1))
    erw [eComul_0_one, eComul_1_one, gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), (gtAssoc ESp ESp ESp 1).map_add, gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), T.add_assoc]
    rfl
  | Int.negSucc 0 =>
    apply espNeg1_hom_ext
    let T := grTensorVecSpace F3 ESp (grTensorVecSpace F3 ESp ESp) (Int.negSucc 0)
    change T.add
      ((gtAssoc ESp ESp ESp (Int.negSucc 0)).toFun (gtPure (A := grTensorVecSpace F3 ESp ESp) (B := ESp) (Int.negSucc 0) 0 rfl ((eComul (Int.negSucc 0)).toFun f1) (f1, f0)))
      ((gtAssoc ESp ESp ESp (Int.negSucc 0)).toFun (gtPure (A := grTensorVecSpace F3 ESp ESp) (B := ESp) 0 (Int.negSucc 0) rfl ((eComul 0).toFun (f1, f0)) f1)) =
      T.add
      (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) (Int.negSucc 0) 0 rfl f1 ((eComul 0).toFun (f1, f0)))
      (gtPure (A := ESp) (B := grTensorVecSpace F3 ESp ESp) 0 (Int.negSucc 0) rfl (f1, f0) ((eComul (Int.negSucc 0)).toFun f1))
    erw [eComul_0_one, eComul_m1_one, gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), (gtAssoc ESp ESp ESp (Int.negSucc 0)).map_add, gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), T.add_assoc]
    rfl
  | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
  | Int.negSucc (_ + 1) => apply lm_ext; intro x; cases x; rfl

private lemma eHopf_counit_left (n : Int) :
    compLM (gtLUnit F3 ESp n) (compLM (gtMap eCounit (fun m => idLM F3 (ESp m)) n) (eComul n)) =
    idLM F3 (ESp n) := by
  match n with
  | Int.ofNat 0 =>
    apply esp0_hom_ext
    · change (gtLUnit F3 ESp 0).toFun ((gtMap eCounit (fun m => idLM F3 (ESp m)) 0).toFun ((eComul 0).toFun (f1, f0))) = (f1, f0)
      rw [eComul_0_one]
      change (gtLUnit F3 ESp 0).toFun (gtPure (A := kGrVec F3) (B := ESp) 0 0 rfl f1 (f1, f0)) = (f1, f0)
      erw [gtLUnit_zero]; rfl
    · let g := compLM (gtLUnit F3 ESp 0) (gtMap eCounit (fun m => idLM F3 (ESp m)) 0)
      change g.toFun ((eComul 0).toFun (f0, f1)) = (f0, f1)
      rw [eComul_0_z, eDeltaZVal_eq, g.map_add, g.map_add, g.map_add, lm_map_neg g]
      have h1 : g.toFun (gtPure 0 0 rfl (f0, f1) (f1, f0)) = (f0, f0) := by
        change (gtLUnit F3 ESp 0).toFun (gtPure (A := kGrVec F3) (B := ESp) 0 0 rfl f0 (f1, f0)) = (f0, f0)
        erw [gtLUnit_zero]; rfl
      have h2 : g.toFun (gtPure 0 0 rfl (f1, f0) (f0, f1)) = (f0, f1) := by
        change (gtLUnit F3 ESp 0).toFun (gtPure (A := kGrVec F3) (B := ESp) 0 0 rfl f1 (f0, f1)) = (f0, f1)
        erw [gtLUnit_zero]; rfl
      have h3 : g.toFun (gtPure 1 (Int.negSucc 0) rfl f1 f1) = (f0, f0) := by
        change (gtLUnit F3 ESp 0).toFun (gtPure (A := kGrVec F3) (B := ESp) 1 (Int.negSucc 0) rfl PUnit.unit f1) = (f0, f0)
        exact gtLUnit_ne (A := ESp) (i := 1) (j := Int.negSucc 0) (n := 0) rfl (by decide) PUnit.unit f1
      have h4 : g.toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (f0, f0) := by
        change (gtLUnit F3 ESp 0).toFun (gtPure (A := kGrVec F3) (B := ESp) (Int.negSucc 0) 1 rfl PUnit.unit f1) = (f0, f0)
        exact gtLUnit_ne (A := ESp) (i := Int.negSucc 0) (j := 1) (n := 0) rfl (by decide) PUnit.unit f1
      rw [h1, h2, h3, h4]; rfl
  | Int.ofNat 1 =>
    apply esp1_hom_ext
    let g := compLM (gtLUnit F3 ESp 1) (gtMap eCounit (fun m => idLM F3 (ESp m)) 1)
    change g.toFun ((eComul 1).toFun f1) = f1
    rw [eComul_1_one, g.map_add]
    have h1 : g.toFun (gtPure 1 0 rfl f1 (f1, f0)) = f0 := by
      change (gtLUnit F3 ESp 1).toFun (gtPure (A := kGrVec F3) (B := ESp) 1 0 rfl PUnit.unit (f1, f0)) = f0
      exact gtLUnit_ne (A := ESp) (i := 1) (j := 0) (n := 1) rfl (by decide) PUnit.unit (f1, f0)
    have h2 : g.toFun (gtPure 0 1 rfl (f1, f0) f1) = f1 := by
      change (gtLUnit F3 ESp 1).toFun (gtPure (A := kGrVec F3) (B := ESp) 0 1 rfl f1 f1) = f1
      erw [gtLUnit_zero]; rfl
    rw [h1, h2]; rfl
  | Int.negSucc 0 =>
    apply espNeg1_hom_ext
    let g := compLM (gtLUnit F3 ESp (Int.negSucc 0)) (gtMap eCounit (fun m => idLM F3 (ESp m)) (Int.negSucc 0))
    change g.toFun ((eComul (Int.negSucc 0)).toFun f1) = f1
    rw [eComul_m1_one, g.map_add]
    have h1 : g.toFun (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0)) = f0 := by
      change (gtLUnit F3 ESp (Int.negSucc 0)).toFun (gtPure (A := kGrVec F3) (B := ESp) (Int.negSucc 0) 0 rfl PUnit.unit (f1, f0)) = f0
      exact gtLUnit_ne (A := ESp) (i := Int.negSucc 0) (j := 0) (n := Int.negSucc 0) rfl (by decide) PUnit.unit (f1, f0)
    have h2 : g.toFun (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1) = f1 := by
      change (gtLUnit F3 ESp (Int.negSucc 0)).toFun (gtPure (A := kGrVec F3) (B := ESp) 0 (Int.negSucc 0) rfl f1 f1) = f1
      erw [gtLUnit_zero]; rfl
    rw [h1, h2]; rfl
  | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
  | Int.negSucc (_ + 1) => apply lm_ext; intro x; cases x; rfl

private lemma eHopf_counit_right (n : Int) :
    compLM (gtRUnit F3 ESp n) (compLM (gtMap (fun m => idLM F3 (ESp m)) eCounit n) (eComul n)) =
    idLM F3 (ESp n) := by
  match n with
  | Int.ofNat 0 =>
    apply esp0_hom_ext
    · change (gtRUnit F3 ESp 0).toFun ((gtMap (fun m => idLM F3 (ESp m)) eCounit 0).toFun ((eComul 0).toFun (f1, f0))) = (f1, f0)
      rw [eComul_0_one]
      change (gtRUnit F3 ESp 0).toFun (gtPure (A := ESp) (B := kGrVec F3) 0 0 rfl (f1, f0) f1) = (f1, f0)
      erw [gtRUnit_zero]; rfl
    · let g := compLM (gtRUnit F3 ESp 0) (gtMap (fun m => idLM F3 (ESp m)) eCounit 0)
      change g.toFun ((eComul 0).toFun (f0, f1)) = (f0, f1)
      rw [eComul_0_z, eDeltaZVal_eq, g.map_add, g.map_add, g.map_add, lm_map_neg g]
      have h1 : g.toFun (gtPure 0 0 rfl (f0, f1) (f1, f0)) = (f0, f1) := by
        change (gtRUnit F3 ESp 0).toFun (gtPure (A := ESp) (B := kGrVec F3) 0 0 rfl (f0, f1) f1) = (f0, f1)
        erw [gtRUnit_zero]; rfl
      have h2 : g.toFun (gtPure 0 0 rfl (f1, f0) (f0, f1)) = (f0, f0) := by
        change (gtRUnit F3 ESp 0).toFun (gtPure (A := ESp) (B := kGrVec F3) 0 0 rfl (f1, f0) f0) = (f0, f0)
        erw [gtRUnit_zero]; rfl
      have h3 : g.toFun (gtPure 1 (Int.negSucc 0) rfl f1 f1) = (f0, f0) := by
        change (gtRUnit F3 ESp 0).toFun (gtPure (A := ESp) (B := kGrVec F3) 1 (Int.negSucc 0) rfl f1 PUnit.unit) = (f0, f0)
        exact gtRUnit_ne (A := ESp) (i := 1) (j := Int.negSucc 0) (n := 0) rfl (by decide) f1 PUnit.unit
      have h4 : g.toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (f0, f0) := by
        change (gtRUnit F3 ESp 0).toFun (gtPure (A := ESp) (B := kGrVec F3) (Int.negSucc 0) 1 rfl f1 PUnit.unit) = (f0, f0)
        exact gtRUnit_ne (A := ESp) (i := Int.negSucc 0) (j := 1) (n := 0) rfl (by decide) f1 PUnit.unit
      rw [h1, h2, h3, h4]; rfl
  | Int.ofNat 1 =>
    apply esp1_hom_ext
    let g := compLM (gtRUnit F3 ESp 1) (gtMap (fun m => idLM F3 (ESp m)) eCounit 1)
    change g.toFun ((eComul 1).toFun f1) = f1
    rw [eComul_1_one, g.map_add]
    have h1 : g.toFun (gtPure 1 0 rfl f1 (f1, f0)) = f1 := by
      change (gtRUnit F3 ESp 1).toFun (gtPure (A := ESp) (B := kGrVec F3) 1 0 rfl f1 f1) = f1
      erw [gtRUnit_zero]; rfl
    have h2 : g.toFun (gtPure 0 1 rfl (f1, f0) f1) = f0 := by
      change (gtRUnit F3 ESp 1).toFun (gtPure (A := ESp) (B := kGrVec F3) 0 1 rfl (f1, f0) PUnit.unit) = f0
      exact gtRUnit_ne (A := ESp) (i := 0) (j := 1) (n := 1) rfl (by decide) (f1, f0) PUnit.unit
    rw [h1, h2]; rfl
  | Int.negSucc 0 =>
    apply espNeg1_hom_ext
    let g := compLM (gtRUnit F3 ESp (Int.negSucc 0)) (gtMap (fun m => idLM F3 (ESp m)) eCounit (Int.negSucc 0))
    change g.toFun ((eComul (Int.negSucc 0)).toFun f1) = f1
    rw [eComul_m1_one, g.map_add]
    have h1 : g.toFun (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0)) = f1 := by
      change (gtRUnit F3 ESp (Int.negSucc 0)).toFun (gtPure (A := ESp) (B := kGrVec F3) (Int.negSucc 0) 0 rfl f1 f1) = f1
      erw [gtRUnit_zero]; rfl
    have h2 : g.toFun (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1) = f0 := by
      change (gtRUnit F3 ESp (Int.negSucc 0)).toFun (gtPure (A := ESp) (B := kGrVec F3) 0 (Int.negSucc 0) rfl (f1, f0) PUnit.unit) = f0
      exact gtRUnit_ne (A := ESp) (i := 0) (j := Int.negSucc 0) (n := Int.negSucc 0) rfl (by decide) (f1, f0) PUnit.unit
    rw [h1, h2]; rfl
  | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
  | Int.negSucc (_ + 1) => apply lm_ext; intro x; cases x; rfl

private lemma eRHS_pure {n i j p q r s : Int} (hij : i + j = n) (hpq : p + q = i) (hrs : r + s = j)
    (a : (ESp p).Carrier) (b : (ESp q).Carrier) (c : (ESp r).Carrier) (d : (ESp s).Carrier) :
    (compLM (gtMap eMul eMul n) (gtMiddleSwap ESp ESp ESp ESp n)).toFun
      (gtPure i j hij (gtPure p q hpq a b) (gtPure r s hrs c d)) =
    (grTensorVecSpace F3 ESp ESp n).smul (koszulSign F3 q r)
      (gtPure (p + r) (q + s) (by omega)
        ((eMul (p + r)).toFun (gtPure p r rfl a c))
        ((eMul (q + s)).toFun (gtPure q s rfl b d))) := by
  change (gtMap eMul eMul n).toFun
    ((grTensorVecSpace F3 (grTensorVecSpace F3 ESp ESp) (grTensorVecSpace F3 ESp ESp) n).smul
      (koszulSign F3 q r)
      (gtPure (p + r) (q + s) (by omega) (gtPure p r rfl a c) (gtPure q s rfl b d))) = _
  rw [(gtMap eMul eMul n).map_smul]; rfl

private lemma eCounit_ne_zero {k : Int} (hk : k ≠ 0) (v : (ESp k).Carrier) :
    kGrEval F3 k ((eCounit k).toFun v) = f0 := by
  match k with
  | Int.ofNat 0 => exact False.elim (hk rfl)
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

private def eBialgL (i j n : Int) (hij : i + j = n) :
    LinearMap F3 (ESp i) (linearMapVecSpace F3 (ESp j) (grTensorVecSpace F3 ESp ESp n)) where
  toFun := fun x => compLM (compLM (eComul n) (eMul n)) ((gtPureLM (A := ESp) (B := ESp) i j hij).toFun x)
  map_add := fun x1 x2 => lm_ext (fun y => by
    change (eComul n).toFun ((eMul n).toFun (gtPure i j hij ((ESp i).add x1 x2) y)) = _
    rw [gtPure_add_left, (eMul n).map_add, (eComul n).map_add]; rfl)
  map_smul := fun r x => lm_ext (fun y => by
    change (eComul n).toFun ((eMul n).toFun (gtPure i j hij ((ESp i).smul r x) y)) = _
    rw [gtPure_smul_left, (eMul n).map_smul, (eComul n).map_smul]; rfl)

private def eBialgR (i j n : Int) (hij : i + j = n) :
    LinearMap F3 (ESp i) (linearMapVecSpace F3 (ESp j) (grTensorVecSpace F3 ESp ESp n)) where
  toFun := fun x => compLM (compLM (gtMap eMul eMul n) (gtMiddleSwap ESp ESp ESp ESp n))
    (compLM ((gtPureLM (A := grTensorVecSpace F3 ESp ESp) (B := grTensorVecSpace F3 ESp ESp) i j hij).toFun ((eComul i).toFun x)) (eComul j))
  map_add := fun x1 x2 => lm_ext (fun y => by
    change (compLM (gtMap eMul eMul n) (gtMiddleSwap ESp ESp ESp ESp n)).toFun
      (gtPure i j hij ((eComul i).toFun ((ESp i).add x1 x2)) ((eComul j).toFun y)) = _
    rw [(eComul i).map_add, gtPure_add_left, (compLM (gtMap eMul eMul n) (gtMiddleSwap ESp ESp ESp ESp n)).map_add]; rfl)
  map_smul := fun r x => lm_ext (fun y => by
    change (compLM (gtMap eMul eMul n) (gtMiddleSwap ESp ESp ESp ESp n)).toFun
      (gtPure i j hij ((eComul i).toFun ((ESp i).smul r x)) ((eComul j).toFun y)) = _
    rw [(eComul i).map_smul, gtPure_smul_left, (compLM (gtMap eMul eMul n) (gtMiddleSwap ESp ESp ESp ESp n)).map_smul]; rfl)

private lemma eHopf_comul_mul_basis (n i j : Int) (hij : i + j = n)
    (a : (ESp i).Carrier) (b : (ESp j).Carrier) :
    (eComul n).toFun ((eMul n).toFun (gtPure i j hij a b)) =
    (gtMap eMul eMul n).toFun ((gtMiddleSwap ESp ESp ESp ESp n).toFun
      (gtPure i j hij ((eComul i).toFun a) ((eComul j).toFun b))) := by
  let RHS_map (m : Int) := compLM (gtMap eMul eMul m) (gtMiddleSwap ESp ESp ESp ESp m)
  change (eComul n).toFun ((eMul n).toFun (gtPure i j hij a b)) =
    (RHS_map n).toFun (gtPure i j hij ((eComul i).toFun a) ((eComul j).toFun b))
  by_cases hi : i = 0 ∨ i = 1 ∨ i = Int.negSucc 0
  · by_cases hj : j = 0 ∨ j = 1 ∨ j = Int.negSucc 0
    · rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · -- (0, 0), n = 0
        have hn : n = 0 := by omega
        subst hn
        -- Bilinear in a, b : ESp 0, so check on the 4 basis pairs ((1,0)/(0,1)) x ((1,0)/(0,1))
        let fL : LinearMap F3 (ESp 0) (linearMapVecSpace F3 (ESp 0) (grTensorVecSpace F3 ESp ESp 0)) := {
          toFun := fun x => compLM (compLM (eComul 0) (eMul 0)) ((gtPureLM (A := ESp) (B := ESp) 0 0 rfl).toFun x)
          map_add := fun x1 x2 => lm_ext (fun y => by
            change (eComul 0).toFun ((eMul 0).toFun (gtPure 0 0 rfl ((ESp 0).add x1 x2) y)) = _
            rw [gtPure_add_left, (eMul 0).map_add, (eComul 0).map_add]; rfl)
          map_smul := fun r x => lm_ext (fun y => by
            change (eComul 0).toFun ((eMul 0).toFun (gtPure 0 0 rfl ((ESp 0).smul r x) y)) = _
            rw [gtPure_smul_left, (eMul 0).map_smul, (eComul 0).map_smul]; rfl)
        }
        let fR : LinearMap F3 (ESp 0) (linearMapVecSpace F3 (ESp 0) (grTensorVecSpace F3 ESp ESp 0)) := {
          toFun := fun x => compLM (RHS_map 0) (compLM ((gtPureLM (A := grTensorVecSpace F3 ESp ESp) (B := grTensorVecSpace F3 ESp ESp) 0 0 rfl).toFun ((eComul 0).toFun x)) (eComul 0))
          map_add := fun x1 x2 => lm_ext (fun y => by
            change (RHS_map 0).toFun (gtPure 0 0 rfl ((eComul 0).toFun ((ESp 0).add x1 x2)) ((eComul 0).toFun y)) = _
            rw [(eComul 0).map_add, gtPure_add_left, (RHS_map 0).map_add]; rfl)
          map_smul := fun r x => lm_ext (fun y => by
            change (RHS_map 0).toFun (gtPure 0 0 rfl ((eComul 0).toFun ((ESp 0).smul r x)) ((eComul 0).toFun y)) = _
            rw [(eComul 0).map_smul, gtPure_smul_left, (RHS_map 0).map_smul]; rfl)
        }
        have hEq : fL = fR := by
          apply esp0_hom_ext
          · apply esp0_hom_ext
            · -- (1,0) * (1,0) = (1,0)
              change (eComul 0).toFun (f1, f0) = (RHS_map 0).toFun (gtPure 0 0 rfl ((eComul 0).toFun (f1, f0)) ((eComul 0).toFun (f1, f0)))
              rw [eComul_0_one]
              dsimp only [eDelta1Val, RHS_map, compLM]
              erw [gtMiddleSwap_pure, koszulSign_zero_left, (grTensorVecSpace F3 _ _ 0).one_smul]
              rfl
            · -- (1,0) * (0,1) = (0,1)
              change (eComul 0).toFun (f0, f1) = (RHS_map 0).toFun (gtPure 0 0 rfl ((eComul 0).toFun (f1, f0)) ((eComul 0).toFun (f0, f1)))
              rw [eComul_0_one, eComul_0_z]
              rw [eDeltaZVal_eq]
              erw [gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), gtPure_neg_right (B := grTensorVecSpace F3 ESp ESp),
                  (RHS_map 0).map_add, (RHS_map 0).map_add, (RHS_map 0).map_add, lm_map_neg (RHS_map 0)]
              have h1 : (RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 0 0 rfl (f0, f1) (f1, f0))) = gtPure 0 0 rfl (f0, f1) (f1, f0) := by
                dsimp only [RHS_map, compLM]; erw [gtMiddleSwap_pure, koszulSign_zero_left, (grTensorVecSpace F3 _ _ 0).one_smul]; rfl
              have h2 : (RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 0 0 rfl (f1, f0) (f0, f1))) = gtPure 0 0 rfl (f1, f0) (f0, f1) := by
                dsimp only [RHS_map, compLM]; erw [gtMiddleSwap_pure, koszulSign_zero_left, (grTensorVecSpace F3 _ _ 0).one_smul]; rfl
              have h3 : (RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 1 (Int.negSucc 0) rfl f1 f1)) = gtPure 1 (Int.negSucc 0) rfl f1 f1 := by
                dsimp only [RHS_map, compLM]; erw [gtMiddleSwap_pure, koszulSign_zero_left, (grTensorVecSpace F3 _ _ 0).one_smul]; rfl
              have h4 : (RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure (Int.negSucc 0) 1 rfl f1 f1)) = gtPure (Int.negSucc 0) 1 rfl f1 f1 := by
                dsimp only [RHS_map, compLM]; erw [gtMiddleSwap_pure, koszulSign_zero_left, (grTensorVecSpace F3 _ _ 0).one_smul]; rfl
              change _ = (grTensorVecSpace F3 ESp ESp 0).add
                ((grTensorVecSpace F3 ESp ESp 0).add
                  ((RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 0 0 rfl (f0, f1) (f1, f0))))
                  ((RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 0 0 rfl (f1, f0) (f0, f1)))))
                ((grTensorVecSpace F3 ESp ESp 0).add
                  ((RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 1 (Int.negSucc 0) rfl f1 f1)))
                  ((grTensorVecSpace F3 ESp ESp 0).neg
                    ((RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure (Int.negSucc 0) 1 rfl f1 f1)))))
              rw [h1, h2, h3, h4]; rfl
          · apply esp0_hom_ext
            · -- (0,1) * (1,0) = (0,1)
              change (eComul 0).toFun (f0, f1) = (RHS_map 0).toFun (gtPure 0 0 rfl ((eComul 0).toFun (f0, f1)) ((eComul 0).toFun (f1, f0)))
              rw [eComul_0_one, eComul_0_z]
              rw [eDeltaZVal_eq]
              erw [gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), gtPure_neg_left (A := grTensorVecSpace F3 ESp ESp),
                  (RHS_map 0).map_add, (RHS_map 0).map_add, (RHS_map 0).map_add, lm_map_neg (RHS_map 0)]
              have h1 : (RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f0, f1) (f1, f0)) (gtPure 0 0 rfl (f1, f0) (f1, f0))) = gtPure 0 0 rfl (f0, f1) (f1, f0) := by
                dsimp only [RHS_map, compLM]; erw [gtMiddleSwap_pure, koszulSign_zero_right, (grTensorVecSpace F3 _ _ 0).one_smul]; rfl
              have h2 : (RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f0, f1)) (gtPure 0 0 rfl (f1, f0) (f1, f0))) = gtPure 0 0 rfl (f1, f0) (f0, f1) := by
                dsimp only [RHS_map, compLM]; erw [gtMiddleSwap_pure, koszulSign_zero_right, (grTensorVecSpace F3 _ _ 0).one_smul]; rfl
              have h3 : (RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 1 (Int.negSucc 0) rfl f1 f1) (gtPure 0 0 rfl (f1, f0) (f1, f0))) = gtPure 1 (Int.negSucc 0) rfl f1 f1 := by
                dsimp only [RHS_map, compLM]; erw [gtMiddleSwap_pure, koszulSign_zero_right, (grTensorVecSpace F3 _ _ 0).one_smul]; rfl
              have h4 : (RHS_map 0).toFun (gtPure 0 0 rfl (gtPure (Int.negSucc 0) 1 rfl f1 f1) (gtPure 0 0 rfl (f1, f0) (f1, f0))) = gtPure (Int.negSucc 0) 1 rfl f1 f1 := by
                dsimp only [RHS_map, compLM]; erw [gtMiddleSwap_pure, koszulSign_zero_right, (grTensorVecSpace F3 _ _ 0).one_smul]; rfl
              change _ = (grTensorVecSpace F3 ESp ESp 0).add
                ((grTensorVecSpace F3 ESp ESp 0).add
                  ((RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f0, f1) (f1, f0)) (gtPure 0 0 rfl (f1, f0) (f1, f0))))
                  ((RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 0 0 rfl (f1, f0) (f0, f1)) (gtPure 0 0 rfl (f1, f0) (f1, f0)))))
                ((grTensorVecSpace F3 ESp ESp 0).add
                  ((RHS_map 0).toFun (gtPure 0 0 rfl (gtPure 1 (Int.negSucc 0) rfl f1 f1) (gtPure 0 0 rfl (f1, f0) (f1, f0))))
                  ((grTensorVecSpace F3 ESp ESp 0).neg
                    ((RHS_map 0).toFun (gtPure 0 0 rfl (gtPure (Int.negSucc 0) 1 rfl f1 f1) (gtPure 0 0 rfl (f1, f0) (f1, f0))))))
              rw [h1, h2, h3, h4]; rfl
            · -- (0,1) * (0,1) = (0,0), Δ(z) * Δ(z) = 0!
              let T0 := grTensorVecSpace F3 ESp ESp 0
              change (eComul 0).toFun (f0, f0) = (RHS_map 0).toFun (gtPure 0 0 rfl ((eComul 0).toFun (f0, f1)) ((eComul 0).toFun (f0, f1)))
              erw [lm_map_zero (eComul 0), eComul_0_z]
              -- Define bilinear mult on T0: mulT u v = RHS_map 0 (gtPure 0 0 rfl u v)
              let mulT (u v : T0.Carrier) : T0.Carrier := (RHS_map 0).toFun (gtPure 0 0 rfl u v)
              have hmL : ∀ u1 u2 v, mulT (T0.add u1 u2) v = T0.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
                dsimp only [mulT]; rw [gtPure_add_left, (RHS_map 0).map_add]
              have hmR : ∀ u v1 v2, mulT u (T0.add v1 v2) = T0.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
                dsimp only [mulT]; rw [gtPure_add_right, (RHS_map 0).map_add]
              have hmNL : ∀ u v, mulT (T0.neg u) v = T0.neg (mulT u v) := fun u v => by
                dsimp only [mulT]; rw [gtPure_neg_left, lm_map_neg (RHS_map 0)]
              have hmNR : ∀ u v, mulT u (T0.neg v) = T0.neg (mulT u v) := fun u v => by
                dsimp only [mulT]; rw [gtPure_neg_right, lm_map_neg (RHS_map 0)]
              let a1 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0)
              let a2 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)
              let a3 := gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1
              let a4 := gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1
              let zz := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f0, f1)
              have h_a11 : mulT a1 a1 = T0.zero := by
                dsimp only [mulT, RHS_map, a1]
                erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]
                exact gtPure_zero_left (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0)
              have h_a22 : mulT a2 a2 = T0.zero := by
                dsimp only [mulT, RHS_map, a2]
                erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]
                exact gtPure_zero_right (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0)
              have h_a12 : mulT a1 a2 = zz := by
                dsimp only [mulT, RHS_map, a1, a2, zz]
                erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
              have h_a21 : mulT a2 a1 = zz := by
                dsimp only [mulT, RHS_map, a1, a2, zz]
                erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
              have h_a13 : mulT a1 a3 = T0.zero := by
                dsimp only [mulT, RHS_map, a1, a3]
                erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]
                exact gtPure_zero_left (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1
              have h_a14 : mulT a1 a4 = T0.zero := by
                dsimp only [mulT, RHS_map, a1, a4]
                erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]
                exact gtPure_zero_left (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1
              have h_a23 : mulT a2 a3 = T0.zero := by
                dsimp only [mulT, RHS_map, a2, a3]
                erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]
                exact gtPure_zero_right (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1
              have h_a24 : mulT a2 a4 = T0.zero := by
                dsimp only [mulT, RHS_map, a2, a4]
                erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]
                exact gtPure_zero_right (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1
              have h_a31 : mulT a3 a1 = T0.zero := by
                dsimp only [mulT, RHS_map, a3, a1]
                erw [eRHS_pure, koszulSign_zero_right, T0.one_smul]
                exact gtPure_zero_left (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1
              have h_a41 : mulT a4 a1 = T0.zero := by
                dsimp only [mulT, RHS_map, a4, a1]
                erw [eRHS_pure, koszulSign_zero_right, T0.one_smul]
                exact gtPure_zero_left (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1
              have h_a32 : mulT a3 a2 = T0.zero := by
                dsimp only [mulT, RHS_map, a3, a2]
                erw [eRHS_pure, koszulSign_zero_right, T0.one_smul]
                exact gtPure_zero_right (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1
              have h_a42 : mulT a4 a2 = T0.zero := by
                dsimp only [mulT, RHS_map, a4, a2]
                erw [eRHS_pure, koszulSign_zero_right, T0.one_smul]
                exact gtPure_zero_right (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1
              have h_a33 : mulT a3 a3 = T0.zero := by
                dsimp only [mulT, RHS_map, a3]
                erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
                erw [gtPure_zero_left (A := ESp) (B := ESp) (n := 0) 2 (-2) rfl (ESp (-2)).zero, vs_neg_zero]
              have h_a44 : mulT a4 a4 = T0.zero := by
                dsimp only [mulT, RHS_map, a4]
                erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
                erw [gtPure_zero_left (A := ESp) (B := ESp) (n := 0) (-2) 2 rfl (ESp 2).zero, vs_neg_zero]
              have h_a34 : mulT a3 a4 = zz := by
                dsimp only [mulT, RHS_map, a3, a4, zz]
                erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
                have hneg : (eMul 0).toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (ESp 0).neg (f0, f1) := rfl
                erw [hneg, gtPure_neg_right, vs_neg_neg]; rfl
              have h_a43 : mulT a4 a3 = zz := by
                dsimp only [mulT, RHS_map, a4, a3, zz]
                erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
                have hneg : (eMul 0).toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (ESp 0).neg (f0, f1) := rfl
                erw [hneg, gtPure_neg_left, vs_neg_neg]; rfl
              change T0.zero = mulT (T0.add (T0.add a1 a2) (T0.add a3 (T0.neg a4)))
                                    (T0.add (T0.add a1 a2) (T0.add a3 (T0.neg a4)))
              repeat (first | rw [hmL] | rw [hmR] | rw [hmNL] | rw [hmNR])
              rw [h_a11, h_a12, h_a21, h_a22, h_a13, h_a14, h_a23, h_a24,
                  h_a31, h_a41, h_a32, h_a42, h_a33, h_a34, h_a43, h_a44,
                  vs_neg_zero]
              repeat (first | rw [T0.zero_add] | rw [vs_add_zero])
              -- Goal: T0.zero = (zz + zz) + (-zz + -zz)
              rw [vs_neg_zero, vs_add_zero, ← vs_neg_add T0 zz zz, T0.add_neg_cancel]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · -- (0, 1), n = 1
        have hn : n = 1 := by omega
        subst hn
        have hEq : eBialgL 0 1 1 rfl = eBialgR 0 1 1 rfl := by
          apply esp0_hom_ext
          · apply esp1_hom_ext
            let T1 := grTensorVecSpace F3 ESp ESp 1
            change (eComul 1).toFun f1 = (RHS_map 1).toFun (gtPure 0 1 rfl ((eComul 0).toFun (f1, f0)) ((eComul 1).toFun f1))
            rw [eComul_0_one, eComul_1_one]
            erw [gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), (RHS_map 1).map_add]
            have h1 : (RHS_map 1).toFun (gtPure 0 1 rfl eDelta1Val (gtPure 1 0 rfl f1 (f1, f0))) = gtPure 1 0 rfl f1 (f1, f0) := by
              dsimp only [RHS_map, eDelta1Val]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
            have h2 : (RHS_map 1).toFun (gtPure 0 1 rfl eDelta1Val (gtPure 0 1 rfl (f1, f0) f1)) = gtPure 0 1 rfl (f1, f0) f1 := by
              dsimp only [RHS_map, eDelta1Val]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
            rw [h1, h2]; rfl
          · apply esp1_hom_ext
            let T1 := grTensorVecSpace F3 ESp ESp 1
            let T0 := grTensorVecSpace F3 ESp ESp 0
            change (eComul 1).toFun f0 = (RHS_map 1).toFun (gtPure 0 1 rfl ((eComul 0).toFun (f0, f1)) ((eComul 1).toFun f1))
            erw [lm_map_zero (eComul 1), eComul_0_z, eComul_1_one, eDeltaZVal_eq]
            let mulT (u : T0.Carrier) (v : T1.Carrier) : T1.Carrier := (RHS_map 1).toFun (gtPure 0 1 rfl u v)
            have hmL : ∀ u1 u2 v, mulT (T0.add u1 u2) v = T1.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
              dsimp only [mulT]; rw [gtPure_add_left, (RHS_map 1).map_add]
            have hmR : ∀ u v1 v2, mulT u (T1.add v1 v2) = T1.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
              dsimp only [mulT]; rw [gtPure_add_right, (RHS_map 1).map_add]
            have hmNL : ∀ u v, mulT (T0.neg u) v = T1.neg (mulT u v) := fun u v => by
              dsimp only [mulT]; rw [gtPure_neg_left, lm_map_neg (RHS_map 1)]
            let a1 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0)
            let a2 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)
            let a3 := gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1
            let a4 := gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1
            let b1 := gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl f1 (f1, f0)
            let b2 := gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0) f1
            let zx := gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f0, f1) f1
            let xz := gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl f1 (f0, f1)
            have h11 : mulT a1 b1 = T1.zero := by
              dsimp only [mulT, RHS_map, a1, b1]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]
              exact gtPure_zero_left (A := ESp) (B := ESp) (n := 1) 1 0 rfl (f1, f0)
            have h12 : mulT a1 b2 = zx := by
              dsimp only [mulT, RHS_map, a1, b2, zx]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
            have h21 : mulT a2 b1 = xz := by
              dsimp only [mulT, RHS_map, a2, b1, xz]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
            have h22 : mulT a2 b2 = T1.zero := by
              dsimp only [mulT, RHS_map, a2, b2]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]
              exact gtPure_zero_right (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0)
            have h31 : mulT a3 b1 = T1.zero := by
              dsimp only [mulT, RHS_map, a3, b1]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
              erw [gtPure_zero_left (A := ESp) (B := ESp) (n := 1) 2 (Int.negSucc 0) rfl f1, vs_neg_zero]
            have h32 : mulT a3 b2 = T1.neg xz := by
              dsimp only [mulT, RHS_map, a3, b2, xz]; erw [eRHS_pure, koszulSign_zero_right, T1.one_smul]
              have hneg : (eMul 0).toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (ESp 0).neg (f0, f1) := rfl
              erw [hneg, gtPure_neg_right]; rfl
            have h41 : mulT a4 b1 = zx := by
              dsimp only [mulT, RHS_map, a4, b1, zx]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
              have hneg : (eMul 0).toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (ESp 0).neg (f0, f1) := rfl
              erw [hneg, gtPure_neg_left, vs_neg_neg]; rfl
            have h42 : mulT a4 b2 = T1.zero := by
              dsimp only [mulT, RHS_map, a4, b2]; erw [eRHS_pure, koszulSign_zero_right, T1.one_smul]
              exact gtPure_zero_right (A := ESp) (B := ESp) (n := 1) (Int.negSucc 0) 2 rfl f1
            change T1.zero = mulT (T0.add (T0.add a1 a2) (T0.add a3 (T0.neg a4))) (T1.add b1 b2)
            repeat (first | rw [hmL] | rw [hmR] | rw [hmNL])
            rw [h11, h12, h21, h22, h31, h32, h41, h42, vs_neg_zero]
            repeat (first | rw [T1.zero_add] | rw [vs_add_zero])
            rw [vs_add_4 T1 zx xz (T1.neg xz) (T1.neg zx), T1.add_comm zx (T1.neg xz),
                vs_add_4 T1 (T1.neg xz) zx xz (T1.neg zx),
                vs_neg_add_cancel, T1.zero_add, T1.add_neg_cancel]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · -- (0, -1), n = -1
        have hn : n = Int.negSucc 0 := by omega
        subst hn
        have hEq : eBialgL 0 (Int.negSucc 0) (Int.negSucc 0) rfl = eBialgR 0 (Int.negSucc 0) (Int.negSucc 0) rfl := by
          apply esp0_hom_ext
          · apply espNeg1_hom_ext
            let Tm1 := grTensorVecSpace F3 ESp ESp (Int.negSucc 0)
            change (eComul (Int.negSucc 0)).toFun f1 = (RHS_map (Int.negSucc 0)).toFun (gtPure 0 (Int.negSucc 0) rfl ((eComul 0).toFun (f1, f0)) ((eComul (Int.negSucc 0)).toFun f1))
            rw [eComul_0_one, eComul_m1_one]
            erw [gtPure_add_right (B := grTensorVecSpace F3 ESp ESp), (RHS_map (Int.negSucc 0)).map_add]
            have h1 : (RHS_map (Int.negSucc 0)).toFun (gtPure 0 (Int.negSucc 0) rfl eDelta1Val (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0))) = gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0) := by
              dsimp only [RHS_map, eDelta1Val]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]; rfl
            have h2 : (RHS_map (Int.negSucc 0)).toFun (gtPure 0 (Int.negSucc 0) rfl eDelta1Val (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1)) = gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1 := by
              dsimp only [RHS_map, eDelta1Val]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]; rfl
            rw [h1, h2]; rfl
          · apply espNeg1_hom_ext
            let Tm1 := grTensorVecSpace F3 ESp ESp (Int.negSucc 0)
            let T0 := grTensorVecSpace F3 ESp ESp 0
            change (eComul (Int.negSucc 0)).toFun f0 = (RHS_map (Int.negSucc 0)).toFun (gtPure 0 (Int.negSucc 0) rfl ((eComul 0).toFun (f0, f1)) ((eComul (Int.negSucc 0)).toFun f1))
            erw [lm_map_zero (eComul (Int.negSucc 0)), eComul_0_z, eComul_m1_one, eDeltaZVal_eq]
            let mulT (u : T0.Carrier) (v : Tm1.Carrier) : Tm1.Carrier := (RHS_map (Int.negSucc 0)).toFun (gtPure 0 (Int.negSucc 0) rfl u v)
            have hmL : ∀ u1 u2 v, mulT (T0.add u1 u2) v = Tm1.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
              dsimp only [mulT]; rw [gtPure_add_left, (RHS_map (Int.negSucc 0)).map_add]
            have hmR : ∀ u v1 v2, mulT u (Tm1.add v1 v2) = Tm1.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
              dsimp only [mulT]; rw [gtPure_add_right, (RHS_map (Int.negSucc 0)).map_add]
            have hmNL : ∀ u v, mulT (T0.neg u) v = Tm1.neg (mulT u v) := fun u v => by
              dsimp only [mulT]; rw [gtPure_neg_left, lm_map_neg (RHS_map (Int.negSucc 0))]
            let a1 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0)
            let a2 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)
            let a3 := gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1
            let a4 := gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1
            let b1 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl f1 (f1, f0)
            let b2 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0) f1
            let zy := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f0, f1) f1
            let yz := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl f1 (f0, f1)
            have h11 : mulT a1 b1 = Tm1.zero := by
              dsimp only [mulT, RHS_map, a1, b1]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]
              exact gtPure_zero_left (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl (f1, f0)
            have h12 : mulT a1 b2 = zy := by
              dsimp only [mulT, RHS_map, a1, b2, zy]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]; rfl
            have h21 : mulT a2 b1 = yz := by
              dsimp only [mulT, RHS_map, a2, b1, yz]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]; rfl
            have h22 : mulT a2 b2 = Tm1.zero := by
              dsimp only [mulT, RHS_map, a2, b2]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]
              exact gtPure_zero_right (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0)
            have h31 : mulT a3 b1 = Tm1.neg zy := by
              dsimp only [mulT, RHS_map, a3, b1, zy]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]; rfl
            have h32 : mulT a3 b2 = Tm1.zero := by
              dsimp only [mulT, RHS_map, a3, b2]; erw [eRHS_pure, koszulSign_zero_right, Tm1.one_smul]
              exact gtPure_zero_right (A := ESp) (B := ESp) (n := Int.negSucc 0) 1 (-2) rfl f1
            have h41 : mulT a4 b1 = Tm1.zero := by
              dsimp only [mulT, RHS_map, a4, b1]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
              erw [gtPure_zero_left (A := ESp) (B := ESp) (n := Int.negSucc 0) (-2) 1 rfl f1, vs_neg_zero]
            have h42 : mulT a4 b2 = yz := by
              dsimp only [mulT, RHS_map, a4, b2, yz]; erw [eRHS_pure, koszulSign_zero_right, Tm1.one_smul]; rfl
            change Tm1.zero = mulT (T0.add (T0.add a1 a2) (T0.add a3 (T0.neg a4))) (Tm1.add b1 b2)
            repeat (first | rw [hmL] | rw [hmR] | rw [hmNL])
            rw [h11, h12, h21, h22, h31, h32, h41, h42, vs_neg_zero]
            repeat (first | rw [Tm1.zero_add] | rw [vs_add_zero])
            rw [vs_add_4 Tm1 zy yz (Tm1.neg zy) (Tm1.neg yz),
                Tm1.add_neg_cancel, Tm1.add_neg_cancel, Tm1.zero_add]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · -- (1, 0), n = 1
        have hn : n = 1 := by omega
        subst hn
        have hEq : eBialgL 1 0 1 rfl = eBialgR 1 0 1 rfl := by
          apply esp1_hom_ext
          apply esp0_hom_ext
          · let T1 := grTensorVecSpace F3 ESp ESp 1
            change (eComul 1).toFun f1 = (RHS_map 1).toFun (gtPure 1 0 rfl ((eComul 1).toFun f1) ((eComul 0).toFun (f1, f0)))
            rw [eComul_0_one, eComul_1_one]
            erw [gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), (RHS_map 1).map_add]
            have h1 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 1 0 rfl f1 (f1, f0)) eDelta1Val) = gtPure 1 0 rfl f1 (f1, f0) := by
              dsimp only [RHS_map, eDelta1Val]; erw [eRHS_pure, koszulSign_zero_right, T1.one_smul]; rfl
            have h2 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 0 1 rfl (f1, f0) f1) eDelta1Val) = gtPure 0 1 rfl (f1, f0) f1 := by
              dsimp only [RHS_map, eDelta1Val]; erw [eRHS_pure, koszulSign_zero_right, T1.one_smul]; rfl
            rw [h1, h2]; rfl
          · let T1 := grTensorVecSpace F3 ESp ESp 1
            let T0 := grTensorVecSpace F3 ESp ESp 0
            change (eComul 1).toFun f0 = (RHS_map 1).toFun (gtPure 1 0 rfl ((eComul 1).toFun f1) ((eComul 0).toFun (f0, f1)))
            erw [lm_map_zero (eComul 1), eComul_0_z, eComul_1_one, eDeltaZVal_eq]
            let mulT (u : T1.Carrier) (v : T0.Carrier) : T1.Carrier := (RHS_map 1).toFun (gtPure 1 0 rfl u v)
            have hmL : ∀ u1 u2 v, mulT (T1.add u1 u2) v = T1.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
              dsimp only [mulT]; rw [gtPure_add_left, (RHS_map 1).map_add]
            have hmR : ∀ u v1 v2, mulT u (T0.add v1 v2) = T1.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
              dsimp only [mulT]; rw [gtPure_add_right, (RHS_map 1).map_add]
            have hmNR : ∀ u v, mulT u (T0.neg v) = T1.neg (mulT u v) := fun u v => by
              dsimp only [mulT]; rw [gtPure_neg_right, lm_map_neg (RHS_map 1)]
            let b1 := gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl f1 (f1, f0)
            let b2 := gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0) f1
            let a1 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0)
            let a2 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)
            let a3 := gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1
            let a4 := gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1
            let zx := gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f0, f1) f1
            let xz := gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl f1 (f0, f1)
            have h11 : mulT b1 a1 = T1.zero := by
              dsimp only [mulT, RHS_map, b1, a1]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]
              exact gtPure_zero_left (A := ESp) (B := ESp) (n := 1) 1 0 rfl (f1, f0)
            have h12 : mulT b1 a2 = xz := by
              dsimp only [mulT, RHS_map, b1, a2, xz]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
            have h13 : mulT b1 a3 = T1.zero := by
              dsimp only [mulT, RHS_map, b1, a3]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]
              exact gtPure_zero_left (A := ESp) (B := ESp) (n := 1) 2 (Int.negSucc 0) rfl f1
            have h14 : mulT b1 a4 = zx := by
              dsimp only [mulT, RHS_map, b1, a4, zx]; erw [eRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
            have h21 : mulT b2 a1 = zx := by
              dsimp only [mulT, RHS_map, b2, a1, zx]; erw [eRHS_pure, koszulSign_zero_right, T1.one_smul]; rfl
            have h22 : mulT b2 a2 = T1.zero := by
              dsimp only [mulT, RHS_map, b2, a2]; erw [eRHS_pure, koszulSign_zero_right, T1.one_smul]
              exact gtPure_zero_right (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0)
            have h23 : mulT b2 a3 = T1.neg xz := by
              dsimp only [mulT, RHS_map, b2, a3, xz]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]; rfl
            have h24 : mulT b2 a4 = T1.zero := by
              dsimp only [mulT, RHS_map, b2, a4]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
              erw [gtPure_zero_right (A := ESp) (B := ESp) (n := 1) (Int.negSucc 0) 2 rfl f1, vs_neg_zero]
            change T1.zero = mulT (T1.add b1 b2) (T0.add (T0.add a1 a2) (T0.add a3 (T0.neg a4)))
            repeat (first | rw [hmL] | rw [hmR] | rw [hmNR])
            rw [h11, h12, h13, h14, h21, h22, h23, h24, vs_neg_zero]
            repeat (first | rw [T1.zero_add] | rw [vs_add_zero])
            rw [vs_add_4 T1 xz (T1.neg zx) zx (T1.neg xz), T1.add_comm (T1.neg zx) (T1.neg xz),
                vs_add_4 T1 xz zx (T1.neg xz) (T1.neg zx), T1.add_neg_cancel, T1.add_neg_cancel, T1.zero_add]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · -- (1, 1), n = 2
        have hn : n = 2 := by omega
        subst hn
        have hEq : eBialgL 1 1 2 rfl = eBialgR 1 1 2 rfl := by
          apply esp1_hom_ext
          apply esp1_hom_ext
          let T2 := grTensorVecSpace F3 ESp ESp 2
          let T1 := grTensorVecSpace F3 ESp ESp 1
          change T2.zero = (RHS_map 2).toFun (gtPure 1 1 rfl ((eComul 1).toFun f1) ((eComul 1).toFun f1))
          rw [eComul_1_one]
          let mulT (u v : T1.Carrier) : T2.Carrier := (RHS_map 2).toFun (gtPure 1 1 rfl u v)
          have hmL : ∀ u1 u2 v, mulT (T1.add u1 u2) v = T2.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
            dsimp only [mulT]; rw [gtPure_add_left, (RHS_map 2).map_add]
          have hmR : ∀ u v1 v2, mulT u (T1.add v1 v2) = T2.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
            dsimp only [mulT]; rw [gtPure_add_right, (RHS_map 2).map_add]
          let b1 := gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl f1 (f1, f0)
          let b2 := gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0) f1
          let xx := gtPure (A := ESp) (B := ESp) (n := 2) 1 1 rfl f1 f1
          have h11 : mulT b1 b1 = T2.zero := by
            dsimp only [mulT, RHS_map, b1]; erw [eRHS_pure, koszulSign_zero_left, T2.one_smul]
            exact gtPure_zero_left (A := ESp) (B := ESp) (n := 2) 2 0 rfl (f1, f0)
          have h22 : mulT b2 b2 = T2.zero := by
            dsimp only [mulT, RHS_map, b2]; erw [eRHS_pure, koszulSign_zero_right, T2.one_smul]
            exact gtPure_zero_right (A := ESp) (B := ESp) (n := 2) 0 2 rfl (f1, f0)
          have h12 : mulT b1 b2 = xx := by
            dsimp only [mulT, RHS_map, b1, b2, xx]; erw [eRHS_pure, koszulSign_zero_left, T2.one_smul]; rfl
          have h21 : mulT b2 b1 = T2.neg xx := by
            dsimp only [mulT, RHS_map, b1, b2, xx]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]; rfl
          change T2.zero = mulT (T1.add b1 b2) (T1.add b1 b2)
          repeat (first | rw [hmL] | rw [hmR])
          rw [h11, h12, h21, h22, T2.zero_add, vs_add_zero, T2.add_neg_cancel]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · -- (1, -1), n = 0
        have hn : n = 0 := by omega
        subst hn
        have hEq : eBialgL 1 (Int.negSucc 0) 0 rfl = eBialgR 1 (Int.negSucc 0) 0 rfl := by
          apply esp1_hom_ext
          apply espNeg1_hom_ext
          let T0 := grTensorVecSpace F3 ESp ESp 0
          let T1 := grTensorVecSpace F3 ESp ESp 1
          let Tm1 := grTensorVecSpace F3 ESp ESp (Int.negSucc 0)
          change (eComul 0).toFun (f0, f1) = (RHS_map 0).toFun (gtPure 1 (Int.negSucc 0) rfl ((eComul 1).toFun f1) ((eComul (Int.negSucc 0)).toFun f1))
          rw [eComul_0_z, eComul_1_one, eComul_m1_one, eDeltaZVal_eq]
          let mulT (u : T1.Carrier) (v : Tm1.Carrier) : T0.Carrier := (RHS_map 0).toFun (gtPure 1 (Int.negSucc 0) rfl u v)
          have hmL : ∀ u1 u2 v, mulT (T1.add u1 u2) v = T0.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
            dsimp only [mulT]; rw [gtPure_add_left, (RHS_map 0).map_add]
          have hmR : ∀ u v1 v2, mulT u (Tm1.add v1 v2) = T0.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
            dsimp only [mulT]; rw [gtPure_add_right, (RHS_map 0).map_add]
          let b1 := gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl f1 (f1, f0)
          let b2 := gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0) f1
          let c1 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl f1 (f1, f0)
          let c2 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0) f1
          let a1 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0)
          let a2 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)
          let a3 := gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1
          let a4 := gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1
          have h11 : mulT b1 c1 = a1 := by
            dsimp only [mulT, RHS_map, b1, c1, a1]; erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
          have h12 : mulT b1 c2 = a3 := by
            dsimp only [mulT, RHS_map, b1, c2, a3]; erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
          have h21 : mulT b2 c1 = T0.neg a4 := by
            dsimp only [mulT, RHS_map, b2, c1, a4]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]; rfl
          have h22 : mulT b2 c2 = a2 := by
            dsimp only [mulT, RHS_map, b2, c2, a2]; erw [eRHS_pure, koszulSign_zero_right, T0.one_smul]; rfl
          change T0.add (T0.add a1 a2) (T0.add a3 (T0.neg a4)) = mulT (T1.add b1 b2) (Tm1.add c1 c2)
          repeat (first | rw [hmL] | rw [hmR])
          rw [h11, h12, h21, h22, vs_add_4 T0 a1 a3 (T0.neg a4) a2, T0.add_comm a1 (T0.neg a4),
              vs_add_4 T0 (T0.neg a4) a1 a3 a2, T0.add_comm (T0.neg a4) a3, T0.add_comm (T0.add a3 (T0.neg a4))]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · -- (-1, 0), n = -1
        have hn : n = Int.negSucc 0 := by omega
        subst hn
        have hEq : eBialgL (Int.negSucc 0) 0 (Int.negSucc 0) rfl = eBialgR (Int.negSucc 0) 0 (Int.negSucc 0) rfl := by
          apply espNeg1_hom_ext
          apply esp0_hom_ext
          · let Tm1 := grTensorVecSpace F3 ESp ESp (Int.negSucc 0)
            change (eComul (Int.negSucc 0)).toFun f1 = (RHS_map (Int.negSucc 0)).toFun (gtPure (Int.negSucc 0) 0 rfl ((eComul (Int.negSucc 0)).toFun f1) ((eComul 0).toFun (f1, f0)))
            rw [eComul_0_one, eComul_m1_one]
            erw [gtPure_add_left (A := grTensorVecSpace F3 ESp ESp), (RHS_map (Int.negSucc 0)).map_add]
            have h1 : (RHS_map (Int.negSucc 0)).toFun (gtPure (Int.negSucc 0) 0 rfl (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0)) eDelta1Val) = gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0) := by
              dsimp only [RHS_map, eDelta1Val]; erw [eRHS_pure, koszulSign_zero_right, Tm1.one_smul]; rfl
            have h2 : (RHS_map (Int.negSucc 0)).toFun (gtPure (Int.negSucc 0) 0 rfl (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1) eDelta1Val) = gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1 := by
              dsimp only [RHS_map, eDelta1Val]; erw [eRHS_pure, koszulSign_zero_right, Tm1.one_smul]; rfl
            rw [h1, h2]; rfl
          · let Tm1 := grTensorVecSpace F3 ESp ESp (Int.negSucc 0)
            let T0 := grTensorVecSpace F3 ESp ESp 0
            change (eComul (Int.negSucc 0)).toFun f0 = (RHS_map (Int.negSucc 0)).toFun (gtPure (Int.negSucc 0) 0 rfl ((eComul (Int.negSucc 0)).toFun f1) ((eComul 0).toFun (f0, f1)))
            erw [lm_map_zero (eComul (Int.negSucc 0)), eComul_0_z, eComul_m1_one, eDeltaZVal_eq]
            let mulT (u : Tm1.Carrier) (v : T0.Carrier) : Tm1.Carrier := (RHS_map (Int.negSucc 0)).toFun (gtPure (Int.negSucc 0) 0 rfl u v)
            have hmL : ∀ u1 u2 v, mulT (Tm1.add u1 u2) v = Tm1.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
              dsimp only [mulT]; rw [gtPure_add_left, (RHS_map (Int.negSucc 0)).map_add]
            have hmR : ∀ u v1 v2, mulT u (T0.add v1 v2) = Tm1.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
              dsimp only [mulT]; rw [gtPure_add_right, (RHS_map (Int.negSucc 0)).map_add]
            have hmNR : ∀ u v, mulT u (T0.neg v) = Tm1.neg (mulT u v) := fun u v => by
              dsimp only [mulT]; rw [gtPure_neg_right, lm_map_neg (RHS_map (Int.negSucc 0))]
            let c1 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl f1 (f1, f0)
            let c2 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0) f1
            let a1 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0)
            let a2 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)
            let a3 := gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1
            let a4 := gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1
            let zy := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f0, f1) f1
            let yz := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl f1 (f0, f1)
            have h11 : mulT c1 a1 = Tm1.zero := by
              dsimp only [mulT, RHS_map, c1, a1]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]
              exact gtPure_zero_left (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl (f1, f0)
            have h12 : mulT c1 a2 = yz := by
              dsimp only [mulT, RHS_map, c1, a2, yz]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]; rfl
            have h13 : mulT c1 a3 = Tm1.neg zy := by
              dsimp only [mulT, RHS_map, c1, a3, zy]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]
              have hneg : (eMul 0).toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (ESp 0).neg (f0, f1) := rfl
              erw [hneg, gtPure_neg_left]; rfl
            have h14 : mulT c1 a4 = Tm1.zero := by
              dsimp only [mulT, RHS_map, c1, a4]; erw [eRHS_pure, koszulSign_zero_left, Tm1.one_smul]
              exact gtPure_zero_left (A := ESp) (B := ESp) (n := Int.negSucc 0) (-2) 1 rfl f1
            have h21 : mulT c2 a1 = zy := by
              dsimp only [mulT, RHS_map, c2, a1, zy]; erw [eRHS_pure, koszulSign_zero_right, Tm1.one_smul]; rfl
            have h22 : mulT c2 a2 = Tm1.zero := by
              dsimp only [mulT, RHS_map, c2, a2]; erw [eRHS_pure, koszulSign_zero_right, Tm1.one_smul]
              exact gtPure_zero_right (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0)
            have h23 : mulT c2 a3 = Tm1.zero := by
              dsimp only [mulT, RHS_map, c2, a3]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
              erw [gtPure_zero_right (A := ESp) (B := ESp) (n := Int.negSucc 0) 1 (-2) rfl f1, vs_neg_zero]
            have h24 : mulT c2 a4 = yz := by
              dsimp only [mulT, RHS_map, c2, a4, yz]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]
              have hneg : (eMul 0).toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (ESp 0).neg (f0, f1) := rfl
              erw [hneg, gtPure_neg_right, vs_neg_neg]; rfl
            change Tm1.zero = mulT (Tm1.add c1 c2) (T0.add (T0.add a1 a2) (T0.add a3 (T0.neg a4)))
            repeat (first | rw [hmL] | rw [hmR] | rw [hmNR])
            rw [h11, h12, h13, h14, h21, h22, h23, h24, vs_neg_zero]
            repeat (first | rw [Tm1.zero_add] | rw [vs_add_zero])
            rw [vs_add_4 Tm1 yz (Tm1.neg zy) zy (Tm1.neg yz), Tm1.add_comm (Tm1.neg zy) (Tm1.neg yz),
                vs_add_4 Tm1 yz zy (Tm1.neg yz) (Tm1.neg zy), Tm1.add_neg_cancel, Tm1.add_neg_cancel, Tm1.zero_add]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · -- (-1, 1), n = 0
        have hn : n = 0 := by omega
        subst hn
        have hEq : eBialgL (Int.negSucc 0) 1 0 rfl = eBialgR (Int.negSucc 0) 1 0 rfl := by
          apply espNeg1_hom_ext
          apply esp1_hom_ext
          let T0 := grTensorVecSpace F3 ESp ESp 0
          let T1 := grTensorVecSpace F3 ESp ESp 1
          let Tm1 := grTensorVecSpace F3 ESp ESp (Int.negSucc 0)
          change (eComul 0).toFun ((ESp 0).neg (f0, f1)) = (RHS_map 0).toFun (gtPure (Int.negSucc 0) 1 rfl ((eComul (Int.negSucc 0)).toFun f1) ((eComul 1).toFun f1))
          erw [lm_map_neg (eComul 0), eComul_0_z, eComul_m1_one, eComul_1_one, eDeltaZVal_eq]
          let mulT (u : Tm1.Carrier) (v : T1.Carrier) : T0.Carrier := (RHS_map 0).toFun (gtPure (Int.negSucc 0) 1 rfl u v)
          have hmL : ∀ u1 u2 v, mulT (Tm1.add u1 u2) v = T0.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
            dsimp only [mulT]; rw [gtPure_add_left, (RHS_map 0).map_add]
          have hmR : ∀ u v1 v2, mulT u (T1.add v1 v2) = T0.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
            dsimp only [mulT]; rw [gtPure_add_right, (RHS_map 0).map_add]
          let c1 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl f1 (f1, f0)
          let c2 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0) f1
          let b1 := gtPure (A := ESp) (B := ESp) (n := 1) 1 0 rfl f1 (f1, f0)
          let b2 := gtPure (A := ESp) (B := ESp) (n := 1) 0 1 rfl (f1, f0) f1
          let a1 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f0, f1) (f1, f0)
          let a2 := gtPure (A := ESp) (B := ESp) (n := 0) 0 0 rfl (f1, f0) (f0, f1)
          let a3 := gtPure (A := ESp) (B := ESp) (n := 0) 1 (Int.negSucc 0) rfl f1 f1
          let a4 := gtPure (A := ESp) (B := ESp) (n := 0) (Int.negSucc 0) 1 rfl f1 f1
          have h11 : mulT c1 b1 = T0.neg a1 := by
            dsimp only [mulT, RHS_map, c1, b1, a1]; erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]
            have hneg : (eMul 0).toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (ESp 0).neg (f0, f1) := rfl
            erw [hneg, gtPure_neg_left]; rfl
          have h12 : mulT c1 b2 = a4 := by
            dsimp only [mulT, RHS_map, c1, b2, a4]; erw [eRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
          have h21 : mulT c2 b1 = T0.neg a3 := by
            dsimp only [mulT, RHS_map, c2, b1, a3]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]; rfl
          have h22 : mulT c2 b2 = T0.neg a2 := by
            dsimp only [mulT, RHS_map, c2, b2, a2]; erw [eRHS_pure, koszulSign_zero_right, T0.one_smul]
            have hneg : (eMul 0).toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (ESp 0).neg (f0, f1) := rfl
            erw [hneg, gtPure_neg_right]; rfl
          change T0.neg (T0.add (T0.add a1 a2) (T0.add a3 (T0.neg a4))) = mulT (Tm1.add c1 c2) (T1.add b1 b2)
          repeat (first | rw [hmL] | rw [hmR])
          rw [h11, h12, h21, h22, vs_neg_add, vs_neg_add, vs_neg_add, vs_neg_neg,
              vs_add_4 T0 (T0.neg a1) a4 (T0.neg a3) (T0.neg a2),
              T0.add_comm (T0.neg a1) (T0.neg a3),
              vs_add_4 T0 (T0.neg a3) (T0.neg a1) a4 (T0.neg a2),
              T0.add_comm (T0.neg a3) a4, T0.add_comm (T0.add a4 (T0.neg a3)),
              T0.add_comm a4 (T0.neg a3)]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · -- (-1, -1), n = -2
        have hn : n = -2 := by omega
        subst hn
        have hEq : eBialgL (Int.negSucc 0) (Int.negSucc 0) (-2) rfl = eBialgR (Int.negSucc 0) (Int.negSucc 0) (-2) rfl := by
          apply espNeg1_hom_ext
          apply espNeg1_hom_ext
          let Tm2 := grTensorVecSpace F3 ESp ESp (-2)
          let Tm1 := grTensorVecSpace F3 ESp ESp (Int.negSucc 0)
          change Tm2.zero = (RHS_map (-2)).toFun (gtPure (Int.negSucc 0) (Int.negSucc 0) rfl ((eComul (Int.negSucc 0)).toFun f1) ((eComul (Int.negSucc 0)).toFun f1))
          rw [eComul_m1_one]
          let mulT (u v : Tm1.Carrier) : Tm2.Carrier := (RHS_map (-2)).toFun (gtPure (Int.negSucc 0) (Int.negSucc 0) rfl u v)
          have hmL : ∀ u1 u2 v, mulT (Tm1.add u1 u2) v = Tm2.add (mulT u1 v) (mulT u2 v) := fun u1 u2 v => by
            dsimp only [mulT]; rw [gtPure_add_left, (RHS_map (-2)).map_add]
          have hmR : ∀ u v1 v2, mulT u (Tm1.add v1 v2) = Tm2.add (mulT u v1) (mulT u v2) := fun u v1 v2 => by
            dsimp only [mulT]; rw [gtPure_add_right, (RHS_map (-2)).map_add]
          let c1 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) (Int.negSucc 0) 0 rfl f1 (f1, f0)
          let c2 := gtPure (A := ESp) (B := ESp) (n := Int.negSucc 0) 0 (Int.negSucc 0) rfl (f1, f0) f1
          let yy := gtPure (A := ESp) (B := ESp) (n := -2) (Int.negSucc 0) (Int.negSucc 0) rfl f1 f1
          have h11 : mulT c1 c1 = Tm2.zero := by
            dsimp only [mulT, RHS_map, c1]; erw [eRHS_pure, koszulSign_zero_left, Tm2.one_smul]
            exact gtPure_zero_left (A := ESp) (B := ESp) (n := -2) (-2) 0 rfl (f1, f0)
          have h22 : mulT c2 c2 = Tm2.zero := by
            dsimp only [mulT, RHS_map, c2]; erw [eRHS_pure, koszulSign_zero_right, Tm2.one_smul]
            exact gtPure_zero_right (A := ESp) (B := ESp) (n := -2) 0 (-2) rfl (f1, f0)
          have h12 : mulT c1 c2 = yy := by
            dsimp only [mulT, RHS_map, c1, c2, yy]; erw [eRHS_pure, koszulSign_zero_left, Tm2.one_smul]; rfl
          have h21 : mulT c2 c1 = Tm2.neg yy := by
            dsimp only [mulT, RHS_map, c1, c2, yy]; erw [eRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]; rfl
          change Tm2.zero = mulT (Tm1.add c1 c2) (Tm1.add c1 c2)
          repeat (first | rw [hmL] | rw [hmR])
          rw [h11, h12, h21, h22, Tm2.zero_add, vs_add_zero, Tm2.add_neg_cancel]
        exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
    · have hb : b = (ESp j).zero := esp_other_zero (fun h => hj (Or.inl h))
        (fun h => hj (Or.inr (Or.inl h))) (fun h => hj (Or.inr (Or.inr h))) b
      rw [hb, gtPure_zero_right, lm_map_zero, lm_map_zero, lm_map_zero, gtPure_zero_right, lm_map_zero]
  · have ha : a = (ESp i).zero := esp_other_zero (fun h => hi (Or.inl h))
      (fun h => hi (Or.inr (Or.inl h))) (fun h => hi (Or.inr (Or.inr h))) a
    rw [ha, gtPure_zero_left, lm_map_zero, lm_map_zero, lm_map_zero, gtPure_zero_left, lm_map_zero]

private lemma eHopf_antipode_left (n : Int) :
    compLM (eMul n) (compLM (gtMap eAntipode (fun m => idLM F3 (ESp m)) n) (eComul n)) =
    compLM (eUnit n) (eCounit n) := by
  match n with
  | Int.ofNat 0 =>
    apply esp0_hom_ext
    · change (eMul 0).toFun ((gtMap eAntipode (fun m => idLM F3 (ESp m)) 0).toFun ((eComul 0).toFun (f1, f0))) = (f1, f0)
      rw [eComul_0_one]; rfl
    · let g := compLM (eMul 0) (gtMap eAntipode (fun m => idLM F3 (ESp m)) 0)
      change g.toFun ((eComul 0).toFun (f0, f1)) = (f0, f0)
      rw [eComul_0_z, eDeltaZVal_eq, g.map_add, g.map_add, g.map_add, lm_map_neg g]
      have h1 : g.toFun (gtPure 0 0 rfl (f0, f1) (f1, f0)) = (f0, f1) := rfl
      have h2 : g.toFun (gtPure 0 0 rfl (f1, f0) (f0, f1)) = (f0, f1) := rfl
      have h3 : g.toFun (gtPure 1 (Int.negSucc 0) rfl f1 f1) = (f0, f2) := rfl
      have h4 : g.toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (f0, f1) := rfl
      rw [h1, h2, h3, h4]; rfl
  | Int.ofNat 1 =>
    apply esp1_hom_ext
    let g := compLM (eMul 1) (gtMap eAntipode (fun m => idLM F3 (ESp m)) 1)
    change g.toFun ((eComul 1).toFun f1) = f0
    rw [eComul_1_one, g.map_add]
    have h1 : g.toFun (gtPure 1 0 rfl f1 (f1, f0)) = f2 := rfl
    have h2 : g.toFun (gtPure 0 1 rfl (f1, f0) f1) = f1 := rfl
    rw [h1, h2]; rfl
  | Int.negSucc 0 =>
    apply espNeg1_hom_ext
    let g := compLM (eMul (Int.negSucc 0)) (gtMap eAntipode (fun m => idLM F3 (ESp m)) (Int.negSucc 0))
    change g.toFun ((eComul (Int.negSucc 0)).toFun f1) = f0
    rw [eComul_m1_one, g.map_add]
    have h1 : g.toFun (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0)) = f2 := rfl
    have h2 : g.toFun (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1) = f1 := rfl
    rw [h1, h2]; rfl
  | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
  | Int.negSucc (_ + 1) => apply lm_ext; intro x; cases x; rfl

private lemma eHopf_antipode_right (n : Int) :
    compLM (eMul n) (compLM (gtMap (fun m => idLM F3 (ESp m)) eAntipode n) (eComul n)) =
    compLM (eUnit n) (eCounit n) := by
  match n with
  | Int.ofNat 0 =>
    apply esp0_hom_ext
    · change (eMul 0).toFun ((gtMap (fun m => idLM F3 (ESp m)) eAntipode 0).toFun ((eComul 0).toFun (f1, f0))) = (f1, f0)
      rw [eComul_0_one]; rfl
    · let g := compLM (eMul 0) (gtMap (fun m => idLM F3 (ESp m)) eAntipode 0)
      change g.toFun ((eComul 0).toFun (f0, f1)) = (f0, f0)
      rw [eComul_0_z, eDeltaZVal_eq, g.map_add, g.map_add, g.map_add, lm_map_neg g]
      have h1 : g.toFun (gtPure 0 0 rfl (f0, f1) (f1, f0)) = (f0, f1) := rfl
      have h2 : g.toFun (gtPure 0 0 rfl (f1, f0) (f0, f1)) = (f0, f1) := rfl
      have h3 : g.toFun (gtPure 1 (Int.negSucc 0) rfl f1 f1) = (f0, f2) := rfl
      have h4 : g.toFun (gtPure (Int.negSucc 0) 1 rfl f1 f1) = (f0, f1) := rfl
      rw [h1, h2, h3, h4]; rfl
  | Int.ofNat 1 =>
    apply esp1_hom_ext
    let g := compLM (eMul 1) (gtMap (fun m => idLM F3 (ESp m)) eAntipode 1)
    change g.toFun ((eComul 1).toFun f1) = f0
    rw [eComul_1_one, g.map_add]
    have h1 : g.toFun (gtPure 1 0 rfl f1 (f1, f0)) = f1 := rfl
    have h2 : g.toFun (gtPure 0 1 rfl (f1, f0) f1) = f2 := rfl
    rw [h1, h2]; rfl
  | Int.negSucc 0 =>
    apply espNeg1_hom_ext
    let g := compLM (eMul (Int.negSucc 0)) (gtMap (fun m => idLM F3 (ESp m)) eAntipode (Int.negSucc 0))
    change g.toFun ((eComul (Int.negSucc 0)).toFun f1) = f0
    rw [eComul_m1_one, g.map_add]
    have h1 : g.toFun (gtPure (Int.negSucc 0) 0 rfl f1 (f1, f0)) = f1 := rfl
    have h2 : g.toFun (gtPure 0 (Int.negSucc 0) rfl (f1, f0) f1) = f2 := rfl
    rw [h1, h2]; rfl
  | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
  | Int.negSucc (_ + 1) => apply lm_ext; intro x; cases x; rfl

private def eHopf : GradedHopfAlgebra F3 ESp where
  m := eMul
  u := eUnit
  Δ := eComul
  ε := eCounit
  S := eAntipode
  mul_assoc := eHopf_mul_assoc
  one_mul := eHopf_mul_left_unit
  mul_one := eHopf_mul_right_unit
  coassoc := eHopf_coassoc
  counit_left := eHopf_counit_left
  counit_right := eHopf_counit_right
  bialgebra_mul := fun n => grTensor_hom_ext (fun i j hij a b => eHopf_comul_mul_basis n i j hij a b)
  bialgebra_one := eComul_0_one
  counit_mul := fun i j n hij x y => by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; have hn : n = 0 := by omega
        subst hn; rfl
      · have hn : n ≠ 0 := by omega
        rw [eCounit_ne_zero hn, eCounit_ne_zero hj, f3_mul_zero]
    · by_cases hn : n = 0
      · subst hn
        rw [eCounit_ne_zero hi, f3_zero_mul]
        match i, j with
        | Int.ofNat 0, _ => exact False.elim (hi rfl)
        | Int.ofNat 1, Int.negSucc 0 => rfl
        | Int.negSucc 0, Int.ofNat 1 => rfl
        | Int.ofNat 1, Int.ofNat _ => rfl
        | Int.ofNat 1, Int.negSucc (_ + 1) => rfl
        | Int.ofNat (_ + 2), _ => rfl
        | Int.negSucc 0, Int.ofNat 0 => rfl
        | Int.negSucc 0, Int.ofNat (_ + 2) => rfl
        | Int.negSucc 0, Int.negSucc _ => rfl
        | Int.negSucc (_ + 1), _ => rfl
      · rw [eCounit_ne_zero hn, eCounit_ne_zero hi, f3_zero_mul]
  counit_one := rfl
  antipode_left := eHopf_antipode_left
  antipode_right := eHopf_antipode_right

-- Linear functional reading the (1, -1) x ⊗ y coefficient in (ESp ⊗ ESp)^0
private def eReadXY : LinearMap F3 (grTensorVecSpace F3 ESp ESp 0) (kVec F3) :=
  grTensorLift
    (fun i j _ =>
      match i, j with
      | Int.ofNat 1, Int.negSucc 0 => fun a b => F3.mul a b
      | _, _ => fun _ _ => f0)
    (fun i j _ a1 a2 b => by
      match i, j with
      | Int.ofNat 1, Int.negSucc 0 => exact f3_right_distrib a1 a2 b
      | Int.ofNat 0, _ => rfl
      | Int.ofNat 1, Int.ofNat _ => rfl
      | Int.ofNat 1, Int.negSucc (_ + 1) => rfl
      | Int.ofNat (_ + 2), _ => rfl
      | Int.negSucc _, _ => rfl)
    (fun i j _ a b1 b2 => by
      match i, j with
      | Int.ofNat 1, Int.negSucc 0 => exact F3.left_distrib a b1 b2
      | Int.ofNat 0, _ => rfl
      | Int.ofNat 1, Int.ofNat _ => rfl
      | Int.ofNat 1, Int.negSucc (_ + 1) => rfl
      | Int.ofNat (_ + 2), _ => rfl
      | Int.negSucc _, _ => rfl)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 1, Int.negSucc 0 => exact F3.mul_assoc r a b
      | Int.ofNat 0, _ => exact (f3_mul_zero r).symm
      | Int.ofNat 1, Int.ofNat _ => exact (f3_mul_zero r).symm
      | Int.ofNat 1, Int.negSucc (_ + 1) => exact (f3_mul_zero r).symm
      | Int.ofNat (_ + 2), _ => exact (f3_mul_zero r).symm
      | Int.negSucc _, _ => exact (f3_mul_zero r).symm)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 1, Int.negSucc 0 =>
        exact f3_mul_smul_r r a b
      | Int.ofNat 0, _ => exact (f3_mul_zero r).symm
      | Int.ofNat 1, Int.ofNat _ => exact (f3_mul_zero r).symm
      | Int.ofNat 1, Int.negSucc (_ + 1) => exact (f3_mul_zero r).symm
      | Int.ofNat (_ + 2), _ => exact (f3_mul_zero r).symm
      | Int.negSucc _, _ => exact (f3_mul_zero r).symm)

lemma ext_counterexample_witness :
    ∃ H : GradedHopfAlgebra f3Field extCounterexampleSpace,
      ¬ IsNonNegConcentrated f3Field extCounterexampleSpace ∧
      ¬ IsNonPosConcentrated f3Field extCounterexampleSpace ∧
      ∀ (ι0 : LinearMap f3Field
            (tensorVecSpace f3Field (extCounterexampleSpace 0) (extCounterexampleSpace 0))
            (grTensorVecSpace f3Field extCounterexampleSpace extCounterexampleSpace 0))
        (π0 : LinearMap f3Field
            (grTensorVecSpace f3Field extCounterexampleSpace extCounterexampleSpace 0)
            (tensorVecSpace f3Field (extCounterexampleSpace 0) (extCounterexampleSpace 0))),
        (∀ a b, ι0.toFun (tPure a b) = gtPure (n := 0) 0 0 rfl a b) →
        (∀ i j (h : i + j = 0) a b,
          π0.toFun (gtPure i j h a b) =
            if hi : i = 0 then
              if hj : j = 0 then
                tPure (cast (congrArg (fun m => (extCounterexampleSpace m).Carrier) hi) a)
                  (cast (congrArg (fun m => (extCounterexampleSpace m).Carrier) hj) b)
              else (tensorVecSpace f3Field (extCounterexampleSpace 0) (extCounterexampleSpace 0)).zero
            else (tensorVecSpace f3Field (extCounterexampleSpace 0) (extCounterexampleSpace 0)).zero) →
        (∃ a : (extCounterexampleSpace 0).Carrier,
          ι0.toFun (π0.toFun ((H.Δ 0).toFun a)) ≠ (H.Δ 0).toFun a) ∧
        ¬ ∃ H0 : ClassicalHopfAlgebra f3Field (extCounterexampleSpace 0),
            (∀ x, H0.m.toFun x = (H.m 0).toFun (ι0.toFun x)) ∧
            (∀ c, H0.u.toFun c = (H.u 0).toFun c) ∧
            (∀ a, H0.Δ.toFun a = π0.toFun ((H.Δ 0).toFun a)) ∧
            (∀ a, H0.ε.toFun a = (H.ε 0).toFun a) ∧
            (∀ a, H0.S.toFun a = (H.S 0).toFun a) := by
  refine ⟨eHopf, ?_, ?_, ?_⟩
  · intro hnn
    have h1 := hnn (Int.negSucc 0) (by decide) f1
    exact F3.one_ne_zero h1
  · intro hnp
    have h1 := hnp 1 (by omega) f1
    exact F3.one_ne_zero h1
  · intro ι0 π0 hι hπ
    have hcomp_zero : compLM eReadXY ι0 = zeroLM F3 _ _ := by
      apply tensor_hom_ext
      intro a b
      change eReadXY.toFun (ι0.toFun (tPure a b)) = f0
      rw [hι a b]; rfl
    have hpi_z : π0.toFun ((eHopf.Δ 0).toFun (f0, f1)) =
        (tensorVecSpace F3 (ESp 0) (ESp 0)).add
          (tPure (f0, f1) (f1, f0)) (tPure (f1, f0) (f0, f1)) := by
      change π0.toFun ((eComul 0).toFun (f0, f1)) = _
      rw [eComul_0_z]
      rw [eDeltaZVal_eq]
      rw [π0.map_add, π0.map_add, π0.map_add, lm_map_neg π0,
          hπ 0 0 rfl (f0, f1) (f1, f0), hπ 0 0 rfl (f1, f0) (f0, f1),
          hπ 1 (Int.negSucc 0) rfl f1 f1, hπ (Int.negSucc 0) 1 rfl f1 f1]
      rw [dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl,
          dif_neg (by decide), dif_neg (by decide),
          vs_neg_zero, vs_add_zero, vs_add_zero]
      rfl
    refine ⟨⟨(f0, f1), ?_⟩, ?_⟩
    · intro heq
      have hval := congrArg eReadXY.toFun heq
      have hL : eReadXY.toFun (ι0.toFun (π0.toFun ((eHopf.Δ 0).toFun (f0, f1)))) = f0 :=
        congrArg (fun g => g.toFun (π0.toFun ((eHopf.Δ 0).toFun (f0, f1)))) hcomp_zero
      have hR : eReadXY.toFun ((eHopf.Δ 0).toFun (f0, f1)) = f1 := by
        change eReadXY.toFun ((eComul 0).toFun (f0, f1)) = f1
        rw [eComul_0_z]
        rw [eDeltaZVal_eq]
        rw [eReadXY.map_add, eReadXY.map_add, eReadXY.map_add, lm_map_neg eReadXY]
        rfl
      rw [hL, hR] at hval
      exact F3.one_ne_zero hval.symm
    · rintro ⟨H0, hm, hu, hΔ, hε, hS⟩
      have hant := congrArg (fun g => g.toFun (f0, f1)) H0.antipode_left
      change H0.m.toFun ((tMap H0.S (idLM F3 (ESp 0))).toFun (H0.Δ.toFun (f0, f1))) =
        H0.u.toFun (H0.ε.toFun (f0, f1)) at hant
      erw [hm, hΔ, hu, hε, hpi_z,
          (tMap H0.S (idLM F3 (ESp 0))).map_add, ι0.map_add, (eHopf.m 0).map_add] at hant
      have hS1 : H0.S.toFun (f1, f0) = (f1, f0) := hS (f1, f0)
      have hSz : H0.S.toFun (f0, f1) = (f0, f1) := hS (f0, f1)
      change (ESp 0).add
          ((eMul 0).toFun (ι0.toFun (tPure (H0.S.toFun (f0, f1)) (f1, f0))))
          ((eMul 0).toFun (ι0.toFun (tPure (H0.S.toFun (f1, f0)) (f0, f1)))) =
        (f0, f0) at hant
      erw [hS1, hSz, hι, hι] at hant
      have h2ne0 : (f0, f2) ≠ (f0, f0) := by
        intro h
        have h2 := congrArg Prod.snd h
        cases h2
      exact h2ne0 hant

-- ============================================================================
-- 5. Part 3b: Concrete Positive Non-Trivial Witness over F_3 (F_3[Z/2] tensor Lambda(x))
-- ============================================================================

private abbrev PSp : GrVecSpace F3 := posWitnessSpace

private lemma f3_add4_swap (x y z w : F3.Carrier) :
    F3.add (F3.add x y) (F3.add z w) = F3.add (F3.add x z) (F3.add y w) := by
  rw [F3.add_assoc, ← F3.add_assoc y z w, F3.add_comm y z, F3.add_assoc z y w, ← F3.add_assoc]

private def pPairMul (a b : F3.Carrier × F3.Carrier) : F3.Carrier × F3.Carrier :=
  (F3.add (F3.mul a.1 b.1) (F3.mul a.2 b.2),
   F3.add (F3.mul a.1 b.2) (F3.mul a.2 b.1))

private lemma pPairMul_add_l (a1 a2 b : F3.Carrier × F3.Carrier) :
    pPairMul (F3.add a1.1 a2.1, F3.add a1.2 a2.2) b =
    (F3.add (pPairMul a1 b).1 (pPairMul a2 b).1, F3.add (pPairMul a1 b).2 (pPairMul a2 b).2) := by
  apply Prod.ext <;>
  (dsimp only [pPairMul]; rw [f3_right_distrib, f3_right_distrib]; exact f3_add4_swap _ _ _ _)

private lemma pPairMul_add_r (a b1 b2 : F3.Carrier × F3.Carrier) :
    pPairMul a (F3.add b1.1 b2.1, F3.add b1.2 b2.2) =
    (F3.add (pPairMul a b1).1 (pPairMul a b2).1, F3.add (pPairMul a b1).2 (pPairMul a b2).2) := by
  apply Prod.ext <;>
  (dsimp only [pPairMul]; rw [F3.left_distrib, F3.left_distrib]; exact f3_add4_swap _ _ _ _)

private lemma pPairMul_smul_l (r : F3.Carrier) (a b : F3.Carrier × F3.Carrier) :
    pPairMul (F3.mul r a.1, F3.mul r a.2) b =
    (F3.mul r (pPairMul a b).1, F3.mul r (pPairMul a b).2) := by
  apply Prod.ext <;>
  (dsimp only [pPairMul]; rw [F3.mul_assoc, F3.mul_assoc, ← F3.left_distrib])

private lemma pPairMul_smul_r (r : F3.Carrier) (a b : F3.Carrier × F3.Carrier) :
    pPairMul a (F3.mul r b.1, F3.mul r b.2) =
    (F3.mul r (pPairMul a b).1, F3.mul r (pPairMul a b).2) := by
  apply Prod.ext
  · dsimp only [pPairMul]; rw [f3_mul_smul_r r a.1 b.1, f3_mul_smul_r r a.2 b.2, ← F3.left_distrib]
  · dsimp only [pPairMul]; rw [f3_mul_smul_r r a.1 b.2, f3_mul_smul_r r a.2 b.1, ← F3.left_distrib]

private lemma pPairMul_one_l (c : F3.Carrier) (a : F3.Carrier × F3.Carrier) :
    pPairMul (c, f0) a = (F3.mul c a.1, F3.mul c a.2) := by
  apply Prod.ext <;> (dsimp only [pPairMul]; rw [f3_zero_mul, f3_add_zero])

private lemma pPairMul_one_r (a : F3.Carrier × F3.Carrier) (c : F3.Carrier) :
    pPairMul a (c, f0) = (F3.mul c a.1, F3.mul c a.2) := by
  apply Prod.ext
  · dsimp only [pPairMul]; rw [f3_mul_zero, f3_add_zero, F3.mul_comm]
  · dsimp only [pPairMul]; rw [f3_mul_zero, f3_zero_add, F3.mul_comm]

private lemma psp_pair_mul_assoc (a b c : F3.Carrier × F3.Carrier) :
    pPairMul (pPairMul a b) c = pPairMul a (pPairMul b c) := by
  apply Prod.ext
  · dsimp only [pPairMul]
    rw [f3_right_distrib, f3_right_distrib, F3.left_distrib, F3.left_distrib,
        F3.mul_assoc, F3.mul_assoc, F3.mul_assoc, F3.mul_assoc,
        f3_add4_swap, F3.add_comm (F3.mul a.2 (F3.mul b.2 c.1)) (F3.mul a.2 (F3.mul b.1 c.2))]
  · dsimp only [pPairMul]
    rw [f3_right_distrib, f3_right_distrib, F3.left_distrib, F3.left_distrib,
        F3.mul_assoc, F3.mul_assoc, F3.mul_assoc, F3.mul_assoc,
        f3_add4_swap, F3.add_comm (F3.mul a.2 (F3.mul b.2 c.2)) (F3.mul a.2 (F3.mul b.1 c.1))]

private lemma pCounit_mul_0 (x y : F3.Carrier × F3.Carrier) :
    F3.add (pPairMul x y).1 (pPairMul x y).2 = F3.mul (F3.add x.1 x.2) (F3.add y.1 y.2) := by
  dsimp only [pPairMul]
  rw [f3_right_distrib, F3.left_distrib, F3.left_distrib,
      f3_add4_swap, F3.add_comm (F3.mul x.2 y.2) (F3.mul x.2 y.1)]

private def pMul0 : LinearMap F3 (grTensorVecSpace F3 PSp PSp 0) (PSp 0) :=
  grTensorLift
    (fun i j _ =>
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 => pPairMul
      | _, _ => fun _ _ => (f0, f0))
    (fun i j _ a1 a2 b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 => exact pPairMul_add_l a1 a2 b
      | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
      | Int.ofNat 0, Int.negSucc _ => rfl
      | Int.ofNat (_ + 1), _ => rfl
      | Int.negSucc _, _ => rfl)
    (fun i j _ a b1 b2 => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 => exact pPairMul_add_r a b1 b2
      | Int.ofNat 0, Int.ofNat (_ + 1) => rfl
      | Int.ofNat 0, Int.negSucc _ => rfl
      | Int.ofNat (_ + 1), _ => rfl
      | Int.negSucc _, _ => rfl)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 => exact pPairMul_smul_l r a b
      | Int.ofNat 0, Int.ofNat (_ + 1) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat (_ + 1), _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc _, _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 0 => exact pPairMul_smul_r r a b
      | Int.ofNat 0, Int.ofNat (_ + 1) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat (_ + 1), _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc _, _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm)

private def pMul1 : LinearMap F3 (grTensorVecSpace F3 PSp PSp 1) (PSp 1) :=
  grTensorLift
    (fun i j _ =>
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => pPairMul
      | Int.ofNat 1, Int.ofNat 0 => pPairMul
      | _, _ => fun _ _ => (f0, f0))
    (fun i j _ a1 a2 b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => exact pPairMul_add_l a1 a2 b
      | Int.ofNat 1, Int.ofNat 0 => exact pPairMul_add_l a1 a2 b
      | Int.ofNat 0, Int.ofNat 0 => rfl
      | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
      | Int.ofNat 0, Int.negSucc _ => rfl
      | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
      | Int.ofNat 1, Int.negSucc _ => rfl
      | Int.ofNat (_ + 2), _ => rfl
      | Int.negSucc _, _ => rfl)
    (fun i j _ a b1 b2 => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => exact pPairMul_add_r a b1 b2
      | Int.ofNat 1, Int.ofNat 0 => exact pPairMul_add_r a b1 b2
      | Int.ofNat 0, Int.ofNat 0 => rfl
      | Int.ofNat 0, Int.ofNat (_ + 2) => rfl
      | Int.ofNat 0, Int.negSucc _ => rfl
      | Int.ofNat 1, Int.ofNat (_ + 1) => rfl
      | Int.ofNat 1, Int.negSucc _ => rfl
      | Int.ofNat (_ + 2), _ => rfl
      | Int.negSucc _, _ => rfl)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => exact pPairMul_smul_l r a b
      | Int.ofNat 1, Int.ofNat 0 => exact pPairMul_smul_l r a b
      | Int.ofNat 0, Int.ofNat 0 => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 0, Int.ofNat (_ + 2) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 1, Int.ofNat (_ + 1) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 1, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat (_ + 2), _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc _, _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm)
    (fun i j _ r a b => by
      match i, j with
      | Int.ofNat 0, Int.ofNat 1 => exact pPairMul_smul_r r a b
      | Int.ofNat 1, Int.ofNat 0 => exact pPairMul_smul_r r a b
      | Int.ofNat 0, Int.ofNat 0 => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 0, Int.ofNat (_ + 2) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 0, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 1, Int.ofNat (_ + 1) => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat 1, Int.negSucc _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.ofNat (_ + 2), _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm
      | Int.negSucc _, _ => exact Prod.ext (f3_mul_zero r).symm (f3_mul_zero r).symm)

private def pMul : ∀ n, LinearMap F3 (grTensorVecSpace F3 PSp PSp n) (PSp n)
  | Int.ofNat 0 => pMul0
  | Int.ofNat 1 => pMul1
  | _ => zeroLM F3 _ _

private def pUnit : ∀ n, LinearMap F3 (kGrVec F3 n) (PSp n)
  | Int.ofNat 0 =>
    { toFun := fun c => (c, f0)
      map_add := fun _ _ => rfl
      map_smul := fun r _ => Prod.ext rfl (f3_mul_zero r).symm }
  | _ => zeroLM F3 _ _

private def pComul : ∀ n, LinearMap F3 (PSp n) (grTensorVecSpace F3 PSp PSp n)
  | Int.ofNat 0 =>
    let T := grTensorVecSpace F3 PSp PSp 0
    let e1 := gtPure (A := PSp) (B := PSp) (n := 0) 0 0 rfl (f1, f0) (f1, f0)
    let e2 := gtPure (A := PSp) (B := PSp) (n := 0) 0 0 rfl (f0, f1) (f0, f1)
    { toFun := fun p => T.add (T.smul p.1 e1) (T.smul p.2 e2)
      map_add := fun p q => vs_lin_comb_add T p.1 q.1 p.2 q.2 e1 e2
      map_smul := fun r p => vs_lin_comb_smul T r p.1 p.2 e1 e2 }
  | Int.ofNat 1 =>
    let T := grTensorVecSpace F3 PSp PSp 1
    let dx := T.add (gtPure (A := PSp) (B := PSp) (n := 1) 1 0 rfl (f1, f0) (f1, f0))
                    (gtPure (A := PSp) (B := PSp) (n := 1) 0 1 rfl (f1, f0) (f1, f0))
    let dgx := T.add (gtPure (A := PSp) (B := PSp) (n := 1) 1 0 rfl (f0, f1) (f0, f1))
                     (gtPure (A := PSp) (B := PSp) (n := 1) 0 1 rfl (f0, f1) (f0, f1))
    { toFun := fun p => T.add (T.smul p.1 dx) (T.smul p.2 dgx)
      map_add := fun p q => vs_lin_comb_add T p.1 q.1 p.2 q.2 dx dgx
      map_smul := fun r p => vs_lin_comb_smul T r p.1 p.2 dx dgx }
  | _ => zeroLM F3 _ _

private def pCounit : ∀ n, LinearMap F3 (PSp n) (kGrVec F3 n)
  | Int.ofNat 0 =>
    { toFun := fun p => F3.add p.1 p.2
      map_add := fun p q => f3_add4_swap p.1 q.1 p.2 q.2
      map_smul := fun r p => (F3.left_distrib r p.1 p.2).symm }
  | _ => zeroLM F3 _ _

private def pAntipode : ∀ n, LinearMap F3 (PSp n) (PSp n)
  | Int.ofNat 0 => idLM F3 (PSp 0)
  | Int.ofNat 1 =>
    { toFun := fun p => (F3.neg p.1, F3.neg p.2)
      map_add := fun p q => Prod.ext (f3_neg_add p.1 q.1) (f3_neg_add p.2 q.2)
      map_smul := fun r p => Prod.ext (f3_neg_mul_right r p.1).symm (f3_neg_mul_right r p.2).symm }
  | _ => zeroLM F3 _ _

private lemma psp_other_zero {n : Int} (h0 : n ≠ 0) (h1 : n ≠ 1) (x : (PSp n).Carrier) :
    x = (PSp n).zero := by
  match n with
  | Int.ofNat 0 => exact False.elim (h0 rfl)
  | Int.ofNat 1 => exact False.elim (h1 rfl)
  | Int.ofNat (_ + 2) => cases x; rfl
  | Int.negSucc _ => cases x; rfl

private lemma psp0_hom_ext {U : VecSpace F3} {f g : LinearMap F3 (PSp 0) U}
    (h1 : f.toFun (f1, f0) = g.toFun (f1, f0))
    (h2 : f.toFun (f0, f1) = g.toFun (f0, f1)) : f = g := by
  apply lm_ext
  intro p
  have hp : p = (PSp 0).add ((PSp 0).smul p.1 (f1, f0)) ((PSp 0).smul p.2 (f0, f1)) :=
    f3_pair_decomp p.1 p.2
  calc f.toFun p
      = f.toFun ((PSp 0).add ((PSp 0).smul p.1 (f1, f0)) ((PSp 0).smul p.2 (f0, f1))) := congrArg f.toFun hp
    _ = U.add (f.toFun ((PSp 0).smul p.1 (f1, f0))) (f.toFun ((PSp 0).smul p.2 (f0, f1))) := f.map_add _ _
    _ = U.add (U.smul p.1 (f.toFun (f1, f0))) (U.smul p.2 (f.toFun (f0, f1))) := congrArg₂ U.add (f.map_smul _ _) (f.map_smul _ _)
    _ = U.add (U.smul p.1 (g.toFun (f1, f0))) (U.smul p.2 (g.toFun (f0, f1))) := by rw [h1, h2]
    _ = U.add (g.toFun ((PSp 0).smul p.1 (f1, f0))) (g.toFun ((PSp 0).smul p.2 (f0, f1))) := (congrArg₂ U.add (g.map_smul _ _) (g.map_smul _ _)).symm
    _ = g.toFun ((PSp 0).add ((PSp 0).smul p.1 (f1, f0)) ((PSp 0).smul p.2 (f0, f1))) := (g.map_add _ _).symm
    _ = g.toFun p := congrArg g.toFun hp.symm

private lemma psp1_hom_ext {U : VecSpace F3} {f g : LinearMap F3 (PSp 1) U}
    (h1 : f.toFun (f1, f0) = g.toFun (f1, f0))
    (h2 : f.toFun (f0, f1) = g.toFun (f0, f1)) : f = g := by
  apply lm_ext
  intro p
  have hp : p = (PSp 1).add ((PSp 1).smul p.1 (f1, f0)) ((PSp 1).smul p.2 (f0, f1)) :=
    f3_pair_decomp p.1 p.2
  calc f.toFun p
      = f.toFun ((PSp 1).add ((PSp 1).smul p.1 (f1, f0)) ((PSp 1).smul p.2 (f0, f1))) := congrArg f.toFun hp
    _ = U.add (f.toFun ((PSp 1).smul p.1 (f1, f0))) (f.toFun ((PSp 1).smul p.2 (f0, f1))) := f.map_add _ _
    _ = U.add (U.smul p.1 (f.toFun (f1, f0))) (U.smul p.2 (f.toFun (f0, f1))) := congrArg₂ U.add (f.map_smul _ _) (f.map_smul _ _)
    _ = U.add (U.smul p.1 (g.toFun (f1, f0))) (U.smul p.2 (g.toFun (f0, f1))) := by rw [h1, h2]
    _ = U.add (g.toFun ((PSp 1).smul p.1 (f1, f0))) (g.toFun ((PSp 1).smul p.2 (f0, f1))) := (congrArg₂ U.add (g.map_smul _ _) (g.map_smul _ _)).symm
    _ = g.toFun ((PSp 1).add ((PSp 1).smul p.1 (f1, f0)) ((PSp 1).smul p.2 (f0, f1))) := (g.map_add _ _).symm
    _ = g.toFun p := congrArg g.toFun hp.symm

private lemma pComul_0_one :
    (pComul 0).toFun (f1, f0) = gtPure (A := PSp) (B := PSp) (n := 0) 0 0 rfl (f1, f0) (f1, f0) := by
  let T := grTensorVecSpace F3 PSp PSp 0
  change T.add (T.smul F3.one (gtPure (A := PSp) (B := PSp) (n := 0) 0 0 rfl (f1, f0) (f1, f0)))
               (T.smul F3.zero (gtPure (A := PSp) (B := PSp) (n := 0) 0 0 rfl (f0, f1) (f0, f1))) = _
  rw [T.one_smul, vs_zero_smul, vs_add_zero]

private lemma pComul_0_g :
    (pComul 0).toFun (f0, f1) = gtPure (A := PSp) (B := PSp) (n := 0) 0 0 rfl (f0, f1) (f0, f1) := by
  let T := grTensorVecSpace F3 PSp PSp 0
  change T.add (T.smul F3.zero (gtPure (A := PSp) (B := PSp) (n := 0) 0 0 rfl (f1, f0) (f1, f0)))
               (T.smul F3.one (gtPure (A := PSp) (B := PSp) (n := 0) 0 0 rfl (f0, f1) (f0, f1))) = _
  rw [vs_zero_smul, T.zero_add, T.one_smul]

private lemma pComul_1_x :
    (pComul 1).toFun (f1, f0) =
    (grTensorVecSpace F3 PSp PSp 1).add
      (gtPure (A := PSp) (B := PSp) (n := 1) 1 0 rfl (f1, f0) (f1, f0))
      (gtPure (A := PSp) (B := PSp) (n := 1) 0 1 rfl (f1, f0) (f1, f0)) := by
  let T := grTensorVecSpace F3 PSp PSp 1
  change T.add (T.smul F3.one (T.add (gtPure (A := PSp) (B := PSp) (n := 1) 1 0 rfl (f1, f0) (f1, f0))
                                     (gtPure (A := PSp) (B := PSp) (n := 1) 0 1 rfl (f1, f0) (f1, f0))))
               (T.smul F3.zero (T.add (gtPure (A := PSp) (B := PSp) (n := 1) 1 0 rfl (f0, f1) (f0, f1))
                                      (gtPure (A := PSp) (B := PSp) (n := 1) 0 1 rfl (f0, f1) (f0, f1)))) = _
  rw [T.one_smul, vs_zero_smul, vs_add_zero]

private lemma pComul_1_gx :
    (pComul 1).toFun (f0, f1) =
    (grTensorVecSpace F3 PSp PSp 1).add
      (gtPure (A := PSp) (B := PSp) (n := 1) 1 0 rfl (f0, f1) (f0, f1))
      (gtPure (A := PSp) (B := PSp) (n := 1) 0 1 rfl (f0, f1) (f0, f1)) := by
  let T := grTensorVecSpace F3 PSp PSp 1
  change T.add (T.smul F3.zero (T.add (gtPure (A := PSp) (B := PSp) (n := 1) 1 0 rfl (f1, f0) (f1, f0))
                                      (gtPure (A := PSp) (B := PSp) (n := 1) 0 1 rfl (f1, f0) (f1, f0))))
               (T.smul F3.one (T.add (gtPure (A := PSp) (B := PSp) (n := 1) 1 0 rfl (f0, f1) (f0, f1))
                                     (gtPure (A := PSp) (B := PSp) (n := 1) 0 1 rfl (f0, f1) (f0, f1)))) = _
  rw [vs_zero_smul, T.zero_add, T.one_smul]

private lemma pRHS_pure {n i j p q r s : Int} (hij : i + j = n) (hpq : p + q = i) (hrs : r + s = j)
    (a : (PSp p).Carrier) (b : (PSp q).Carrier) (c : (PSp r).Carrier) (d : (PSp s).Carrier) :
    (compLM (gtMap pMul pMul n) (gtMiddleSwap PSp PSp PSp PSp n)).toFun
      (gtPure i j hij (gtPure p q hpq a b) (gtPure r s hrs c d)) =
    (grTensorVecSpace F3 PSp PSp n).smul (koszulSign F3 q r)
      (gtPure (p + r) (q + s) (by omega)
        ((pMul (p + r)).toFun (gtPure p r rfl a c))
        ((pMul (q + s)).toFun (gtPure q s rfl b d))) := by
  change (gtMap pMul pMul n).toFun
    ((grTensorVecSpace F3 (grTensorVecSpace F3 PSp PSp) (grTensorVecSpace F3 PSp PSp) n).smul
      (koszulSign F3 q r)
      (gtPure (p + r) (q + s) (by omega) (gtPure p r rfl a c) (gtPure q s rfl b d))) = _
  rw [(gtMap pMul pMul n).map_smul]; rfl

private lemma pCounit_ne_zero {k : Int} (hk : k ≠ 0) (v : (PSp k).Carrier) :
    kGrEval F3 k ((pCounit k).toFun v) = f0 := by
  match k with
  | Int.ofNat 0 => exact False.elim (hk rfl)
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

private def pHopf : GradedHopfAlgebra F3 PSp where
  m := pMul
  u := pUnit
  Δ := pComul
  ε := pCounit
  S := pAntipode
  mul_assoc := fun n => by
    apply grTensor3L_hom_ext
    intro k l hkl i j hij a b c
    subst hij
    match n with
    | Int.ofNat 0 =>
      by_cases hi : i = Int.ofNat 0 ∨ i = Int.ofNat 1
      · by_cases hj : j = Int.ofNat 0 ∨ j = Int.ofNat 1
        · by_cases hl : l = Int.ofNat 0 ∨ l = Int.ofNat 1
          · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
              (try (exfalso; exact absurd hkl (by decide)))
            exact psp_pair_mul_assoc a b c
          · have hc := psp_other_zero (fun h => hl (Or.inl h)) (fun h => hl (Or.inr h)) c
            rw [hc, gtPure_zero_right, lm_map_zero, lm_map_zero]
        · have hb := psp_other_zero (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h)) b
          rw [hb, gtPure_zero_right, gtPure_zero_left, lm_map_zero, lm_map_zero]
      · have ha := psp_other_zero (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) a
        rw [ha, gtPure_zero_left, gtPure_zero_left, lm_map_zero, lm_map_zero]
    | Int.ofNat 1 =>
      by_cases hi : i = Int.ofNat 0 ∨ i = Int.ofNat 1
      · by_cases hj : j = Int.ofNat 0 ∨ j = Int.ofNat 1
        · by_cases hl : l = Int.ofNat 0 ∨ l = Int.ofNat 1
          · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
              (try (exfalso; exact absurd hkl (by decide))) <;>
              exact psp_pair_mul_assoc a b c
          · have hc := psp_other_zero (fun h => hl (Or.inl h)) (fun h => hl (Or.inr h)) c
            rw [hc, gtPure_zero_right, lm_map_zero, lm_map_zero]
        · have hb := psp_other_zero (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h)) b
          rw [hb, gtPure_zero_right, gtPure_zero_left, lm_map_zero, lm_map_zero]
      · have ha := psp_other_zero (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) a
        rw [ha, gtPure_zero_left, gtPure_zero_left, lm_map_zero, lm_map_zero]
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  one_mul := fun n => by
    apply grTensor_hom_ext
    intro i j hij c a
    match i with
    | Int.ofNat 0 =>
      have hj : j = n := by change 0 + j = n at hij; omega
      subst hj
      change (pMul j).toFun (gtPure 0 j (Int.zero_add j) ((pUnit 0).toFun c) a) =
        (gtLUnit F3 PSp j).toFun (gtPure (A := kGrVec F3) (B := PSp) 0 j (Int.zero_add j) c a)
      erw [gtLUnit_zero]
      match j with
      | Int.ofNat 0 => exact pPairMul_one_l c a
      | Int.ofNat 1 => exact pPairMul_one_l c a
      | Int.ofNat (_ + 2) => rfl
      | Int.negSucc _ => rfl
    | Int.ofNat (k + 1) =>
      change (pMul n).toFun (gtPure (Int.ofNat (k + 1)) j hij (PSp (Int.ofNat (k + 1))).zero a) =
        (gtLUnit F3 PSp n).toFun (gtPure (A := kGrVec F3) (B := PSp) (Int.ofNat (k + 1)) j hij c a)
      have hne : j ≠ n := by change ((k + 1 : Nat) : Int) + j = n at hij; omega
      rw [gtPure_zero_left, lm_map_zero,
          gtLUnit_ne (A := PSp) (i := Int.ofNat (k + 1)) (j := j) (n := n) hij hne c a]
    | Int.negSucc k =>
      change (pMul n).toFun (gtPure (Int.negSucc k) j hij (PSp (Int.negSucc k)).zero a) =
        (gtLUnit F3 PSp n).toFun (gtPure (A := kGrVec F3) (B := PSp) (Int.negSucc k) j hij c a)
      have hne : j ≠ n := by change (-((k + 1 : Nat) : Int)) + j = n at hij; omega
      rw [gtPure_zero_left, lm_map_zero,
          gtLUnit_ne (A := PSp) (i := Int.negSucc k) (j := j) (n := n) hij hne c a]
  mul_one := fun n => by
    apply grTensor_hom_ext
    intro i j hij a c
    match j with
    | Int.ofNat 0 =>
      have hi : i = n := by change i + 0 = n at hij; omega
      subst hi
      change (pMul i).toFun (gtPure i 0 (Int.add_zero i) a ((pUnit 0).toFun c)) =
        (gtRUnit F3 PSp i).toFun (gtPure (A := PSp) (B := kGrVec F3) i 0 (Int.add_zero i) a c)
      erw [gtRUnit_zero]
      match i with
      | Int.ofNat 0 => exact pPairMul_one_r a c
      | Int.ofNat 1 => exact pPairMul_one_r a c
      | Int.ofNat (_ + 2) => rfl
      | Int.negSucc _ => rfl
    | Int.ofNat (k + 1) =>
      change (pMul n).toFun (gtPure i (Int.ofNat (k + 1)) hij a (PSp (Int.ofNat (k + 1))).zero) =
        (gtRUnit F3 PSp n).toFun (gtPure (A := PSp) (B := kGrVec F3) i (Int.ofNat (k + 1)) hij a c)
      have hne : i ≠ n := by change i + ((k + 1 : Nat) : Int) = n at hij; omega
      rw [gtPure_zero_right, lm_map_zero,
          gtRUnit_ne (A := PSp) (i := i) (j := Int.ofNat (k + 1)) (n := n) hij hne a c]
    | Int.negSucc k =>
      change (pMul n).toFun (gtPure i (Int.negSucc k) hij a (PSp (Int.negSucc k)).zero) =
        (gtRUnit F3 PSp n).toFun (gtPure (A := PSp) (B := kGrVec F3) i (Int.negSucc k) hij a c)
      have hne : i ≠ n := by change i + (-((k + 1 : Nat) : Int)) = n at hij; omega
      rw [gtPure_zero_right, lm_map_zero,
          gtRUnit_ne (A := PSp) (i := i) (j := Int.negSucc k) (n := n) hij hne a c]
  coassoc := fun n => by
    match n with
    | Int.ofNat 0 =>
      apply psp0_hom_ext
      · change (gtAssoc PSp PSp PSp 0).toFun ((gtMap pComul (fun m => idLM F3 (PSp m)) 0).toFun ((pComul 0).toFun (f1, f0))) =
          (gtMap (fun m => idLM F3 (PSp m)) pComul 0).toFun ((pComul 0).toFun (f1, f0))
        rw [pComul_0_one]
        change (gtAssoc PSp PSp PSp 0).toFun (gtPure 0 0 rfl ((pComul 0).toFun (f1, f0)) (f1, f0)) =
          gtPure 0 0 rfl (f1, f0) ((pComul 0).toFun (f1, f0))
        rw [pComul_0_one]; rfl
      · change (gtAssoc PSp PSp PSp 0).toFun ((gtMap pComul (fun m => idLM F3 (PSp m)) 0).toFun ((pComul 0).toFun (f0, f1))) =
          (gtMap (fun m => idLM F3 (PSp m)) pComul 0).toFun ((pComul 0).toFun (f0, f1))
        rw [pComul_0_g]
        change (gtAssoc PSp PSp PSp 0).toFun (gtPure 0 0 rfl ((pComul 0).toFun (f0, f1)) (f0, f1)) =
          gtPure 0 0 rfl (f0, f1) ((pComul 0).toFun (f0, f1))
        rw [pComul_0_g]; rfl
    | Int.ofNat 1 =>
      let T := grTensorVecSpace F3 PSp (grTensorVecSpace F3 PSp PSp) 1
      apply psp1_hom_ext
      · change (gtAssoc PSp PSp PSp 1).toFun ((gtMap pComul (fun m => idLM F3 (PSp m)) 1).toFun ((pComul 1).toFun (f1, f0))) =
          (gtMap (fun m => idLM F3 (PSp m)) pComul 1).toFun ((pComul 1).toFun (f1, f0))
        rw [pComul_1_x, (gtMap pComul (fun m => idLM F3 (PSp m)) 1).map_add, (gtAssoc PSp PSp PSp 1).map_add,
            (gtMap (fun m => idLM F3 (PSp m)) pComul 1).map_add]
        change T.add
          ((gtAssoc PSp PSp PSp 1).toFun (gtPure 1 0 rfl ((pComul 1).toFun (f1, f0)) (f1, f0)))
          ((gtAssoc PSp PSp PSp 1).toFun (gtPure 0 1 rfl ((pComul 0).toFun (f1, f0)) (f1, f0))) =
          T.add
          (gtPure 1 0 rfl (f1, f0) ((pComul 0).toFun (f1, f0)))
          (gtPure 0 1 rfl (f1, f0) ((pComul 1).toFun (f1, f0)))
        erw [pComul_1_x, pComul_0_one,
             gtPure_add_left (A := grTensorVecSpace F3 PSp PSp),
             (gtAssoc PSp PSp PSp 1).map_add,
             gtPure_add_right (B := grTensorVecSpace F3 PSp PSp),
             T.add_assoc]
        rfl
      · change (gtAssoc PSp PSp PSp 1).toFun ((gtMap pComul (fun m => idLM F3 (PSp m)) 1).toFun ((pComul 1).toFun (f0, f1))) =
          (gtMap (fun m => idLM F3 (PSp m)) pComul 1).toFun ((pComul 1).toFun (f0, f1))
        rw [pComul_1_gx, (gtMap pComul (fun m => idLM F3 (PSp m)) 1).map_add, (gtAssoc PSp PSp PSp 1).map_add,
            (gtMap (fun m => idLM F3 (PSp m)) pComul 1).map_add]
        change T.add
          ((gtAssoc PSp PSp PSp 1).toFun (gtPure 1 0 rfl ((pComul 1).toFun (f0, f1)) (f0, f1)))
          ((gtAssoc PSp PSp PSp 1).toFun (gtPure 0 1 rfl ((pComul 0).toFun (f0, f1)) (f0, f1))) =
          T.add
          (gtPure 1 0 rfl (f0, f1) ((pComul 0).toFun (f0, f1)))
          (gtPure 0 1 rfl (f0, f1) ((pComul 1).toFun (f0, f1)))
        erw [pComul_1_gx, pComul_0_g,
             gtPure_add_left (A := grTensorVecSpace F3 PSp PSp),
             (gtAssoc PSp PSp PSp 1).map_add,
             gtPure_add_right (B := grTensorVecSpace F3 PSp PSp),
             T.add_assoc]
        rfl
    | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
    | Int.negSucc _ => apply lm_ext; intro x; cases x; rfl
  counit_left := fun n => by
    match n with
    | Int.ofNat 0 =>
      apply psp0_hom_ext
      · change (gtLUnit F3 PSp 0).toFun ((gtMap pCounit (fun m => idLM F3 (PSp m)) 0).toFun ((pComul 0).toFun (f1, f0))) = (f1, f0)
        rw [pComul_0_one]
        change (gtLUnit F3 PSp 0).toFun (gtPure (A := kGrVec F3) (B := PSp) 0 0 rfl f1 (f1, f0)) = (f1, f0)
        erw [gtLUnit_zero]; rfl
      · change (gtLUnit F3 PSp 0).toFun ((gtMap pCounit (fun m => idLM F3 (PSp m)) 0).toFun ((pComul 0).toFun (f0, f1))) = (f0, f1)
        rw [pComul_0_g]
        change (gtLUnit F3 PSp 0).toFun (gtPure (A := kGrVec F3) (B := PSp) 0 0 rfl f1 (f0, f1)) = (f0, f1)
        erw [gtLUnit_zero]; rfl
    | Int.ofNat 1 =>
      let g := compLM (gtLUnit F3 PSp 1) (gtMap pCounit (fun m => idLM F3 (PSp m)) 1)
      apply psp1_hom_ext
      · change g.toFun ((pComul 1).toFun (f1, f0)) = (f1, f0)
        rw [pComul_1_x, g.map_add]
        have h1 : g.toFun (gtPure 1 0 rfl (f1, f0) (f1, f0)) = (f0, f0) := by
          change (gtLUnit F3 PSp 1).toFun (gtPure (A := kGrVec F3) (B := PSp) 1 0 rfl PUnit.unit (f1, f0)) = (f0, f0)
          exact gtLUnit_ne (A := PSp) (i := 1) (j := 0) (n := 1) rfl (by decide) PUnit.unit (f1, f0)
        have h2 : g.toFun (gtPure 0 1 rfl (f1, f0) (f1, f0)) = (f1, f0) := by
          change (gtLUnit F3 PSp 1).toFun (gtPure (A := kGrVec F3) (B := PSp) 0 1 rfl f1 (f1, f0)) = (f1, f0)
          erw [gtLUnit_zero]; rfl
        rw [h1, h2]; rfl
      · change g.toFun ((pComul 1).toFun (f0, f1)) = (f0, f1)
        rw [pComul_1_gx, g.map_add]
        have h1 : g.toFun (gtPure 1 0 rfl (f0, f1) (f0, f1)) = (f0, f0) := by
          change (gtLUnit F3 PSp 1).toFun (gtPure (A := kGrVec F3) (B := PSp) 1 0 rfl PUnit.unit (f0, f1)) = (f0, f0)
          exact gtLUnit_ne (A := PSp) (i := 1) (j := 0) (n := 1) rfl (by decide) PUnit.unit (f0, f1)
        have h2 : g.toFun (gtPure 0 1 rfl (f0, f1) (f0, f1)) = (f0, f1) := by
          change (gtLUnit F3 PSp 1).toFun (gtPure (A := kGrVec F3) (B := PSp) 0 1 rfl f1 (f0, f1)) = (f0, f1)
          erw [gtLUnit_zero]; rfl
        rw [h1, h2]; rfl
    | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
    | Int.negSucc _ => apply lm_ext; intro x; cases x; rfl
  counit_right := fun n => by
    match n with
    | Int.ofNat 0 =>
      apply psp0_hom_ext
      · change (gtRUnit F3 PSp 0).toFun ((gtMap (fun m => idLM F3 (PSp m)) pCounit 0).toFun ((pComul 0).toFun (f1, f0))) = (f1, f0)
        rw [pComul_0_one]
        change (gtRUnit F3 PSp 0).toFun (gtPure (A := PSp) (B := kGrVec F3) 0 0 rfl (f1, f0) f1) = (f1, f0)
        erw [gtRUnit_zero]; rfl
      · change (gtRUnit F3 PSp 0).toFun ((gtMap (fun m => idLM F3 (PSp m)) pCounit 0).toFun ((pComul 0).toFun (f0, f1))) = (f0, f1)
        rw [pComul_0_g]
        change (gtRUnit F3 PSp 0).toFun (gtPure (A := PSp) (B := kGrVec F3) 0 0 rfl (f0, f1) f1) = (f0, f1)
        erw [gtRUnit_zero]; rfl
    | Int.ofNat 1 =>
      let g := compLM (gtRUnit F3 PSp 1) (gtMap (fun m => idLM F3 (PSp m)) pCounit 1)
      apply psp1_hom_ext
      · change g.toFun ((pComul 1).toFun (f1, f0)) = (f1, f0)
        rw [pComul_1_x, g.map_add]
        have h1 : g.toFun (gtPure 1 0 rfl (f1, f0) (f1, f0)) = (f1, f0) := by
          change (gtRUnit F3 PSp 1).toFun (gtPure (A := PSp) (B := kGrVec F3) 1 0 rfl (f1, f0) f1) = (f1, f0)
          erw [gtRUnit_zero]; rfl
        have h2 : g.toFun (gtPure 0 1 rfl (f1, f0) (f1, f0)) = (f0, f0) := by
          change (gtRUnit F3 PSp 1).toFun (gtPure (A := PSp) (B := kGrVec F3) 0 1 rfl (f1, f0) PUnit.unit) = (f0, f0)
          exact gtRUnit_ne (A := PSp) (i := 0) (j := 1) (n := 1) rfl (by decide) (f1, f0) PUnit.unit
        rw [h1, h2]; rfl
      · change g.toFun ((pComul 1).toFun (f0, f1)) = (f0, f1)
        rw [pComul_1_gx, g.map_add]
        have h1 : g.toFun (gtPure 1 0 rfl (f0, f1) (f0, f1)) = (f0, f1) := by
          change (gtRUnit F3 PSp 1).toFun (gtPure (A := PSp) (B := kGrVec F3) 1 0 rfl (f0, f1) f1) = (f0, f1)
          erw [gtRUnit_zero]; rfl
        have h2 : g.toFun (gtPure 0 1 rfl (f0, f1) (f0, f1)) = (f0, f0) := by
          change (gtRUnit F3 PSp 1).toFun (gtPure (A := PSp) (B := kGrVec F3) 0 1 rfl (f0, f1) PUnit.unit) = (f0, f0)
          exact gtRUnit_ne (A := PSp) (i := 0) (j := 1) (n := 1) rfl (by decide) (f0, f1) PUnit.unit
        rw [h1, h2]; rfl
    | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
    | Int.negSucc _ => apply lm_ext; intro x; cases x; rfl
  bialgebra_mul := fun n => by
    apply grTensor_hom_ext
    intro i j hij a b
    let RHS_map (m : Int) := compLM (gtMap pMul pMul m) (gtMiddleSwap PSp PSp PSp PSp m)
    change (pComul n).toFun ((pMul n).toFun (gtPure i j hij a b)) =
      (RHS_map n).toFun (gtPure i j hij ((pComul i).toFun a) ((pComul j).toFun b))
    by_cases hi : i = 0 ∨ i = 1
    · by_cases hj : j = 0 ∨ j = 1
      · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · -- (0, 0), n = 0
          have hn : n = 0 := by omega
          subst hn
          let T0 := grTensorVecSpace F3 PSp PSp 0
          let fL : LinearMap F3 (PSp 0) (linearMapVecSpace F3 (PSp 0) T0) := {
            toFun := fun x => compLM (compLM (pComul 0) (pMul 0)) ((gtPureLM (A := PSp) (B := PSp) 0 0 rfl).toFun x)
            map_add := fun x1 x2 => lm_ext (fun y => by
              change (pComul 0).toFun ((pMul 0).toFun (gtPure 0 0 rfl ((PSp 0).add x1 x2) y)) = _
              rw [gtPure_add_left, (pMul 0).map_add, (pComul 0).map_add]; rfl)
            map_smul := fun r x => lm_ext (fun y => by
              change (pComul 0).toFun ((pMul 0).toFun (gtPure 0 0 rfl ((PSp 0).smul r x) y)) = _
              rw [gtPure_smul_left, (pMul 0).map_smul, (pComul 0).map_smul]; rfl)
          }
          let fR : LinearMap F3 (PSp 0) (linearMapVecSpace F3 (PSp 0) T0) := {
            toFun := fun x => compLM (RHS_map 0) (compLM ((gtPureLM (A := grTensorVecSpace F3 PSp PSp) (B := grTensorVecSpace F3 PSp PSp) 0 0 rfl).toFun ((pComul 0).toFun x)) (pComul 0))
            map_add := fun x1 x2 => lm_ext (fun y => by
              change (RHS_map 0).toFun (gtPure 0 0 rfl ((pComul 0).toFun ((PSp 0).add x1 x2)) ((pComul 0).toFun y)) = _
              rw [(pComul 0).map_add, gtPure_add_left, (RHS_map 0).map_add]; rfl)
            map_smul := fun r x => lm_ext (fun y => by
              change (RHS_map 0).toFun (gtPure 0 0 rfl ((pComul 0).toFun ((PSp 0).smul r x)) ((pComul 0).toFun y)) = _
              rw [(pComul 0).map_smul, gtPure_smul_left, (RHS_map 0).map_smul]; rfl)
          }
          have hEq : fL = fR := by
            apply psp0_hom_ext <;> apply psp0_hom_ext
            · change (pComul 0).toFun (f1, f0) = (RHS_map 0).toFun (gtPure 0 0 rfl ((pComul 0).toFun (f1, f0)) ((pComul 0).toFun (f1, f0)))
              rw [pComul_0_one]; dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
            · change (pComul 0).toFun (f0, f1) = (RHS_map 0).toFun (gtPure 0 0 rfl ((pComul 0).toFun (f1, f0)) ((pComul 0).toFun (f0, f1)))
              rw [pComul_0_one, pComul_0_g]; dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
            · change (pComul 0).toFun (f0, f1) = (RHS_map 0).toFun (gtPure 0 0 rfl ((pComul 0).toFun (f0, f1)) ((pComul 0).toFun (f1, f0)))
              rw [pComul_0_one, pComul_0_g]; dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
            · change (pComul 0).toFun (f1, f0) = (RHS_map 0).toFun (gtPure 0 0 rfl ((pComul 0).toFun (f0, f1)) ((pComul 0).toFun (f0, f1)))
              rw [pComul_0_one, pComul_0_g]; dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T0.one_smul]; rfl
          exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
        · -- (0, 1), n = 1
          have hn : n = 1 := by omega
          subst hn
          let T1 := grTensorVecSpace F3 PSp PSp 1
          let fL : LinearMap F3 (PSp 0) (linearMapVecSpace F3 (PSp 1) T1) := {
            toFun := fun x => compLM (compLM (pComul 1) (pMul 1)) ((gtPureLM (A := PSp) (B := PSp) 0 1 rfl).toFun x)
            map_add := fun x1 x2 => lm_ext (fun y => by
              change (pComul 1).toFun ((pMul 1).toFun (gtPure 0 1 rfl ((PSp 0).add x1 x2) y)) = _
              rw [gtPure_add_left, (pMul 1).map_add, (pComul 1).map_add]; rfl)
            map_smul := fun r x => lm_ext (fun y => by
              change (pComul 1).toFun ((pMul 1).toFun (gtPure 0 1 rfl ((PSp 0).smul r x) y)) = _
              rw [gtPure_smul_left, (pMul 1).map_smul, (pComul 1).map_smul]; rfl)
          }
          let fR : LinearMap F3 (PSp 0) (linearMapVecSpace F3 (PSp 1) T1) := {
            toFun := fun x => compLM (RHS_map 1) (compLM ((gtPureLM (A := grTensorVecSpace F3 PSp PSp) (B := grTensorVecSpace F3 PSp PSp) 0 1 rfl).toFun ((pComul 0).toFun x)) (pComul 1))
            map_add := fun x1 x2 => lm_ext (fun y => by
              change (RHS_map 1).toFun (gtPure 0 1 rfl ((pComul 0).toFun ((PSp 0).add x1 x2)) ((pComul 1).toFun y)) = _
              rw [(pComul 0).map_add, gtPure_add_left, (RHS_map 1).map_add]; rfl)
            map_smul := fun r x => lm_ext (fun y => by
              change (RHS_map 1).toFun (gtPure 0 1 rfl ((pComul 0).toFun ((PSp 0).smul r x)) ((pComul 1).toFun y)) = _
              rw [(pComul 0).map_smul, gtPure_smul_left, (RHS_map 1).map_smul]; rfl)
          }
          have hEq : fL = fR := by
            apply psp0_hom_ext <;> apply psp1_hom_ext
            · change (pComul 1).toFun (f1, f0) = (RHS_map 1).toFun (gtPure 0 1 rfl ((pComul 0).toFun (f1, f0)) ((pComul 1).toFun (f1, f0)))
              rw [pComul_0_one, pComul_1_x]
              erw [gtPure_add_right (B := grTensorVecSpace F3 PSp PSp), (RHS_map 1).map_add]
              have s1 : (RHS_map 1).toFun (gtPure 0 1 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 1 0 rfl (f1, f0) (f1, f0))) = gtPure 1 0 rfl (f1, f0) (f1, f0) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              have s2 : (RHS_map 1).toFun (gtPure 0 1 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 0 1 rfl (f1, f0) (f1, f0))) = gtPure 0 1 rfl (f1, f0) (f1, f0) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              rw [s1, s2]; rfl
            · change (pComul 1).toFun (f0, f1) = (RHS_map 1).toFun (gtPure 0 1 rfl ((pComul 0).toFun (f1, f0)) ((pComul 1).toFun (f0, f1)))
              rw [pComul_0_one, pComul_1_gx]
              erw [gtPure_add_right (B := grTensorVecSpace F3 PSp PSp), (RHS_map 1).map_add]
              have s1 : (RHS_map 1).toFun (gtPure 0 1 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 1 0 rfl (f0, f1) (f0, f1))) = gtPure 1 0 rfl (f0, f1) (f0, f1) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              have s2 : (RHS_map 1).toFun (gtPure 0 1 rfl (gtPure 0 0 rfl (f1, f0) (f1, f0)) (gtPure 0 1 rfl (f0, f1) (f0, f1))) = gtPure 0 1 rfl (f0, f1) (f0, f1) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              rw [s1, s2]; rfl
            · change (pComul 1).toFun (f0, f1) = (RHS_map 1).toFun (gtPure 0 1 rfl ((pComul 0).toFun (f0, f1)) ((pComul 1).toFun (f1, f0)))
              rw [pComul_0_g, pComul_1_x, pComul_1_gx]
              erw [gtPure_add_right (B := grTensorVecSpace F3 PSp PSp), (RHS_map 1).map_add]
              have s1 : (RHS_map 1).toFun (gtPure 0 1 rfl (gtPure 0 0 rfl (f0, f1) (f0, f1)) (gtPure 1 0 rfl (f1, f0) (f1, f0))) = gtPure 1 0 rfl (f0, f1) (f0, f1) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              have s2 : (RHS_map 1).toFun (gtPure 0 1 rfl (gtPure 0 0 rfl (f0, f1) (f0, f1)) (gtPure 0 1 rfl (f1, f0) (f1, f0))) = gtPure 0 1 rfl (f0, f1) (f0, f1) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              rw [s1, s2]; rfl
            · change (pComul 1).toFun (f1, f0) = (RHS_map 1).toFun (gtPure 0 1 rfl ((pComul 0).toFun (f0, f1)) ((pComul 1).toFun (f0, f1)))
              rw [pComul_0_g, pComul_1_x, pComul_1_gx]
              erw [gtPure_add_right (B := grTensorVecSpace F3 PSp PSp), (RHS_map 1).map_add]
              have s1 : (RHS_map 1).toFun (gtPure 0 1 rfl (gtPure 0 0 rfl (f0, f1) (f0, f1)) (gtPure 1 0 rfl (f0, f1) (f0, f1))) = gtPure 1 0 rfl (f1, f0) (f1, f0) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              have s2 : (RHS_map 1).toFun (gtPure 0 1 rfl (gtPure 0 0 rfl (f0, f1) (f0, f1)) (gtPure 0 1 rfl (f0, f1) (f0, f1))) = gtPure 0 1 rfl (f1, f0) (f1, f0) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              rw [s1, s2]; rfl
          exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
        · -- (1, 0), n = 1
          have hn : n = 1 := by omega
          subst hn
          let T1 := grTensorVecSpace F3 PSp PSp 1
          let fL : LinearMap F3 (PSp 1) (linearMapVecSpace F3 (PSp 0) T1) := {
            toFun := fun x => compLM (compLM (pComul 1) (pMul 1)) ((gtPureLM (A := PSp) (B := PSp) 1 0 rfl).toFun x)
            map_add := fun x1 x2 => lm_ext (fun y => by
              change (pComul 1).toFun ((pMul 1).toFun (gtPure 1 0 rfl ((PSp 1).add x1 x2) y)) = _
              rw [gtPure_add_left, (pMul 1).map_add, (pComul 1).map_add]; rfl)
            map_smul := fun r x => lm_ext (fun y => by
              change (pComul 1).toFun ((pMul 1).toFun (gtPure 1 0 rfl ((PSp 1).smul r x) y)) = _
              rw [gtPure_smul_left, (pMul 1).map_smul, (pComul 1).map_smul]; rfl)
          }
          let fR : LinearMap F3 (PSp 1) (linearMapVecSpace F3 (PSp 0) T1) := {
            toFun := fun x => compLM (RHS_map 1) (compLM ((gtPureLM (A := grTensorVecSpace F3 PSp PSp) (B := grTensorVecSpace F3 PSp PSp) 1 0 rfl).toFun ((pComul 1).toFun x)) (pComul 0))
            map_add := fun x1 x2 => lm_ext (fun y => by
              change (RHS_map 1).toFun (gtPure 1 0 rfl ((pComul 1).toFun ((PSp 1).add x1 x2)) ((pComul 0).toFun y)) = _
              rw [(pComul 1).map_add, gtPure_add_left, (RHS_map 1).map_add]; rfl)
            map_smul := fun r x => lm_ext (fun y => by
              change (RHS_map 1).toFun (gtPure 1 0 rfl ((pComul 1).toFun ((PSp 1).smul r x)) ((pComul 0).toFun y)) = _
              rw [(pComul 1).map_smul, gtPure_smul_left, (RHS_map 1).map_smul]; rfl)
          }
          have hEq : fL = fR := by
            apply psp1_hom_ext <;> apply psp0_hom_ext
            · change (pComul 1).toFun (f1, f0) = (RHS_map 1).toFun (gtPure 1 0 rfl ((pComul 1).toFun (f1, f0)) ((pComul 0).toFun (f1, f0)))
              rw [pComul_0_one, pComul_1_x]
              erw [gtPure_add_left (A := grTensorVecSpace F3 PSp PSp), (RHS_map 1).map_add]
              have s1 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 1 0 rfl (f1, f0) (f1, f0)) (gtPure 0 0 rfl (f1, f0) (f1, f0))) = gtPure 1 0 rfl (f1, f0) (f1, f0) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              have s2 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 0 1 rfl (f1, f0) (f1, f0)) (gtPure 0 0 rfl (f1, f0) (f1, f0))) = gtPure 0 1 rfl (f1, f0) (f1, f0) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_right, T1.one_smul]; rfl
              rw [s1, s2]; rfl
            · change (pComul 1).toFun (f0, f1) = (RHS_map 1).toFun (gtPure 1 0 rfl ((pComul 1).toFun (f1, f0)) ((pComul 0).toFun (f0, f1)))
              rw [pComul_0_g, pComul_1_x, pComul_1_gx]
              erw [gtPure_add_left (A := grTensorVecSpace F3 PSp PSp), (RHS_map 1).map_add]
              have s1 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 1 0 rfl (f1, f0) (f1, f0)) (gtPure 0 0 rfl (f0, f1) (f0, f1))) = gtPure 1 0 rfl (f0, f1) (f0, f1) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              have s2 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 0 1 rfl (f1, f0) (f1, f0)) (gtPure 0 0 rfl (f0, f1) (f0, f1))) = gtPure 0 1 rfl (f0, f1) (f0, f1) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_right, T1.one_smul]; rfl
              rw [s1, s2]; rfl
            · change (pComul 1).toFun (f0, f1) = (RHS_map 1).toFun (gtPure 1 0 rfl ((pComul 1).toFun (f0, f1)) ((pComul 0).toFun (f1, f0)))
              rw [pComul_0_one, pComul_1_gx]
              erw [gtPure_add_left (A := grTensorVecSpace F3 PSp PSp), (RHS_map 1).map_add]
              have s1 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 1 0 rfl (f0, f1) (f0, f1)) (gtPure 0 0 rfl (f1, f0) (f1, f0))) = gtPure 1 0 rfl (f0, f1) (f0, f1) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              have s2 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 0 1 rfl (f0, f1) (f0, f1)) (gtPure 0 0 rfl (f1, f0) (f1, f0))) = gtPure 0 1 rfl (f0, f1) (f0, f1) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_right, T1.one_smul]; rfl
              rw [s1, s2]; rfl
            · change (pComul 1).toFun (f1, f0) = (RHS_map 1).toFun (gtPure 1 0 rfl ((pComul 1).toFun (f0, f1)) ((pComul 0).toFun (f0, f1)))
              rw [pComul_0_g, pComul_1_x, pComul_1_gx]
              erw [gtPure_add_left (A := grTensorVecSpace F3 PSp PSp), (RHS_map 1).map_add]
              have s1 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 1 0 rfl (f0, f1) (f0, f1)) (gtPure 0 0 rfl (f0, f1) (f0, f1))) = gtPure 1 0 rfl (f1, f0) (f1, f0) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T1.one_smul]; rfl
              have s2 : (RHS_map 1).toFun (gtPure 1 0 rfl (gtPure 0 1 rfl (f0, f1) (f0, f1)) (gtPure 0 0 rfl (f0, f1) (f0, f1))) = gtPure 0 1 rfl (f1, f0) (f1, f0) := by
                dsimp only [RHS_map]; erw [pRHS_pure, koszulSign_zero_right, T1.one_smul]; rfl
              rw [s1, s2]; rfl
          exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
        · -- (1, 1), n = 2: 0 = 0 by Koszul sign (-1)^(1*1) = -1!
          have hn : n = 2 := by omega
          subst hn
          let T2 := grTensorVecSpace F3 PSp PSp 2
          let T1 := grTensorVecSpace F3 PSp PSp 1
          let fL : LinearMap F3 (PSp 1) (linearMapVecSpace F3 (PSp 1) T2) := zeroLM F3 _ _
          let fR : LinearMap F3 (PSp 1) (linearMapVecSpace F3 (PSp 1) T2) := {
            toFun := fun x => compLM (RHS_map 2) (compLM ((gtPureLM (A := grTensorVecSpace F3 PSp PSp) (B := grTensorVecSpace F3 PSp PSp) 1 1 rfl).toFun ((pComul 1).toFun x)) (pComul 1))
            map_add := fun x1 x2 => lm_ext (fun y => by
              change (RHS_map 2).toFun (gtPure 1 1 rfl ((pComul 1).toFun ((PSp 1).add x1 x2)) ((pComul 1).toFun y)) = _
              rw [(pComul 1).map_add, gtPure_add_left, (RHS_map 2).map_add]; rfl)
            map_smul := fun r x => lm_ext (fun y => by
              change (RHS_map 2).toFun (gtPure 1 1 rfl ((pComul 1).toFun ((PSp 1).smul r x)) ((pComul 1).toFun y)) = _
              rw [(pComul 1).map_smul, gtPure_smul_left, (RHS_map 2).map_smul]; rfl)
          }
          have hpair : ∀ (u v : F3.Carrier × F3.Carrier),
              (RHS_map 2).toFun (gtPure 1 1 rfl
                (T1.add (gtPure 1 0 rfl u u) (gtPure 0 1 rfl u u))
                (T1.add (gtPure 1 0 rfl v v) (gtPure 0 1 rfl v v))) = T2.zero := fun u v => by
            let mulT (x y : T1.Carrier) : T2.Carrier := (RHS_map 2).toFun (gtPure 1 1 rfl x y)
            have hmL : ∀ x1 x2 y, mulT (T1.add x1 x2) y = T2.add (mulT x1 y) (mulT x2 y) := fun x1 x2 y => by
              dsimp only [mulT]; rw [gtPure_add_left, (RHS_map 2).map_add]
            have hmR : ∀ x y1 y2, mulT x (T1.add y1 y2) = T2.add (mulT x y1) (mulT x y2) := fun x y1 y2 => by
              dsimp only [mulT]; rw [gtPure_add_right, (RHS_map 2).map_add]
            have s1 : mulT (gtPure 1 0 rfl u u) (gtPure 1 0 rfl v v) = T2.zero := by
              dsimp only [mulT, RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T2.one_smul]
              exact gtPure_zero_left (A := PSp) (B := PSp) (n := 2) 2 0 rfl ((pMul 0).toFun (gtPure 0 0 rfl u v))
            have s2 : mulT (gtPure 1 0 rfl u u) (gtPure 0 1 rfl v v) =
                gtPure 1 1 rfl ((pMul 1).toFun (gtPure 1 0 rfl u v)) ((pMul 1).toFun (gtPure 0 1 rfl u v)) := by
              dsimp only [mulT, RHS_map]; erw [pRHS_pure, koszulSign_zero_left, T2.one_smul]; rfl
            have s3 : mulT (gtPure 0 1 rfl u u) (gtPure 1 0 rfl v v) =
                T2.neg (gtPure 1 1 rfl ((pMul 1).toFun (gtPure 0 1 rfl u v)) ((pMul 1).toFun (gtPure 1 0 rfl u v))) := by
              dsimp only [mulT, RHS_map]; erw [pRHS_pure]; rw [koszulSign_odd (by decide), vs_neg_one_smul]; rfl
            have s4 : mulT (gtPure 0 1 rfl u u) (gtPure 0 1 rfl v v) = T2.zero := by
              dsimp only [mulT, RHS_map]; erw [pRHS_pure, koszulSign_zero_right, T2.one_smul]
              exact gtPure_zero_right (A := PSp) (B := PSp) (n := 2) 0 2 rfl ((pMul 0).toFun (gtPure 0 0 rfl u v))
            have hmcomm : (pMul 1).toFun (gtPure 1 0 rfl u v) = (pMul 1).toFun (gtPure 0 1 rfl u v) := rfl
            change mulT (T1.add (gtPure 1 0 rfl u u) (gtPure 0 1 rfl u u))
                        (T1.add (gtPure 1 0 rfl v v) (gtPure 0 1 rfl v v)) = T2.zero
            rw [hmL, hmR, hmR, s1, s2, s3, s4, hmcomm, T2.zero_add, vs_add_zero, T2.add_neg_cancel]
          have hEq : fL = fR := by
            apply psp1_hom_ext <;> apply psp1_hom_ext
            · change T2.zero = (RHS_map 2).toFun (gtPure 1 1 rfl ((pComul 1).toFun (f1, f0)) ((pComul 1).toFun (f1, f0)))
              erw [pComul_1_x, hpair]
            · change T2.zero = (RHS_map 2).toFun (gtPure 1 1 rfl ((pComul 1).toFun (f1, f0)) ((pComul 1).toFun (f0, f1)))
              erw [pComul_1_x, pComul_1_gx, hpair]
            · change T2.zero = (RHS_map 2).toFun (gtPure 1 1 rfl ((pComul 1).toFun (f0, f1)) ((pComul 1).toFun (f1, f0)))
              erw [pComul_1_x, pComul_1_gx, hpair]
            · change T2.zero = (RHS_map 2).toFun (gtPure 1 1 rfl ((pComul 1).toFun (f0, f1)) ((pComul 1).toFun (f0, f1)))
              erw [pComul_1_gx, hpair]
          exact congrArg (fun φ => (φ.toFun a).toFun b) hEq
      · have hb := psp_other_zero (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h)) b
        rw [hb, gtPure_zero_right, lm_map_zero, lm_map_zero, lm_map_zero, gtPure_zero_right, lm_map_zero]
    · have ha := psp_other_zero (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) a
      rw [ha, gtPure_zero_left, lm_map_zero, lm_map_zero, lm_map_zero, gtPure_zero_left, lm_map_zero]
  bialgebra_one := pComul_0_one
  counit_mul := fun i j n hij x y => by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        have hn : n = 0 := by omega
        subst hn
        exact pCounit_mul_0 x y
      · have hn : n ≠ 0 := by omega
        rw [pCounit_ne_zero hn, pCounit_ne_zero hj, f3_mul_zero]
    · by_cases hn : n = 0
      · subst hn
        have hx_or : i = 1 ∨ (i ≠ 0 ∧ i ≠ 1) := by
          by_cases h1 : i = 1
          · exact Or.inl h1
          · exact Or.inr ⟨hi, h1⟩
        rcases hx_or with rfl | ⟨h0, h1⟩
        · have hj1 : j = Int.negSucc 0 := by omega
          subst hj1
          cases y
          rw [pCounit_ne_zero (k := 1) (by decide), f3_zero_mul]; rfl
        · have hx0 := psp_other_zero h0 h1 x
          rw [hx0, gtPure_zero_left, lm_map_zero, lm_map_zero, pCounit_ne_zero hi, f3_zero_mul]; rfl
      · rw [pCounit_ne_zero hn, pCounit_ne_zero hi, f3_zero_mul]
  counit_one := rfl
  antipode_left := fun n => by
    match n with
    | Int.ofNat 0 =>
      apply psp0_hom_ext
      · change (pMul 0).toFun ((gtMap pAntipode (fun m => idLM F3 (PSp m)) 0).toFun ((pComul 0).toFun (f1, f0))) = (f1, f0)
        rw [pComul_0_one]; rfl
      · change (pMul 0).toFun ((gtMap pAntipode (fun m => idLM F3 (PSp m)) 0).toFun ((pComul 0).toFun (f0, f1))) = (f1, f0)
        rw [pComul_0_g]; rfl
    | Int.ofNat 1 =>
      let g := compLM (pMul 1) (gtMap pAntipode (fun m => idLM F3 (PSp m)) 1)
      apply psp1_hom_ext
      · change g.toFun ((pComul 1).toFun (f1, f0)) = (f0, f0)
        rw [pComul_1_x, g.map_add]
        have h1 : g.toFun (gtPure 1 0 rfl (f1, f0) (f1, f0)) = (f2, f0) := rfl
        have h2 : g.toFun (gtPure 0 1 rfl (f1, f0) (f1, f0)) = (f1, f0) := rfl
        rw [h1, h2]; rfl
      · change g.toFun ((pComul 1).toFun (f0, f1)) = (f0, f0)
        rw [pComul_1_gx, g.map_add]
        have h1 : g.toFun (gtPure 1 0 rfl (f0, f1) (f0, f1)) = (f2, f0) := rfl
        have h2 : g.toFun (gtPure 0 1 rfl (f0, f1) (f0, f1)) = (f1, f0) := rfl
        rw [h1, h2]; rfl
    | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
    | Int.negSucc _ => apply lm_ext; intro x; cases x; rfl
  antipode_right := fun n => by
    match n with
    | Int.ofNat 0 =>
      apply psp0_hom_ext
      · change (pMul 0).toFun ((gtMap (fun m => idLM F3 (PSp m)) pAntipode 0).toFun ((pComul 0).toFun (f1, f0))) = (f1, f0)
        rw [pComul_0_one]; rfl
      · change (pMul 0).toFun ((gtMap (fun m => idLM F3 (PSp m)) pAntipode 0).toFun ((pComul 0).toFun (f0, f1))) = (f1, f0)
        rw [pComul_0_g]; rfl
    | Int.ofNat 1 =>
      let g := compLM (pMul 1) (gtMap (fun m => idLM F3 (PSp m)) pAntipode 1)
      apply psp1_hom_ext
      · change g.toFun ((pComul 1).toFun (f1, f0)) = (f0, f0)
        rw [pComul_1_x, g.map_add]
        have h1 : g.toFun (gtPure 1 0 rfl (f1, f0) (f1, f0)) = (f1, f0) := rfl
        have h2 : g.toFun (gtPure 0 1 rfl (f1, f0) (f1, f0)) = (f2, f0) := rfl
        rw [h1, h2]; rfl
      · change g.toFun ((pComul 1).toFun (f0, f1)) = (f0, f0)
        rw [pComul_1_gx, g.map_add]
        have h1 : g.toFun (gtPure 1 0 rfl (f0, f1) (f0, f1)) = (f1, f0) := rfl
        have h2 : g.toFun (gtPure 0 1 rfl (f0, f1) (f0, f1)) = (f2, f0) := rfl
        rw [h1, h2]; rfl
    | Int.ofNat (_ + 2) => apply lm_ext; intro x; cases x; rfl
    | Int.negSucc _ => apply lm_ext; intro x; cases x; rfl

lemma pos_witness_theorem :
    ∃ H : GradedHopfAlgebra f3Field posWitnessSpace,
      IsNonNegConcentrated f3Field posWitnessSpace ∧
      (∃ x : (posWitnessSpace 1).Carrier, x ≠ (posWitnessSpace 1).zero) ∧
      ∃ g : (posWitnessSpace 0).Carrier,
        g ≠ (H.u 0).toFun f3Field.one ∧
        (H.m 0).toFun (gtPure (n := 0) 0 0 rfl g g) = (H.u 0).toFun f3Field.one := by
  refine ⟨pHopf, ?_, ?_, (f0, f1), ?_, rfl⟩
  · intro n hn x
    match n with
    | Int.ofNat k => exfalso; exact absurd hn (by change ¬((k : Int) < 0); omega)
    | Int.negSucc _ => cases x; rfl
  · refine ⟨(f1, f0), ?_⟩
    intro h
    have h1 := congrArg Prod.fst h
    exact F3.one_ne_zero h1
  · intro h
    have h1 := congrArg Prod.fst h
    exact F3.one_ne_zero h1.symm

end OMA.S_mo_330836

theorem OMA.solution : type_of% @OMA.S_mo_330836.main :=
  ⟨OMA.S_mo_330836.deg0_hopf_theorem,
   OMA.S_mo_330836.kunneth_zero_diff_theorem,
   OMA.S_mo_330836.ext_counterexample_witness,
   OMA.S_mo_330836.pos_witness_theorem⟩
