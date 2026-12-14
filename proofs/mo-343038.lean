import OMAStatements.S_mo_343038

namespace OMA.S_mo_343038

-- ============================================================================
-- Section 1: Basic F_2-Vector Space, Sum, and Cast Helpers
-- ============================================================================

private abbrev boolF2Vec : F2Vec where
  Carrier := Bool
  zero := false
  add := xor
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_self := fun a => by cases a <;> rfl

private def unitF2Vec : F2Vec where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_self := fun _ => rfl

private def prodF2Vec (V W : F2Vec) : F2Vec where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add := fun x y => (V.add x.1 y.1, W.add x.2 y.2)
  add_assoc := fun x y z => by
    apply Prod.ext
    · exact V.add_assoc x.1 y.1 z.1
    · exact W.add_assoc x.2 y.2 z.2
  zero_add := fun x => by
    apply Prod.ext
    · exact V.zero_add x.1
    · exact W.zero_add x.2
  add_comm := fun x y => by
    apply Prod.ext
    · exact V.add_comm x.1 y.1
    · exact W.add_comm x.2 y.2
  add_self := fun x => by
    apply Prod.ext
    · exact V.add_self x.1
    · exact W.add_self x.2

private theorem f2_add_zero (V : F2Vec) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem f2_eq_of_add_eq_zero (V : F2Vec) {x y : V.Carrier}
    (h : V.add x y = V.zero) : x = y := by
  have h1 := congrArg (V.add x) h
  rw [← V.add_assoc, V.add_self, V.zero_add, f2_add_zero] at h1
  exact h1.symm

private theorem f2_add_left_comm (V : F2Vec) (x y z : V.Carrier) :
    V.add x (V.add y z) = V.add y (V.add x z) := by
  rw [← V.add_assoc, V.add_comm x y, V.add_assoc]

private theorem f2_add_cancel_self (V : F2Vec) (x y : V.Carrier) :
    V.add x (V.add x y) = y := by
  rw [← V.add_assoc, V.add_self, V.zero_add]

private theorem vecSum_bool_eq_f2Sum (l : List Bool) :
    vecSum boolF2Vec l = f2Sum l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    change xor b (vecSum boolF2Vec bs) = xor b (f2Sum bs)
    rw [ih]

private theorem vecSum_append (V : F2Vec) (l1 l2 : List V.Carrier) :
    vecSum V (l1 ++ l2) = V.add (vecSum V l1) (vecSum V l2) := by
  induction l1 with
  | nil =>
    change vecSum V l2 = V.add V.zero (vecSum V l2)
    rw [V.zero_add]
  | cons x xs ih =>
    change V.add x (vecSum V (xs ++ l2)) = V.add (V.add x (vecSum V xs)) (vecSum V l2)
    rw [ih, V.add_assoc]

private theorem vecSum_map_zero {α : Type} (V : F2Vec) (l : List α) :
    vecSum V (l.map fun _ => V.zero) = V.zero := by
  induction l with
  | nil => rfl
  | cons _ xs ih =>
    change V.add V.zero (vecSum V (xs.map fun _ => V.zero)) = V.zero
    rw [ih, V.zero_add]

private theorem vecSum_map_linear_map {α : Type} (V W : F2Vec) (F : V.Carrier → W.Carrier)
    (h0 : F V.zero = W.zero) (ha : ∀ x y, F (V.add x y) = W.add (F x) (F y))
    (l : List α) (g : α → V.Carrier) :
    vecSum W (l.map fun x => F (g x)) = F (vecSum V (l.map g)) := by
  induction l with
  | nil => exact h0.symm
  | cons x xs ih =>
    change W.add (F (g x)) (vecSum W (xs.map fun y => F (g y))) = F (V.add (g x) (vecSum V (xs.map g)))
    rw [ih, ha]

private theorem f2Sum_map_zero {α : Type} (l : List α) :
    f2Sum (l.map fun _ => false) = false := by
  rw [← vecSum_bool_eq_f2Sum]
  exact vecSum_map_zero boolF2Vec l

private theorem vecSum_map_vecSum {α : Type} (V : F2Vec) (l : List α)
    (g : α → List V.Carrier) :
    vecSum V (l.map fun x => vecSum V (g x)) =
    vecSum V (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change V.add (vecSum V (g x)) (vecSum V (xs.map fun y => vecSum V (g y))) =
      vecSum V (g x ++ xs.flatMap g)
    rw [vecSum_append, ih]

private theorem castDeg_rfl (D : Nat → F2Vec) {n : Nat} (x : (D n).Carrier) :
    castDeg D rfl x = x := rfl

private theorem castDeg_trans (D : Nat → F2Vec) {m n k : Nat}
    (h1 : m = n) (h2 : n = k) (x : (D m).Carrier) :
    castDeg D h2 (castDeg D h1 x) = castDeg D (h1.trans h2) x := by
  cases h1
  cases h2
  rfl

private theorem castDeg_zero (D : Nat → F2Vec) {m n : Nat} (h : m = n) :
    castDeg D h (D m).zero = (D n).zero := by
  cases h
  rfl

private theorem castDeg_add (D : Nat → F2Vec) {m n : Nat} (h : m = n)
    (x y : (D m).Carrier) :
    castDeg D h ((D m).add x y) = (D n).add (castDeg D h x) (castDeg D h y) := by
  cases h
  rfl

private theorem castInt_rfl (D : Int → F2Vec) {n : Int} (x : (D n).Carrier) :
    castInt D rfl x = x := rfl

private theorem castInt_trans (D : Int → F2Vec) {m n k : Int}
    (h1 : m = n) (h2 : n = k) (x : (D m).Carrier) :
    castInt D h2 (castInt D h1 x) = castInt D (h1.trans h2) x := by
  cases h1
  cases h2
  rfl

private theorem castInt_zero (D : Int → F2Vec) {m n : Int} (h : m = n) :
    castInt D h (D m).zero = (D n).zero := by
  cases h
  rfl

private theorem castInt_add (D : Int → F2Vec) {m n : Int} (h : m = n)
    (x y : (D m).Carrier) :
    castInt D h ((D m).add x y) = (D n).add (castInt D h x) (castInt D h y) := by
  cases h
  rfl

private theorem chi_deg0 (A : ConnGradedF2HopfAlg) (a : (A.deg 0).Carrier) :
    A.chi 0 a = a := by
  have hc := A.deg0_connected a
  cases h : A.counit a
  · rw [h] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [hc, A.chi_zero]
  · rw [h] at hc; simp only [↓reduceIte] at hc
    rw [hc, A.chi_one]

private theorem mul_deg0_right (A : ConnGradedF2HopfAlg) {p : Nat}
    (a : (A.deg p).Carrier) (b : (A.deg 0).Carrier) :
    A.mul a b = if A.counit b then a else (A.deg p).zero := by
  have hc := A.deg0_connected b
  cases h : A.counit b
  · rw [h] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [hc, A.mul_zero_right]; rfl
  · rw [h] at hc; simp only [↓reduceIte] at hc ⊢
    rw [hc, A.mul_one]

private theorem mul_deg0_left (A : ConnGradedF2HopfAlg) {p : Nat}
    (a : (A.deg 0).Carrier) (b : (A.deg p).Carrier) :
    castDeg A.deg (Nat.zero_add p) (A.mul a b) = if A.counit a then b else (A.deg p).zero := by
  have hc := A.deg0_connected a
  cases h : A.counit a
  · rw [h] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [hc, A.mul_zero_left, castDeg_zero]
  · rw [h] at hc; simp only [↓reduceIte] at hc ⊢
    rw [hc, A.one_mul]

private theorem coAct_castInt {A : ConnGradedF2HopfAlg} (P : StableHF2Pairing A)
    {r : Nat} {m n : Int} (h : m = n) (a : (A.deg r).Carrier) (u : (P.cohom m).Carrier) :
    P.coAct a (castInt P.cohom h u) =
    castInt P.cohom (congrArg (fun z => z + (r : Int)) h) (P.coAct a u) := by
  cases h
  rfl

private theorem coAct_castDeg {A : ConnGradedF2HopfAlg} (P : StableHF2Pairing A)
    {p q : Nat} {n : Int} (h : p = q) (a : (A.deg p).Carrier) (u : (P.cohom n).Carrier) :
    P.coAct (castDeg A.deg h a) u =
    castInt P.cohom (congrArg (fun k : Nat => n + (k : Int)) h) (P.coAct a u) := by
  cases h
  rfl

private theorem homAct_castDeg {A : ConnGradedF2HopfAlg} (P : StableHF2Pairing A)
    {p q : Nat} {n : Int} (h : p = q) (a : (A.deg p).Carrier) (x : (P.homol n).Carrier) :
    P.homAct (castDeg A.deg h a) x =
    castInt P.homol (congrArg (fun k : Nat => n - (k : Int)) h) (P.homAct a x) := by
  cases h
  rfl

private theorem kron_castInt {A : ConnGradedF2HopfAlg} (P : StableHF2Pairing A)
    {m n : Int} (h : m = n) (u : (P.cohom m).Carrier) (x : (P.homol m).Carrier) :
    P.kron (castInt P.cohom h u) (castInt P.homol h x) = P.kron u x := by
  cases h
  rfl

private theorem coAct_deg0 {A : ConnGradedF2HopfAlg} (P : StableHF2Pairing A)
    {n : Int} (a : (A.deg 0).Carrier) (u : (P.cohom n).Carrier) :
    castInt P.cohom (Int.add_zero n) (P.coAct a u) =
    if A.counit a then u else (P.cohom n).zero := by
  have hc := A.deg0_connected a
  cases h : A.counit a
  · rw [h] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [hc, P.coAct_zero_left]; exact castInt_zero P.cohom _
  · rw [h] at hc; simp only [↓reduceIte] at hc ⊢
    rw [hc, P.coAct_one]

private theorem homAct_deg0 {A : ConnGradedF2HopfAlg} (P : StableHF2Pairing A)
    {n : Int} (a : (A.deg 0).Carrier) (x : (P.homol n).Carrier) :
    castInt P.homol (Int.sub_zero n) (P.homAct a x) =
    if A.counit a then x else (P.homol n).zero := by
  have hc := A.deg0_connected a
  cases h : A.counit a
  · rw [h] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [hc, P.homAct_zero_left]; exact castInt_zero P.homol _
  · rw [h] at hc; simp only [↓reduceIte] at hc ⊢
    rw [hc, P.homAct_one]

private theorem counit_castDeg (A : ConnGradedF2HopfAlg) {p q : Nat} (h : p = q)
    (a : (A.deg p).Carrier) : A.counit (castDeg A.deg h a) = A.counit a := by
  cases h; rfl

private theorem chi_castDeg (A : ConnGradedF2HopfAlg) {p q : Nat} (h : p = q)
    (a : (A.deg p).Carrier) :
    A.chi q (castDeg A.deg h a) = castDeg A.deg h (A.chi p a) := by
  cases h
  rfl

private theorem mul_castDeg_left (A : ConnGradedF2HopfAlg) {p p' q : Nat} (h : p = p')
    (a : (A.deg p).Carrier) (b : (A.deg q).Carrier) :
    A.mul (castDeg A.deg h a) b =
    castDeg A.deg (congrArg (fun k : Nat => k + q) h) (A.mul a b) := by
  cases h
  rfl

private theorem mul_castDeg_right (A : ConnGradedF2HopfAlg) {p q q' : Nat} (h : q = q')
    (a : (A.deg p).Carrier) (b : (A.deg q).Carrier) :
    A.mul a (castDeg A.deg h b) =
    castDeg A.deg (congrArg (fun k : Nat => p + k) h) (A.mul a b) := by
  cases h
  rfl

-- ============================================================================
-- Section 2: Part 1 — Kronecker-Pairing Adjointness and Unique Determination
-- ============================================================================

private theorem int_eq_from_add3 {r a b c : Nat} (n : Int) (habc : a + b + c = r) :
    (n - (r : Int)) + (c : Int) + (b : Int) = n - (a : Int) := by
  have h1 : (r : Int) = (a : Int) + (b : Int) + (c : Int) := by
    rw [← habc, Int.natCast_add, Int.natCast_add]
  rw [h1, ← Int.sub_sub, ← Int.sub_sub, Int.sub_add_cancel, Int.sub_add_cancel]

private theorem int_eq_from_add2 {r p c : Nat} (n : Int) (hpc : p + c = r) :
    (n - (r : Int)) + (c : Int) = n - (p : Int) := by
  have h1 : (r : Int) = (p : Int) + (c : Int) := by
    rw [← hpc, Int.natCast_add]
  rw [h1, ← Int.sub_sub, Int.sub_add_cancel]

private theorem part1_adjoint_zero (A : ConnGradedF2HopfAlg) (P : StableHF2Pairing A)
    (n : Int) (theta : (A.deg 0).Carrier) (x : (P.homol n).Carrier)
    (u : (P.cohom (n - (0 : Nat))).Carrier) :
    P.kron u (P.homAct theta x) =
    P.kron (castInt P.cohom (Int.sub_add_cancel n (0 : Nat)) (P.coAct (A.chi 0 theta) u)) x := by
  rw [chi_deg0]
  have hc := A.deg0_connected theta
  cases h : A.counit theta
  · rw [h] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [hc, P.homAct_zero_left, P.coAct_zero_left, castInt_zero, P.kron_zero_right, P.kron_zero_left]
  · rw [h] at hc; simp only [↓reduceIte] at hc
    rw [hc]
    have h0 : n - ((0 : Nat) : Int) = n := Int.sub_zero n
    rw [← kron_castInt P h0 u (P.homAct A.one x)]
    rw [P.homAct_one x]
    have hco : castInt P.cohom h0 u =
        castInt P.cohom (Int.sub_add_cancel n (0 : Nat)) (P.coAct A.one u) := by
      have h1 := congrArg (castInt P.cohom h0) (P.coAct_one u).symm
      rw [castInt_trans] at h1
      exact h1
    rw [hco]

private def kronTrilinear (A : ConnGradedF2HopfAlg) (P : StableHF2Pairing A)
    (r : Nat) (n : Int) (u : (P.cohom (n - (r : Int))).Carrier)
    (x : (P.homol n).Carrier) : TrilinearMap A.deg r boolF2Vec where
  eval := fun a b c habc x1 x2 x3 =>
    P.kron
      (castInt P.cohom (int_eq_from_add3 n habc) (P.coAct x2 (P.coAct (A.chi c x3) u)))
      (P.homAct x1 x)
  zero_1 := fun _ _ _ _ _ _ => by
    rw [P.homAct_zero_left, P.kron_zero_right]
  add_1 := fun _ _ _ _ _ _ _ _ => by
    rw [P.homAct_add_left, P.kron_add_right]
  zero_2 := fun _ _ _ _ _ _ => by
    rw [P.coAct_zero_left, castInt_zero, P.kron_zero_left]
  add_2 := fun _ _ _ _ _ _ _ _ => by
    rw [P.coAct_add_left, castInt_add, P.kron_add_left]
  zero_3 := fun _ _ _ _ _ _ => by
    rw [A.chi_zero, P.coAct_zero_left, P.coAct_zero_right, castInt_zero, P.kron_zero_left]
  add_3 := fun _ _ _ _ _ _ _ _ => by
    rw [A.chi_add, P.coAct_add_left, P.coAct_add_right, castInt_add, P.kron_add_left]

private theorem part1_adjoint_pos (A : ConnGradedF2HopfAlg) (P : StableHF2Pairing A)
    {r : Nat} (n : Int) (theta : (A.deg r).Carrier) (x : (P.homol n).Carrier)
    (u : (P.cohom (n - (r : Int))).Carrier) :
    P.kron u (P.homAct theta x) =
    P.kron (castInt P.cohom (Int.sub_add_cancel n r) (P.coAct (A.chi r theta) u)) x := by
  have hcoassoc := A.comul_coassoc boolF2Vec (kronTrilinear A P r n u x) theta
  -- Simplify LHS of coassociativity to <chi(theta) u, x>
  have hlhs :
      vecSum boolF2Vec ((A.comul theta).map fun t1 =>
        vecSum boolF2Vec ((A.comul t1.2.1).map fun t2 =>
          (kronTrilinear A P r n u x).eval t2.1.val (t1.1.val - t2.1.val) (r - t1.1.val)
            (by
              have h1 : t1.1.val ≤ r := Nat.lt_succ_iff.mp t1.1.isLt
              have h2 : t2.1.val ≤ t1.1.val := Nat.lt_succ_iff.mp t2.1.isLt
              rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
            t2.2.1 t2.2.2 t1.2.2)) =
      P.kron (castInt P.cohom (Int.sub_add_cancel n r) (P.coAct (A.chi r theta) u)) x := by
    have hinner :
        ((A.comul theta).map fun t1 =>
          vecSum boolF2Vec ((A.comul t1.2.1).map fun t2 =>
            (kronTrilinear A P r n u x).eval t2.1.val (t1.1.val - t2.1.val) (r - t1.1.val)
              (by
                have h1 : t1.1.val ≤ r := Nat.lt_succ_iff.mp t1.1.isLt
                have h2 : t2.1.val ≤ t1.1.val := Nat.lt_succ_iff.mp t2.1.isLt
                rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
              t2.2.1 t2.2.2 t1.2.2)) =
        ((A.comul theta).map fun t1 =>
          P.kron
            (castInt P.cohom (Int.sub_add_cancel n r)
              (P.coAct (A.chi r
                (if h : t1.1.val = 0 then
                  if A.counit t1.2.1 then castDeg A.deg (by rw [h, Nat.sub_zero]) t1.2.2 else (A.deg r).zero
                 else (A.deg r).zero)) u)) x) := by
      apply List.map_congr_left
      intro t1 _
      rcases t1 with ⟨⟨p, hp⟩, a1, a2⟩
      cases p with
      | zero =>
        simp only [↓reduceDIte]
        have hstep :
            ((A.comul a1).map fun t2 =>
              (kronTrilinear A P r n u x).eval t2.1.val (0 - t2.1.val) (r - 0)
                (by
                  have h2 : t2.1.val ≤ 0 := Nat.lt_succ_iff.mp t2.1.isLt
                  rw [Nat.add_sub_of_le h2, Nat.zero_add, Nat.sub_zero])
                t2.2.1 t2.2.2 a2) =
            ((A.comul a1).map fun t2 =>
              P.kron
                (castInt P.cohom (Int.sub_add_cancel n r) (P.coAct (A.chi r a2) u))
                (castInt P.homol (Int.sub_zero n)
                  (P.homAct
                    (if h2 : t2.1.val = 0 then
                      if A.counit t2.2.2 then castDeg A.deg h2 t2.2.1 else (A.deg 0).zero
                     else (A.deg 0).zero) x))) := by
          apply List.map_congr_left
          intro t2 _
          rcases t2 with ⟨⟨q, hq⟩, b1, b2⟩
          have hq0 : q = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hq)
          subst hq0
          simp only [↓reduceDIte]
          change P.kron
              (castInt P.cohom _ (P.coAct b2 (P.coAct (A.chi r a2) u)))
              (P.homAct b1 x) = _
          have hdeg0 := coAct_deg0 P b2 (P.coAct (A.chi r a2) u)
          cases hc2 : A.counit b2
          · rw [hc2] at hdeg0; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg0 ⊢
            have hzero : P.coAct b2 (P.coAct (A.chi r a2) u) =
                (P.cohom (((n - (r : Int)) + (r : Int)) + (0 : Nat))).zero := by
              have hz := congrArg (castInt P.cohom (Int.add_zero _).symm) hdeg0
              rw [castInt_trans, castInt_rfl, castInt_zero] at hz
              exact hz
            rw [hzero, castInt_zero, P.kron_zero_left, P.homAct_zero_left]
            have hz0 : castInt P.homol (Int.sub_zero n) (P.homol (n - (0 : Nat))).zero = (P.homol n).zero := castInt_zero P.homol _
            rw [hz0, P.kron_zero_right]
          · rw [hc2] at hdeg0; simp only [↓reduceIte] at hdeg0 ⊢
            have hval : P.coAct b2 (P.coAct (A.chi r a2) u) =
                castInt P.cohom (Int.add_zero _).symm (P.coAct (A.chi r a2) u) := by
              have hv := congrArg (castInt P.cohom (Int.add_zero _).symm) hdeg0
              rw [castInt_trans, castInt_rfl] at hv
              exact hv
            rw [hval, castInt_trans]
            rw [← kron_castInt P (Int.sub_zero n)
              (castInt P.cohom _ (P.coAct (A.chi r a2) u)) (P.homAct b1 x)]
            rw [castInt_trans]
            rfl
        rw [hstep]
        rw [vecSum_map_linear_map (A.deg 0) boolF2Vec
          (fun w => P.kron
            (castInt P.cohom (Int.sub_add_cancel n r) (P.coAct (A.chi r a2) u))
            (castInt P.homol (Int.sub_zero n) (P.homAct w x)))
          (by
            rw [P.homAct_zero_left]
            have hz : castInt P.homol (Int.sub_zero n) (P.homol (n - (0 : Nat))).zero = (P.homol n).zero := castInt_zero P.homol _
            rw [hz, P.kron_zero_right])
          (fun w1 w2 => by
            rw [P.homAct_add_left]
            have ha : castInt P.homol (Int.sub_zero n) ((P.homol (n - (0 : Nat))).add (P.homAct w1 x) (P.homAct w2 x)) =
              (P.homol n).add (castInt P.homol (Int.sub_zero n) (P.homAct w1 x)) (castInt P.homol (Int.sub_zero n) (P.homAct w2 x)) :=
              castInt_add P.homol _ _ _
            rw [ha, P.kron_add_right])
          (A.comul a1)
          (fun t2 =>
            if h2 : t2.1.val = 0 then
              if A.counit t2.2.2 then castDeg A.deg h2 t2.2.1 else (A.deg 0).zero
            else (A.deg 0).zero)]
        rw [A.comul_counit_right a1]
        rw [homAct_deg0]
        cases hc1 : A.counit a1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [P.kron_zero_right, A.chi_zero, P.coAct_zero_left, castInt_zero, P.kron_zero_left]
        · simp only [↓reduceIte]
          rfl
      | succ p' =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        rw [A.chi_zero, P.coAct_zero_left, castInt_zero, P.kron_zero_left]
        rw [vecSum_bool_eq_f2Sum]
        have h1_le : p' + 1 ≤ r := Nat.lt_succ_iff.mp hp
        have hpos : 0 < p' + 1 := Nat.succ_pos p'
        let v : (P.cohom (n - ((p' + 1 : Nat) : Int))).Carrier :=
          castInt P.cohom (int_eq_from_add2 n (Nat.add_sub_of_le h1_le))
            (P.coAct (A.chi (r - (p' + 1)) a2) u)
        have hcv := P.cartan_vanish hpos a1 v x
        rw [← hcv]
        congr 1
        apply List.map_congr_left
        intro t2 _
        change P.kron (castInt P.cohom _ (P.coAct t2.2.2 (P.coAct (A.chi (r - (p' + 1)) a2) u))) (P.homAct t2.2.1 x) =
          P.kron (castInt P.cohom _ (P.coAct t2.2.2 v)) (P.homAct t2.2.1 x)
        dsimp only [v]
        rw [coAct_castInt, castInt_trans]
    rw [hinner]
    rw [vecSum_map_linear_map (A.deg r) boolF2Vec
      (fun w => P.kron (castInt P.cohom (Int.sub_add_cancel n r) (P.coAct (A.chi r w) u)) x)
      (by rw [A.chi_zero, P.coAct_zero_left, castInt_zero, P.kron_zero_left])
      (fun w1 w2 => by rw [A.chi_add, P.coAct_add_left, castInt_add, P.kron_add_left])
      (A.comul theta)
      (fun t1 =>
        if h : t1.1.val = 0 then
          if A.counit t1.2.1 then castDeg A.deg (by rw [h, Nat.sub_zero]) t1.2.2 else (A.deg r).zero
        else (A.deg r).zero)]
    rw [A.comul_counit_left theta]
  -- Simplify RHS of coassociativity to <u, theta_*(x)>
  have hrhs :
      vecSum boolF2Vec ((A.comul theta).map fun t1 =>
        vecSum boolF2Vec ((A.comul t1.2.2).map fun t2 =>
          (kronTrilinear A P r n u x).eval t1.1.val t2.1.val ((r - t1.1.val) - t2.1.val)
            (by
              have h1 : t1.1.val ≤ r := Nat.lt_succ_iff.mp t1.1.isLt
              have h2 : t2.1.val ≤ r - t1.1.val := Nat.lt_succ_iff.mp t2.1.isLt
              rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
            t1.2.1 t2.2.1 t2.2.2)) =
      P.kron u (P.homAct theta x) := by
    have hinner :
        ((A.comul theta).map fun t1 =>
          vecSum boolF2Vec ((A.comul t1.2.2).map fun t2 =>
            (kronTrilinear A P r n u x).eval t1.1.val t2.1.val ((r - t1.1.val) - t2.1.val)
              (by
                have h1 : t1.1.val ≤ r := Nat.lt_succ_iff.mp t1.1.isLt
                have h2 : t2.1.val ≤ r - t1.1.val := Nat.lt_succ_iff.mp t2.1.isLt
                rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
              t1.2.1 t2.2.1 t2.2.2)) =
        ((A.comul theta).map fun t1 =>
          P.kron u (P.homAct
            (if h : t1.1.val = r then
              if A.counit t1.2.2 then castDeg A.deg h t1.2.1 else (A.deg r).zero
             else (A.deg r).zero) x)) := by
      apply List.map_congr_left
      intro t1 _
      rcases t1 with ⟨⟨p, hp⟩, a1, a2⟩
      have h1_le : p ≤ r := Nat.lt_succ_iff.mp hp
      have hstep :
          ((A.comul a2).map fun t2 =>
            (kronTrilinear A P r n u x).eval p t2.1.val ((r - p) - t2.1.val)
              (by
                have h2 : t2.1.val ≤ r - p := Nat.lt_succ_iff.mp t2.1.isLt
                rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1_le])
              a1 t2.2.1 t2.2.2) =
          ((A.comul a2).map fun t2 =>
            P.kron
              (castInt P.cohom (int_eq_from_add2 n (Nat.add_sub_of_le h1_le))
                (P.coAct
                  (castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                    (A.mul t2.2.1 (A.chi ((r - p) - t2.1.val) t2.2.2))) u))
              (P.homAct a1 x)) := by
        apply List.map_congr_left
        intro t2 _
        change P.kron (castInt P.cohom _ (P.coAct t2.2.1 (P.coAct (A.chi ((r - p) - t2.1.val) t2.2.2) u)))
            (P.homAct a1 x) = _
        rw [coAct_castDeg, castInt_trans]
        rw [← P.coAct_mul t2.2.1 (A.chi ((r - p) - t2.1.val) t2.2.2) u, castInt_trans]
      rw [hstep]
      rw [vecSum_map_linear_map (A.deg (r - p)) boolF2Vec
        (fun w => P.kron
          (castInt P.cohom (int_eq_from_add2 n (Nat.add_sub_of_le h1_le)) (P.coAct w u))
          (P.homAct a1 x))
        (by rw [P.coAct_zero_left, castInt_zero, P.kron_zero_left])
        (fun w1 w2 => by rw [P.coAct_add_left, castInt_add, P.kron_add_left])
        (A.comul a2)
        (fun t2 =>
          castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
            (A.mul t2.2.1 (A.chi ((r - p) - t2.1.val) t2.2.2)))]
      cases Nat.eq_or_lt_of_le h1_le with
      | inl htr =>
        subst htr
        simp only [↓reduceDIte]
        have hsum0 :
            vecSum (A.deg (p - p)) ((A.comul a2).map fun t2 =>
              castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                (A.mul t2.2.1 (A.chi ((p - p) - t2.1.val) t2.2.2))) = a2 := by
          have hmap :
              ((A.comul a2).map fun t2 =>
                castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                  (A.mul t2.2.1 (A.chi ((p - p) - t2.1.val) t2.2.2))) =
              ((A.comul a2).map fun t2 =>
                if h2 : t2.1.val = p - p then
                  if A.counit t2.2.2 then castDeg A.deg h2 t2.2.1 else (A.deg (p - p)).zero
                else (A.deg (p - p)).zero) := by
            apply List.map_congr_left
            intro t2 _
            have hpp : p - p = 0 := Nat.sub_self p
            have ht20 : t2.1.val = 0 :=
              Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.lt_succ_iff.mp t2.1.isLt) (Nat.le_of_eq hpp))
            have ht2eq : t2.1.val = p - p := ht20.trans hpp.symm
            have hrem0 : (p - p) - t2.1.val = 0 := by rw [ht20, Nat.sub_zero, Nat.sub_self]
            rw [dif_pos ht2eq]
            have hchi0 : A.chi ((p - p) - t2.1.val) t2.2.2 = t2.2.2 := by
              have h1 := chi_castDeg A hrem0 t2.2.2
              rw [chi_deg0] at h1
              have hback := congrArg (castDeg A.deg hrem0.symm) h1
              rw [castDeg_trans, castDeg_rfl, castDeg_trans, castDeg_rfl] at hback
              exact hback.symm
            rw [hchi0]
            have hmul0 : A.mul t2.2.1 t2.2.2 =
                castDeg A.deg (congrArg (fun k : Nat => t2.1.val + k) hrem0.symm)
                  (A.mul t2.2.1 (castDeg A.deg hrem0 t2.2.2)) := by
              rw [mul_castDeg_right, castDeg_trans, castDeg_rfl]
            rw [hmul0, castDeg_trans, mul_deg0_right]
            have hc2_cast : A.counit (castDeg A.deg hrem0 t2.2.2) = A.counit t2.2.2 := counit_castDeg A hrem0 t2.2.2
            rw [hc2_cast]
            cases A.counit t2.2.2
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact castDeg_zero A.deg _
            · simp only [↓reduceIte]
          rw [hmap, A.comul_counit_right a2]
        rw [hsum0]
        have hpp : p - p = 0 := Nat.sub_self p
        have hco0 : P.coAct a2 u =
            castInt P.cohom (congrArg (fun k : Nat => (n - (p : Int)) + (k : Int)) hpp.symm)
              (P.coAct (castDeg A.deg hpp a2) u) := by
          rw [coAct_castDeg, castInt_trans, castInt_rfl]
        rw [hco0, castInt_trans]
        have hdeg0 := coAct_deg0 P (castDeg A.deg hpp a2) u
        have hc2_cast : A.counit (castDeg A.deg hpp a2) = A.counit a2 := counit_castDeg A hpp a2
        rw [hc2_cast] at hdeg0
        cases hc2 : A.counit a2
        · rw [hc2] at hdeg0; simp only [Bool.false_eq_true, ↓reduceIte] at hdeg0 ⊢
          have hzero : P.coAct (castDeg A.deg hpp a2) u =
              (P.cohom ((n - (p : Int)) + (0 : Nat))).zero := by
            have hz := congrArg (castInt P.cohom (Int.add_zero _).symm) hdeg0
            rw [castInt_trans, castInt_rfl, castInt_zero] at hz
            exact hz
          rw [hzero, castInt_zero, P.kron_zero_left, P.homAct_zero_left, P.kron_zero_right]
        · rw [hc2] at hdeg0; simp only [↓reduceIte] at hdeg0 ⊢
          have hval : P.coAct (castDeg A.deg hpp a2) u =
              castInt P.cohom (Int.add_zero _).symm u := by
            have hv := congrArg (castInt P.cohom (Int.add_zero _).symm) hdeg0
            rw [castInt_trans, castInt_rfl] at hv
            exact hv
          rw [hval, castInt_trans, castInt_rfl]
          rfl
      | inr hlt =>
        have hne : p ≠ r := Nat.ne_of_lt hlt
        rw [dif_neg hne, P.homAct_zero_left, P.kron_zero_right]
        have hpos : 0 < r - p := Nat.sub_pos_of_lt hlt
        rw [A.chi_right hpos a2, P.coAct_zero_left, castInt_zero, P.kron_zero_left]
    rw [hinner]
    rw [vecSum_map_linear_map (A.deg r) boolF2Vec
      (fun w => P.kron u (P.homAct w x))
      (by rw [P.homAct_zero_left, P.kron_zero_right])
      (fun w1 w2 => by rw [P.homAct_add_left, P.kron_add_right])
      (A.comul theta)
      (fun t1 =>
        if h : t1.1.val = r then
          if A.counit t1.2.2 then castDeg A.deg h t1.2.1 else (A.deg r).zero
        else (A.deg r).zero)]
    rw [A.comul_counit_right theta]
  rw [← hrhs, ← hlhs]
  exact hcoassoc.symm

private theorem part1_kronecker_adjoint (A : ConnGradedF2HopfAlg) (P : StableHF2Pairing A)
    (r : Nat) (n : Int) (theta : (A.deg r).Carrier) (x : (P.homol n).Carrier) :
    (∀ u : (P.cohom (n - r)).Carrier,
      P.kron u (P.homAct theta x) =
      P.kron (castInt P.cohom (Int.sub_add_cancel n r) (P.coAct (A.chi r theta) u)) x) ∧
    (∀ y : (P.homol (n - r)).Carrier,
      (∀ u : (P.cohom (n - r)).Carrier,
        P.kron u y = P.kron (castInt P.cohom (Int.sub_add_cancel n r) (P.coAct (A.chi r theta) u)) x) ↔
      y = P.homAct theta x) := by
  have hadj : ∀ u : (P.cohom (n - r)).Carrier,
      P.kron u (P.homAct theta x) =
      P.kron (castInt P.cohom (Int.sub_add_cancel n r) (P.coAct (A.chi r theta) u)) x := by
    intro u
    cases r with
    | zero => exact part1_adjoint_zero A P n theta x u
    | succ _ => exact part1_adjoint_pos A P n theta x u
  refine ⟨hadj, fun y => ⟨fun h => ?_, fun h u => by rw [h]; exact hadj u⟩⟩
  apply f2_eq_of_add_eq_zero (P.homol (n - r))
  apply P.kron_nondeg
  intro u
  rw [P.kron_add_right, h u, ← hadj u]
  cases P.kron u (P.homAct theta x) <;> rfl

-- ============================================================================
-- Section 3: Part 2 — Steenrod Antipode Recursion and Low-Degree Formulas
-- ============================================================================

private theorem part2_recursion (A : ConnGradedF2HopfAlg) (S : CartanFamily A)
    (r : Nat) (hr : 0 < r) :
    A.chi r (S.sq r) =
    vecSum (A.deg r) ((List.finRange r).map fun i =>
      castDeg A.deg
        (by
          have hle : i.val + 1 ≤ r := i.isLt
          exact Nat.add_sub_of_le hle)
        (A.mul (S.sq (i.val + 1)) (A.chi (r - (i.val + 1)) (S.sq (r - (i.val + 1)))))) := by
  have hcr := A.chi_right hr (S.sq r)
  rw [S.sq_cartan r, List.map_map, List.finRange_succ] at hcr
  change (A.deg r).add
      (castDeg A.deg (Nat.add_sub_of_le (Nat.zero_le r)) (A.mul (S.sq 0) (A.chi (r - 0) (S.sq (r - 0)))))
      (vecSum (A.deg r) (((List.finRange r).map Fin.succ).map fun p =>
        castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.isLt))
          (A.mul (S.sq p.val) (A.chi (r - p.val) (S.sq (r - p.val)))))) = (A.deg r).zero at hcr
  rw [S.sq_zero, A.one_mul, List.map_map] at hcr
  exact f2_eq_of_add_eq_zero (A.deg r) hcr

private theorem part2_low_degree (A : ConnGradedF2HopfAlg) (S : CartanFamily A)
    (h11 : A.mul (S.sq 1) (S.sq 1) = (A.deg 2).zero)
    (h12 : A.mul (S.sq 1) (S.sq 2) = S.sq 3) :
    A.chi 1 (S.sq 1) = S.sq 1 ∧
    A.chi 2 (S.sq 2) = S.sq 2 ∧
    A.chi 3 (S.sq 3) = A.mul (S.sq 2) (S.sq 1) ∧
    ∀ (P : StableHF2Pairing A) (n : Int) (u : (P.cohom (n - 3)).Carrier) (x : (P.homol n).Carrier),
      P.kron u (P.homAct (S.sq 3) x) =
      P.kron (castInt P.cohom (Int.sub_add_cancel n 3) (P.coAct (A.mul (S.sq 2) (S.sq 1)) u)) x := by
  have hchi1 : A.chi 1 (S.sq 1) = S.sq 1 := by
    have h1 := part2_recursion A S 1 (by decide)
    change A.chi 1 (S.sq 1) = (A.deg 1).add (A.mul (S.sq 1) (A.chi 0 (S.sq 0))) (A.deg 1).zero at h1
    rw [S.sq_zero, A.chi_one, A.mul_one, f2_add_zero] at h1
    exact h1
  have hchi2 : A.chi 2 (S.sq 2) = S.sq 2 := by
    have h2 := part2_recursion A S 2 (by decide)
    change A.chi 2 (S.sq 2) =
      (A.deg 2).add (A.mul (S.sq 1) (A.chi 1 (S.sq 1)))
        ((A.deg 2).add (A.mul (S.sq 2) (A.chi 0 (S.sq 0))) (A.deg 2).zero) at h2
    rw [hchi1, h11, S.sq_zero, A.chi_one, A.mul_one, f2_add_zero, (A.deg 2).zero_add] at h2
    exact h2
  have hchi3 : A.chi 3 (S.sq 3) = A.mul (S.sq 2) (S.sq 1) := by
    have h3 := part2_recursion A S 3 (by decide)
    change A.chi 3 (S.sq 3) =
      (A.deg 3).add (A.mul (S.sq 1) (A.chi 2 (S.sq 2)))
        ((A.deg 3).add (A.mul (S.sq 2) (A.chi 1 (S.sq 1)))
          ((A.deg 3).add (A.mul (S.sq 3) (A.chi 0 (S.sq 0))) (A.deg 3).zero)) at h3
    rw [hchi2, h12, hchi1, S.sq_zero, A.chi_one, A.mul_one, f2_add_zero] at h3
    rw [(A.deg 3).add_comm (A.mul (S.sq 2) (S.sq 1)) (S.sq 3), f2_add_cancel_self] at h3
    exact h3
  refine ⟨hchi1, hchi2, hchi3, fun P n u x => ?_⟩
  have h1 := (part1_kronecker_adjoint A P 3 n (S.sq 3) x).1 u
  rw [hchi3] at h1
  exact h1

-- ============================================================================
-- Section 4: Part 3 — Uniqueness of the Antipode
-- ============================================================================

private def antipodeTrilinear (A : ConnGradedF2HopfAlg)
    (psi : ∀ r : Nat, (A.deg r).Carrier → (A.deg r).Carrier)
    (hpsi_zero : ∀ r, psi r (A.deg r).zero = (A.deg r).zero)
    (hpsi_add : ∀ r a b, psi r ((A.deg r).add a b) = (A.deg r).add (psi r a) (psi r b))
    (r : Nat) : TrilinearMap A.deg r (A.deg r) where
  eval := fun p q s hpqs x1 x2 x3 =>
    castDeg A.deg hpqs (A.mul (A.mul (A.chi p x1) x2) (psi s x3))
  zero_1 := fun _ _ _ _ _ _ => by
    rw [A.chi_zero, A.mul_zero_left, A.mul_zero_left, castDeg_zero]
  add_1 := fun _ _ _ _ _ _ _ _ => by
    rw [A.chi_add, A.mul_add_left, A.mul_add_left, castDeg_add]
  zero_2 := fun _ _ _ _ _ _ => by
    rw [A.mul_zero_right, A.mul_zero_left, castDeg_zero]
  add_2 := fun _ _ _ _ _ _ _ _ => by
    rw [A.mul_add_right, A.mul_add_left, castDeg_add]
  zero_3 := fun _ _ _ _ _ _ => by
    rw [hpsi_zero, A.mul_zero_right, castDeg_zero]
  add_3 := fun _ _ _ _ _ _ _ _ => by
    rw [hpsi_add, A.mul_add_right, castDeg_add]

private theorem part3_antipode_unique (A : ConnGradedF2HopfAlg)
    (psi : ∀ r : Nat, (A.deg r).Carrier → (A.deg r).Carrier)
    (hpsi_zero : ∀ r, psi r (A.deg r).zero = (A.deg r).zero)
    (hpsi_add : ∀ r a b, psi r ((A.deg r).add a b) = (A.deg r).add (psi r a) (psi r b))
    (hpsi_one : psi 0 A.one = A.one)
    (hpsi_right : ∀ r, 0 < r → ∀ a : (A.deg r).Carrier,
      vecSum (A.deg r) ((A.comul a).map fun t =>
        castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t.1.isLt))
          (A.mul t.2.1 (psi (r - t.1.val) t.2.2))) = (A.deg r).zero)
    (r : Nat) (a : (A.deg r).Carrier) : psi r a = A.chi r a := by
  have hpsi_deg0 : ∀ b : (A.deg 0).Carrier, psi 0 b = b := by
    intro b
    have hc := A.deg0_connected b
    cases h : A.counit b
    · rw [h] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
      rw [hc, hpsi_zero]
    · rw [h] at hc; simp only [↓reduceIte] at hc
      rw [hc, hpsi_one]
  have hpsi_castDeg : ∀ {p q : Nat} (h : p = q) (b : (A.deg p).Carrier),
      psi q (castDeg A.deg h b) = castDeg A.deg h (psi p b) := by
    intro p q h b; cases h; rfl
  have hcoassoc := A.comul_coassoc (A.deg r) (antipodeTrilinear A psi hpsi_zero hpsi_add r) a
  -- LHS of coassociativity = psi r a
  have hlhs :
      vecSum (A.deg r) ((A.comul a).map fun t1 =>
        vecSum (A.deg r) ((A.comul t1.2.1).map fun t2 =>
          (antipodeTrilinear A psi hpsi_zero hpsi_add r).eval t2.1.val (t1.1.val - t2.1.val) (r - t1.1.val)
            (by
              have h1 : t1.1.val ≤ r := Nat.lt_succ_iff.mp t1.1.isLt
              have h2 : t2.1.val ≤ t1.1.val := Nat.lt_succ_iff.mp t2.1.isLt
              rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
            t2.2.1 t2.2.2 t1.2.2)) = psi r a := by
    have hinner :
        ((A.comul a).map fun t1 =>
          vecSum (A.deg r) ((A.comul t1.2.1).map fun t2 =>
            (antipodeTrilinear A psi hpsi_zero hpsi_add r).eval t2.1.val (t1.1.val - t2.1.val) (r - t1.1.val)
              (by
                have h1 : t1.1.val ≤ r := Nat.lt_succ_iff.mp t1.1.isLt
                have h2 : t2.1.val ≤ t1.1.val := Nat.lt_succ_iff.mp t2.1.isLt
                rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
              t2.2.1 t2.2.2 t1.2.2)) =
        ((A.comul a).map fun t1 =>
          psi r (if h : t1.1.val = 0 then
            if A.counit t1.2.1 then castDeg A.deg (by rw [h, Nat.sub_zero]) t1.2.2 else (A.deg r).zero
          else (A.deg r).zero)) := by
      apply List.map_congr_left
      intro t1 _
      rcases t1 with ⟨⟨p, hp⟩, a1, a2⟩
      have h1_le : p ≤ r := Nat.lt_succ_iff.mp hp
      have hstep :
          ((A.comul a1).map fun t2 =>
            (antipodeTrilinear A psi hpsi_zero hpsi_add r).eval t2.1.val (p - t2.1.val) (r - p)
              (by
                have h2 : t2.1.val ≤ p := Nat.lt_succ_iff.mp t2.1.isLt
                rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1_le])
              t2.2.1 t2.2.2 a2) =
          ((A.comul a1).map fun t2 =>
            castDeg A.deg (Nat.add_sub_of_le h1_le)
              (A.mul
                (castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                  (A.mul (A.chi t2.1.val t2.2.1) t2.2.2))
                (psi (r - p) a2))) := by
        apply List.map_congr_left
        intro t2 _
        change castDeg A.deg _ (A.mul (A.mul (A.chi t2.1.val t2.2.1) t2.2.2) (psi (r - p) a2)) = _
        rw [mul_castDeg_left, castDeg_trans]
      rw [hstep]
      rw [vecSum_map_linear_map (A.deg p) (A.deg r)
        (fun w => castDeg A.deg (Nat.add_sub_of_le h1_le) (A.mul w (psi (r - p) a2)))
        (by rw [A.mul_zero_left, castDeg_zero])
        (fun w1 w2 => by rw [A.mul_add_left, castDeg_add])
        (A.comul a1)
        (fun t2 =>
          castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
            (A.mul (A.chi t2.1.val t2.2.1) t2.2.2))]
      cases p with
      | zero =>
        simp only [↓reduceDIte]
        have hsum0 :
            vecSum (A.deg 0) ((A.comul a1).map fun t2 =>
              castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                (A.mul (A.chi t2.1.val t2.2.1) t2.2.2)) = a1 := by
          have hmap :
              ((A.comul a1).map fun t2 =>
                castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                  (A.mul (A.chi t2.1.val t2.2.1) t2.2.2)) =
              ((A.comul a1).map fun t2 =>
                if h2 : t2.1.val = 0 then
                  if A.counit t2.2.2 then castDeg A.deg h2 t2.2.1 else (A.deg 0).zero
                else (A.deg 0).zero) := by
            apply List.map_congr_left
            intro t2 _
            rcases t2 with ⟨⟨q, hq⟩, b1, b2⟩
            have hq0 : q = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hq)
            subst hq0
            simp only [↓reduceDIte]
            rw [chi_deg0, mul_deg0_right]
            cases A.counit b2 <;> rfl
          rw [hmap, A.comul_counit_right a1]
        rw [hsum0, mul_deg0_left]
        cases A.counit a1
        · simp only [Bool.false_eq_true, ↓reduceIte, hpsi_zero]
        · simp only [↓reduceIte]; rfl
      | succ d =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte, hpsi_zero]
        rw [A.chi_left (Nat.succ_pos d) a1, A.mul_zero_left, castDeg_zero]
    rw [hinner]
    rw [vecSum_map_linear_map (A.deg r) (A.deg r) (psi r) (hpsi_zero r) (hpsi_add r)
      (A.comul a)
      (fun t1 =>
        if h : t1.1.val = 0 then
          if A.counit t1.2.1 then castDeg A.deg (by rw [h, Nat.sub_zero]) t1.2.2 else (A.deg r).zero
        else (A.deg r).zero)]
    rw [A.comul_counit_left a]
  -- RHS of coassociativity = A.chi r a
  have hrhs :
      vecSum (A.deg r) ((A.comul a).map fun t1 =>
        vecSum (A.deg r) ((A.comul t1.2.2).map fun t2 =>
          (antipodeTrilinear A psi hpsi_zero hpsi_add r).eval t1.1.val t2.1.val ((r - t1.1.val) - t2.1.val)
            (by
              have h1 : t1.1.val ≤ r := Nat.lt_succ_iff.mp t1.1.isLt
              have h2 : t2.1.val ≤ r - t1.1.val := Nat.lt_succ_iff.mp t2.1.isLt
              rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
            t1.2.1 t2.2.1 t2.2.2)) = A.chi r a := by
    have hinner :
        ((A.comul a).map fun t1 =>
          vecSum (A.deg r) ((A.comul t1.2.2).map fun t2 =>
            (antipodeTrilinear A psi hpsi_zero hpsi_add r).eval t1.1.val t2.1.val ((r - t1.1.val) - t2.1.val)
              (by
                have h1 : t1.1.val ≤ r := Nat.lt_succ_iff.mp t1.1.isLt
                have h2 : t2.1.val ≤ r - t1.1.val := Nat.lt_succ_iff.mp t2.1.isLt
                rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
              t1.2.1 t2.2.1 t2.2.2)) =
        ((A.comul a).map fun t1 =>
          A.chi r (if h : t1.1.val = r then
            if A.counit t1.2.2 then castDeg A.deg h t1.2.1 else (A.deg r).zero
          else (A.deg r).zero)) := by
      apply List.map_congr_left
      intro t1 _
      rcases t1 with ⟨⟨p, hp⟩, a1, a2⟩
      have h1_le : p ≤ r := Nat.lt_succ_iff.mp hp
      have hstep :
          ((A.comul a2).map fun t2 =>
            (antipodeTrilinear A psi hpsi_zero hpsi_add r).eval p t2.1.val ((r - p) - t2.1.val)
              (by
                have h2 : t2.1.val ≤ r - p := Nat.lt_succ_iff.mp t2.1.isLt
                rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1_le])
              a1 t2.2.1 t2.2.2) =
          ((A.comul a2).map fun t2 =>
            castDeg A.deg (Nat.add_sub_of_le h1_le)
              (A.mul (A.chi p a1)
                (castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                  (A.mul t2.2.1 (psi ((r - p) - t2.1.val) t2.2.2))))) := by
        apply List.map_congr_left
        intro t2 _
        change castDeg A.deg _ (A.mul (A.mul (A.chi p a1) t2.2.1) (psi ((r - p) - t2.1.val) t2.2.2)) = _
        rw [mul_castDeg_right, castDeg_trans]
        rw [← A.mul_assoc (A.chi p a1) t2.2.1 (psi ((r - p) - t2.1.val) t2.2.2), castDeg_trans]
      rw [hstep]
      rw [vecSum_map_linear_map (A.deg (r - p)) (A.deg r)
        (fun w => castDeg A.deg (Nat.add_sub_of_le h1_le) (A.mul (A.chi p a1) w))
        (by rw [A.mul_zero_right, castDeg_zero])
        (fun w1 w2 => by rw [A.mul_add_right, castDeg_add])
        (A.comul a2)
        (fun t2 =>
          castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
            (A.mul t2.2.1 (psi ((r - p) - t2.1.val) t2.2.2)))]
      cases Nat.eq_or_lt_of_le h1_le with
      | inl htr =>
        subst htr
        simp only [↓reduceDIte]
        have hsum0 :
            vecSum (A.deg (p - p)) ((A.comul a2).map fun t2 =>
              castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                (A.mul t2.2.1 (psi ((p - p) - t2.1.val) t2.2.2))) = a2 := by
          have hmap :
              ((A.comul a2).map fun t2 =>
                castDeg A.deg (Nat.add_sub_of_le (Nat.lt_succ_iff.mp t2.1.isLt))
                  (A.mul t2.2.1 (psi ((p - p) - t2.1.val) t2.2.2))) =
              ((A.comul a2).map fun t2 =>
                if h2 : t2.1.val = p - p then
                  if A.counit t2.2.2 then castDeg A.deg h2 t2.2.1 else (A.deg (p - p)).zero
                else (A.deg (p - p)).zero) := by
            apply List.map_congr_left
            intro t2 _
            have hpp : p - p = 0 := Nat.sub_self p
            have ht20 : t2.1.val = 0 :=
              Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.lt_succ_iff.mp t2.1.isLt) (Nat.le_of_eq hpp))
            have ht2eq : t2.1.val = p - p := ht20.trans hpp.symm
            have hrem0 : (p - p) - t2.1.val = 0 := by rw [ht20, Nat.sub_zero, Nat.sub_self]
            rw [dif_pos ht2eq]
            have hp0 : psi ((p - p) - t2.1.val) t2.2.2 = t2.2.2 := by
              have h1 := hpsi_castDeg hrem0 t2.2.2
              rw [hpsi_deg0] at h1
              have hb := congrArg (castDeg A.deg hrem0.symm) h1
              rw [castDeg_trans, castDeg_rfl, castDeg_trans, castDeg_rfl] at hb
              exact hb.symm
            rw [hp0]
            have hmul0 : A.mul t2.2.1 t2.2.2 =
                castDeg A.deg (congrArg (fun k : Nat => t2.1.val + k) hrem0.symm)
                  (A.mul t2.2.1 (castDeg A.deg hrem0 t2.2.2)) := by
              rw [mul_castDeg_right, castDeg_trans, castDeg_rfl]
            rw [hmul0, castDeg_trans, mul_deg0_right]
            have hc2 : A.counit (castDeg A.deg hrem0 t2.2.2) = A.counit t2.2.2 := counit_castDeg A hrem0 t2.2.2
            rw [hc2]
            cases A.counit t2.2.2
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact castDeg_zero A.deg _
            · simp only [↓reduceIte]
          rw [hmap, A.comul_counit_right a2]
        rw [hsum0]
        have hpp : p - p = 0 := Nat.sub_self p
        have hmul0 : A.mul (A.chi p a1) a2 =
            castDeg A.deg (congrArg (fun k : Nat => p + k) hpp.symm)
              (A.mul (A.chi p a1) (castDeg A.deg hpp a2)) := by
          rw [mul_castDeg_right, castDeg_trans, castDeg_rfl]
        rw [hmul0, castDeg_trans, mul_deg0_right]
        have hc2 : A.counit (castDeg A.deg hpp a2) = A.counit a2 := counit_castDeg A hpp a2
        rw [hc2]
        cases A.counit a2
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (castDeg_rfl A.deg _).trans (A.chi_zero p).symm
        · simp only [↓reduceIte]; exact castDeg_rfl A.deg _
      | inr hlt =>
        have hne : p ≠ r := Nat.ne_of_lt hlt
        rw [dif_neg hne, A.chi_zero]
        have hpos : 0 < r - p := Nat.sub_pos_of_lt hlt
        rw [hpsi_right (r - p) hpos a2, A.mul_zero_right, castDeg_zero]
    rw [hinner]
    rw [vecSum_map_linear_map (A.deg r) (A.deg r) (A.chi r) (A.chi_zero r) (A.chi_add r)
      (A.comul a)
      (fun t1 =>
        if h : t1.1.val = r then
          if A.counit t1.2.2 then castDeg A.deg h t1.2.1 else (A.deg r).zero
        else (A.deg r).zero)]
    rw [A.comul_counit_right a]
  rw [← hlhs, ← hrhs]
  exact hcoassoc

-- ============================================================================
-- Section 5: Reflective Mod-2 Sum Equality for Finite Coassociativity
-- ============================================================================

private abbrev A1Triple := Fin 8 × Fin 8 × Fin 8

private def tripleEq (x y : A1Triple) : Bool :=
  Nat.beq x.1.val y.1.val && Nat.beq x.2.1.val y.2.1.val && Nat.beq x.2.2.val y.2.2.val

private theorem tripleEq_refl (x : A1Triple) : tripleEq x x = true := by
  rcases x with ⟨⟨a, _⟩, ⟨b, _⟩, ⟨c, _⟩⟩
  change (Nat.beq a a && Nat.beq b b && Nat.beq c c) = true
  rw [Nat.beq_refl, Nat.beq_refl, Nat.beq_refl]
  rfl

private theorem eq_of_tripleEq_true {x y : A1Triple} (h : tripleEq x y = true) : x = y := by
  rcases x with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩⟩
  rcases y with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩, ⟨c2, hc2⟩⟩
  change (Nat.beq a1 a2 && Nat.beq b1 b2 && Nat.beq c1 c2) = true at h
  cases h1 : Nat.beq a1 a2 <;> cases h2 : Nat.beq b1 b2 <;> cases h3 : Nat.beq c1 c2
  all_goals try (rw [h1, h2, h3] at h; exact False.elim (Bool.noConfusion h))
  have ea := Nat.eq_of_beq_eq_true h1
  have eb := Nat.eq_of_beq_eq_true h2
  have ec := Nat.eq_of_beq_eq_true h3
  subst ea; subst eb; subst ec; rfl

private def parityCount (l : List A1Triple) (k : A1Triple) : Bool :=
  l.foldr (fun x acc => xor (tripleEq x k) acc) false

private theorem parityCount_cons (a : A1Triple) (t : List A1Triple) (k : A1Triple) :
    parityCount (a :: t) k = xor (tripleEq a k) (parityCount t k) := rfl

private theorem parityCount_of_not_mem {l : List A1Triple} {k : A1Triple} (h : k ∉ l) :
    parityCount l k = false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [parityCount_cons]
    have hne : tripleEq a k = false := by
      cases heq : tripleEq a k
      · rfl
      · exfalso
        have hak : a = k := eq_of_tripleEq_true heq
        subst hak
        exact h (List.Mem.head t)
    rw [hne, Bool.false_xor]
    exact ih (fun hm => h (List.Mem.tail a hm))

private theorem parityCount_filter_ne (l : List A1Triple) (a k : A1Triple) :
    parityCount (l.filter fun x => !(tripleEq x a)) k =
    if tripleEq k a then false else parityCount l k := by
  induction l with
  | nil =>
    cases tripleEq k a <;> rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases hxa : tripleEq x a
    · simp only [Bool.not_false, ↓reduceIte, parityCount_cons, ih]
      cases hka : tripleEq k a
      · rfl
      · have hxk : tripleEq x k = false := by
          cases hxk' : tripleEq x k
          · rfl
          · exfalso
            have h1 := eq_of_tripleEq_true hxk'
            have h2 := eq_of_tripleEq_true hka
            rw [h1, h2, tripleEq_refl] at hxa
            exact Bool.noConfusion hxa
        rw [hxk]; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih, parityCount_cons]
      cases hka : tripleEq k a
      · have hxk : tripleEq x k = false := by
          cases hxk' : tripleEq x k
          · rfl
          · exfalso
            have h1 := eq_of_tripleEq_true hxk'
            have h2 := eq_of_tripleEq_true hxa
            rw [← h1, h2, tripleEq_refl] at hka
            exact Bool.noConfusion hka
        rw [hxk, Bool.false_xor]
      · rfl

private theorem vecSum_partition (V : F2Vec) (f : A1Triple → V.Carrier) (a : A1Triple) (l : List A1Triple) :
    vecSum V (l.map f) =
    V.add (if parityCount l a then f a else V.zero)
      (vecSum V ((l.filter fun x => !(tripleEq x a)).map f)) := by
  induction l with
  | nil =>
    change V.zero = V.add V.zero V.zero
    rw [V.zero_add]
  | cons x xs ih =>
    rw [List.filter_cons, parityCount_cons]
    cases hxa : tripleEq x a
    · simp only [Bool.false_xor, Bool.not_false, ↓reduceIte, List.map_cons]
      change V.add (f x) (vecSum V (xs.map f)) =
        V.add (if parityCount xs a then f a else V.zero)
          (V.add (f x) (vecSum V ((xs.filter fun y => !(tripleEq y a)).map f)))
      rw [ih, f2_add_left_comm]
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      have heq : x = a := eq_of_tripleEq_true hxa
      rw [heq]
      change V.add (f a) (vecSum V (xs.map f)) = _
      rw [ih]
      cases parityCount xs a
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, V.zero_add]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, V.zero_add, f2_add_cancel_self]

private theorem length_filter_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_succ_of_le ih
    · simp only [↓reduceIte]
      exact Nat.succ_le_succ ih

private theorem vecSum_zero_of_parity_false (V : F2Vec) (f : A1Triple → V.Carrier) :
    ∀ (n : Nat) (l : List A1Triple), l.length ≤ n → (∀ k, parityCount l k = false) →
      vecSum V (l.map f) = V.zero := by
  intro n
  induction n with
  | zero =>
    intro l hlen _
    cases l with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hlen)
  | succ n ih =>
    intro l hlen hpar
    cases l with
    | nil => rfl
    | cons a t =>
      rw [vecSum_partition V f a (a :: t), hpar a]
      simp only [Bool.false_eq_true, ↓reduceIte, V.zero_add]
      have hfil : ((a :: t).filter fun x => !(tripleEq x a)) = t.filter (fun x => !(tripleEq x a)) := by
        rw [List.filter_cons, tripleEq_refl]; rfl
      rw [hfil]
      apply ih
      · exact Nat.le_trans (length_filter_le _ t) (Nat.le_of_succ_le_succ hlen)
      · intro k
        rw [← hfil, parityCount_filter_ne]
        cases tripleEq k a
        · exact hpar k
        · rfl

private theorem vecSum_eq_of_parity_aux (V : F2Vec) (f : A1Triple → V.Carrier) :
    ∀ (n : Nat) (l1 l2 : List A1Triple), l1.length ≤ n →
      (∀ k, parityCount l1 k = parityCount l2 k) →
      vecSum V (l1.map f) = vecSum V (l2.map f) := by
  intro n
  induction n with
  | zero =>
    intro l1 l2 hlen hpar
    cases l1 with
    | nil =>
      exact (vecSum_zero_of_parity_false V f l2.length l2 (Nat.le_refl _) (fun k => (hpar k).symm)).symm
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hlen)
  | succ n ih =>
    intro l1 l2 hlen hpar
    cases l1 with
    | nil =>
      exact (vecSum_zero_of_parity_false V f l2.length l2 (Nat.le_refl _) (fun k => (hpar k).symm)).symm
    | cons a t =>
      rw [vecSum_partition V f a (a :: t), vecSum_partition V f a l2, hpar a]
      congr 1
      have hfil : ((a :: t).filter fun x => !(tripleEq x a)) = t.filter (fun x => !(tripleEq x a)) := by
        rw [List.filter_cons, tripleEq_refl]; rfl
      rw [hfil]
      apply ih
      · exact Nat.le_trans (length_filter_le _ t) (Nat.le_of_succ_le_succ hlen)
      · intro k
        rw [← hfil, parityCount_filter_ne, parityCount_filter_ne]
        cases tripleEq k a
        · exact hpar k
        · rfl

private def tripleMem (k : A1Triple) : List A1Triple → Bool
  | [] => false
  | x :: xs => tripleEq x k || tripleMem k xs

private theorem tripleMem_true_mem {k : A1Triple} {l : List A1Triple} (h : tripleMem k l = true) : k ∈ l := by
  induction l with
  | nil => exact False.elim (Bool.noConfusion h)
  | cons x xs ih =>
    change (tripleEq x k || tripleMem k xs) = true at h
    cases hxk : tripleEq x k
    · rw [hxk] at h
      exact List.Mem.tail x (ih h)
    · have heq := eq_of_tripleEq_true hxk
      subst heq
      exact List.Mem.head xs

private theorem tripleMem_false_not_mem {k : A1Triple} {l : List A1Triple} (h : tripleMem k l = false) : k ∉ l := by
  induction l with
  | nil => intro hm; exact nomatch hm
  | cons x xs ih =>
    change (tripleEq x k || tripleMem k xs) = false at h
    cases hxk : tripleEq x k
    · rw [hxk] at h
      intro hm
      cases hm with
      | head =>
        rw [tripleEq_refl] at hxk
        exact Bool.noConfusion hxk
      | tail _ htl => exact ih h htl
    · rw [hxk] at h
      exact False.elim (Bool.noConfusion h)

private theorem vecSum_eq_of_all_parity (V : F2Vec) (f : A1Triple → V.Carrier)
    (l1 l2 : List A1Triple)
    (hall : (l1 ++ l2).all (fun k => parityCount l1 k == parityCount l2 k) = true) :
    vecSum V (l1.map f) = vecSum V (l2.map f) := by
  apply vecSum_eq_of_parity_aux V f l1.length l1 l2 (Nat.le_refl _)
  intro k
  have hmem := List.all_eq_true.mp hall k
  cases h1 : tripleMem k (l1 ++ l2)
  · have hnm : k ∉ l1 ++ l2 := tripleMem_false_not_mem h1
    have hnm1 : k ∉ l1 := fun hm => hnm (List.mem_append_left l2 hm)
    have hnm2 : k ∉ l2 := fun hm => hnm (List.mem_append_right l1 hm)
    rw [parityCount_of_not_mem hnm1, parityCount_of_not_mem hnm2]
  · have hm : k ∈ l1 ++ l2 := tripleMem_true_mem h1
    have hb := hmem hm
    cases hpa : parityCount l1 k <;> cases hpb : parityCount l2 k
    · rfl
    · rw [hpa, hpb] at hb; exact False.elim (Bool.noConfusion hb)
    · rw [hpa, hpb] at hb; exact False.elim (Bool.noConfusion hb)
    · rfl

-- ============================================================================
-- Section 6: Concrete Realization — A(1) on H*(RP^6; F_2) / H_*(RP^6; F_2)
-- ============================================================================

private def a1Deg : Nat → F2Vec
  | 0 => boolF2Vec
  | 1 => boolF2Vec
  | 2 => boolF2Vec
  | 3 => prodF2Vec boolF2Vec boolF2Vec
  | 4 => boolF2Vec
  | 5 => boolF2Vec
  | 6 => boolF2Vec
  | _ + 7 => unitF2Vec

private def a1DegOf : Fin 8 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 5
  | ⟨7, _⟩ => 6

private def a1BasisElem : ∀ (b : Fin 8), (a1Deg (a1DegOf b)).Carrier
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => (true, false)
  | ⟨4, _⟩ => (false, true)
  | ⟨5, _⟩ => true
  | ⟨6, _⟩ => true
  | ⟨7, _⟩ => true

private def a1Mul : ∀ {p q : Nat}, (a1Deg p).Carrier → (a1Deg q).Carrier → (a1Deg (p + q)).Carrier
  | 0, 0, a, b => a && b
  | 0, 1, a, b => a && b
  | 0, 2, a, b => a && b
  | 0, 3, a, (b1, b2) => (a && b1, a && b2)
  | 0, 4, a, b => a && b
  | 0, 5, a, b => a && b
  | 0, 6, a, b => a && b
  | 1, 0, a, b => a && b
  | 1, 1, _, _ => false
  | 1, 2, a, b => (a && b, false)
  | 1, 3, a, (_, b2) => a && b2
  | 1, 4, _, _ => false
  | 1, 5, a, b => a && b
  | 2, 0, a, b => a && b
  | 2, 1, a, b => (false, a && b)
  | 2, 2, a, b => a && b
  | 2, 3, a, (b1, _) => a && b1
  | 2, 4, a, b => a && b
  | 3, 0, (a1, a2), b => (a1 && b, a2 && b)
  | 3, 1, (a1, _), b => a1 && b
  | 3, 2, (_, a2), b => a2 && b
  | 3, 3, (a1, a2), (b1, b2) => xor (a1 && b1) (a2 && b2)
  | 4, 0, a, b => a && b
  | 4, 1, _, _ => false
  | 4, 2, a, b => a && b
  | 5, 0, a, b => a && b
  | 5, 1, a, b => a && b
  | 6, 0, a, b => a && b
  | 0, k + 7, _, _ => (a1Deg (0 + (k + 7))).zero
  | 1, k + 6, _, _ => (a1Deg (1 + (k + 6))).zero
  | 2, k + 5, _, _ => (a1Deg (2 + (k + 5))).zero
  | 3, k + 4, _, _ => (a1Deg (3 + (k + 4))).zero
  | 4, k + 3, _, _ => (a1Deg (4 + (k + 3))).zero
  | 5, k + 2, _, _ => (a1Deg (5 + (k + 2))).zero
  | 6, k + 1, _, _ => (a1Deg (6 + (k + 1))).zero
  | k + 7, q, _, _ => (a1Deg ((k + 7) + q)).zero

private def a1Counit : ∀ {r : Nat}, (a1Deg r).Carrier → Bool
  | 0, a => a
  | _ + 1, _ => false

private def a1Chi : ∀ (r : Nat), (a1Deg r).Carrier → (a1Deg r).Carrier
  | 0, a => a
  | 1, a => a
  | 2, a => a
  | 3, (a1, a2) => (a2, a1)
  | 4, a => a
  | 5, a => a
  | 6, a => a
  | _ + 7, _ => ()

private def a1ComulBasis : Fin 8 → List (Fin 8 × Fin 8)
  | ⟨0, _⟩ => [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  | ⟨1, _⟩ => [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩)]
  | ⟨2, _⟩ => [(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩)]
  | ⟨3, _⟩ => [(⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
               (⟨2, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨0, by decide⟩)]
  | ⟨4, _⟩ => [(⟨0, by decide⟩, ⟨4, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
               (⟨2, by decide⟩, ⟨1, by decide⟩), (⟨4, by decide⟩, ⟨0, by decide⟩)]
  | ⟨5, _⟩ => [(⟨0, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
               (⟨1, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩),
               (⟨4, by decide⟩, ⟨1, by decide⟩), (⟨5, by decide⟩, ⟨0, by decide⟩)]
  | ⟨6, _⟩ => [(⟨0, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩),
               (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩),
               (⟨3, by decide⟩, ⟨2, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩),
               (⟨5, by decide⟩, ⟨1, by decide⟩), (⟨6, by decide⟩, ⟨0, by decide⟩)]
  | ⟨7, _⟩ => [(⟨0, by decide⟩, ⟨7, by decide⟩), (⟨1, by decide⟩, ⟨6, by decide⟩),
               (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩),
               (⟨4, by decide⟩, ⟨3, by decide⟩), (⟨5, by decide⟩, ⟨2, by decide⟩),
               (⟨6, by decide⟩, ⟨1, by decide⟩), (⟨7, by decide⟩, ⟨0, by decide⟩)]

private def a1ComulList0 : List (Σ p : Fin 1, (a1Deg p.val).Carrier × (a1Deg (0 - p.val)).Carrier) :=
  [⟨⟨0, by decide⟩, (true, true)⟩]

private def a1ComulList1 : List (Σ p : Fin 2, (a1Deg p.val).Carrier × (a1Deg (1 - p.val)).Carrier) :=
  [⟨⟨0, by decide⟩, (true, true)⟩, ⟨⟨1, by decide⟩, (true, true)⟩]

private def a1ComulList2 : List (Σ p : Fin 3, (a1Deg p.val).Carrier × (a1Deg (2 - p.val)).Carrier) :=
  [⟨⟨0, by decide⟩, (true, true)⟩, ⟨⟨1, by decide⟩, (true, true)⟩, ⟨⟨2, by decide⟩, (true, true)⟩]

private def a1ComulList3a : List (Σ p : Fin 4, (a1Deg p.val).Carrier × (a1Deg (3 - p.val)).Carrier) :=
  [⟨⟨0, by decide⟩, (true, (true, false))⟩, ⟨⟨1, by decide⟩, (true, true)⟩,
   ⟨⟨2, by decide⟩, (true, true)⟩, ⟨⟨3, by decide⟩, ((true, false), true)⟩]

private def a1ComulList3b : List (Σ p : Fin 4, (a1Deg p.val).Carrier × (a1Deg (3 - p.val)).Carrier) :=
  [⟨⟨0, by decide⟩, (true, (false, true))⟩, ⟨⟨1, by decide⟩, (true, true)⟩,
   ⟨⟨2, by decide⟩, (true, true)⟩, ⟨⟨3, by decide⟩, ((false, true), true)⟩]

private def a1ComulList4 : List (Σ p : Fin 5, (a1Deg p.val).Carrier × (a1Deg (4 - p.val)).Carrier) :=
  [⟨⟨0, by decide⟩, (true, true)⟩, ⟨⟨1, by decide⟩, (true, (true, false))⟩,
   ⟨⟨1, by decide⟩, (true, (false, true))⟩, ⟨⟨3, by decide⟩, ((true, false), true)⟩,
   ⟨⟨3, by decide⟩, ((false, true), true)⟩, ⟨⟨4, by decide⟩, (true, true)⟩]

private def a1ComulList5 : List (Σ p : Fin 6, (a1Deg p.val).Carrier × (a1Deg (5 - p.val)).Carrier) :=
  [⟨⟨0, by decide⟩, (true, true)⟩, ⟨⟨1, by decide⟩, (true, true)⟩,
   ⟨⟨2, by decide⟩, (true, (true, false))⟩, ⟨⟨2, by decide⟩, (true, (false, true))⟩,
   ⟨⟨3, by decide⟩, ((true, false), true)⟩, ⟨⟨3, by decide⟩, ((false, true), true)⟩,
   ⟨⟨4, by decide⟩, (true, true)⟩, ⟨⟨5, by decide⟩, (true, true)⟩]

private def a1ComulList6 : List (Σ p : Fin 7, (a1Deg p.val).Carrier × (a1Deg (6 - p.val)).Carrier) :=
  [⟨⟨0, by decide⟩, (true, true)⟩, ⟨⟨1, by decide⟩, (true, true)⟩,
   ⟨⟨2, by decide⟩, (true, true)⟩, ⟨⟨3, by decide⟩, ((true, false), (false, true))⟩,
   ⟨⟨3, by decide⟩, ((false, true), (true, false))⟩, ⟨⟨4, by decide⟩, (true, true)⟩,
   ⟨⟨5, by decide⟩, (true, true)⟩, ⟨⟨6, by decide⟩, (true, true)⟩]

private def a1Comul : ∀ {r : Nat}, (a1Deg r).Carrier →
    List (Σ p : Fin (r + 1), (a1Deg p.val).Carrier × (a1Deg (r - p.val)).Carrier)
  | 0 => fun (a : Bool) => if a then a1ComulList0 else []
  | 1 => fun (a : Bool) => if a then a1ComulList1 else []
  | 2 => fun (a : Bool) => if a then a1ComulList2 else []
  | 3 => fun ((a1, a2) : Bool × Bool) => (if a1 then a1ComulList3a else []) ++ (if a2 then a1ComulList3b else [])
  | 4 => fun (a : Bool) => if a then a1ComulList4 else []
  | 5 => fun (a : Bool) => if a then a1ComulList5 else []
  | 6 => fun (a : Bool) => if a then a1ComulList6 else []
  | _ + 7 => fun _ => []

private def evalTripleCode (V : F2Vec) {r : Nat} (F : TrilinearMap a1Deg r V) (t : A1Triple) : V.Carrier :=
  if hdeg : a1DegOf t.1 + a1DegOf t.2.1 + a1DegOf t.2.2 = r then
    F.eval (a1DegOf t.1) (a1DegOf t.2.1) (a1DegOf t.2.2) hdeg
      (a1BasisElem t.1) (a1BasisElem t.2.1) (a1BasisElem t.2.2)
  else V.zero

private def lhsTripleCodes (b : Fin 8) : List A1Triple :=
  (a1ComulBasis b).flatMap fun (p, z) =>
    (a1ComulBasis p).map fun (x, y) => (x, y, z)

private def rhsTripleCodes (b : Fin 8) : List A1Triple :=
  (a1ComulBasis b).flatMap fun (x, q) =>
    (a1ComulBasis q).map fun (y, z) => (x, y, z)

private theorem list_all_append {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h1 : l1.all p = true) (h2 : l2.all p = true) : (l1 ++ l2).all p = true := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    change (p x && (xs ++ l2).all p) = true
    change (p x && xs.all p) = true at h1
    cases hpx : p x
    · rw [hpx] at h1; exact False.elim (Bool.noConfusion h1)
    · rw [hpx] at h1; exact ih h1

private theorem a1_triple_parity_ok_val (b : Fin 8) :
    ((lhsTripleCodes b ++ rhsTripleCodes b).all fun k =>
      parityCount (lhsTripleCodes b) k == parityCount (rhsTripleCodes b) k) = true := by
  have h0 : ((lhsTripleCodes ⟨0, by decide⟩ ++ rhsTripleCodes ⟨0, by decide⟩).all fun k =>
      parityCount (lhsTripleCodes ⟨0, by decide⟩) k == parityCount (rhsTripleCodes ⟨0, by decide⟩) k) = true := by decide
  have h1 : ((lhsTripleCodes ⟨1, by decide⟩ ++ rhsTripleCodes ⟨1, by decide⟩).all fun k =>
      parityCount (lhsTripleCodes ⟨1, by decide⟩) k == parityCount (rhsTripleCodes ⟨1, by decide⟩) k) = true := by decide
  have h2 : ((lhsTripleCodes ⟨2, by decide⟩ ++ rhsTripleCodes ⟨2, by decide⟩).all fun k =>
      parityCount (lhsTripleCodes ⟨2, by decide⟩) k == parityCount (rhsTripleCodes ⟨2, by decide⟩) k) = true := by decide
  have h3 : ((lhsTripleCodes ⟨3, by decide⟩ ++ rhsTripleCodes ⟨3, by decide⟩).all fun k =>
      parityCount (lhsTripleCodes ⟨3, by decide⟩) k == parityCount (rhsTripleCodes ⟨3, by decide⟩) k) = true := by decide
  have h4 : ((lhsTripleCodes ⟨4, by decide⟩ ++ rhsTripleCodes ⟨4, by decide⟩).all fun k =>
      parityCount (lhsTripleCodes ⟨4, by decide⟩) k == parityCount (rhsTripleCodes ⟨4, by decide⟩) k) = true := by decide
  have h5 : ((lhsTripleCodes ⟨5, by decide⟩ ++ rhsTripleCodes ⟨5, by decide⟩).all fun k =>
      parityCount (lhsTripleCodes ⟨5, by decide⟩) k == parityCount (rhsTripleCodes ⟨5, by decide⟩) k) = true :=
    list_all_append _ _ _ (by decide) (by decide)
  have h6 : ((lhsTripleCodes ⟨6, by decide⟩ ++ rhsTripleCodes ⟨6, by decide⟩).all fun k =>
      parityCount (lhsTripleCodes ⟨6, by decide⟩) k == parityCount (rhsTripleCodes ⟨6, by decide⟩) k) = true :=
    list_all_append _ _ _ (by decide) (by decide)
  have hpc_app : ∀ (l1 l2 : List A1Triple) (k : A1Triple),
      parityCount (l1 ++ l2) k = xor (parityCount l1 k) (parityCount l2 k) := by
    intro l1 l2 k
    induction l1 with
    | nil => change parityCount l2 k = xor false (parityCount l2 k); cases parityCount l2 k <;> rfl
    | cons x xs ih =>
      rw [List.cons_append, parityCount_cons, parityCount_cons, ih]
      cases tripleEq x k <;> cases parityCount xs k <;> cases parityCount l2 k <;> rfl
  have hpc_split : ∀ (l : List A1Triple) (k : A1Triple),
      parityCount l k = xor (parityCount (l.take 18) k) (parityCount (l.drop 18) k) := by
    intro l k
    conv => lhs; rw [← List.take_append_drop 18 l]
    exact hpc_app (l.take 18) (l.drop 18) k
  have h7 : ((lhsTripleCodes ⟨7, by decide⟩ ++ rhsTripleCodes ⟨7, by decide⟩).all fun k =>
      parityCount (lhsTripleCodes ⟨7, by decide⟩) k == parityCount (rhsTripleCodes ⟨7, by decide⟩) k) = true := by
    have hfun : (fun k => parityCount (lhsTripleCodes ⟨7, by decide⟩) k == parityCount (rhsTripleCodes ⟨7, by decide⟩) k) =
        (fun k =>
          xor (parityCount ((lhsTripleCodes ⟨7, by decide⟩).take 18) k)
              (parityCount ((lhsTripleCodes ⟨7, by decide⟩).drop 18) k) ==
          xor (parityCount ((rhsTripleCodes ⟨7, by decide⟩).take 18) k)
              (parityCount ((rhsTripleCodes ⟨7, by decide⟩).drop 18) k)) := by
      funext k
      rw [hpc_split (lhsTripleCodes ⟨7, by decide⟩) k, hpc_split (rhsTripleCodes ⟨7, by decide⟩) k]
    rw [hfun]
    exact list_all_append _ _ _ (by decide) (by decide)
  rcases b with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7

private theorem a1_triple_parity_ok (b : Fin 8) :
    ((lhsTripleCodes b ++ rhsTripleCodes b).all fun k =>
      parityCount (lhsTripleCodes b) k == parityCount (rhsTripleCodes b) k) = true :=
  a1_triple_parity_ok_val b

private theorem a1_coassoc_basis (V : F2Vec) (b : Fin 8)
    (F : TrilinearMap a1Deg (a1DegOf b) V) :
    vecSum V ((lhsTripleCodes b).map (evalTripleCode V F)) =
    vecSum V ((rhsTripleCodes b).map (evalTripleCode V F)) :=
  vecSum_eq_of_all_parity V (evalTripleCode V F) (lhsTripleCodes b) (rhsTripleCodes b)
    (a1_triple_parity_ok b)

private theorem a1_coassoc_0 (V : F2Vec) (F : TrilinearMap a1Deg 0 V) (x : Bool) :
    vecSum V ((a1Comul (r := 0) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.1).map fun t2 =>
        F.eval t2.1.val (t1.1.val - t2.1.val) (0 - t1.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t2.2.1 t2.2.2 t1.2.2)) =
    vecSum V ((a1Comul (r := 0) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.2).map fun t2 =>
        F.eval t1.1.val t2.1.val ((0 - t1.1.val) - t2.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t1.2.1 t2.2.1 t2.2.2)) := by
  cases x <;> rfl

private theorem a1_coassoc_1 (V : F2Vec) (F : TrilinearMap a1Deg 1 V) (x : Bool) :
    vecSum V ((a1Comul (r := 1) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.1).map fun t2 =>
        F.eval t2.1.val (t1.1.val - t2.1.val) (1 - t1.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t2.2.1 t2.2.2 t1.2.2)) =
    vecSum V ((a1Comul (r := 1) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.2).map fun t2 =>
        F.eval t1.1.val t2.1.val ((1 - t1.1.val) - t2.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t1.2.1 t2.2.1 t2.2.2)) := by
  cases x
  · rfl
  · dsimp only [a1Comul]
    rw [vecSum_map_vecSum, vecSum_map_vecSum]
    exact a1_coassoc_basis V ⟨1, by decide⟩ F

private theorem a1_coassoc_2 (V : F2Vec) (F : TrilinearMap a1Deg 2 V) (x : Bool) :
    vecSum V ((a1Comul (r := 2) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.1).map fun t2 =>
        F.eval t2.1.val (t1.1.val - t2.1.val) (2 - t1.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t2.2.1 t2.2.2 t1.2.2)) =
    vecSum V ((a1Comul (r := 2) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.2).map fun t2 =>
        F.eval t1.1.val t2.1.val ((2 - t1.1.val) - t2.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t1.2.1 t2.2.1 t2.2.2)) := by
  cases x
  · rfl
  · dsimp only [a1Comul]
    rw [vecSum_map_vecSum, vecSum_map_vecSum]
    exact a1_coassoc_basis V ⟨2, by decide⟩ F

private theorem a1_coassoc_3 (V : F2Vec) (F : TrilinearMap a1Deg 3 V) (x : Bool × Bool) :
    vecSum V ((a1Comul (r := 3) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.1).map fun t2 =>
        F.eval t2.1.val (t1.1.val - t2.1.val) (3 - t1.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t2.2.1 t2.2.2 t1.2.2)) =
    vecSum V ((a1Comul (r := 3) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.2).map fun t2 =>
        F.eval t1.1.val t2.1.val ((3 - t1.1.val) - t2.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t1.2.1 t2.2.1 t2.2.2)) := by
  rcases x with ⟨b1, b2⟩
  cases b1 <;> cases b2
  · rfl
  · dsimp only [a1Comul]
    rw [vecSum_map_vecSum, vecSum_map_vecSum]
    exact a1_coassoc_basis V ⟨4, by decide⟩ F
  · dsimp only [a1Comul]
    rw [vecSum_map_vecSum, vecSum_map_vecSum]
    exact a1_coassoc_basis V ⟨3, by decide⟩ F
  · change vecSum V ((a1ComulList3a ++ a1ComulList3b).map _) =
      vecSum V ((a1ComulList3a ++ a1ComulList3b).map _)
    rw [List.map_append, List.map_append, vecSum_append, vecSum_append]
    congr 1
    · rw [vecSum_map_vecSum, vecSum_map_vecSum]
      exact a1_coassoc_basis V ⟨3, by decide⟩ F
    · rw [vecSum_map_vecSum, vecSum_map_vecSum]
      exact a1_coassoc_basis V ⟨4, by decide⟩ F

private theorem a1_coassoc_4 (V : F2Vec) (F : TrilinearMap a1Deg 4 V) (x : Bool) :
    vecSum V ((a1Comul (r := 4) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.1).map fun t2 =>
        F.eval t2.1.val (t1.1.val - t2.1.val) (4 - t1.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t2.2.1 t2.2.2 t1.2.2)) =
    vecSum V ((a1Comul (r := 4) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.2).map fun t2 =>
        F.eval t1.1.val t2.1.val ((4 - t1.1.val) - t2.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t1.2.1 t2.2.1 t2.2.2)) := by
  cases x
  · rfl
  · dsimp only [a1Comul]
    rw [vecSum_map_vecSum, vecSum_map_vecSum]
    exact a1_coassoc_basis V ⟨5, by decide⟩ F

private theorem a1_coassoc_5 (V : F2Vec) (F : TrilinearMap a1Deg 5 V) (x : Bool) :
    vecSum V ((a1Comul (r := 5) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.1).map fun t2 =>
        F.eval t2.1.val (t1.1.val - t2.1.val) (5 - t1.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t2.2.1 t2.2.2 t1.2.2)) =
    vecSum V ((a1Comul (r := 5) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.2).map fun t2 =>
        F.eval t1.1.val t2.1.val ((5 - t1.1.val) - t2.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t1.2.1 t2.2.1 t2.2.2)) := by
  cases x
  · rfl
  · dsimp only [a1Comul]
    rw [vecSum_map_vecSum, vecSum_map_vecSum]
    exact a1_coassoc_basis V ⟨6, by decide⟩ F

private theorem a1_coassoc_6 (V : F2Vec) (F : TrilinearMap a1Deg 6 V) (x : Bool) :
    vecSum V ((a1Comul (r := 6) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.1).map fun t2 =>
        F.eval t2.1.val (t1.1.val - t2.1.val) (6 - t1.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t2.2.1 t2.2.2 t1.2.2)) =
    vecSum V ((a1Comul (r := 6) x).map fun t1 =>
      vecSum V ((a1Comul t1.2.2).map fun t2 =>
        F.eval t1.1.val t2.1.val ((6 - t1.1.val) - t2.1.val)
          (by have h1 := Nat.lt_succ_iff.mp t1.1.isLt; have h2 := Nat.lt_succ_iff.mp t2.1.isLt; rw [Nat.add_assoc, Nat.add_sub_of_le h2, Nat.add_sub_of_le h1])
          t1.2.1 t2.2.1 t2.2.2)) := by
  cases x
  · rfl
  · dsimp only [a1Comul]
    rw [vecSum_map_vecSum, vecSum_map_vecSum]
    exact a1_coassoc_basis V ⟨7, by decide⟩ F

private theorem a1_mul_zero_left : ∀ {p q : Nat} (b : (a1Deg q).Carrier),
    a1Mul (a1Deg p).zero b = (a1Deg (p + q)).zero := by
  intro p q b
  match p, q, b with
  | 0, 0, b => cases b <;> rfl
  | 0, 1, b => cases b <;> rfl
  | 0, 2, b => cases b <;> rfl
  | 0, 3, (b1, b2) => cases b1 <;> cases b2 <;> rfl
  | 0, 4, b => cases b <;> rfl
  | 0, 5, b => cases b <;> rfl
  | 0, 6, b => cases b <;> rfl
  | 1, 0, b => cases b <;> rfl
  | 1, 1, _ => rfl
  | 1, 2, b => cases b <;> rfl
  | 1, 3, (b1, b2) => cases b1 <;> cases b2 <;> rfl
  | 1, 4, _ => rfl
  | 1, 5, b => cases b <;> rfl
  | 2, 0, b => cases b <;> rfl
  | 2, 1, b => cases b <;> rfl
  | 2, 2, b => cases b <;> rfl
  | 2, 3, (b1, b2) => cases b1 <;> cases b2 <;> rfl
  | 2, 4, b => cases b <;> rfl
  | 3, 0, b => cases b <;> rfl
  | 3, 1, b => cases b <;> rfl
  | 3, 2, b => cases b <;> rfl
  | 3, 3, (b1, b2) => cases b1 <;> cases b2 <;> rfl
  | 4, 0, b => cases b <;> rfl
  | 4, 1, _ => rfl
  | 4, 2, b => cases b <;> rfl
  | 5, 0, b => cases b <;> rfl
  | 5, 1, b => cases b <;> rfl
  | 6, 0, b => cases b <;> rfl
  | 0, _ + 7, _ => rfl
  | 1, _ + 6, _ => rfl
  | 2, _ + 5, _ => rfl
  | 3, _ + 4, _ => rfl
  | 4, _ + 3, _ => rfl
  | 5, _ + 2, _ => rfl
  | 6, _ + 1, _ => rfl
  | _ + 7, _, _ => rfl

private theorem a1_mul_zero_right : ∀ {p q : Nat} (a : (a1Deg p).Carrier),
    a1Mul a (a1Deg q).zero = (a1Deg (p + q)).zero := by
  intro p q a
  match p, q, a with
  | 0, 0, a => cases a <;> rfl
  | 0, 1, a => cases a <;> rfl
  | 0, 2, a => cases a <;> rfl
  | 0, 3, a => cases a <;> rfl
  | 0, 4, a => cases a <;> rfl
  | 0, 5, a => cases a <;> rfl
  | 0, 6, a => cases a <;> rfl
  | 1, 0, a => cases a <;> rfl
  | 1, 1, _ => rfl
  | 1, 2, a => cases a <;> rfl
  | 1, 3, a => cases a <;> rfl
  | 1, 4, _ => rfl
  | 1, 5, a => cases a <;> rfl
  | 2, 0, a => cases a <;> rfl
  | 2, 1, a => cases a <;> rfl
  | 2, 2, a => cases a <;> rfl
  | 2, 3, a => cases a <;> rfl
  | 2, 4, a => cases a <;> rfl
  | 3, 0, (a1, a2) => cases a1 <;> cases a2 <;> rfl
  | 3, 1, (a1, a2) => cases a1 <;> cases a2 <;> rfl
  | 3, 2, (a1, a2) => cases a1 <;> cases a2 <;> rfl
  | 3, 3, (a1, a2) => cases a1 <;> cases a2 <;> rfl
  | 4, 0, a => cases a <;> rfl
  | 4, 1, _ => rfl
  | 4, 2, a => cases a <;> rfl
  | 5, 0, a => cases a <;> rfl
  | 5, 1, a => cases a <;> rfl
  | 6, 0, a => cases a <;> rfl
  | 0, _ + 7, _ => rfl
  | 1, _ + 6, _ => rfl
  | 2, _ + 5, _ => rfl
  | 3, _ + 4, _ => rfl
  | 4, _ + 3, _ => rfl
  | 5, _ + 2, _ => rfl
  | 6, _ + 1, _ => rfl
  | _ + 7, _, _ => rfl

private theorem a1_mul_add_left : ∀ {p q : Nat} (a1 a2 : (a1Deg p).Carrier) (b : (a1Deg q).Carrier),
    a1Mul ((a1Deg p).add a1 a2) b = (a1Deg (p + q)).add (a1Mul a1 b) (a1Mul a2 b) := by
  intro p q a1 a2 b
  match p, q, a1, a2, b with
  | 0, 0, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 0, 1, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 0, 2, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 0, 3, a1, a2, (b1, b2) => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 0, 4, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 0, 5, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 0, 6, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 1, 0, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 1, 1, _, _, _ => rfl
  | 1, 2, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 1, 3, a1, a2, (b1, b2) => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 1, 4, _, _, _ => rfl
  | 1, 5, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 2, 0, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 2, 1, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 2, 2, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 2, 3, a1, a2, (b1, b2) => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 2, 4, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 0, (x1, x2), (y1, y2), b => cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases b <;> rfl
  | 3, 1, (x1, x2), (y1, y2), b => cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases b <;> rfl
  | 3, 2, (x1, x2), (y1, y2), b => cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases b <;> rfl
  | 3, 3, (x1, x2), (y1, y2), (b1, b2) => cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases b1 <;> cases b2 <;> rfl
  | 4, 0, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 4, 1, _, _, _ => rfl
  | 4, 2, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 5, 0, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 5, 1, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 6, 0, a1, a2, b => cases a1 <;> cases a2 <;> cases b <;> rfl
  | 0, _ + 7, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 1, _ + 6, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 2, _ + 5, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 3, _ + 4, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 4, _ + 3, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 5, _ + 2, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 6, _ + 1, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | _ + 7, _, _, _, _ => exact ((a1Deg _).zero_add _).symm

private theorem a1_mul_add_right : ∀ {p q : Nat} (a : (a1Deg p).Carrier) (b1 b2 : (a1Deg q).Carrier),
    a1Mul a ((a1Deg q).add b1 b2) = (a1Deg (p + q)).add (a1Mul a b1) (a1Mul a b2) := by
  intro p q a b1 b2
  match p, q, a, b1, b2 with
  | 0, 0, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 0, 1, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 0, 2, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 0, 3, a, (x1, x2), (y1, y2) => cases a <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  | 0, 4, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 0, 5, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 0, 6, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 1, 0, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 1, 1, _, _, _ => rfl
  | 1, 2, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 1, 3, a, (x1, x2), (y1, y2) => cases a <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  | 1, 4, _, _, _ => rfl
  | 1, 5, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 2, 0, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 2, 1, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 2, 2, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 2, 3, a, (x1, x2), (y1, y2) => cases a <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  | 2, 4, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 3, 0, (a1, a2), b1, b2 => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 3, 1, (a1, a2), b1, b2 => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 3, 2, (a1, a2), b1, b2 => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 3, 3, (a1, a2), (x1, x2), (y1, y2) => cases a1 <;> cases a2 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  | 4, 0, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 4, 1, _, _, _ => rfl
  | 4, 2, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 5, 0, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 5, 1, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 6, 0, a, b1, b2 => cases a <;> cases b1 <;> cases b2 <;> rfl
  | 0, _ + 7, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 1, _ + 6, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 2, _ + 5, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 3, _ + 4, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 4, _ + 3, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 5, _ + 2, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | 6, _ + 1, _, _, _ => exact ((a1Deg _).zero_add _).symm
  | _ + 7, _, _, _, _ => exact ((a1Deg _).zero_add _).symm

private theorem a1_mul_assoc : ∀ {p q r : Nat}
    (a : (a1Deg p).Carrier) (b : (a1Deg q).Carrier) (c : (a1Deg r).Carrier),
    castDeg a1Deg (Nat.add_assoc p q r) (a1Mul (a1Mul a b) c) = a1Mul a (a1Mul b c) := by
  intro p q r a b c
  match p, q, r with
  | 0, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 0, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 0, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 0, 3 => rcases c with ⟨c1, c2⟩; cases a <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 0, 0, 4 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 0, 5 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 0, 6 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 1, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 1, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 1, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 1, 3 => rcases c with ⟨c1, c2⟩; cases a <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 0, 1, 4 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 1, 5 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 2, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 2, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 2, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 2, 3 => rcases c with ⟨c1, c2⟩; cases a <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 0, 2, 4 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 3, 0 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 0, 3, 1 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 0, 3, 2 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 0, 3, 3 => rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  | 0, 4, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 4, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 4, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 5, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 5, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 6, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 0, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 0, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 0, 3 => rcases c with ⟨c1, c2⟩; cases a <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 1, 0, 4 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 0, 5 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 1, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 1, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 1, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 1, 3 => rcases c with ⟨c1, c2⟩; cases a <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 1, 1, 4 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 2, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 2, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 2, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 2, 3 => rcases c with ⟨c1, c2⟩; cases a <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 1, 3, 0 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 1, 3, 1 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 1, 3, 2 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 1, 4, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 4, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 1, 5, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 0, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 0, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 0, 3 => rcases c with ⟨c1, c2⟩; cases a <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 2, 0, 4 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 1, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 1, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 1, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 1, 3 => rcases c with ⟨c1, c2⟩; cases a <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 2, 2, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 2, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 2, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 2, 3, 0 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 2, 3, 1 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 2, 4, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 3, 0, 0 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c <;> rfl
  | 3, 0, 1 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c <;> rfl
  | 3, 0, 2 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c <;> rfl
  | 3, 0, 3 => rcases a with ⟨a1, a2⟩; rcases c with ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c1 <;> cases c2 <;> rfl
  | 3, 1, 0 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c <;> rfl
  | 3, 1, 1 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c <;> rfl
  | 3, 1, 2 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c <;> rfl
  | 3, 2, 0 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c <;> rfl
  | 3, 2, 1 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> cases c <;> rfl
  | 3, 3, 0 => rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c <;> rfl
  | 4, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 4, 0, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 4, 0, 2 => cases a <;> cases b <;> cases c <;> rfl
  | 4, 1, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 4, 1, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 4, 2, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 5, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 5, 0, 1 => cases a <;> cases b <;> cases c <;> rfl
  | 5, 1, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 6, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
  | 0, 0, k + 7 =>
    have hgt : 7 ≤ 0 + (0 + (k + 7)) := by rw [Nat.add_comm k 7, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (0 + (0 + (k + 7)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 0, 1, k + 6 =>
    have hgt : 7 ≤ 0 + (1 + (k + 6)) := by rw [Nat.add_comm k 6, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (0 + (1 + (k + 6)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 0, 2, k + 5 =>
    have hgt : 7 ≤ 0 + (2 + (k + 5)) := by rw [Nat.add_comm k 5, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (0 + (2 + (k + 5)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 0, 3, k + 4 =>
    have hgt : 7 ≤ 0 + (3 + (k + 4)) := by rw [Nat.add_comm k 4, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (0 + (3 + (k + 4)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 0, 4, k + 3 =>
    have hgt : 7 ≤ 0 + (4 + (k + 3)) := by rw [Nat.add_comm k 3, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (0 + (4 + (k + 3)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 0, 5, k + 2 =>
    have hgt : 7 ≤ 0 + (5 + (k + 2)) := by rw [Nat.add_comm k 2, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (0 + (5 + (k + 2)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 0, 6, k + 1 =>
    have hgt : 7 ≤ 0 + (6 + (k + 1)) := by rw [Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (0 + (6 + (k + 1)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 1, 0, k + 6 =>
    have hgt : 7 ≤ 1 + (0 + (k + 6)) := by rw [Nat.add_comm k 6, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (1 + (0 + (k + 6)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 1, 1, k + 5 =>
    have hgt : 7 ≤ 1 + (1 + (k + 5)) := by rw [Nat.add_comm k 5, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (1 + (1 + (k + 5)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 1, 2, k + 4 =>
    have hgt : 7 ≤ 1 + (2 + (k + 4)) := by rw [Nat.add_comm k 4, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (1 + (2 + (k + 4)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 1, 3, k + 3 =>
    have hgt : 7 ≤ 1 + (3 + (k + 3)) := by rw [Nat.add_comm k 3, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (1 + (3 + (k + 3)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 1, 4, k + 2 =>
    have hgt : 7 ≤ 1 + (4 + (k + 2)) := by rw [Nat.add_comm k 2, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (1 + (4 + (k + 2)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 1, 5, k + 1 =>
    have hgt : 7 ≤ 1 + (5 + (k + 1)) := by rw [Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (1 + (5 + (k + 1)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 1, k + 6, r =>
    have hgt : 7 ≤ 1 + ((k + 6) + r) := by rw [Nat.add_comm k 6, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_trans (Nat.le_add_right 7 k) (Nat.le_add_right _ r)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (1 + ((k + 6) + r))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 2, 0, k + 5 =>
    have hgt : 7 ≤ 2 + (0 + (k + 5)) := by rw [Nat.add_comm k 5, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (2 + (0 + (k + 5)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 2, 1, k + 4 =>
    have hgt : 7 ≤ 2 + (1 + (k + 4)) := by rw [Nat.add_comm k 4, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (2 + (1 + (k + 4)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 2, 2, k + 3 =>
    have hgt : 7 ≤ 2 + (2 + (k + 3)) := by rw [Nat.add_comm k 3, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (2 + (2 + (k + 3)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 2, 3, k + 2 =>
    have hgt : 7 ≤ 2 + (3 + (k + 2)) := by rw [Nat.add_comm k 2, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (2 + (3 + (k + 2)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 2, 4, k + 1 =>
    have hgt : 7 ≤ 2 + (4 + (k + 1)) := by rw [Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (2 + (4 + (k + 1)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 2, k + 5, r =>
    have hgt : 7 ≤ 2 + ((k + 5) + r) := by rw [Nat.add_comm k 5, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_trans (Nat.le_add_right 7 k) (Nat.le_add_right _ r)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (2 + ((k + 5) + r))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 3, 0, k + 4 =>
    have hgt : 7 ≤ 3 + (0 + (k + 4)) := by rw [Nat.add_comm k 4, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (3 + (0 + (k + 4)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 3, 1, k + 3 =>
    have hgt : 7 ≤ 3 + (1 + (k + 3)) := by rw [Nat.add_comm k 3, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (3 + (1 + (k + 3)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 3, 2, k + 2 =>
    have hgt : 7 ≤ 3 + (2 + (k + 2)) := by rw [Nat.add_comm k 2, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (3 + (2 + (k + 2)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 3, 3, k + 1 =>
    have hgt : 7 ≤ 3 + (3 + (k + 1)) := by rw [Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (3 + (3 + (k + 1)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 3, k + 4, r =>
    have hgt : 7 ≤ 3 + ((k + 4) + r) := by rw [Nat.add_comm k 4, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_trans (Nat.le_add_right 7 k) (Nat.le_add_right _ r)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (3 + ((k + 4) + r))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 4, 0, k + 3 =>
    have hgt : 7 ≤ 4 + (0 + (k + 3)) := by rw [Nat.add_comm k 3, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (4 + (0 + (k + 3)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 4, 1, k + 2 =>
    have hgt : 7 ≤ 4 + (1 + (k + 2)) := by rw [Nat.add_comm k 2, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (4 + (1 + (k + 2)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 4, 2, k + 1 =>
    have hgt : 7 ≤ 4 + (2 + (k + 1)) := by rw [Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (4 + (2 + (k + 1)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 4, k + 3, r =>
    have hgt : 7 ≤ 4 + ((k + 3) + r) := by rw [Nat.add_comm k 3, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_trans (Nat.le_add_right 7 k) (Nat.le_add_right _ r)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (4 + ((k + 3) + r))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 5, 0, k + 2 =>
    have hgt : 7 ≤ 5 + (0 + (k + 2)) := by rw [Nat.add_comm k 2, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (5 + (0 + (k + 2)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 5, 1, k + 1 =>
    have hgt : 7 ≤ 5 + (1 + (k + 1)) := by rw [Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (5 + (1 + (k + 1)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 5, k + 2, r =>
    have hgt : 7 ≤ 5 + ((k + 2) + r) := by rw [Nat.add_comm k 2, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_trans (Nat.le_add_right 7 k) (Nat.le_add_right _ r)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (5 + ((k + 2) + r))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 6, 0, k + 1 =>
    have hgt : 7 ≤ 6 + (0 + (k + 1)) := by rw [Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_add_right 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (6 + (0 + (k + 1)))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 6, k + 1, r =>
    have hgt : 7 ≤ 6 + ((k + 1) + r) := by rw [Nat.add_comm k 1, ← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.le_trans (Nat.le_add_right 7 k) (Nat.le_add_right _ r)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (6 + ((k + 1) + r))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 0, k + 7, r =>
    have hgt : 7 ≤ 0 + ((k + 7) + r) := by rw [Nat.zero_add]; exact Nat.le_trans (Nat.le_add_left 7 k) (Nat.le_add_right _ r)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (0 + ((k + 7) + r))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | k + 7, q, r =>
    have hgt : 7 ≤ (k + 7) + (q + r) := Nat.le_trans (Nat.le_add_left 7 k) (Nat.le_add_right _ _)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg ((k + 7) + (q + r))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _

private def a1Hopf : ConnGradedF2HopfAlg where
  deg := a1Deg
  one := true
  mul := a1Mul
  mul_zero_left := a1_mul_zero_left
  mul_zero_right := a1_mul_zero_right
  mul_add_left := a1_mul_add_left
  mul_add_right := a1_mul_add_right
  mul_assoc := a1_mul_assoc
  one_mul := by
    intro p a
    match p, a with
    | 0, a => cases a <;> rfl
    | 1, a => cases a <;> rfl
    | 2, a => cases a <;> rfl
    | 3, (a1, a2) => cases a1 <;> cases a2 <;> rfl
    | 4, a => cases a <;> rfl
    | 5, a => cases a <;> rfl
    | 6, a => cases a <;> rfl
    | _ + 7, _ => rfl
  mul_one := by
    intro p a
    match p, a with
    | 0, a => cases a <;> rfl
    | 1, a => cases a <;> rfl
    | 2, a => cases a <;> rfl
    | 3, (a1, a2) => cases a1 <;> cases a2 <;> rfl
    | 4, a => cases a <;> rfl
    | 5, a => cases a <;> rfl
    | 6, a => cases a <;> rfl
    | _ + 7, _ => rfl
  counit := a1Counit
  counit_one := rfl
  counit_pos := by
    intro r hr a
    cases r with
    | zero => exact False.elim (Nat.lt_irrefl 0 hr)
    | succ _ => rfl
  counit_zero := by
    intro r
    cases r <;> rfl
  counit_add := by
    intro r a b
    cases r <;> rfl
  deg0_connected := by
    intro a
    cases a <;> rfl
  comul := a1Comul
  comul_counit_left := by
    intro r a
    match r, a with
    | 0, a => cases a <;> rfl
    | 1, a => cases a <;> rfl
    | 2, a => cases a <;> rfl
    | 3, (a1, a2) => cases a1 <;> cases a2 <;> rfl
    | 4, a => cases a <;> rfl
    | 5, a => cases a <;> rfl
    | 6, a => cases a <;> rfl
    | _ + 7, _ => rfl
  comul_counit_right := by
    intro r a
    match r, a with
    | 0, a => cases a <;> rfl
    | 1, a => cases a <;> rfl
    | 2, a => cases a <;> rfl
    | 3, (a1, a2) => cases a1 <;> cases a2 <;> rfl
    | 4, a => cases a <;> rfl
    | 5, a => cases a <;> rfl
    | 6, a => cases a <;> rfl
    | _ + 7, _ => rfl
  comul_coassoc := by
    intro r V F x
    match r, x with
    | 0, x => exact a1_coassoc_0 V F x
    | 1, x => exact a1_coassoc_1 V F x
    | 2, x => exact a1_coassoc_2 V F x
    | 3, x => exact a1_coassoc_3 V F x
    | 4, x => exact a1_coassoc_4 V F x
    | 5, x => exact a1_coassoc_5 V F x
    | 6, x => exact a1_coassoc_6 V F x
    | _ + 7, _ => rfl
  chi := a1Chi
  chi_zero := by
    intro r
    match r with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | _ + 7 => rfl
  chi_add := by
    intro r a b
    match r, a, b with
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | 2, _, _ => rfl
    | 3, (_, _), (_, _) => rfl
    | 4, _, _ => rfl
    | 5, _, _ => rfl
    | 6, _, _ => rfl
    | _ + 7, _, _ => rfl
  chi_one := rfl
  chi_right := by
    intro r hr a
    match r, a with
    | 0, _ => exact False.elim (Nat.lt_irrefl 0 hr)
    | 1, a => cases a <;> rfl
    | 2, a => cases a <;> rfl
    | 3, (a1, a2) => cases a1 <;> cases a2 <;> rfl
    | 4, a => cases a <;> rfl
    | 5, a => cases a <;> rfl
    | 6, a => cases a <;> rfl
    | _ + 7, _ => rfl
  chi_left := by
    intro r hr a
    match r, a with
    | 0, _ => exact False.elim (Nat.lt_irrefl 0 hr)
    | 1, a => cases a <;> rfl
    | 2, a => cases a <;> rfl
    | 3, (a1, a2) => cases a1 <;> cases a2 <;> rfl
    | 4, a => cases a <;> rfl
    | 5, a => cases a <;> rfl
    | 6, a => cases a <;> rfl
    | _ + 7, _ => rfl

-- ============================================================================
-- Section 7: H*(RP^6; F_2) and H_*(RP^6; F_2) Pairing over A(1)
-- ============================================================================

private def rp6Vec : Int → F2Vec
  | Int.ofNat 0 => boolF2Vec
  | Int.ofNat 1 => boolF2Vec
  | Int.ofNat 2 => boolF2Vec
  | Int.ofNat 3 => boolF2Vec
  | Int.ofNat 4 => boolF2Vec
  | Int.ofNat 5 => boolF2Vec
  | Int.ofNat 6 => boolF2Vec
  | _ => unitF2Vec

private def rp6Read : ∀ (n : Int), (rp6Vec n).Carrier → Bool
  | Int.ofNat 0, u => u
  | Int.ofNat 1, u => u
  | Int.ofNat 2, u => u
  | Int.ofNat 3, u => u
  | Int.ofNat 4, u => u
  | Int.ofNat 5, u => u
  | Int.ofNat 6, u => u
  | _, _ => false

private def rp6Write : ∀ (n : Int), Bool → (rp6Vec n).Carrier
  | Int.ofNat 0, b => b
  | Int.ofNat 1, b => b
  | Int.ofNat 2, b => b
  | Int.ofNat 3, b => b
  | Int.ofNat 4, b => b
  | Int.ofNat 5, b => b
  | Int.ofNat 6, b => b
  | n, _ => (rp6Vec n).zero

private theorem rp6Read_zero (n : Int) : rp6Read n (rp6Vec n).zero = false := by
  cases n with
  | ofNat k =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => rfl
  | negSucc _ => rfl

private theorem rp6Read_add (n : Int) (u1 u2 : (rp6Vec n).Carrier) :
    rp6Read n ((rp6Vec n).add u1 u2) = xor (rp6Read n u1) (rp6Read n u2) := by
  cases n with
  | ofNat k =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => rfl
  | negSucc _ => rfl

private theorem rp6Write_false (n : Int) : rp6Write n false = (rp6Vec n).zero := by
  cases n with
  | ofNat k =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => rfl
  | negSucc _ => rfl

private theorem rp6Write_xor (n : Int) (b1 b2 : Bool) :
    rp6Write n (xor b1 b2) = (rp6Vec n).add (rp6Write n b1) (rp6Write n b2) := by
  cases n with
  | ofNat k =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => rfl
  | negSucc _ => rfl

private theorem rp6Read_rp6Write (n : Int) (b : Bool) :
    rp6Read n (rp6Write n b) =
    match n with
    | Int.ofNat k => if k ≤ 6 then b else false
    | Int.negSucc _ => false := by
  cases n with
  | ofNat k =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => rfl
  | negSucc _ => rfl

private theorem rp6Write_castInt {m n : Int} (h : m = n) (b : Bool) :
    castInt rp6Vec h (rp6Write m b) = rp6Write n b := by
  cases h; rfl

-- Action of A(1) on H*(RP^6; F_2): scalar coefficient of a(t^m) in degree m + r
private def a1CoCoeff : ∀ {r : Nat}, (a1Deg r).Carrier → Nat → Bool
  | 0, a, m => a && decide (m ≤ 6)
  | 1, a, m => a && decide (m ≤ 5) && decide (m % 2 == 1)
  | 2, a, m => a && decide (m ≤ 4) && decide ((m * (m - 1) / 2) % 2 == 1)
  | 3, (a1, a2), m =>
      xor
        (a1 && decide (m ≤ 3) && decide ((m * (m - 1) / 2) % 2 == 1) && decide ((m + 2) % 2 == 1))
        (a2 && decide (m ≤ 3) && decide (m % 2 == 1) && decide (((m + 1) * m / 2) % 2 == 1))
  | 4, a, m =>
      a && decide (m ≤ 2) && decide ((m * (m - 1) / 2) % 2 == 1) && decide (((m + 2) * (m + 1) / 2) % 2 == 1)
  | 5, a, m =>
      a && decide (m ≤ 1) && decide ((m * (m - 1) / 2) % 2 == 1) && decide ((m + 2) % 2 == 1) && decide (((m + 3) * (m + 2) / 2) % 2 == 1)
  | 6, a, m =>
      a && decide (m == 0) && decide ((m * (m - 1) / 2) % 2 == 1)
  | _ + 7, _, _ => false

private def rp6CoAct {r : Nat} {n : Int} (a : (a1Deg r).Carrier) (u : (rp6Vec n).Carrier) :
    (rp6Vec (n + (r : Int))).Carrier :=
  match n, u with
  | Int.ofNat m, u => rp6Write (Int.ofNat m + (r : Int)) (a1CoCoeff a m && rp6Read (Int.ofNat m) u)
  | Int.negSucc k, _ => (rp6Vec (Int.negSucc k + (r : Int))).zero

private def rp6HomAct {r : Nat} {n : Int} (a : (a1Deg r).Carrier) (x : (rp6Vec n).Carrier) :
    (rp6Vec (n - (r : Int))).Carrier :=
  match n, x with
  | Int.ofNat m, x =>
      if r ≤ m then
        rp6Write (Int.ofNat m - (r : Int)) (a1CoCoeff (a1Chi r a) (m - r) && rp6Read (Int.ofNat m) x)
      else (rp6Vec (Int.ofNat m - (r : Int))).zero
  | Int.negSucc k, _ => (rp6Vec (Int.negSucc k - (r : Int))).zero

private def rp6Kron {n : Int} (u : (rp6Vec n).Carrier) (x : (rp6Vec n).Carrier) : Bool :=
  rp6Read n u && rp6Read n x

private theorem a1CoCoeff_zero (r m : Nat) : a1CoCoeff (r := r) (a1Deg r).zero m = false := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

private theorem a1CoCoeff_add (r : Nat) (a1 a2 : (a1Deg r).Carrier) (m : Nat) :
    a1CoCoeff ((a1Deg r).add a1 a2) m = xor (a1CoCoeff a1 m) (a1CoCoeff a2 m) := by
  match r, a1, a2 with
  | 0, a1, a2 => dsimp only [a1CoCoeff, a1Deg, boolF2Vec]; cases a1 <;> cases a2 <;> cases decide (m ≤ 6) <;> rfl
  | 1, a1, a2 => dsimp only [a1CoCoeff, a1Deg, boolF2Vec]; cases a1 <;> cases a2 <;> cases decide (m ≤ 5) <;> cases decide (m % 2 == 1) <;> rfl
  | 2, a1, a2 => dsimp only [a1CoCoeff, a1Deg, boolF2Vec]; cases a1 <;> cases a2 <;> cases decide (m ≤ 4) <;> cases decide ((m * (m - 1) / 2) % 2 == 1) <;> rfl
  | 3, (x1, x2), (y1, y2) =>
    dsimp only [a1CoCoeff, a1Deg, boolF2Vec, prodF2Vec]
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
      cases decide (m ≤ 3) <;> cases decide ((m * (m - 1) / 2) % 2 == 1) <;>
      cases decide ((m + 2) % 2 == 1) <;> cases decide (m % 2 == 1) <;>
      cases decide (((m + 1) * m / 2) % 2 == 1) <;> rfl
  | 4, a1, a2 =>
    dsimp only [a1CoCoeff, a1Deg, boolF2Vec]
    cases a1 <;> cases a2 <;> cases decide (m ≤ 2) <;>
      cases decide ((m * (m - 1) / 2) % 2 == 1) <;> cases decide (((m + 2) * (m + 1) / 2) % 2 == 1) <;> rfl
  | 5, a1, a2 =>
    dsimp only [a1CoCoeff, a1Deg, boolF2Vec]
    cases a1 <;> cases a2 <;> cases decide (m ≤ 1) <;>
      cases decide ((m * (m - 1) / 2) % 2 == 1) <;> cases decide ((m + 2) % 2 == 1) <;>
      cases decide (((m + 3) * (m + 2) / 2) % 2 == 1) <;> rfl
  | 6, a1, a2 =>
    dsimp only [a1CoCoeff, a1Deg, boolF2Vec]
    cases a1 <;> cases a2 <;> cases decide (m == 0) <;> cases decide ((m * (m - 1) / 2) % 2 == 1) <;> rfl
  | _ + 7, _, _ => rfl

private theorem a1CoCoeff_gt6 (r m : Nat) (a : (a1Deg r).Carrier) (hm : 7 ≤ m) :
    a1CoCoeff a m = false := by
  have ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  rw [hk]
  match r, a with
  | 0, a =>
    have h : decide (k + 7 ≤ 6) = false := decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 k)))
    change (a && decide (k + 7 ≤ 6)) = false
    rw [h]; cases a <;> rfl
  | 1, a =>
    have h : decide (k + 7 ≤ 5) = false := decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 k)))
    change (a && decide (k + 7 ≤ 5) && _) = false
    rw [h]; cases a <;> rfl
  | 2, a =>
    have h : decide (k + 7 ≤ 4) = false := decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 k)))
    change (a && decide (k + 7 ≤ 4) && _) = false
    rw [h]; cases a <;> rfl
  | 3, (a1, a2) =>
    have h : decide (k + 7 ≤ 3) = false := decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 k)))
    change xor (a1 && decide (k + 7 ≤ 3) && _ && _) (a2 && decide (k + 7 ≤ 3) && _ && _) = false
    rw [h]; cases a1 <;> cases a2 <;> rfl
  | 4, a =>
    have h : decide (k + 7 ≤ 2) = false := decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 k)))
    change (a && decide (k + 7 ≤ 2) && _ && _) = false
    rw [h]; cases a <;> rfl
  | 5, a =>
    have h : decide (k + 7 ≤ 1) = false := decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 k)))
    change (a && decide (k + 7 ≤ 1) && _ && _ && _) = false
    rw [h]; cases a <;> rfl
  | 6, a =>
    have h : decide (k + 7 == 0) = false := rfl
    change (a && decide (k + 7 == 0) && _) = false
    rw [h]; cases a <;> rfl
  | _ + 7, _ => rfl

private theorem a1CoCoeff_mul_finite (p q m : Nat) (hp : p ≤ 6) (hq : q ≤ 6) (hm : m ≤ 6)
    (a : (a1Deg p).Carrier) (b : (a1Deg q).Carrier) :
    (a1CoCoeff a (m + q) && a1CoCoeff b m) = a1CoCoeff (a1Mul a b) m := by
  match p, q, m with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 0, 4 | 0, 0, 5 | 0, 0, 6 => cases a <;> cases b <;> rfl
  | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3 | 0, 1, 4 | 0, 1, 5 | 0, 1, 6 => cases a <;> cases b <;> rfl
  | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, 3 | 0, 2, 4 | 0, 2, 5 | 0, 2, 6 => cases a <;> cases b <;> rfl
  | 0, 3, 0 | 0, 3, 1 | 0, 3, 2 | 0, 3, 3 | 0, 3, 4 | 0, 3, 5 | 0, 3, 6 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 0, 4, 0 | 0, 4, 1 | 0, 4, 2 | 0, 4, 3 | 0, 4, 4 | 0, 4, 5 | 0, 4, 6 => cases a <;> cases b <;> rfl
  | 0, 5, 0 | 0, 5, 1 | 0, 5, 2 | 0, 5, 3 | 0, 5, 4 | 0, 5, 5 | 0, 5, 6 => cases a <;> cases b <;> rfl
  | 0, 6, 0 | 0, 6, 1 | 0, 6, 2 | 0, 6, 3 | 0, 6, 4 | 0, 6, 5 | 0, 6, 6 => cases a <;> cases b <;> rfl
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 0, 4 | 1, 0, 5 | 1, 0, 6 => cases a <;> cases b <;> rfl
  | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3 | 1, 1, 4 | 1, 1, 5 | 1, 1, 6 => cases a <;> cases b <;> rfl
  | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 | 1, 2, 3 | 1, 2, 4 | 1, 2, 5 | 1, 2, 6 => cases a <;> cases b <;> rfl
  | 1, 3, 0 | 1, 3, 1 | 1, 3, 2 | 1, 3, 3 | 1, 3, 4 | 1, 3, 5 | 1, 3, 6 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 1, 4, 0 | 1, 4, 1 | 1, 4, 2 | 1, 4, 3 | 1, 4, 4 | 1, 4, 5 | 1, 4, 6 => cases a <;> cases b <;> rfl
  | 1, 5, 0 | 1, 5, 1 | 1, 5, 2 | 1, 5, 3 | 1, 5, 4 | 1, 5, 5 | 1, 5, 6 => cases a <;> cases b <;> rfl
  | 1, 6, 0 | 1, 6, 1 | 1, 6, 2 | 1, 6, 3 | 1, 6, 4 | 1, 6, 5 | 1, 6, 6 => cases a <;> cases b <;> rfl
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 0, 3 | 2, 0, 4 | 2, 0, 5 | 2, 0, 6 => cases a <;> cases b <;> rfl
  | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 1, 3 | 2, 1, 4 | 2, 1, 5 | 2, 1, 6 => cases a <;> cases b <;> rfl
  | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 | 2, 2, 3 | 2, 2, 4 | 2, 2, 5 | 2, 2, 6 => cases a <;> cases b <;> rfl
  | 2, 3, 0 | 2, 3, 1 | 2, 3, 2 | 2, 3, 3 | 2, 3, 4 | 2, 3, 5 | 2, 3, 6 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 2, 4, 0 | 2, 4, 1 | 2, 4, 2 | 2, 4, 3 | 2, 4, 4 | 2, 4, 5 | 2, 4, 6 => cases a <;> cases b <;> rfl
  | 2, 5, 0 | 2, 5, 1 | 2, 5, 2 | 2, 5, 3 | 2, 5, 4 | 2, 5, 5 | 2, 5, 6 => cases a <;> cases b <;> rfl
  | 2, 6, 0 | 2, 6, 1 | 2, 6, 2 | 2, 6, 3 | 2, 6, 4 | 2, 6, 5 | 2, 6, 6 => cases a <;> cases b <;> rfl
  | 3, 0, 0 | 3, 0, 1 | 3, 0, 2 | 3, 0, 3 | 3, 0, 4 | 3, 0, 5 | 3, 0, 6 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 1, 0 | 3, 1, 1 | 3, 1, 2 | 3, 1, 3 | 3, 1, 4 | 3, 1, 5 | 3, 1, 6 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 2, 0 | 3, 2, 1 | 3, 2, 2 | 3, 2, 3 | 3, 2, 4 | 3, 2, 5 | 3, 2, 6 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 3, 0 | 3, 3, 1 | 3, 3, 2 | 3, 3, 3 | 3, 3, 4 | 3, 3, 5 | 3, 3, 6 => rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 3, 4, 0 | 3, 4, 1 | 3, 4, 2 | 3, 4, 3 | 3, 4, 4 | 3, 4, 5 | 3, 4, 6 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 5, 0 | 3, 5, 1 | 3, 5, 2 | 3, 5, 3 | 3, 5, 4 | 3, 5, 5 | 3, 5, 6 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 6, 0 | 3, 6, 1 | 3, 6, 2 | 3, 6, 3 | 3, 6, 4 | 3, 6, 5 | 3, 6, 6 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 4, 0, 0 | 4, 0, 1 | 4, 0, 2 | 4, 0, 3 | 4, 0, 4 | 4, 0, 5 | 4, 0, 6 => cases a <;> cases b <;> rfl
  | 4, 1, 0 | 4, 1, 1 | 4, 1, 2 | 4, 1, 3 | 4, 1, 4 | 4, 1, 5 | 4, 1, 6 => cases a <;> cases b <;> rfl
  | 4, 2, 0 | 4, 2, 1 | 4, 2, 2 | 4, 2, 3 | 4, 2, 4 | 4, 2, 5 | 4, 2, 6 => cases a <;> cases b <;> rfl
  | 4, 3, 0 | 4, 3, 1 | 4, 3, 2 | 4, 3, 3 | 4, 3, 4 | 4, 3, 5 | 4, 3, 6 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 4, 4, 0 | 4, 4, 1 | 4, 4, 2 | 4, 4, 3 | 4, 4, 4 | 4, 4, 5 | 4, 4, 6 => cases a <;> cases b <;> rfl
  | 4, 5, 0 | 4, 5, 1 | 4, 5, 2 | 4, 5, 3 | 4, 5, 4 | 4, 5, 5 | 4, 5, 6 => cases a <;> cases b <;> rfl
  | 4, 6, 0 | 4, 6, 1 | 4, 6, 2 | 4, 6, 3 | 4, 6, 4 | 4, 6, 5 | 4, 6, 6 => cases a <;> cases b <;> rfl
  | 5, 0, 0 | 5, 0, 1 | 5, 0, 2 | 5, 0, 3 | 5, 0, 4 | 5, 0, 5 | 5, 0, 6 => cases a <;> cases b <;> rfl
  | 5, 1, 0 | 5, 1, 1 | 5, 1, 2 | 5, 1, 3 | 5, 1, 4 | 5, 1, 5 | 5, 1, 6 => cases a <;> cases b <;> rfl
  | 5, 2, 0 | 5, 2, 1 | 5, 2, 2 | 5, 2, 3 | 5, 2, 4 | 5, 2, 5 | 5, 2, 6 => cases a <;> cases b <;> rfl
  | 5, 3, 0 | 5, 3, 1 | 5, 3, 2 | 5, 3, 3 | 5, 3, 4 | 5, 3, 5 | 5, 3, 6 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 5, 4, 0 | 5, 4, 1 | 5, 4, 2 | 5, 4, 3 | 5, 4, 4 | 5, 4, 5 | 5, 4, 6 => cases a <;> cases b <;> rfl
  | 5, 5, 0 | 5, 5, 1 | 5, 5, 2 | 5, 5, 3 | 5, 5, 4 | 5, 5, 5 | 5, 5, 6 => cases a <;> cases b <;> rfl
  | 5, 6, 0 | 5, 6, 1 | 5, 6, 2 | 5, 6, 3 | 5, 6, 4 | 5, 6, 5 | 5, 6, 6 => cases a <;> cases b <;> rfl
  | 6, 0, 0 | 6, 0, 1 | 6, 0, 2 | 6, 0, 3 | 6, 0, 4 | 6, 0, 5 | 6, 0, 6 => cases a <;> cases b <;> rfl
  | 6, 1, 0 | 6, 1, 1 | 6, 1, 2 | 6, 1, 3 | 6, 1, 4 | 6, 1, 5 | 6, 1, 6 => cases a <;> cases b <;> rfl
  | 6, 2, 0 | 6, 2, 1 | 6, 2, 2 | 6, 2, 3 | 6, 2, 4 | 6, 2, 5 | 6, 2, 6 => cases a <;> cases b <;> rfl
  | 6, 3, 0 | 6, 3, 1 | 6, 3, 2 | 6, 3, 3 | 6, 3, 4 | 6, 3, 5 | 6, 3, 6 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 6, 4, 0 | 6, 4, 1 | 6, 4, 2 | 6, 4, 3 | 6, 4, 4 | 6, 4, 5 | 6, 4, 6 => cases a <;> cases b <;> rfl
  | 6, 5, 0 | 6, 5, 1 | 6, 5, 2 | 6, 5, 3 | 6, 5, 4 | 6, 5, 5 | 6, 5, 6 => cases a <;> cases b <;> rfl
  | 6, 6, 0 | 6, 6, 1 | 6, 6, 2 | 6, 6, 3 | 6, 6, 4 | 6, 6, 5 | 6, 6, 6 => cases a <;> cases b <;> rfl
  | _ + 7, _, _ => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hp)
  | _, _ + 7, _ => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hq)
  | _, _, _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)

private theorem a1CoCoeff_deg_gt6 {r : Nat} (h : 7 ≤ r) (a : (a1Deg r).Carrier) (m : Nat) :
    a1CoCoeff a m = false := by
  have ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h
  subst hk; rfl

private theorem rp6Read_gt6 {m : Nat} (h : 7 ≤ m) (x : (rp6Vec (Int.ofNat m)).Carrier) :
    rp6Read (Int.ofNat m) x = false := by
  have ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h
  subst hk; rfl

private theorem a1CoCoeff_mul (p q m : Nat) (a : (a1Deg p).Carrier) (b : (a1Deg q).Carrier) :
    (a1CoCoeff a (m + q) && a1CoCoeff b m) = a1CoCoeff (a1Mul a b) m := by
  cases hp : decide (p ≤ 6)
  · have hgt : 7 ≤ p := Nat.lt_of_not_ge (of_decide_eq_false hp)
    have hgt2 : 7 ≤ p + q := Nat.le_trans hgt (Nat.le_add_right p q)
    rw [a1CoCoeff_deg_gt6 hgt a (m + q), a1CoCoeff_deg_gt6 hgt2 (a1Mul a b) m, Bool.false_and]
  · cases hq : decide (q ≤ 6)
    · have hgt : 7 ≤ q := Nat.lt_of_not_ge (of_decide_eq_false hq)
      have hgt2 : 7 ≤ p + q := Nat.le_trans hgt (Nat.le_add_left q p)
      rw [a1CoCoeff_deg_gt6 hgt b m, a1CoCoeff_deg_gt6 hgt2 (a1Mul a b) m, Bool.and_false]
    · cases hm : decide (m ≤ 6)
      · have hgt : 7 ≤ m := Nat.lt_of_not_ge (of_decide_eq_false hm)
        rw [a1CoCoeff_gt6 q m b hgt, a1CoCoeff_gt6 (p + q) m (a1Mul a b) hgt, Bool.and_false]
      · exact a1CoCoeff_mul_finite p q m (of_decide_eq_true hp) (of_decide_eq_true hq) (of_decide_eq_true hm) a b

private theorem a1_chi_anti_mul (p q : Nat) (a : (a1Deg p).Carrier) (b : (a1Deg q).Carrier) :
    castDeg a1Deg (Nat.add_comm p q) (a1Chi (p + q) (a1Mul a b)) =
    a1Mul (a1Chi q b) (a1Chi p a) := by
  match p, q with
  | 0, 0 => cases a <;> cases b <;> rfl
  | 0, 1 => cases a <;> cases b <;> rfl
  | 0, 2 => cases a <;> cases b <;> rfl
  | 0, 3 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 0, 4 => cases a <;> cases b <;> rfl
  | 0, 5 => cases a <;> cases b <;> rfl
  | 0, 6 => cases a <;> cases b <;> rfl
  | 1, 0 => cases a <;> cases b <;> rfl
  | 1, 1 => cases a <;> cases b <;> rfl
  | 1, 2 => cases a <;> cases b <;> rfl
  | 1, 3 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 1, 4 => cases a <;> cases b <;> rfl
  | 1, 5 => cases a <;> cases b <;> rfl
  | 2, 0 => cases a <;> cases b <;> rfl
  | 2, 1 => cases a <;> cases b <;> rfl
  | 2, 2 => cases a <;> cases b <;> rfl
  | 2, 3 => rcases b with ⟨b1, b2⟩; cases a <;> cases b1 <;> cases b2 <;> rfl
  | 2, 4 => cases a <;> cases b <;> rfl
  | 3, 0 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 1 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 2 => rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases b <;> rfl
  | 3, 3 => rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 4, 0 => cases a <;> cases b <;> rfl
  | 4, 1 => cases a <;> cases b <;> rfl
  | 4, 2 => cases a <;> cases b <;> rfl
  | 5, 0 => cases a <;> cases b <;> rfl
  | 5, 1 => cases a <;> cases b <;> rfl
  | 6, 0 => cases a <;> cases b <;> rfl
  | 0, k + 7 =>
    have hgt : 7 ≤ (k + 7) + 0 := by rw [Nat.add_assoc]; exact Nat.le_add_left 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg ((k + 7) + 0)).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 1, k + 6 =>
    have hgt : 7 ≤ (k + 6) + 1 := by rw [Nat.add_assoc]; exact Nat.le_add_left 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg ((k + 6) + 1)).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 2, k + 5 =>
    have hgt : 7 ≤ (k + 5) + 2 := by rw [Nat.add_assoc]; exact Nat.le_add_left 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg ((k + 5) + 2)).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 3, k + 4 =>
    have hgt : 7 ≤ (k + 4) + 3 := by rw [Nat.add_assoc]; exact Nat.le_add_left 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg ((k + 4) + 3)).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 4, k + 3 =>
    have hgt : 7 ≤ (k + 3) + 4 := by rw [Nat.add_assoc]; exact Nat.le_add_left 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg ((k + 3) + 4)).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 5, k + 2 =>
    have hgt : 7 ≤ (k + 2) + 5 := by rw [Nat.add_assoc]; exact Nat.le_add_left 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg ((k + 2) + 5)).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | 6, k + 1 =>
    have hgt : 7 ≤ (k + 1) + 6 := by rw [Nat.add_assoc]; exact Nat.le_add_left 7 k
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg ((k + 1) + 6)).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _
  | k + 7, q =>
    have hgt : 7 ≤ q + (k + 7) := Nat.le_trans (Nat.le_add_left 7 k) (Nat.le_add_left _ q)
    have ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt; have hu : ∀ x y : (a1Deg (q + (k + 7))).Carrier, x = y := by rw [hm]; intro _ _; rfl
    exact hu _ _

private theorem rp6_cartan_coeff (r : Nat) (hr : 0 < r) (m : Nat) (hm : m ≤ 6)
    (theta : (a1Deg r).Carrier) :
    f2Sum ((a1Comul theta).map fun t =>
      if t.1.val ≤ m then
        if r ≤ m then
          a1CoCoeff t.2.2 (m - r) && a1CoCoeff (a1Chi t.1.val t.2.1) (m - t.1.val)
        else false
      else false) = false := by
  match r, theta with
  | 0, _ => exact False.elim (Nat.lt_irrefl 0 hr)
  | 1, theta =>
    cases theta
    · rfl
    · match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)
  | 2, theta =>
    cases theta
    · rfl
    · match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)
  | 3, (b1, b2) =>
    cases b1 <;> cases b2
    · rfl
    · match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)
    · match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)
    · match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)
  | 4, theta =>
    cases theta
    · rfl
    · match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)
  | 5, theta =>
    cases theta
    · rfl
    · match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)
  | 6, theta =>
    cases theta
    · rfl
    · match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 7 _)) hm)
  | _ + 7, _ => rfl

private theorem rp6_coAct_mul {p q : Nat} {n : Int}
    (a : (a1Deg p).Carrier) (b : (a1Deg q).Carrier) (u : (rp6Vec n).Carrier) :
    castInt rp6Vec (by rw [Int.add_assoc, Int.add_comm (q : Int) (p : Int), ← Int.natCast_add])
      (rp6CoAct a (rp6CoAct b u)) = rp6CoAct (a1Mul a b) u := by
  cases n with
  | negSucc _ =>
    change castInt rp6Vec _ (rp6CoAct a (rp6Vec _).zero) = (rp6Vec _).zero
    have hzero : ∀ {r : Nat} {k : Int} (c : (a1Deg r).Carrier),
        rp6CoAct c (rp6Vec k).zero = (rp6Vec (k + (r : Int))).zero := by
      intro r k c
      cases k with
      | ofNat m =>
        change rp6Write _ (a1CoCoeff c m && rp6Read (Int.ofNat m) (rp6Vec (Int.ofNat m)).zero) = _
        rw [rp6Read_zero, Bool.and_false, rp6Write_false]
      | negSucc _ => rfl
    rw [hzero, castInt_zero]
  | ofNat m =>
    change castInt rp6Vec _
      (rp6Write (Int.ofNat (m + q) + (p : Int))
        (a1CoCoeff a (m + q) && rp6Read (Int.ofNat (m + q)) (rp6Write (Int.ofNat (m + q)) (a1CoCoeff b m && rp6Read (Int.ofNat m) u)))) =
      rp6Write (Int.ofNat m + ((p + q : Nat) : Int)) (a1CoCoeff (a1Mul a b) m && rp6Read (Int.ofNat m) u)
    rw [rp6Write_castInt, rp6Read_rp6Write]
    dsimp only
    congr 1
    cases hmq : decide (m + q ≤ 6)
    · have hnot : ¬ (m + q ≤ 6) := of_decide_eq_false hmq
      rw [if_neg hnot, Bool.and_false]
      have hgt : 7 ≤ m + q := Nat.lt_of_not_ge hnot
      rw [← a1CoCoeff_mul, a1CoCoeff_gt6 p (m + q) a hgt, Bool.false_and, Bool.false_and]
    · have hok : m + q ≤ 6 := of_decide_eq_true hmq
      rw [if_pos hok, ← Bool.and_assoc, a1CoCoeff_mul]

private theorem rp6_homAct_mul {p q : Nat} {n : Int}
    (a : (a1Deg p).Carrier) (b : (a1Deg q).Carrier) (x : (rp6Vec n).Carrier) :
    castInt rp6Vec (by rw [Int.sub_sub, Int.add_comm (q : Int) (p : Int), ← Int.natCast_add])
      (rp6HomAct a (rp6HomAct b x)) = rp6HomAct (a1Mul a b) x := by
  have hzero : ∀ {r : Nat} {k : Int} (c : (a1Deg r).Carrier),
      rp6HomAct c (rp6Vec k).zero = (rp6Vec (k - (r : Int))).zero := by
    intro r k c
    cases k with
    | ofNat m =>
      change (if r ≤ m then rp6Write _ (a1CoCoeff (a1Chi r c) (m - r) && rp6Read (Int.ofNat m) (rp6Vec (Int.ofNat m)).zero) else (rp6Vec _).zero) = _
      cases hle : decide (r ≤ m)
      · rw [if_neg (of_decide_eq_false hle)]
      · rw [if_pos (of_decide_eq_true hle), rp6Read_zero, Bool.and_false, rp6Write_false]
    | negSucc _ => rfl
  cases n with
  | negSucc _ =>
    change castInt rp6Vec _ (rp6HomAct a (rp6Vec _).zero) = (rp6Vec _).zero
    rw [hzero, castInt_zero]
  | ofNat m =>
    cases hqm_d : decide (q ≤ m)
    · have hqm : ¬ (q ≤ m) := of_decide_eq_false hqm_d
      have hnotpq : ¬ (p + q ≤ m) := fun hle => hqm (Nat.le_trans (Nat.le_add_left q p) hle)
      change castInt rp6Vec _ (rp6HomAct a (if q ≤ m then _ else _)) = (if p + q ≤ m then _ else _)
      rw [if_neg hqm, if_neg hnotpq, hzero, castInt_zero]
    · have hqm : q ≤ m := of_decide_eq_true hqm_d
      have hsubq : Int.ofNat m - (q : Int) = Int.ofNat (m - q) := (Int.ofNat_sub hqm).symm
      cases hpm_d : decide (p ≤ m - q)
      · have hpm : ¬ (p ≤ m - q) := of_decide_eq_false hpm_d
        have hnotpq : ¬ (p + q ≤ m) := fun hle => hpm (Nat.le_sub_of_add_le hle)
        have heq1 : rp6HomAct b x =
            castInt rp6Vec hsubq.symm (rp6Write (Int.ofNat (m - q)) (a1CoCoeff (a1Chi q b) (m - q) && rp6Read (Int.ofNat m) x)) := by
          change (if q ≤ m then _ else _) = _
          rw [if_pos hqm, rp6Write_castInt]
        have hact_cast : ∀ {k1 k2 : Int} (hk : k1 = k2) (w : (rp6Vec k1).Carrier),
            rp6HomAct a (castInt rp6Vec hk w) =
            castInt rp6Vec (congrArg (fun z => z - (p : Int)) hk) (rp6HomAct a w) := by
          intro k1 k2 hk w; cases hk; rfl
        rw [heq1, hact_cast, castInt_trans]
        change castInt rp6Vec _ (if p ≤ m - q then _ else _) = (if p + q ≤ m then _ else _)
        rw [if_neg hpm, if_neg hnotpq, castInt_zero]
      · have hpm : p ≤ m - q := of_decide_eq_true hpm_d
        have hpqm : p + q ≤ m := by
          have := Nat.add_le_add_right hpm q
          rwa [Nat.sub_add_cancel hqm] at this
        have hsubpq : (m - q) - p = m - (p + q) := by rw [Nat.sub_sub, Nat.add_comm]
        have heq1 : rp6HomAct b x =
            castInt rp6Vec hsubq.symm (rp6Write (Int.ofNat (m - q)) (a1CoCoeff (a1Chi q b) (m - q) && rp6Read (Int.ofNat m) x)) := by
          change (if q ≤ m then _ else _) = _
          rw [if_pos hqm, rp6Write_castInt]
        have hact_cast : ∀ {k1 k2 : Int} (hk : k1 = k2) (w : (rp6Vec k1).Carrier),
            rp6HomAct a (castInt rp6Vec hk w) =
            castInt rp6Vec (congrArg (fun z => z - (p : Int)) hk) (rp6HomAct a w) := by
          intro k1 k2 hk w; cases hk; rfl
        rw [heq1, hact_cast, castInt_trans]
        change castInt rp6Vec _ (if p ≤ m - q then _ else _) = (if p + q ≤ m then _ else _)
        rw [if_pos hpm, if_pos hpqm, rp6Write_castInt, rp6Read_rp6Write]
        dsimp only
        congr 1
        cases hmq6_d : decide (m - q ≤ 6)
        · have hnot6 : ¬ (m - q ≤ 6) := of_decide_eq_false hmq6_d
          rw [if_neg hnot6, Bool.and_false]
          have hgt : 7 ≤ m := Nat.le_trans (Nat.lt_of_not_ge hnot6) (Nat.sub_le m q)
          have hread0 : rp6Read (Int.ofNat m) x = false := rp6Read_gt6 hgt x
          rw [hread0, Bool.and_false]
        · have hmq6 : m - q ≤ 6 := of_decide_eq_true hmq6_d
          rw [if_pos hmq6, ← Bool.and_assoc]
          have hadd : (m - q - p) + p = m - q := Nat.sub_add_cancel hpm
          have hcoeff : (a1CoCoeff (a1Chi p a) (m - q - p) && a1CoCoeff (a1Chi q b) (m - q)) =
              a1CoCoeff (a1Chi (p + q) (a1Mul a b)) (m - (p + q)) := by
            have h1 := a1CoCoeff_mul q p (m - q - p) (a1Chi q b) (a1Chi p a)
            rw [hadd, Bool.and_comm] at h1
            rw [h1, ← a1_chi_anti_mul p q a b, ← hsubpq]
            have hcast : ∀ {d1 d2 : Nat} (hd : d1 = d2) (v : (a1Deg d1).Carrier) (k : Nat),
                a1CoCoeff (castDeg a1Deg hd v) k = a1CoCoeff v k := by
              intro d1 d2 hd v k; cases hd; rfl
            exact hcast (Nat.add_comm p q) (a1Chi (p + q) (a1Mul a b)) (m - q - p)
          rw [hcoeff]

private def rp6Pairing : StableHF2Pairing a1Hopf where
  homol := rp6Vec
  cohom := rp6Vec
  coAct := rp6CoAct
  coAct_zero_left := by
    intro r n u
    cases n with
    | ofNat m =>
      change rp6Write _ (a1CoCoeff (a1Deg r).zero m && rp6Read (Int.ofNat m) u) = _
      rw [a1CoCoeff_zero, Bool.false_and, rp6Write_false]
    | negSucc _ => rfl
  coAct_zero_right := by
    intro r n a
    cases n with
    | ofNat m =>
      change rp6Write _ (a1CoCoeff a m && rp6Read (Int.ofNat m) (rp6Vec (Int.ofNat m)).zero) = _
      rw [rp6Read_zero, Bool.and_false, rp6Write_false]
    | negSucc _ => rfl
  coAct_add_left := by
    intro r n a1 a2 u
    dsimp only [a1Hopf] at a1 a2 ⊢
    cases n with
    | ofNat m =>
      change rp6Write _ (a1CoCoeff ((a1Deg r).add a1 a2) m && rp6Read (Int.ofNat m) u) =
        (rp6Vec _).add (rp6Write _ (a1CoCoeff a1 m && rp6Read (Int.ofNat m) u))
          (rp6Write _ (a1CoCoeff a2 m && rp6Read (Int.ofNat m) u))
      rw [a1CoCoeff_add, ← rp6Write_xor]
      congr 1
      cases a1CoCoeff a1 m <;> cases a1CoCoeff a2 m <;> cases rp6Read (Int.ofNat m) u <;> rfl
    | negSucc _ =>
      change (rp6Vec _).zero = (rp6Vec _).add (rp6Vec _).zero (rp6Vec _).zero
      rw [(rp6Vec _).zero_add]
  coAct_add_right := by
    intro r n a u1 u2
    cases n with
    | ofNat m =>
      change rp6Write _ (a1CoCoeff a m && rp6Read (Int.ofNat m) ((rp6Vec (Int.ofNat m)).add u1 u2)) =
        (rp6Vec _).add (rp6Write _ (a1CoCoeff a m && rp6Read (Int.ofNat m) u1))
          (rp6Write _ (a1CoCoeff a m && rp6Read (Int.ofNat m) u2))
      rw [rp6Read_add, ← rp6Write_xor]
      congr 1
      cases a1CoCoeff a m <;> cases rp6Read (Int.ofNat m) u1 <;> cases rp6Read (Int.ofNat m) u2 <;> rfl
    | negSucc _ =>
      change (rp6Vec _).zero = (rp6Vec _).add (rp6Vec _).zero (rp6Vec _).zero
      rw [(rp6Vec _).zero_add]
  coAct_one := by
    intro n u
    cases n with
    | ofNat m =>
      have hw : castInt rp6Vec (Int.add_zero (Int.ofNat m))
          (rp6Write (Int.ofNat m + (0 : Nat)) (a1CoCoeff (r := 0) (true : (a1Deg 0).Carrier) m && rp6Read (Int.ofNat m) u)) =
          rp6Write (Int.ofNat m) (a1CoCoeff (r := 0) (true : (a1Deg 0).Carrier) m && rp6Read (Int.ofNat m) u) :=
        rp6Write_castInt (Int.add_zero (Int.ofNat m)) _
      change castInt rp6Vec (Int.add_zero (Int.ofNat m))
        (rp6Write (Int.ofNat m + (0 : Nat)) (a1CoCoeff (r := 0) (true : (a1Deg 0).Carrier) m && rp6Read (Int.ofNat m) u)) = u
      rw [hw]
      match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => cases u <;> rfl
      | _ + 7 => rfl
    | negSucc _ => rfl
  coAct_mul := rp6_coAct_mul
  homAct := rp6HomAct
  homAct_zero_left := by
    intro r n x
    cases n with
    | ofNat m =>
      change (if r ≤ m then rp6Write _ (a1CoCoeff (a1Hopf.chi r (a1Hopf.deg r).zero) (m - r) && rp6Read (Int.ofNat m) x) else (rp6Vec _).zero) = _
      cases hle : decide (r ≤ m)
      · rw [if_neg (of_decide_eq_false hle)]
      · rw [if_pos (of_decide_eq_true hle), a1Hopf.chi_zero]
        dsimp only [a1Hopf]
        rw [a1CoCoeff_zero, Bool.false_and, rp6Write_false]
    | negSucc _ => rfl
  homAct_zero_right := by
    intro r n a
    cases n with
    | ofNat m =>
      change (if r ≤ m then rp6Write _ (a1CoCoeff (a1Chi r a) (m - r) && rp6Read (Int.ofNat m) (rp6Vec (Int.ofNat m)).zero) else (rp6Vec _).zero) = _
      cases hle : decide (r ≤ m)
      · rw [if_neg (of_decide_eq_false hle)]
      · rw [if_pos (of_decide_eq_true hle), rp6Read_zero, Bool.and_false, rp6Write_false]
    | negSucc _ => rfl
  homAct_add_left := by
    intro r n a1 a2 x
    cases n with
    | ofNat m =>
      change (if r ≤ m then rp6Write _ (a1CoCoeff (a1Hopf.chi r ((a1Hopf.deg r).add a1 a2)) (m - r) && rp6Read (Int.ofNat m) x) else (rp6Vec _).zero) =
        (rp6Vec _).add
          (if r ≤ m then rp6Write _ (a1CoCoeff (a1Hopf.chi r a1) (m - r) && rp6Read (Int.ofNat m) x) else (rp6Vec _).zero)
          (if r ≤ m then rp6Write _ (a1CoCoeff (a1Hopf.chi r a2) (m - r) && rp6Read (Int.ofNat m) x) else (rp6Vec _).zero)
      cases hle : decide (r ≤ m)
      · have hnot := of_decide_eq_false hle
        rw [if_neg hnot, if_neg hnot, if_neg hnot, (rp6Vec _).zero_add]
      · have hok := of_decide_eq_true hle
        rw [if_pos hok, if_pos hok, if_pos hok, a1Hopf.chi_add]
        dsimp only [a1Hopf] at a1 a2 ⊢
        rw [a1CoCoeff_add, ← rp6Write_xor]
        congr 1
        cases a1CoCoeff (a1Chi r a1) (m - r) <;> cases a1CoCoeff (a1Chi r a2) (m - r) <;> cases rp6Read (Int.ofNat m) x <;> rfl
    | negSucc _ =>
      change (rp6Vec _).zero = (rp6Vec _).add (rp6Vec _).zero (rp6Vec _).zero
      rw [(rp6Vec _).zero_add]
  homAct_add_right := by
    intro r n a x1 x2
    cases n with
    | ofNat m =>
      change (if r ≤ m then rp6Write _ (a1CoCoeff (a1Chi r a) (m - r) && rp6Read (Int.ofNat m) ((rp6Vec (Int.ofNat m)).add x1 x2)) else (rp6Vec _).zero) =
        (rp6Vec _).add
          (if r ≤ m then rp6Write _ (a1CoCoeff (a1Chi r a) (m - r) && rp6Read (Int.ofNat m) x1) else (rp6Vec _).zero)
          (if r ≤ m then rp6Write _ (a1CoCoeff (a1Chi r a) (m - r) && rp6Read (Int.ofNat m) x2) else (rp6Vec _).zero)
      cases hle : decide (r ≤ m)
      · have hnot := of_decide_eq_false hle
        rw [if_neg hnot, if_neg hnot, if_neg hnot, (rp6Vec _).zero_add]
      · have hok := of_decide_eq_true hle
        rw [if_pos hok, if_pos hok, if_pos hok, rp6Read_add, ← rp6Write_xor]
        congr 1
        cases a1CoCoeff (a1Chi r a) (m - r) <;> cases rp6Read (Int.ofNat m) x1 <;> cases rp6Read (Int.ofNat m) x2 <;> rfl
    | negSucc _ =>
      change (rp6Vec _).zero = (rp6Vec _).add (rp6Vec _).zero (rp6Vec _).zero
      rw [(rp6Vec _).zero_add]
  homAct_one := by
    intro n x
    cases n with
    | ofNat m =>
      match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => cases x <;> rfl
      | _ + 7 => rfl
    | negSucc _ => rfl
  homAct_mul := rp6_homAct_mul
  kron := rp6Kron
  kron_zero_left := by
    intro n x
    change (rp6Read n (rp6Vec n).zero && rp6Read n x) = false
    rw [rp6Read_zero, Bool.false_and]
  kron_zero_right := by
    intro n u
    change (rp6Read n u && rp6Read n (rp6Vec n).zero) = false
    rw [rp6Read_zero, Bool.and_false]
  kron_add_left := by
    intro n u1 u2 x
    change (rp6Read n ((rp6Vec n).add u1 u2) && rp6Read n x) =
      xor (rp6Read n u1 && rp6Read n x) (rp6Read n u2 && rp6Read n x)
    rw [rp6Read_add]
    cases rp6Read n u1 <;> cases rp6Read n u2 <;> cases rp6Read n x <;> rfl
  kron_add_right := by
    intro n u x1 x2
    change (rp6Read n u && rp6Read n ((rp6Vec n).add x1 x2)) =
      xor (rp6Read n u && rp6Read n x1) (rp6Read n u && rp6Read n x2)
    rw [rp6Read_add]
    cases rp6Read n u <;> cases rp6Read n x1 <;> cases rp6Read n x2 <;> rfl
  kron_nondeg := by
    intro n x h
    cases n with
    | ofNat m =>
      match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
        have h1 := h true
        cases x
        · rfl
        · exact False.elim (Bool.noConfusion h1)
      | _ + 7 => rfl
    | negSucc _ => rfl
  cartan_vanish := by
    intro r hr n theta u x
    dsimp only [a1Hopf] at theta ⊢
    cases n with
    | negSucc _ =>
      have hmap :
          ((a1Comul theta).map fun t =>
            rp6Kron (castInt rp6Vec
              (by
                have hle : t.1.val ≤ r := Nat.lt_succ_iff.mp t.1.isLt
                have hsub : ((r - t.1.val : Nat) : Int) = (r : Int) - (t.1.val : Int) := Int.ofNat_sub hle
                rw [hsub, ← Int.add_sub_assoc, Int.sub_add_cancel])
              (rp6CoAct t.2.2 u)) (rp6HomAct t.2.1 x)) =
          ((a1Comul theta).map fun _ => false) := by
        apply List.map_congr_left
        intro t _
        change (rp6Read _ _ && rp6Read _ (rp6Vec _).zero) = false
        rw [rp6Read_zero, Bool.and_false]
      rw [hmap, f2Sum_map_zero]
    | ofNat m =>
      cases hm6_d : decide (m ≤ 6)
      · have hgt : 7 ≤ m := Nat.lt_of_not_ge (of_decide_eq_false hm6_d)
        have hread0 : rp6Read (Int.ofNat m) x = false := rp6Read_gt6 hgt x
        have hmap :
            ((a1Comul theta).map fun t =>
              rp6Kron (castInt rp6Vec
                (by
                  have hle : t.1.val ≤ r := Nat.lt_succ_iff.mp t.1.isLt
                  have hsub : ((r - t.1.val : Nat) : Int) = (r : Int) - (t.1.val : Int) := Int.ofNat_sub hle
                  rw [hsub, ← Int.add_sub_assoc, Int.sub_add_cancel])
                (rp6CoAct t.2.2 u)) (rp6HomAct t.2.1 x)) =
            ((a1Comul theta).map fun _ => false) := by
          apply List.map_congr_left
          intro t _
          change (rp6Read _ _ && rp6Read _ (if t.1.val ≤ m then rp6Write _ (_ && rp6Read (Int.ofNat m) x) else (rp6Vec _).zero)) = false
          rw [hread0, Bool.and_false]
          cases htm_d : decide (t.1.val ≤ m)
          · rw [if_neg (of_decide_eq_false htm_d), rp6Read_zero, Bool.and_false]
          · rw [if_pos (of_decide_eq_true htm_d), rp6Write_false, rp6Read_zero, Bool.and_false]
        rw [hmap, f2Sum_map_zero]
      · have hm6 : m ≤ 6 := of_decide_eq_true hm6_d
        cases hrm_d : decide (r ≤ m)
        · have hrm : ¬ (r ≤ m) := of_decide_eq_false hrm_d
          have hneg : ∃ k : Nat, Int.ofNat m - (r : Int) = Int.negSucc k := by
            have hlt : m < r := Nat.lt_of_not_ge hrm
            refine ⟨r - m - 1, ?_⟩
            have h1 : m + (r - m) = r := Nat.add_sub_of_le (Nat.le_of_lt hlt)
            have h2 : r - m = (r - m - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)).symm
            change (m : Int) - (r : Int) = -(((r - m - 1) + 1 : Nat) : Int)
            rw [← h2, ← h1, Int.natCast_add, ← Int.sub_sub, Int.sub_self, Int.zero_sub, Nat.add_sub_cancel_left]
          rcases hneg with ⟨k, hk⟩
          have hco_cast : ∀ {k1 k2 : Int} (h : k1 = k2) {s : Nat} (c : (a1Deg s).Carrier) (w : (rp6Vec k1).Carrier),
              rp6CoAct c (castInt rp6Vec h w) =
              castInt rp6Vec (congrArg (fun z => z + (s : Int)) h) (rp6CoAct c w) := by
            intro k1 k2 h s c w; cases h; rfl
          have hmap :
              ((a1Comul theta).map fun t =>
                rp6Kron (castInt rp6Vec
                  (by
                    have hle : t.1.val ≤ r := Nat.lt_succ_iff.mp t.1.isLt
                    have hsub : ((r - t.1.val : Nat) : Int) = (r : Int) - (t.1.val : Int) := Int.ofNat_sub hle
                    rw [hsub, ← Int.add_sub_assoc, Int.sub_add_cancel])
                  (rp6CoAct t.2.2 u)) (rp6HomAct t.2.1 x)) =
              ((a1Comul theta).map fun _ => false) := by
            apply List.map_congr_left
            intro t _
            have hu' : u = castInt rp6Vec hk.symm (castInt rp6Vec hk u) := by
              rw [castInt_trans, castInt_rfl]
            rw [hu', hco_cast, castInt_trans]
            change (rp6Read _ (castInt rp6Vec _ (rp6Vec _).zero) && _) = false
            rw [castInt_zero, rp6Read_zero, Bool.false_and]
          rw [hmap, f2Sum_map_zero]
        · have hrm : r ≤ m := of_decide_eq_true hrm_d
          have hsubr : Int.ofNat m - (r : Int) = Int.ofNat (m - r) := (Int.ofNat_sub hrm).symm
          have hco_cast : ∀ {k1 k2 : Int} (hk : k1 = k2) {s : Nat} (c : (a1Deg s).Carrier) (w : (rp6Vec k1).Carrier),
              rp6CoAct c (castInt rp6Vec hk w) =
              castInt rp6Vec (congrArg (fun z => z + (s : Int)) hk) (rp6CoAct c w) := by
            intro k1 k2 hk s c w; cases hk; rfl
          have hmap :
              ((a1Comul theta).map fun t =>
                rp6Kron (castInt rp6Vec
                  (by
                    have hle : t.1.val ≤ r := Nat.lt_succ_iff.mp t.1.isLt
                    have hsub : ((r - t.1.val : Nat) : Int) = (r : Int) - (t.1.val : Int) := Int.ofNat_sub hle
                    rw [hsub, ← Int.add_sub_assoc, Int.sub_add_cancel])
                  (rp6CoAct t.2.2 u)) (rp6HomAct t.2.1 x)) =
              ((a1Comul theta).map fun t =>
                (if t.1.val ≤ m then
                  if r ≤ m then
                    a1CoCoeff t.2.2 (m - r) && a1CoCoeff (a1Chi t.1.val t.2.1) (m - t.1.val)
                  else false
                else false) && (rp6Read (Int.ofNat (m - r)) (castInt rp6Vec hsubr u) && rp6Read (Int.ofNat m) x)) := by
            apply List.map_congr_left
            intro t _
            have hle_t : t.1.val ≤ r := Nat.lt_succ_iff.mp t.1.isLt
            have htm : t.1.val ≤ m := Nat.le_trans hle_t hrm
            rw [if_pos htm, if_pos hrm]
            have hu_eq : rp6CoAct t.2.2 u =
                castInt rp6Vec (congrArg (fun z => z + ((r - t.1.val : Nat) : Int)) hsubr.symm)
                  (rp6CoAct t.2.2 (castInt rp6Vec hsubr u)) := by
              rw [hco_cast hsubr, castInt_trans, castInt_rfl]
            rw [hu_eq, castInt_trans]
            change (rp6Read (Int.ofNat m - (t.1.val : Int))
                (castInt rp6Vec _ (rp6Write (Int.ofNat (m - r) + ((r - t.1.val : Nat) : Int))
                  (a1CoCoeff t.2.2 (m - r) && rp6Read (Int.ofNat (m - r)) (castInt rp6Vec hsubr u)))) &&
              rp6Read (Int.ofNat m - (t.1.val : Int))
                (if t.1.val ≤ m then
                  rp6Write (Int.ofNat m - (t.1.val : Int)) (a1CoCoeff (a1Chi t.1.val t.2.1) (m - t.1.val) && rp6Read (Int.ofNat m) x)
                else _)) = _
            rw [if_pos htm, rp6Write_castInt]
            have hmt : Int.ofNat m - (t.1.val : Int) = Int.ofNat (m - t.1.val) := (Int.ofNat_sub htm).symm
            have hread_cast : ∀ {k1 k2 : Int} (hk : k1 = k2) (b : Bool),
                rp6Read k1 (rp6Write k1 b) = rp6Read k2 (rp6Write k2 b) := by
              intro k1 k2 hk b; cases hk; rfl
            rw [hread_cast hmt, hread_cast hmt, rp6Read_rp6Write, rp6Read_rp6Write]
            have hmt6 : m - t.1.val ≤ 6 := Nat.le_trans (Nat.sub_le m t.1.val) hm6
            simp only [hmt6, ↓reduceIte]
            cases a1CoCoeff t.2.2 (m - r) <;> cases a1CoCoeff (a1Chi t.1.val t.2.1) (m - t.1.val) <;>
              cases rp6Read (Int.ofNat (m - r)) (castInt rp6Vec hsubr u) <;> cases rp6Read (Int.ofNat m) x <;> rfl
          rw [hmap]
          have hpull : ∀ {α : Type} (l : List α) (g : α → Bool) (c : Bool),
              f2Sum (l.map fun t => g t && c) = (f2Sum (l.map g) && c) := by
            intro α l g c
            induction l with
            | nil => cases c <;> rfl
            | cons b bs ih =>
              change xor (g b && c) (f2Sum (bs.map fun y => g y && c)) = (xor (g b) (f2Sum (bs.map g)) && c)
              rw [ih]
              cases g b <;> cases f2Sum (bs.map g) <;> cases c <;> rfl
          rw [hpull (a1Comul theta)
            (fun t =>
              if t.1.val ≤ m then
                if r ≤ m then
                  a1CoCoeff t.2.2 (m - r) && a1CoCoeff (a1Chi t.1.val t.2.1) (m - t.1.val)
                else false
              else false)
            (rp6Read (Int.ofNat (m - r)) (castInt rp6Vec hsubr u) && rp6Read (Int.ofNat m) x)]
          rw [rp6_cartan_coeff r hr m hm6 theta, Bool.false_and]

private theorem part4_witness :
    ∃ (A : ConnGradedF2HopfAlg) (P : StableHF2Pairing A)
      (sq0 : (A.deg 0).Carrier) (sq1 : (A.deg 1).Carrier)
      (sq2 : (A.deg 2).Carrier) (sq3 : (A.deg 3).Carrier),
      sq0 = A.one ∧
      A.comul sq1 = [⟨⟨0, by decide⟩, (sq0, sq1)⟩, ⟨⟨1, by decide⟩, (sq1, sq0)⟩] ∧
      A.comul sq2 = [⟨⟨0, by decide⟩, (sq0, sq2)⟩, ⟨⟨1, by decide⟩, (sq1, sq1)⟩, ⟨⟨2, by decide⟩, (sq2, sq0)⟩] ∧
      A.comul sq3 = [⟨⟨0, by decide⟩, (sq0, sq3)⟩, ⟨⟨1, by decide⟩, (sq1, sq2)⟩,
                     ⟨⟨2, by decide⟩, (sq2, sq1)⟩, ⟨⟨3, by decide⟩, (sq3, sq0)⟩] ∧
      A.mul sq1 sq1 = (A.deg 2).zero ∧
      A.mul sq1 sq2 = sq3 ∧
      A.chi 3 sq3 = A.mul sq2 sq1 ∧
      A.chi 3 sq3 ≠ sq3 ∧
      (∃ (u : (P.cohom (6 - (3 : Nat))).Carrier) (x : (P.homol 6).Carrier),
        P.kron u (P.homAct sq3 x) = false ∧
        P.kron (castInt P.cohom (Int.sub_add_cancel 6 (3 : Nat)) (P.coAct sq3 u)) x = true) ∧
      (∃ (u' : (P.cohom (4 - (3 : Nat))).Carrier) (x' : (P.homol 4).Carrier),
        P.kron u' (P.homAct sq3 x') = true ∧
        P.kron (castInt P.cohom (Int.sub_add_cancel 4 (3 : Nat)) (P.coAct sq3 u')) x' = false) := by
  refine ⟨a1Hopf, rp6Pairing, true, true, true, (true, false), rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h
    exact Bool.noConfusion h1
  · exact ⟨true, true, rfl, rfl⟩
  · exact ⟨true, true, rfl, rfl⟩

end OMA.S_mo_343038

theorem OMA.solution : type_of% @OMA.S_mo_343038.main :=
  ⟨OMA.S_mo_343038.part1_kronecker_adjoint,
   fun A S => ⟨OMA.S_mo_343038.part2_recursion A S, OMA.S_mo_343038.part2_low_degree A S⟩,
   OMA.S_mo_343038.part3_antipode_unique,
   OMA.S_mo_343038.part4_witness⟩
