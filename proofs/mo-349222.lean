import OMAStatements.S_mo_349222

namespace OMA.P_mo_349222

open OMA.S_mo_349222

-- ============================================================================
-- Section 1: Basic Algebra for FieldF, Vec, LinHom, LinIsoEquiv, Rep, CochainCpx
-- ============================================================================

section FieldLemmas

variable (F : FieldF)

private lemma f_zero_add (a : F.K) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

private lemma f_neg_add (a : F.K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private lemma f_add_right_cancel {a b c : F.K} (h : F.add a c = F.add b c) : a = b := by
  have h1 : F.add (F.add a c) (F.neg c) = F.add (F.add b c) (F.neg c) := congrArg (F.add · (F.neg c)) h
  rw [F.add_assoc, F.add_assoc, F.add_neg, F.add_zero, F.add_zero] at h1
  exact h1

private lemma f_add_left_cancel {a b c : F.K} (h : F.add c a = F.add c b) : a = b := by
  apply f_add_right_cancel F (c := c)
  rw [F.add_comm a c, F.add_comm b c]
  exact h

private lemma f_neg_zero : F.neg F.zero = F.zero := by
  apply f_add_left_cancel F (c := F.zero)
  rw [F.add_neg, F.add_zero]

private lemma f_neg_neg (a : F.K) : F.neg (F.neg a) = a := by
  apply f_add_left_cancel F (c := F.neg a)
  rw [F.add_neg, f_neg_add]

private lemma f_neg_add_rev (a b : F.K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply f_add_left_cancel F (c := F.add a b)
  rw [F.add_neg]
  have h1 : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) =
      F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by
    rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc (F.neg a), ← F.add_assoc]
  rw [h1, F.add_neg, F.add_neg, F.add_zero]

private lemma f_mul_zero (a : F.K) : F.mul a F.zero = F.zero := by
  apply f_add_left_cancel F (c := F.mul a F.zero)
  rw [← F.left_distrib, F.add_zero, F.add_zero]

private lemma f_zero_mul (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private lemma f_one_mul (a : F.K) : F.mul F.one a = a := by
  rw [F.mul_comm, F.mul_one]

private lemma f_right_distrib (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma f_mul_neg (a b : F.K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_add_left_cancel F (c := F.mul a b)
  rw [← F.left_distrib, F.add_neg, f_mul_zero, F.add_neg]

private lemma f_neg_mul (a b : F.K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private lemma f_inv_mul {a : F.K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

private lemma f_eq_zero_of_mul_eq_zero {a b : F.K} (ha : a ≠ F.zero) (hab : F.mul a b = F.zero) :
    b = F.zero := by
  have h1 : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.zero := congrArg (F.mul (F.inv a)) hab
  rw [← F.mul_assoc, f_inv_mul F ha, f_one_mul, f_mul_zero] at h1
  exact h1

private lemma f_add_neg_cancel_right (a b : F.K) : F.add (F.add a b) (F.neg b) = a := by
  rw [F.add_assoc, F.add_neg, F.add_zero]

private lemma f_eq_of_add_neg_eq_zero {a b : F.K} (h : F.add a (F.neg b) = F.zero) : a = b := by
  apply f_add_right_cancel F (c := F.neg b)
  rw [h, F.add_neg]

private lemma f_add_four (a b c d : F.K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

end FieldLemmas

section VecLemmas

variable {F : FieldF} (V : Vec F)

private lemma v_zero_add (x : V.V) : V.add V.zero x = x := by
  rw [V.add_comm, V.add_zero]

private lemma v_neg_add (x : V.V) : V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private lemma v_add_right_cancel {x y z : V.V} (h : V.add x z = V.add y z) : x = y := by
  have h1 : V.add (V.add x z) (V.neg z) = V.add (V.add y z) (V.neg z) :=
    congrArg (V.add · (V.neg z)) h
  rw [V.add_assoc, V.add_assoc, V.add_neg, V.add_zero, V.add_zero] at h1
  exact h1

private lemma v_add_left_cancel {x y z : V.V} (h : V.add z x = V.add z y) : x = y := by
  apply v_add_right_cancel V (z := z)
  rw [V.add_comm x z, V.add_comm y z]
  exact h

private lemma v_neg_zero : V.neg V.zero = V.zero := by
  apply v_add_left_cancel V (z := V.zero)
  rw [V.add_neg, V.add_zero]

private lemma v_neg_neg (x : V.V) : V.neg (V.neg x) = x := by
  apply v_add_left_cancel V (z := V.neg x)
  rw [V.add_neg, v_neg_add]

private lemma v_neg_add_rev (x y : V.V) : V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  apply v_add_left_cancel V (z := V.add x y)
  rw [V.add_neg]
  have h1 : V.add (V.add x y) (V.add (V.neg x) (V.neg y)) =
      V.add (V.add x (V.neg x)) (V.add y (V.neg y)) := by
    rw [V.add_assoc, ← V.add_assoc y, V.add_comm y (V.neg x), V.add_assoc (V.neg x), ← V.add_assoc]
  rw [h1, V.add_neg, V.add_neg, V.add_zero]

private lemma v_smul_zero (c : F.K) : V.smul c V.zero = V.zero := by
  apply v_add_left_cancel V (z := V.smul c V.zero)
  rw [← V.smul_add, V.add_zero, V.add_zero]

private lemma v_zero_smul (x : V.V) : V.smul F.zero x = V.zero := by
  apply v_add_left_cancel V (z := V.smul F.zero x)
  rw [← V.add_smul, F.add_zero, V.add_zero]

private lemma v_smul_neg (c : F.K) (x : V.V) : V.smul c (V.neg x) = V.neg (V.smul c x) := by
  apply v_add_left_cancel V (z := V.smul c x)
  rw [← V.smul_add, V.add_neg, v_smul_zero, V.add_neg]

private lemma v_neg_smul (c : F.K) (x : V.V) : V.smul (F.neg c) x = V.neg (V.smul c x) := by
  apply v_add_left_cancel V (z := V.smul c x)
  rw [← V.add_smul, F.add_neg, v_zero_smul, V.add_neg]

private lemma v_add_neg_cancel_right (x y : V.V) : V.add (V.add x y) (V.neg y) = x := by
  rw [V.add_assoc, V.add_neg, V.add_zero]

private lemma v_neg_add_cancel_left (x y : V.V) : V.add (V.neg x) (V.add x y) = y := by
  rw [← V.add_assoc, v_neg_add, v_zero_add]

private lemma v_eq_of_add_neg_eq_zero {x y : V.V} (h : V.add x (V.neg y) = V.zero) : x = y := by
  apply v_add_right_cancel V (z := V.neg y)
  rw [h, V.add_neg]

private lemma v_add_four (a b c d : V.V) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private lemma v_telescope (t x s d : V.V) :
    V.add t (V.neg (V.add s d)) = V.add (V.add t (V.neg (V.add x d))) (V.add x (V.neg s)) := by
  rw [v_neg_add_rev, v_neg_add_rev, V.add_assoc t,
      V.add_comm (V.neg x) (V.neg d), V.add_assoc (V.neg d), ← V.add_assoc (V.neg x),
      v_neg_add, v_zero_add, V.add_comm (V.neg d)]

private lemma lin_map_neg {U W : Vec F} (f : LinHom U W) (x : U.V) :
    f.fn (U.neg x) = W.neg (f.fn x) := by
  apply v_add_left_cancel W (z := f.fn x)
  rw [← f.map_add, U.add_neg, f.map_zero, W.add_neg]

private lemma rep_act_neg {G : Grp} (M : Rep F G) (g : G.G) (x : M.V) :
    M.act g (M.neg x) = M.neg (M.act g x) := by
  apply v_add_left_cancel M.toVec (z := M.act g x)
  rw [← M.act_add, M.add_neg, M.act_zero, M.add_neg]

private lemma linIsoEquiv_symm {U W : Vec F} (h : LinIsoEquiv U W) : LinIsoEquiv W U := by
  induction h with
  | refl U => exact LinIsoEquiv.refl U
  | fwd f hf => exact LinIsoEquiv.bwd f hf
  | bwd f hf => exact LinIsoEquiv.fwd f hf
  | trans _ _ ih1 ih2 => exact LinIsoEquiv.trans ih2 ih1

/-- Constructive 1-dimensionality predicate for Vec F (preserved by LinIsoEquiv). -/
private def HasDim1 (U : Vec F) : Prop :=
  ∃ e : U.V, e ≠ U.zero ∧ ∀ x : U.V, ∃ c : F.K, U.smul c e = x

private lemma hasDim1_fwd {U W : Vec F} (f : LinHom U W) (hf : Function.Bijective f.fn)
    (hU : HasDim1 U) : HasDim1 W := by
  rcases hU with ⟨e, he, hspan⟩
  refine ⟨f.fn e, ?_, ?_⟩
  · intro h0
    apply he
    apply hf.1
    rw [h0, f.map_zero]
  · intro y
    rcases hf.2 y with ⟨x, rfl⟩
    rcases hspan x with ⟨c, rfl⟩
    exact ⟨c, (f.map_smul c e).symm⟩

private lemma hasDim1_bwd {U W : Vec F} (f : LinHom W U) (hf : Function.Bijective f.fn)
    (hU : HasDim1 U) : HasDim1 W := by
  rcases hU with ⟨e, he, hspan⟩
  rcases hf.2 e with ⟨e', he'⟩
  refine ⟨e', ?_, ?_⟩
  · intro h0
    apply he
    rw [← he', h0, f.map_zero]
  · intro y
    rcases hspan (f.fn y) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply hf.1
    rw [f.map_smul, he', hc]

private lemma hasDim1_of_linIsoEquiv {U W : Vec F} (h : LinIsoEquiv U W) :
    HasDim1 U → HasDim1 W := by
  induction h with
  | refl _ => exact id
  | fwd f hf => exact hasDim1_fwd f hf
  | bwd f hf => exact hasDim1_bwd f hf
  | trans _ _ ih1 ih2 => exact fun hU => ih2 (ih1 hU)

private lemma hasDim1_vecF1 (F : FieldF) : HasDim1 (vecF1 F) := by
  refine ⟨F.one, Ne.symm F.zero_ne_one, fun x => ⟨x, F.mul_one x⟩⟩

private lemma not_hasDim1_vecF2 (F : FieldF) : ¬ HasDim1 (vecF2 F) := by
  intro ⟨⟨u, v⟩, hne, hspan⟩
  rcases hspan (F.one, F.zero) with ⟨c1, hc1⟩
  rcases hspan (F.zero, F.one) with ⟨c2, hc2⟩
  have h11 : F.mul c1 u = F.one := congrArg Prod.fst hc1
  have h12 : F.mul c1 v = F.zero := congrArg Prod.snd hc1
  have h21 : F.mul c2 u = F.zero := congrArg Prod.fst hc2
  have h22 : F.mul c2 v = F.one := congrArg Prod.snd hc2
  have hu : u ≠ F.zero := by
    intro hu0
    rw [hu0, f_mul_zero] at h11
    exact F.zero_ne_one h11
  have hc2_0 : c2 = F.zero := by
    apply f_eq_zero_of_mul_eq_zero F hu
    rw [F.mul_comm, h21]
  rw [hc2_0, f_zero_mul] at h22
  exact F.zero_ne_one h22

/-- Direct product of two F-vector spaces. -/
private def vecProd (U W : Vec F) : Vec F where
  V := U.V × W.V
  zero := (U.zero, W.zero)
  add := fun p q => (U.add p.1 q.1, W.add p.2 q.2)
  neg := fun p => (U.neg p.1, W.neg p.2)
  smul := fun c p => (U.smul c p.1, W.smul c p.2)
  add_assoc := fun x y z => Prod.ext (U.add_assoc x.1 y.1 z.1) (W.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (U.add_comm x.1 y.1) (W.add_comm x.2 y.2)
  add_zero := fun x => Prod.ext (U.add_zero x.1) (W.add_zero x.2)
  add_neg := fun x => Prod.ext (U.add_neg x.1) (W.add_neg x.2)
  smul_add := fun c x y => Prod.ext (U.smul_add c x.1 y.1) (W.smul_add c x.2 y.2)
  add_smul := fun c d x => Prod.ext (U.add_smul c d x.1) (W.add_smul c d x.2)
  mul_smul := fun c d x => Prod.ext (U.mul_smul c d x.1) (W.mul_smul c d x.2)
  one_smul := fun x => Prod.ext (U.one_smul x.1) (W.one_smul x.2)

private lemma linIsoEquiv_prod_left {U1 U2 W : Vec F} (h : LinIsoEquiv U1 U2) :
    LinIsoEquiv (vecProd U1 W) (vecProd U2 W) := by
  induction h with
  | refl _ => exact LinIsoEquiv.refl _
  | fwd f hf =>
    refine LinIsoEquiv.fwd
      { fn := fun p => (f.fn p.1, p.2)
        map_zero := Prod.ext f.map_zero rfl
        map_add := fun x y => Prod.ext (f.map_add x.1 y.1) rfl
        map_smul := fun c x => Prod.ext (f.map_smul c x.1) rfl } ?_
    constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      have h1 : f.fn p1 = f.fn q1 := congrArg Prod.fst hpq
      have h2 : p2 = q2 := congrArg Prod.snd hpq
      exact Prod.ext (hf.1 h1) h2
    · intro q
      rcases hf.2 q.1 with ⟨x, hx⟩
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  | bwd f hf =>
    refine LinIsoEquiv.bwd
      { fn := fun p => (f.fn p.1, p.2)
        map_zero := Prod.ext f.map_zero rfl
        map_add := fun x y => Prod.ext (f.map_add x.1 y.1) rfl
        map_smul := fun c x => Prod.ext (f.map_smul c x.1) rfl } ?_
    constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      have h1 : f.fn p1 = f.fn q1 := congrArg Prod.fst hpq
      have h2 : p2 = q2 := congrArg Prod.snd hpq
      exact Prod.ext (hf.1 h1) h2
    · intro q
      rcases hf.2 q.1 with ⟨x, hx⟩
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  | trans _ _ ih1 ih2 => exact LinIsoEquiv.trans ih1 ih2

private lemma linIsoEquiv_prod_right {U W1 W2 : Vec F} (h : LinIsoEquiv W1 W2) :
    LinIsoEquiv (vecProd U W1) (vecProd U W2) := by
  induction h with
  | refl _ => exact LinIsoEquiv.refl _
  | fwd f hf =>
    refine LinIsoEquiv.fwd
      { fn := fun p => (p.1, f.fn p.2)
        map_zero := Prod.ext rfl f.map_zero
        map_add := fun x y => Prod.ext rfl (f.map_add x.2 y.2)
        map_smul := fun c x => Prod.ext rfl (f.map_smul c x.2) } ?_
    constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      have h1 : p1 = q1 := congrArg Prod.fst hpq
      have h2 : f.fn p2 = f.fn q2 := congrArg Prod.snd hpq
      exact Prod.ext h1 (hf.1 h2)
    · intro q
      rcases hf.2 q.2 with ⟨y, hy⟩
      exact ⟨(q.1, y), Prod.ext rfl hy⟩
  | bwd f hf =>
    refine LinIsoEquiv.bwd
      { fn := fun p => (p.1, f.fn p.2)
        map_zero := Prod.ext rfl f.map_zero
        map_add := fun x y => Prod.ext rfl (f.map_add x.2 y.2)
        map_smul := fun c x => Prod.ext rfl (f.map_smul c x.2) } ?_
    constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      have h1 : p1 = q1 := congrArg Prod.fst hpq
      have h2 : f.fn p2 = f.fn q2 := congrArg Prod.snd hpq
      exact Prod.ext h1 (hf.1 h2)
    · intro q
      rcases hf.2 q.2 with ⟨y, hy⟩
      exact ⟨(q.1, y), Prod.ext rfl hy⟩
  | trans _ _ ih1 ih2 => exact LinIsoEquiv.trans ih1 ih2

private lemma linIsoEquiv_prod {U1 U2 W1 W2 : Vec F}
    (hU : LinIsoEquiv U1 U2) (hW : LinIsoEquiv W1 W2) :
    LinIsoEquiv (vecProd U1 W1) (vecProd U2 W2) :=
  LinIsoEquiv.trans (linIsoEquiv_prod_left hU) (linIsoEquiv_prod_right hW)

end VecLemmas

-- ============================================================================
-- Section 2: Cast Helpers, TotSpace Algebra, HyperVec, and 3-Step QuasiIso Theorem
-- ============================================================================

section TotSpaceSection

variable {F : FieldF} {G : Grp}

private lemma fin_choose {r : Nat} {α : Type} {P : Fin r → α → Prop}
    (h : ∀ i, ∃ a, P i a) : ∃ f : Fin r → α, ∀ i, P i (f i) := by
  induction r with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    rcases ih (P := fun i a => P i.castSucc a) (fun i => h i.castSucc) with ⟨f, hf⟩
    rcases h (Fin.last r) with ⟨a, ha⟩
    refine ⟨fun i => if hi : i.val < r then f ⟨i.val, hi⟩ else a, ?_⟩
    intro i
    by_cases hi : i.val < r
    · simp only [hi, dite_true]
      exact hf ⟨i.val, hi⟩
    · simp only [hi, dite_false]
      have hlast : i = Fin.last r := Fin.ext (by simp [Fin.last]; omega)
      rw [hlast]
      exact ha

private lemma cast_obj_rfl (C : CochainCpx F G) {a : Int} {h : a = a} (x : (C.obj a).V) :
    cast (congrArg (fun k => (C.obj k).V) h) x = x := rfl

private lemma cast_obj_trans (C : CochainCpx F G) {a b c : Int} {h1 : a = b} {h2 : b = c}
    (x : (C.obj a).V) :
    cast (congrArg (fun k => (C.obj k).V) h2)
      (cast (congrArg (fun k => (C.obj k).V) h1) x) =
    cast (congrArg (fun k => (C.obj k).V) (Eq.trans h1 h2)) x := by
  subst h1; subst h2; rfl

private lemma cast_obj_zero (C : CochainCpx F G) {a b : Int} {h : a = b} :
    cast (congrArg (fun k => (C.obj k).V) h) (C.obj a).zero = (C.obj b).zero := by
  subst h; rfl

private lemma cast_obj_add (C : CochainCpx F G) {a b : Int} {h : a = b} (x y : (C.obj a).V) :
    cast (congrArg (fun k => (C.obj k).V) h) ((C.obj a).add x y) =
    (C.obj b).add (cast (congrArg (fun k => (C.obj k).V) h) x)
                  (cast (congrArg (fun k => (C.obj k).V) h) y) := by
  subst h; rfl

private lemma cast_obj_neg (C : CochainCpx F G) {a b : Int} {h : a = b} (x : (C.obj a).V) :
    cast (congrArg (fun k => (C.obj k).V) h) ((C.obj a).neg x) =
    (C.obj b).neg (cast (congrArg (fun k => (C.obj k).V) h) x) := by
  subst h; rfl

private lemma cast_obj_smul (C : CochainCpx F G) {a b : Int} {h : a = b} (c : F.K)
    (x : (C.obj a).V) :
    cast (congrArg (fun k => (C.obj k).V) h) ((C.obj a).smul c x) =
    (C.obj b).smul c (cast (congrArg (fun k => (C.obj k).V) h) x) := by
  subst h; rfl

private lemma cast_obj_d (C : CochainCpx F G) {a b : Int} {h : a = b} (x : (C.obj a).V) :
    (C.d b).fn (cast (congrArg (fun k => (C.obj k).V) h) x) =
    cast (congrArg (fun k => (C.obj k).V) (congrArg (· + 1) h)) ((C.d a).fn x) := by
  subst h; rfl

private lemma cast_obj_f {A B : CochainCpx F G} (φ : CochainHom A B) {a b : Int} {h : a = b}
    (x : (A.obj a).V) :
    (φ.f b).fn (cast (congrArg (fun k => (A.obj k).V) h) x) =
    cast (congrArg (fun k => (B.obj k).V) h) ((φ.f a).fn x) := by
  subst h; rfl

private lemma cast_obj_d0 (Γ : CellRes2 F G) (C : CochainCpx F G) {a b : Int} {h : a = b}
    (x : Fin Γ.r0 → (C.obj a).V) (j : Fin Γ.r1) :
    Γ.d0 (C.obj b) (fun i => cast (congrArg (fun k => (C.obj k).V) h) (x i)) j =
    cast (congrArg (fun k => (C.obj k).V) h) (Γ.d0 (C.obj a) x j) := by
  subst h; rfl

private lemma cast_obj_d1 (Γ : CellRes2 F G) (C : CochainCpx F G) {a b : Int} {h : a = b}
    (x : Fin Γ.r1 → (C.obj a).V) (l : Fin Γ.r2) :
    Γ.d1 (C.obj b) (fun j => cast (congrArg (fun k => (C.obj k).V) h) (x j)) l =
    cast (congrArg (fun k => (C.obj k).V) h) (Γ.d1 (C.obj a) x l) := by
  subst h; rfl

private lemma d0_neg (Γ : CellRes2 F G) (M : Rep F G) (x : Fin Γ.r0 → M.V) (j : Fin Γ.r1) :
    Γ.d0 M (fun i => M.neg (x i)) j = M.neg (Γ.d0 M x j) := by
  apply v_add_left_cancel M.toVec (z := Γ.d0 M x j)
  rw [← Γ.d0_add, M.add_neg]
  have h0 : (fun i => M.add (x i) (M.neg (x i))) = (fun _ => M.zero) := by
    funext i; exact M.add_neg (x i)
  rw [h0, Γ.d0_zero]

private lemma d1_neg (Γ : CellRes2 F G) (M : Rep F G) (x : Fin Γ.r1 → M.V) (l : Fin Γ.r2) :
    Γ.d1 M (fun j => M.neg (x j)) l = M.neg (Γ.d1 M x l) := by
  apply v_add_left_cancel M.toVec (z := Γ.d1 M x l)
  rw [← Γ.d1_add, M.add_neg]
  have h0 : (fun j => M.add (x j) (M.neg (x j))) = (fun _ => M.zero) := by
    funext j; exact M.add_neg (x j)
  rw [h0, Γ.d1_zero]

private lemma totSpace_ext {Γ : CellRes2 F G} {C : CochainCpx F G} {n : Int}
    {a b : TotSpace Γ C n}
    (h1 : ∀ i, a.1 i = b.1 i) (h2 : ∀ j, a.2.1 j = b.2.1 j) (h3 : ∀ l, a.2.2 l = b.2.2 l) :
    a = b := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  have e1 : a1 = b1 := funext h1
  have e2 : a2 = b2 := funext h2
  have e3 : a3 = b3 := funext h3
  rw [e1, e2, e3]

private lemma totDiff_zero (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int) :
    totDiff Γ C n (totZero Γ C n) = totZero Γ C (n + 1) := by
  apply totSpace_ext
  · intro i; exact (C.d n).map_zero
  · intro j
    simp only [totDiff, totZero]
    rw [Γ.d0_zero, (C.d (n - 1)).map_zero, cast_obj_zero, cast_obj_zero,
        v_neg_zero, (C.obj (n + 1 - 1)).add_zero] <;> try omega
  · intro l
    simp only [totDiff, totZero]
    rw [Γ.d1_zero, (C.d (n - 2)).map_zero, cast_obj_zero, cast_obj_zero,
        (C.obj (n + 1 - 2)).add_zero] <;> try omega

private lemma totDiff_add (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a b : TotSpace Γ C n) :
    totDiff Γ C n (totAdd Γ C n a b) = totAdd Γ C (n + 1) (totDiff Γ C n a) (totDiff Γ C n b) := by
  apply totSpace_ext
  · intro i; exact (C.d n).map_add (a.1 i) (b.1 i)
  · intro j
    simp only [totDiff, totAdd]
    rw [Γ.d0_add, (C.d (n - 1)).map_add, cast_obj_add, cast_obj_add,
        v_neg_add_rev, v_add_four] <;> try omega
  · intro l
    simp only [totDiff, totAdd]
    rw [Γ.d1_add, (C.d (n - 2)).map_add, cast_obj_add, cast_obj_add, v_add_four] <;> try omega

private lemma totDiff_neg (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a : TotSpace Γ C n) :
    totDiff Γ C n (totNeg Γ C n a) = totNeg Γ C (n + 1) (totDiff Γ C n a) := by
  apply totSpace_ext
  · intro i; exact lin_map_neg (C.d n).toLinHom (a.1 i)
  · intro j
    simp only [totDiff, totNeg]
    rw [d0_neg, lin_map_neg (C.d (n - 1)).toLinHom, cast_obj_neg, cast_obj_neg, v_neg_add_rev] <;> try omega
  · intro l
    simp only [totDiff, totNeg]
    rw [d1_neg, lin_map_neg (C.d (n - 2)).toLinHom, cast_obj_neg, cast_obj_neg, v_neg_add_rev] <;> try omega

private lemma totDiff_smul (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (c : F.K) (a : TotSpace Γ C n) :
    totDiff Γ C n (totSmul Γ C n c a) = totSmul Γ C (n + 1) c (totDiff Γ C n a) := by
  apply totSpace_ext
  · intro i; exact (C.d n).map_smul c (a.1 i)
  · intro j
    simp only [totDiff, totSmul]
    rw [Γ.d0_smul, (C.d (n - 1)).map_smul, cast_obj_smul, cast_obj_smul,
        (C.obj (n + 1 - 1)).smul_add, v_smul_neg] <;> try omega
  · intro l
    simp only [totDiff, totSmul]
    rw [Γ.d1_smul, (C.d (n - 2)).map_smul, cast_obj_smul, cast_obj_smul,
        (C.obj (n + 1 - 2)).smul_add] <;> try omega

private lemma totDiff_sq (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (t : TotSpace Γ C n) :
    totDiff Γ C (n + 1) (totDiff Γ C n t) = totZero Γ C (n + 1 + 1) := by
  apply totSpace_ext
  · intro i
    exact C.d_sq n (t.1 i)
  · intro j
    simp only [totDiff, totZero]
    rw [(C.d (n + 1 - 1)).map_add, lin_map_neg (C.d (n + 1 - 1)).toLinHom,
        cast_obj_add, cast_obj_neg, cast_obj_d, cast_obj_d, cast_obj_trans, cast_obj_trans] <;> try omega
    · have hsq : (C.d (n - 1 + 1)).fn ((C.d (n - 1)).fn (t.2.1 j)) = (C.obj (n - 1 + 1 + 1)).zero :=
        C.d_sq (n - 1) (t.2.1 j)
      rw [hsq, cast_obj_zero (h := by omega), v_neg_zero, (C.obj (n + 1 + 1 - 1)).add_zero]
      rw [← Γ.d0_nat (C.d n) t.1 j]
      exact (C.obj (n + 1 + 1 - 1)).add_neg _
  · intro l
    simp only [totDiff, totZero]
    rw [Γ.d1_add, cast_obj_add (h := by omega), (C.d (n + 1 - 2)).map_add, cast_obj_add (h := by omega)]
    have h1 : Γ.d1 (C.obj (n + 1 - 1))
        (fun j => cast (congrArg (fun k => (C.obj k).V) (Int.add_sub_cancel n 1).symm)
          (Γ.d0 (C.obj n) t.1 j)) l = (C.obj (n + 1 - 1)).zero := by
      rw [cast_obj_d1 (h := by omega), Γ.d1_d0, cast_obj_zero (h := by omega)]
    rw [h1, cast_obj_zero (h := by omega), v_zero_add]
    rw [d1_neg, cast_obj_neg (h := by omega),
        cast_obj_d (h := by omega), cast_obj_d (h := by omega),
        cast_obj_trans (h1 := by omega) (h2 := by omega),
        cast_obj_trans (h1 := by omega) (h2 := by omega)]
    have hsq2 : (C.d (n - 2 + 1)).fn ((C.d (n - 2)).fn (t.2.2 l)) = (C.obj (n - 2 + 1 + 1)).zero :=
      C.d_sq (n - 2) (t.2.2 l)
    rw [hsq2, cast_obj_zero (h := by omega), (C.obj (n + 1 + 1 - 2)).add_zero]
    have hnat : Γ.d1 (C.obj (n + 1 - 1))
        (fun j => cast (congrArg (fun k => (C.obj k).V)
          (Eq.trans (Int.sub_add_cancel n 1) (Int.add_sub_cancel n 1).symm))
          ((C.d (n - 1)).fn (t.2.1 j))) l =
        cast (congrArg (fun k => (C.obj k).V)
          (Eq.trans (Int.sub_add_cancel n 1) (Int.add_sub_cancel n 1).symm))
          ((C.d (n - 1)).fn (Γ.d1 (C.obj (n - 1)) t.2.1 l)) := by
      rw [cast_obj_d1 (h := by omega), Γ.d1_nat (C.d (n - 1))]
    rw [hnat, cast_obj_trans (h1 := by omega) (h2 := by omega), v_neg_add]

private lemma cast_totSpace_components (Γ : CellRes2 F G) (C : CochainCpx F G)
    {a b : Int} {h : a = b} (t : TotSpace Γ C a) :
    cast (congrArg (TotSpace Γ C) h) t =
      (fun i => cast (congrArg (fun k => (C.obj k).V) h) (t.1 i),
       fun j => cast (congrArg (fun k => (C.obj k).V) (congrArg (· - 1) h)) (t.2.1 j),
       fun l => cast (congrArg (fun k => (C.obj k).V) (congrArg (· - 2) h)) (t.2.2 l)) := by
  subst h; rfl

private lemma cast_totAdd (Γ : CellRes2 F G) (C : CochainCpx F G)
    {a b : Int} {h : a = b} (x y : TotSpace Γ C a) :
    cast (congrArg (TotSpace Γ C) h) (totAdd Γ C a x y) =
    totAdd Γ C b (cast (congrArg (TotSpace Γ C) h) x) (cast (congrArg (TotSpace Γ C) h) y) := by
  subst h; rfl

private lemma cast_totNeg (Γ : CellRes2 F G) (C : CochainCpx F G)
    {a b : Int} {h : a = b} (x : TotSpace Γ C a) :
    cast (congrArg (TotSpace Γ C) h) (totNeg Γ C a x) =
    totNeg Γ C b (cast (congrArg (TotSpace Γ C) h) x) := by
  subst h; rfl

private lemma cast_totSmul (Γ : CellRes2 F G) (C : CochainCpx F G)
    {a b : Int} {h : a = b} (c : F.K) (x : TotSpace Γ C a) :
    cast (congrArg (TotSpace Γ C) h) (totSmul Γ C a c x) =
    totSmul Γ C b c (cast (congrArg (TotSpace Γ C) h) x) := by
  subst h; rfl

private lemma cast_totZero (Γ : CellRes2 F G) (C : CochainCpx F G) {a b : Int} {h : a = b} :
    cast (congrArg (TotSpace Γ C) h) (totZero Γ C a) = totZero Γ C b := by
  subst h; rfl

private lemma cast_tot_symm_cancel (Γ : CellRes2 F G) (C : CochainCpx F G) {a b : Int}
    (h : a = b) (t : TotSpace Γ C a) :
    cast (congrArg (TotSpace Γ C) h.symm) (cast (congrArg (TotSpace Γ C) h) t) = t := by
  subst h; rfl

private lemma totAdd_assoc (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a b c : TotSpace Γ C n) :
    totAdd Γ C n (totAdd Γ C n a b) c = totAdd Γ C n a (totAdd Γ C n b c) :=
  totSpace_ext (fun _ => (C.obj n).add_assoc _ _ _)
    (fun _ => (C.obj (n - 1)).add_assoc _ _ _) (fun _ => (C.obj (n - 2)).add_assoc _ _ _)

private lemma totAdd_comm (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a b : TotSpace Γ C n) :
    totAdd Γ C n a b = totAdd Γ C n b a :=
  totSpace_ext (fun _ => (C.obj n).add_comm _ _)
    (fun _ => (C.obj (n - 1)).add_comm _ _) (fun _ => (C.obj (n - 2)).add_comm _ _)

private lemma totAdd_zero (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a : TotSpace Γ C n) :
    totAdd Γ C n a (totZero Γ C n) = a :=
  totSpace_ext (fun _ => (C.obj n).add_zero _)
    (fun _ => (C.obj (n - 1)).add_zero _) (fun _ => (C.obj (n - 2)).add_zero _)

private lemma totAdd_neg (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a : TotSpace Γ C n) :
    totAdd Γ C n a (totNeg Γ C n a) = totZero Γ C n :=
  totSpace_ext (fun _ => (C.obj n).add_neg _)
    (fun _ => (C.obj (n - 1)).add_neg _) (fun _ => (C.obj (n - 2)).add_neg _)

private lemma totNeg_add_rev (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a b : TotSpace Γ C n) :
    totNeg Γ C n (totAdd Γ C n a b) = totAdd Γ C n (totNeg Γ C n a) (totNeg Γ C n b) :=
  totSpace_ext (fun _ => v_neg_add_rev (C.obj n).toVec _ _)
    (fun _ => v_neg_add_rev (C.obj (n - 1)).toVec _ _)
    (fun _ => v_neg_add_rev (C.obj (n - 2)).toVec _ _)

private lemma totNeg_neg (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a : TotSpace Γ C n) :
    totNeg Γ C n (totNeg Γ C n a) = a :=
  totSpace_ext (fun _ => v_neg_neg (C.obj n).toVec _)
    (fun _ => v_neg_neg (C.obj (n - 1)).toVec _)
    (fun _ => v_neg_neg (C.obj (n - 2)).toVec _)

private lemma totSmul_add (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (c : F.K) (a b : TotSpace Γ C n) :
    totSmul Γ C n c (totAdd Γ C n a b) = totAdd Γ C n (totSmul Γ C n c a) (totSmul Γ C n c b) :=
  totSpace_ext (fun _ => (C.obj n).smul_add _ _ _)
    (fun _ => (C.obj (n - 1)).smul_add _ _ _) (fun _ => (C.obj (n - 2)).smul_add _ _ _)

private lemma totAdd_smul (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (c d : F.K) (a : TotSpace Γ C n) :
    totSmul Γ C n (F.add c d) a = totAdd Γ C n (totSmul Γ C n c a) (totSmul Γ C n d a) :=
  totSpace_ext (fun _ => (C.obj n).add_smul _ _ _)
    (fun _ => (C.obj (n - 1)).add_smul _ _ _) (fun _ => (C.obj (n - 2)).add_smul _ _ _)

private lemma totMul_smul (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (c d : F.K) (a : TotSpace Γ C n) :
    totSmul Γ C n (F.mul c d) a = totSmul Γ C n c (totSmul Γ C n d a) :=
  totSpace_ext (fun _ => (C.obj n).mul_smul _ _ _)
    (fun _ => (C.obj (n - 1)).mul_smul _ _ _) (fun _ => (C.obj (n - 2)).mul_smul _ _ _)

private lemma totOne_smul (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a : TotSpace Γ C n) :
    totSmul Γ C n F.one a = a :=
  totSpace_ext (fun _ => (C.obj n).one_smul _)
    (fun _ => (C.obj (n - 1)).one_smul _) (fun _ => (C.obj (n - 2)).one_smul _)

private lemma hyperRel_refl (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (a : { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) }) :
    HyperRel Γ C n a a := by
  refine ⟨totZero Γ C (n - 1), ?_⟩
  rw [totDiff_zero, totAdd_neg, cast_totZero] <;> try omega

private lemma hyperRel_symm (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    {a b : { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) }}
    (h : HyperRel Γ C n a b) : HyperRel Γ C n b a := by
  rcases h with ⟨s, hs⟩
  refine ⟨totNeg Γ C (n - 1) s, ?_⟩
  rw [totDiff_neg, hs, ← cast_totNeg, totNeg_add_rev, totNeg_neg, totAdd_comm] <;> try omega

private lemma hyperRel_trans (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    {a b c : { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) }}
    (h1 : HyperRel Γ C n a b) (h2 : HyperRel Γ C n b c) : HyperRel Γ C n a c := by
  rcases h1 with ⟨s1, hs1⟩
  rcases h2 with ⟨s2, hs2⟩
  refine ⟨totAdd Γ C (n - 1) s1 s2, ?_⟩
  rw [totDiff_add, hs1, hs2, ← cast_totAdd] <;> try omega
  congr 1
  apply totSpace_ext
  · intro i
    simp only [totAdd, totNeg]
    rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg (b.1.1 i)), v_neg_add, v_zero_add]
  · intro j
    simp only [totAdd, totNeg]
    rw [(C.obj (n - 1)).add_assoc, ← (C.obj (n - 1)).add_assoc ((C.obj (n - 1)).neg (b.1.2.1 j)), v_neg_add, v_zero_add]
  · intro l
    simp only [totAdd, totNeg]
    rw [(C.obj (n - 2)).add_assoc, ← (C.obj (n - 2)).add_assoc ((C.obj (n - 2)).neg (b.1.2.2 l)), v_neg_add, v_zero_add]

private lemma hyperRel_of_quot_eq (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    {a b : { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) }}
    (h : Quot.mk (HyperRel Γ C n) a = Quot.mk (HyperRel Γ C n) b) :
    HyperRel Γ C n a b := by
  let P : HyperType Γ C n → Prop :=
    Quot.lift (fun c => HyperRel Γ C n a c)
      (fun c1 c2 hc => propext ⟨fun h1 => hyperRel_trans Γ C n h1 hc,
        fun h2 => hyperRel_trans Γ C n h2 (hyperRel_symm Γ C n hc)⟩)
  have hP : P (Quot.mk (HyperRel Γ C n) a) = P (Quot.mk (HyperRel Γ C n) b) := congrArg P h
  exact hP.mp (hyperRel_refl Γ C n a)

/-- The F-vector space structure on HyperType Γ C n. -/
private def HyperVec (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int) : Vec F where
  V := HyperType Γ C n
  zero := Quot.mk _ ⟨totZero Γ C n, totDiff_zero Γ C n⟩
  add := fun x y =>
    Quot.liftOn₂ x y
      (fun a b => Quot.mk _ ⟨totAdd Γ C n a.1 b.1, by
        rw [totDiff_add, a.2, b.2, totAdd_zero]⟩)
      (fun a b1 b2 hb => by
        apply Quot.sound
        rcases hb with ⟨s, hs⟩
        refine ⟨s, ?_⟩
        rw [hs]
        congr 1
        apply totSpace_ext
        · intro i
          simp only [totAdd, totNeg]
          rw [v_neg_add_rev, v_add_four, (C.obj n).add_neg, v_zero_add]
        · intro j
          simp only [totAdd, totNeg]
          rw [v_neg_add_rev, v_add_four, (C.obj (n - 1)).add_neg, v_zero_add]
        · intro l
          simp only [totAdd, totNeg]
          rw [v_neg_add_rev, v_add_four, (C.obj (n - 2)).add_neg, v_zero_add])
      (fun a1 a2 b ha => by
        apply Quot.sound
        rcases ha with ⟨s, hs⟩
        refine ⟨s, ?_⟩
        rw [hs]
        congr 1
        apply totSpace_ext
        · intro i
          simp only [totAdd, totNeg]
          rw [v_neg_add_rev, v_add_four, (C.obj n).add_neg, (C.obj n).add_zero]
        · intro j
          simp only [totAdd, totNeg]
          rw [v_neg_add_rev, v_add_four, (C.obj (n - 1)).add_neg, (C.obj (n - 1)).add_zero]
        · intro l
          simp only [totAdd, totNeg]
          rw [v_neg_add_rev, v_add_four, (C.obj (n - 2)).add_neg, (C.obj (n - 2)).add_zero])
  neg := fun x =>
    Quot.liftOn x
      (fun a => Quot.mk _ ⟨totNeg Γ C n a.1, by rw [totDiff_neg, a.2]; exact totSpace_ext (fun _ => v_neg_zero _) (fun _ => v_neg_zero _) (fun _ => v_neg_zero _)⟩)
      (fun a b hab => by
        apply Quot.sound
        rcases hab with ⟨s, hs⟩
        refine ⟨totNeg Γ C (n - 1) s, ?_⟩
        rw [totDiff_neg, hs, ← cast_totNeg, totNeg_add_rev]; omega)
  smul := fun c x =>
    Quot.liftOn x
      (fun a => Quot.mk _ ⟨totSmul Γ C n c a.1, by
        rw [totDiff_smul, a.2]
        exact totSpace_ext (fun _ => v_smul_zero _ _)
          (fun _ => v_smul_zero _ _) (fun _ => v_smul_zero _ _)⟩)
      (fun a b hab => by
        apply Quot.sound
        rcases hab with ⟨s, hs⟩
        refine ⟨totSmul Γ C (n - 1) c s, ?_⟩
        rw [totDiff_smul, hs, ← cast_totSmul (h := Int.sub_add_cancel n 1 |>.symm), totSmul_add]
        congr 1
        exact totSpace_ext (fun i => by simp [totAdd, totSmul, totNeg, v_smul_neg])
          (fun j => by simp [totAdd, totSmul, totNeg, v_smul_neg])
          (fun l => by simp [totAdd, totSmul, totNeg, v_smul_neg]))
  add_assoc := fun x y z => by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_)))
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totAdd_assoc Γ C n a.1 b.1 c.1)
  add_comm := fun x y => by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totAdd_comm Γ C n a.1 b.1)
  add_zero := fun x => by
    refine Quot.inductionOn x (fun a => ?_)
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totAdd_zero Γ C n a.1)
  add_neg := fun x => by
    refine Quot.inductionOn x (fun a => ?_)
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totAdd_neg Γ C n a.1)
  smul_add := fun c x y => by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totSmul_add Γ C n c a.1 b.1)
  add_smul := fun c d x => by
    refine Quot.inductionOn x (fun a => ?_)
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totAdd_smul Γ C n c d a.1)
  mul_smul := fun c d x => by
    refine Quot.inductionOn x (fun a => ?_)
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totMul_smul Γ C n c d a.1)
  one_smul := fun x => by
    refine Quot.inductionOn x (fun a => ?_)
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totOne_smul Γ C n a.1)

private def linHomOfHyperLinMap (Γ : CellRes2 F G) (C : CochainCpx F G) (n : Int)
    (W : Vec F) (φ : HyperType Γ C n → W.V) (hφ : IsHyperLinMap Γ C n W φ) :
    LinHom (HyperVec Γ C n) W where
  fn := φ
  map_zero := by
    let z0 : { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) } :=
      ⟨totZero Γ C n, totDiff_zero Γ C n⟩
    have hadd := hφ.1 z0 z0 (by rw [totAdd_zero]; exact z0.2)
    have hzz : (⟨totAdd Γ C n z0.1 z0.1, by rw [totAdd_zero]; exact z0.2⟩ :
        { t : TotSpace Γ C n // totDiff Γ C n t = totZero Γ C (n + 1) }) = z0 :=
      Subtype.ext (totAdd_zero Γ C n z0.1)
    rw [hzz] at hadd
    apply v_add_left_cancel W (z := φ (Quot.mk _ z0))
    rw [W.add_zero]
    exact hadd.symm
  map_add := fun x y => by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    exact hφ.1 a b (by rw [totDiff_add, a.2, b.2, totAdd_zero])
  map_smul := fun c x => by
    refine Quot.inductionOn x (fun a => ?_)
    exact hφ.2 c a _

/-- Induced map on TotSpace from a cochain map. -/
private def totMap (Γ : CellRes2 F G) {A B : CochainCpx F G} (φ : CochainHom A B) (n : Int)
    (t : TotSpace Γ A n) : TotSpace Γ B n :=
  (fun i => (φ.f n).fn (t.1 i),
   fun j => (φ.f (n - 1)).fn (t.2.1 j),
   fun l => (φ.f (n - 2)).fn (t.2.2 l))

private lemma totMap_zero (Γ : CellRes2 F G) {A B : CochainCpx F G} (φ : CochainHom A B) (n : Int) :
    totMap Γ φ n (totZero Γ A n) = totZero Γ B n :=
  totSpace_ext (fun _ => (φ.f n).map_zero)
    (fun _ => (φ.f (n - 1)).map_zero) (fun _ => (φ.f (n - 2)).map_zero)

private lemma totMap_add (Γ : CellRes2 F G) {A B : CochainCpx F G} (φ : CochainHom A B) (n : Int)
    (a b : TotSpace Γ A n) :
    totMap Γ φ n (totAdd Γ A n a b) = totAdd Γ B n (totMap Γ φ n a) (totMap Γ φ n b) :=
  totSpace_ext (fun _ => (φ.f n).map_add _ _)
    (fun _ => (φ.f (n - 1)).map_add _ _) (fun _ => (φ.f (n - 2)).map_add _ _)

private lemma totMap_neg (Γ : CellRes2 F G) {A B : CochainCpx F G} (φ : CochainHom A B) (n : Int)
    (a : TotSpace Γ A n) :
    totMap Γ φ n (totNeg Γ A n a) = totNeg Γ B n (totMap Γ φ n a) :=
  totSpace_ext (fun _ => lin_map_neg (φ.f n).toLinHom _)
    (fun _ => lin_map_neg (φ.f (n - 1)).toLinHom _)
    (fun _ => lin_map_neg (φ.f (n - 2)).toLinHom _)

private lemma totMap_smul (Γ : CellRes2 F G) {A B : CochainCpx F G} (φ : CochainHom A B) (n : Int)
    (c : F.K) (a : TotSpace Γ A n) :
    totMap Γ φ n (totSmul Γ A n c a) = totSmul Γ B n c (totMap Γ φ n a) :=
  totSpace_ext (fun _ => (φ.f n).map_smul _ _)
    (fun _ => (φ.f (n - 1)).map_smul _ _) (fun _ => (φ.f (n - 2)).map_smul _ _)

private lemma totMap_diff (Γ : CellRes2 F G) {A B : CochainCpx F G} (φ : CochainHom A B) (n : Int)
    (t : TotSpace Γ A n) :
    totMap Γ φ (n + 1) (totDiff Γ A n t) = totDiff Γ B n (totMap Γ φ n t) := by
  apply totSpace_ext
  · intro i; exact φ.comm n (t.1 i)
  · intro j
    simp only [totMap, totDiff]
    rw [(φ.f (n + 1 - 1)).map_add, lin_map_neg (φ.f (n + 1 - 1)).toLinHom,
        cast_obj_f, cast_obj_f, Γ.d0_nat (φ.f n), φ.comm (n - 1)] <;> try omega
  · intro l
    simp only [totMap, totDiff]
    rw [(φ.f (n + 1 - 2)).map_add, cast_obj_f, cast_obj_f,
        Γ.d1_nat (φ.f (n - 1)), φ.comm (n - 2)] <;> try omega

private lemma cast_totMap (Γ : CellRes2 F G) {A B : CochainCpx F G} (φ : CochainHom A B)
    {a b : Int} {h : a = b} (t : TotSpace Γ A a) :
    totMap Γ φ b (cast (congrArg (TotSpace Γ A) h) t) =
    cast (congrArg (TotSpace Γ B) h) (totMap Γ φ a t) := by
  subst h; rfl

/-- Induced F-linear map on hypercohomology HyperVec Γ A n -> HyperVec Γ B n. -/
private def hyperMap (Γ : CellRes2 F G) {A B : CochainCpx F G} (φ : CochainHom A B) (n : Int) :
    LinHom (HyperVec Γ A n) (HyperVec Γ B n) where
  fn := Quot.lift
    (fun a => Quot.mk _ ⟨totMap Γ φ n a.1, by rw [← totMap_diff, a.2, totMap_zero]⟩)
    (fun a b hab => by
      apply Quot.sound
      rcases hab with ⟨s, hs⟩
      refine ⟨totMap Γ φ (n - 1) s, ?_⟩
      rw [← totMap_diff, hs, cast_totMap (h := (Int.sub_add_cancel n 1).symm), totMap_add, totMap_neg])
  map_zero := by
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totMap_zero Γ φ n)
  map_add := fun x y => by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totMap_add Γ φ n a.1 b.1)
  map_smul := fun c x => by
    refine Quot.inductionOn x (fun a => ?_)
    change Quot.mk _ _ = Quot.mk _ _
    congr 1; exact Subtype.ext (totMap_smul Γ φ n c a.1)

/-- Constructive 3-step surjectivity of totMap on hypercohomology for a quasi-isomorphism. -/
private lemma totMap_quasiIso_surj (Γ : CellRes2 F G) {A B : CochainCpx F G}
    (φ : CochainHom A B) (hφ : IsQuasiIso φ) (n : Int)
    (y : TotSpace Γ B n) (hy : totDiff Γ B n y = totZero Γ B (n + 1)) :
    ∃ (x : TotSpace Γ A n) (u : TotSpace Γ B (n - 1)),
      totDiff Γ A n x = totZero Γ A (n + 1) ∧
      totAdd Γ B n (totMap Γ φ n x)
        (cast (congrArg (TotSpace Γ B) (Int.sub_add_cancel n 1)) (totDiff Γ B (n - 1) u)) = y := by
  have hy0 : ∀ i, (B.d n).fn (y.1 i) = (B.obj (n + 1)).zero :=
    fun i => congrFun (congrArg Prod.fst hy) i
  have hy1 : ∀ j, Γ.d0 (B.obj n) y.1 j =
      cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1)) ((B.d (n - 1)).fn (y.2.1 j)) := by
    intro j
    have hj := congrFun (congrArg (fun p => p.2.1) hy) j
    simp only [totDiff, totZero] at hj
    have hj' := v_eq_of_add_neg_eq_zero (B.obj (n + 1 - 1)).toVec hj
    have hj2 := congrArg (cast (congrArg (fun k => (B.obj k).V) (Int.add_sub_cancel n 1))) hj'
    rw [cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega)] at hj2
    exact hj2
  have hy2 : ∀ l, (B.obj (n - 1)).add (Γ.d1 (B.obj (n - 1)) y.2.1 l)
      (cast (congrArg (fun k => (B.obj k).V) (by omega : n - 2 + 1 = n - 1))
        ((B.d (n - 2)).fn (y.2.2 l))) = (B.obj (n - 1)).zero := by
    intro l
    have hl := congrFun (congrArg (fun p => p.2.2) hy) l
    simp only [totDiff, totZero] at hl
    have hl' := congrArg (cast (congrArg (fun k => (B.obj k).V) (by omega : n + 1 - 2 = n - 1))) hl
    rw [cast_obj_add (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_zero (h := by omega), cast_obj_rfl (h := by omega)] at hl'
    exact hl'
  -- Step 1: lift y.1
  have hex0 : ∀ i, ∃ p : (A.obj n).V × (B.obj (n - 1)).V,
      (A.d n).fn p.1 = (A.obj (n + 1)).zero ∧
      (B.obj n).add ((φ.f n).fn p.1)
        (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1)) ((B.d (n - 1)).fn p.2)) = y.1 i := by
    intro i
    rcases hφ.1 n (y.1 i) (hy0 i) with ⟨xi, zi, hxi, hzi⟩
    exact ⟨(xi, zi), hxi, hzi⟩
  rcases fin_choose hex0 with ⟨p0, hp0⟩
  let x0 : Fin Γ.r0 → (A.obj n).V := fun i => (p0 i).1
  let u0 : Fin Γ.r0 → (B.obj (n - 1)).V := fun i => (p0 i).2
  have hx0_d : ∀ i, (A.d n).fn (x0 i) = (A.obj (n + 1)).zero := fun i => (hp0 i).1
  have hu0_eq : ∀ i, (B.obj n).add ((φ.f n).fn (x0 i))
      (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1)) ((B.d (n - 1)).fn (u0 i))) = y.1 i :=
    fun i => (hp0 i).2
  -- Step 2: lift y.2.1 - d0(u0)
  let y1' : Fin Γ.r1 → (B.obj (n - 1)).V :=
    fun j => (B.obj (n - 1)).add (y.2.1 j) ((B.obj (n - 1)).neg (Γ.d0 (B.obj (n - 1)) u0 j))
  have hy1'_d : ∀ j, (B.d (n - 1)).fn (y1' j) =
      cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1).symm)
        ((φ.f n).fn (Γ.d0 (A.obj n) x0 j)) := by
    intro j
    have hstep : cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1))
        ((B.d (n - 1)).fn (y1' j)) = (φ.f n).fn (Γ.d0 (A.obj n) x0 j) := by
      simp only [y1']
      rw [(B.d (n - 1)).map_add, lin_map_neg (B.d (n - 1)).toLinHom, cast_obj_add, cast_obj_neg,
          ← hy1 j, Γ.d0_nat (B.d (n - 1)), ← cast_obj_d0, Γ.d0_nat (φ.f n)] <;> try omega
      have hy0_eq : Γ.d0 (B.obj n) y.1 j =
          (B.obj n).add (Γ.d0 (B.obj n) (fun i => (φ.f n).fn (x0 i)) j)
            (Γ.d0 (B.obj n) (fun i => cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1))
              ((B.d (n - 1)).fn (u0 i))) j) := by
        rw [← Γ.d0_add]
        congr 1; funext i; exact (hu0_eq i).symm
      rw [hy0_eq, v_add_neg_cancel_right]
    have := congrArg (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1).symm)) hstep
    rw [cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega)] at this
    exact this
  have hd0x0_d : ∀ j, (A.d n).fn (Γ.d0 (A.obj n) x0 j) = (A.obj (n + 1)).zero := by
    intro j
    rw [Γ.d0_nat (A.d n)]
    have : (fun i => (A.d n).fn (x0 i)) = (fun _ => (A.obj (n + 1)).zero) := funext hx0_d
    rw [this, Γ.d0_zero]
  have hex1_0 : ∀ j, ∃ w : (A.obj (n - 1)).V,
      (A.d (n - 1)).fn w =
        cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel n 1).symm) (Γ.d0 (A.obj n) x0 j) :=
    fun j => hφ.2 n (Γ.d0 (A.obj n) x0 j) (y1' j) (hd0x0_d j) (hy1'_d j)
  rcases fin_choose hex1_0 with ⟨x1_0, hx1_0⟩
  let y1'' : Fin Γ.r1 → (B.obj (n - 1)).V :=
    fun j => (B.obj (n - 1)).add (y1' j) ((B.obj (n - 1)).neg ((φ.f (n - 1)).fn (x1_0 j)))
  have hy1''_d : ∀ j, (B.d (n - 1)).fn (y1'' j) = (B.obj (n - 1 + 1)).zero := by
    intro j
    simp only [y1'']
    rw [(B.d (n - 1)).map_add, lin_map_neg (B.d (n - 1)).toLinHom, ← φ.comm (n - 1),
        hx1_0 j, cast_obj_f, hy1'_d j, (B.obj (n - 1 + 1)).add_neg] <;> try omega
  have hex1_1 : ∀ j, ∃ p : (A.obj (n - 1)).V × (B.obj (n - 1 - 1)).V,
      (A.d (n - 1)).fn p.1 = (A.obj (n - 1 + 1)).zero ∧
      (B.obj (n - 1)).add ((φ.f (n - 1)).fn p.1)
        (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
          ((B.d (n - 1 - 1)).fn p.2)) = y1'' j := by
    intro j
    rcases hφ.1 (n - 1) (y1'' j) (hy1''_d j) with ⟨xj, zj, hxj, hzj⟩
    exact ⟨(xj, zj), hxj, hzj⟩
  rcases fin_choose hex1_1 with ⟨p1, hp1⟩
  let x1 : Fin Γ.r1 → (A.obj (n - 1)).V := fun j => (A.obj (n - 1)).add (x1_0 j) (p1 j).1
  let u1 : Fin Γ.r1 → (B.obj (n - 1 - 1)).V := fun j => (B.obj (n - 1 - 1)).neg (p1 j).2
  have hx1_d : ∀ j, (A.d (n - 1)).fn (x1 j) =
      cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel n 1).symm) (Γ.d0 (A.obj n) x0 j) := by
    intro j
    simp only [x1]
    rw [(A.d (n - 1)).map_add, hx1_0 j, (hp1 j).1, (A.obj (n - 1 + 1)).add_zero]
  have hu1_eq : ∀ j, (B.obj (n - 1)).add ((φ.f (n - 1)).fn (x1 j))
      ((B.obj (n - 1)).add (Γ.d0 (B.obj (n - 1)) u0 j)
        ((B.obj (n - 1)).neg (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
          ((B.d (n - 1 - 1)).fn (u1 j))))) = y.2.1 j := by
    intro j
    simp only [x1, u1]
    rw [(φ.f (n - 1)).map_add, lin_map_neg (B.d (n - 1 - 1)).toLinHom, cast_obj_neg, v_neg_neg] <;> try omega
    have hstep := (hp1 j).2
    simp only [y1'', y1'] at hstep
    rw [(B.obj (n - 1)).add_comm (Γ.d0 (B.obj (n - 1)) u0 j), ← (B.obj (n - 1)).add_assoc,
        (B.obj (n - 1)).add_assoc ((φ.f (n - 1)).fn (x1_0 j)), hstep]
    rw [(B.obj (n - 1)).add_comm ((φ.f (n - 1)).fn (x1_0 j)),
        (B.obj (n - 1)).add_assoc _ ((B.obj (n - 1)).neg ((φ.f (n - 1)).fn (x1_0 j))),
        v_neg_add, (B.obj (n - 1)).add_zero,
        (B.obj (n - 1)).add_assoc, v_neg_add, (B.obj (n - 1)).add_zero]
  -- Step 3: lift y.2.2 - d1(u1)
  have h12 : n - 1 - 1 = n - 2 := by omega
  let u1c : Fin Γ.r1 → (B.obj (n - 2)).V :=
    fun j => cast (congrArg (fun k => (B.obj k).V) h12) (u1 j)
  let y2' : Fin Γ.r2 → (B.obj (n - 2)).V :=
    fun l => (B.obj (n - 2)).add (y.2.2 l) ((B.obj (n - 2)).neg (Γ.d1 (B.obj (n - 2)) u1c l))
  let target2 : Fin Γ.r2 → (A.obj (n - 1)).V :=
    fun l => (A.obj (n - 1)).neg (Γ.d1 (A.obj (n - 1)) x1 l)
  have htarget2_d : ∀ l, (A.d (n - 1)).fn (target2 l) = (A.obj (n - 1 + 1)).zero := by
    intro l
    simp only [target2]
    rw [lin_map_neg (A.d (n - 1)).toLinHom, Γ.d1_nat (A.d (n - 1))]
    have hfun : (fun j => (A.d (n - 1)).fn (x1 j)) =
        (fun j => cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel n 1).symm)
          (Γ.d0 (A.obj n) x0 j)) := funext hx1_d
    rw [hfun, cast_obj_d1, Γ.d1_d0, cast_obj_zero, v_neg_zero] <;> try omega
  have hy2'_d : ∀ l, (B.d (n - 1 - 1)).fn
      (cast (congrArg (fun k => (B.obj k).V) h12.symm) (y2' l)) =
      cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1).symm)
        ((φ.f (n - 1)).fn (target2 l)) := by
    intro l
    have hstep : cast (congrArg (fun k => (B.obj k).V) (by omega : n - 2 + 1 = n - 1))
        ((B.d (n - 2)).fn (y2' l)) = (φ.f (n - 1)).fn (target2 l) := by
      simp only [y2', target2]
      rw [(B.d (n - 2)).map_add, lin_map_neg (B.d (n - 2)).toLinHom, cast_obj_add, cast_obj_neg,
          lin_map_neg (φ.f (n - 1)).toLinHom, Γ.d1_nat (φ.f (n - 1))] <;> try omega
      have hd_y2 : cast (congrArg (fun k => (B.obj k).V) (by omega : n - 2 + 1 = n - 1))
          ((B.d (n - 2)).fn (y.2.2 l)) = (B.obj (n - 1)).neg (Γ.d1 (B.obj (n - 1)) y.2.1 l) := by
        apply v_add_left_cancel (B.obj (n - 1)).toVec (z := Γ.d1 (B.obj (n - 1)) y.2.1 l)
        rw [hy2 l, (B.obj (n - 1)).add_neg]
      rw [hd_y2]
      have hd_d1u1 : cast (congrArg (fun k => (B.obj k).V) (by omega : n - 2 + 1 = n - 1))
          ((B.d (n - 2)).fn (Γ.d1 (B.obj (n - 2)) u1c l)) =
          Γ.d1 (B.obj (n - 1)) (fun j => cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
            ((B.d (n - 1 - 1)).fn (u1 j))) l := by
        rw [Γ.d1_nat (B.d (n - 2)), ← cast_obj_d1] <;> try omega
        congr 1; funext j
        simp only [u1c]
        rw [cast_obj_d, cast_obj_trans] <;> try omega
      rw [hd_d1u1]
      have hd1_y1 : Γ.d1 (B.obj (n - 1)) y.2.1 l =
          (B.obj (n - 1)).add (Γ.d1 (B.obj (n - 1)) (fun j => (φ.f (n - 1)).fn (x1 j)) l)
            ((B.obj (n - 1)).neg (Γ.d1 (B.obj (n - 1))
              (fun j => cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
                ((B.d (n - 1 - 1)).fn (u1 j))) l)) := by
        have hfun : y.2.1 = fun j => (B.obj (n - 1)).add ((φ.f (n - 1)).fn (x1 j))
            ((B.obj (n - 1)).add (Γ.d0 (B.obj (n - 1)) u0 j)
              ((B.obj (n - 1)).neg (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
                ((B.d (n - 1 - 1)).fn (u1 j))))) := funext (fun j => (hu1_eq j).symm)
        rw [hfun, Γ.d1_add, Γ.d1_add, Γ.d1_d0, v_zero_add, d1_neg]
      rw [hd1_y1, v_neg_add_rev, v_neg_neg, v_add_neg_cancel_right]
    rw [cast_obj_d] <;> try omega
    have := congrArg (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1).symm)) hstep
    rw [cast_obj_trans (h1 := by omega) (h2 := by omega)] at this
    exact this
  have hex2_0 : ∀ l, ∃ w : (A.obj (n - 1 - 1)).V,
      (A.d (n - 1 - 1)).fn w =
        cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel (n - 1) 1).symm) (target2 l) :=
    fun l => hφ.2 (n - 1) (target2 l)
      (cast (congrArg (fun k => (B.obj k).V) h12.symm) (y2' l)) (htarget2_d l) (hy2'_d l)
  rcases fin_choose hex2_0 with ⟨x2_0, hx2_0⟩
  let x2_0c : Fin Γ.r2 → (A.obj (n - 2)).V :=
    fun l => cast (congrArg (fun k => (A.obj k).V) h12) (x2_0 l)
  let y2'' : Fin Γ.r2 → (B.obj (n - 2)).V :=
    fun l => (B.obj (n - 2)).add (y2' l) ((B.obj (n - 2)).neg ((φ.f (n - 2)).fn (x2_0c l)))
  have hy2''_d : ∀ l, (B.d (n - 2)).fn (y2'' l) = (B.obj (n - 2 + 1)).zero := by
    intro l
    simp only [y2'', x2_0c]
    rw [(B.d (n - 2)).map_add, lin_map_neg (B.d (n - 2)).toLinHom, ← φ.comm (n - 2),
        cast_obj_d, hx2_0 l, cast_obj_trans, cast_obj_f] <;> try omega
    have hstep := congrArg (cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 - 1 + 1 = n - 2 + 1))) (hy2'_d l)
    rw [cast_obj_d (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega)] at hstep
    rw [cast_obj_trans (h1 := by omega) (h2 := by omega)] at hstep
    rw [hstep, (B.obj (n - 2 + 1)).add_neg]
  have hex2_1 : ∀ l, ∃ p : (A.obj (n - 2)).V × (B.obj (n - 2 - 1)).V,
      (A.d (n - 2)).fn p.1 = (A.obj (n - 2 + 1)).zero ∧
      (B.obj (n - 2)).add ((φ.f (n - 2)).fn p.1)
        (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 2) 1))
          ((B.d (n - 2 - 1)).fn p.2)) = y2'' l := by
    intro l
    rcases hφ.1 (n - 2) (y2'' l) (hy2''_d l) with ⟨xl, zl, hxl, hzl⟩
    exact ⟨(xl, zl), hxl, hzl⟩
  rcases fin_choose hex2_1 with ⟨p2, hp2⟩
  let x2 : Fin Γ.r2 → (A.obj (n - 2)).V := fun l => (A.obj (n - 2)).add (x2_0c l) (p2 l).1
  let u2 : Fin Γ.r2 → (B.obj (n - 1 - 2)).V :=
    fun l => cast (congrArg (fun k => (B.obj k).V) (by omega : n - 2 - 1 = n - 1 - 2)) (p2 l).2
  refine ⟨(x0, x1, x2), (u0, u1, u2), ?_, ?_⟩
  · apply totSpace_ext
    · intro i; exact hx0_d i
    · intro j
      simp only [totDiff, totZero]
      rw [hx1_d j, cast_obj_trans, (A.obj (n + 1 - 1)).add_neg] <;> try omega
    · intro l
      simp only [totDiff, totZero, x2, x2_0c]
      rw [(A.d (n - 2)).map_add, (hp2 l).1, (A.obj (n - 2 + 1)).add_zero,
          cast_obj_d, hx2_0 l, cast_obj_trans, cast_obj_trans] <;> try omega
      simp only [target2]
      rw [cast_obj_neg, (A.obj (n + 1 - 2)).add_neg] <;> try omega
  · rw [cast_totSpace_components (h := by omega)]
    apply totSpace_ext
    · intro i
      simp only [totAdd, totMap, totDiff]
      exact hu0_eq i
    · intro j
      simp only [totAdd, totMap, totDiff]
      rw [cast_obj_add, cast_obj_neg, cast_obj_trans, cast_obj_trans, cast_obj_rfl (h := by omega)] <;> try omega
      exact hu1_eq j
    · intro l
      simp only [totAdd, totMap, totDiff, x2, u2]
      rw [(φ.f (n - 2)).map_add, cast_obj_add, cast_obj_trans, cast_obj_trans] <;> try omega
      have hcast1 : cast (congrArg (fun k => (B.obj k).V)
          (Eq.trans (Int.add_sub_assoc (n - 1) 1 2).symm (congrArg (· - 2) (Int.sub_add_cancel n 1))))
          (Γ.d1 (B.obj (n - 1 - 1)) u1 l) = Γ.d1 (B.obj (n - 2)) u1c l := by
        simp only [u1c]; rw [cast_obj_d1 (h := by omega)]
      have hcast2 : cast (congrArg (fun k => (B.obj k).V)
          (Eq.trans (Eq.trans (congrArg (· + 1) (@Int.sub_eq_add_neg (n - 1) 2))
            (Eq.trans (Int.add_right_comm (n - 1) (-2) 1) (@Int.sub_eq_add_neg (n - 1 + 1) 2).symm))
            (congrArg (· - 2) (Int.sub_add_cancel n 1))))
          ((B.d (n - 1 - 2)).fn (cast (congrArg (fun k => (B.obj k).V) (by omega : n - 2 - 1 = n - 1 - 2)) (p2 l).2)) =
          cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 2) 1))
            ((B.d (n - 2 - 1)).fn (p2 l).2) := by
        rw [cast_obj_d (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega)]
      rw [hcast1, hcast2]
      have hstep := (hp2 l).2
      simp only [y2'', y2'] at hstep
      rw [(B.obj (n - 2)).add_comm (Γ.d1 (B.obj (n - 2)) u1c l),
          ← (B.obj (n - 2)).add_assoc, (B.obj (n - 2)).add_assoc ((φ.f (n - 2)).fn (x2_0c l)), hstep]
      rw [(B.obj (n - 2)).add_comm ((φ.f (n - 2)).fn (x2_0c l)),
          (B.obj (n - 2)).add_assoc _ ((B.obj (n - 2)).neg ((φ.f (n - 2)).fn (x2_0c l))),
          v_neg_add, (B.obj (n - 2)).add_zero,
          (B.obj (n - 2)).add_assoc, v_neg_add, (B.obj (n - 2)).add_zero]

/-- Constructive 3-step injectivity of totMap on hypercohomology for a quasi-isomorphism. -/
private lemma totMap_quasiIso_inj (Γ : CellRes2 F G) {A B : CochainCpx F G}
    (φ : CochainHom A B) (hφ : IsQuasiIso φ) (n : Int)
    (x : TotSpace Γ A n) (hx : totDiff Γ A n x = totZero Γ A (n + 1))
    (u : TotSpace Γ B (n - 1))
    (hu : totDiff Γ B (n - 1) u =
      cast (congrArg (TotSpace Γ B) (Int.sub_add_cancel n 1).symm) (totMap Γ φ n x)) :
    ∃ w : TotSpace Γ A (n - 1),
      totDiff Γ A (n - 1) w =
        cast (congrArg (TotSpace Γ A) (Int.sub_add_cancel n 1).symm) x := by
  have hx0 : ∀ i, (A.d n).fn (x.1 i) = (A.obj (n + 1)).zero :=
    fun i => congrFun (congrArg Prod.fst hx) i
  have hx1 : ∀ j, Γ.d0 (A.obj n) x.1 j =
      cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel n 1)) ((A.d (n - 1)).fn (x.2.1 j)) := by
    intro j
    have hj := congrFun (congrArg (fun p => p.2.1) hx) j
    simp only [totDiff, totZero] at hj
    have hj' := v_eq_of_add_neg_eq_zero (A.obj (n + 1 - 1)).toVec hj
    have hj2 := congrArg (cast (congrArg (fun k => (A.obj k).V) (Int.add_sub_cancel n 1))) hj'
    rw [cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega)] at hj2
    exact hj2
  have hx2 : ∀ l, (A.obj (n - 1)).add (Γ.d1 (A.obj (n - 1)) x.2.1 l)
      (cast (congrArg (fun k => (A.obj k).V) (by omega : n - 2 + 1 = n - 1))
        ((A.d (n - 2)).fn (x.2.2 l))) = (A.obj (n - 1)).zero := by
    intro l
    have hl := congrFun (congrArg (fun p => p.2.2) hx) l
    simp only [totDiff, totZero] at hl
    have hl' := congrArg (cast (congrArg (fun k => (A.obj k).V) (by omega : n + 1 - 2 = n - 1))) hl
    rw [cast_obj_add (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_zero (h := by omega), cast_obj_rfl (h := by omega)] at hl'
    exact hl'
  rw [cast_totSpace_components (h := (Int.sub_add_cancel n 1).symm)] at hu
  have hu0 : ∀ i, (B.d (n - 1)).fn (u.1 i) =
      cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1).symm) ((φ.f n).fn (x.1 i)) :=
    fun i => congrFun (congrArg Prod.fst hu) i
  have hu1 : ∀ j, (B.obj (n - 1)).add (Γ.d0 (B.obj (n - 1)) u.1 j)
      ((B.obj (n - 1)).neg (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
        ((B.d (n - 1 - 1)).fn (u.2.1 j)))) = (φ.f (n - 1)).fn (x.2.1 j) := by
    intro j
    have hj := congrFun (congrArg (fun p => p.2.1) hu) j
    simp only [totDiff, totMap] at hj
    have hj' := congrArg (cast (congrArg (fun k => (B.obj k).V) (Int.add_sub_cancel (n - 1) 1))) hj
    rw [cast_obj_add (h := by omega), cast_obj_neg (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega), cast_obj_rfl (h := by omega)] at hj'
    exact hj'
  have hu2 : ∀ l, (B.obj (n - 2)).add
      (Γ.d1 (B.obj (n - 2)) (fun j => cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 - 1 = n - 2)) (u.2.1 j)) l)
      (cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 - 2 + 1 = n - 2))
        ((B.d (n - 1 - 2)).fn (u.2.2 l))) = (φ.f (n - 2)).fn (x.2.2 l) := by
    intro l
    have hl := congrFun (congrArg (fun p => p.2.2) hu) l
    simp only [totDiff, totMap] at hl
    have hl' := congrArg (cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 + 1 - 2 = n - 2))) hl
    rw [cast_obj_add (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega)] at hl'
    rw [← cast_obj_d1 (h := by omega)] at hl'
    exact hl'
  -- Step 1: find w0
  have hex0_0 : ∀ i, ∃ w : (A.obj (n - 1)).V,
      (A.d (n - 1)).fn w =
        cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel n 1).symm) (x.1 i) :=
    fun i => hφ.2 n (x.1 i) (u.1 i) (hx0 i) (hu0 i)
  rcases fin_choose hex0_0 with ⟨w0_0, hw0_0⟩
  let u0' : Fin Γ.r0 → (B.obj (n - 1)).V :=
    fun i => (B.obj (n - 1)).add (u.1 i) ((B.obj (n - 1)).neg ((φ.f (n - 1)).fn (w0_0 i)))
  have hu0'_d : ∀ i, (B.d (n - 1)).fn (u0' i) = (B.obj (n - 1 + 1)).zero := by
    intro i
    simp only [u0']
    rw [(B.d (n - 1)).map_add, lin_map_neg (B.d (n - 1)).toLinHom, ← φ.comm (n - 1),
        hw0_0 i, cast_obj_f, hu0 i, (B.obj (n - 1 + 1)).add_neg] <;> try omega
  have hex0_1 : ∀ i, ∃ p : (A.obj (n - 1)).V × (B.obj (n - 1 - 1)).V,
      (A.d (n - 1)).fn p.1 = (A.obj (n - 1 + 1)).zero ∧
      (B.obj (n - 1)).add ((φ.f (n - 1)).fn p.1)
        (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
          ((B.d (n - 1 - 1)).fn p.2)) = u0' i := by
    intro i
    rcases hφ.1 (n - 1) (u0' i) (hu0'_d i) with ⟨wi, vi, hwi, hvi⟩
    exact ⟨(wi, vi), hwi, hvi⟩
  rcases fin_choose hex0_1 with ⟨q0, hq0⟩
  let w0 : Fin Γ.r0 → (A.obj (n - 1)).V := fun i => (A.obj (n - 1)).add (w0_0 i) (q0 i).1
  let v0 : Fin Γ.r0 → (B.obj (n - 1 - 1)).V := fun i => (q0 i).2
  have hw0_d : ∀ i, (A.d (n - 1)).fn (w0 i) =
      cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel n 1).symm) (x.1 i) := by
    intro i; simp only [w0]; rw [(A.d (n - 1)).map_add, hw0_0 i, (hq0 i).1, (A.obj (n - 1 + 1)).add_zero]
  have hv0_eq : ∀ i, u.1 i = (B.obj (n - 1)).add ((φ.f (n - 1)).fn (w0 i))
      (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
        ((B.d (n - 1 - 1)).fn (v0 i))) := by
    intro i
    have hstep := (hq0 i).2
    simp only [u0'] at hstep
    simp only [w0, v0]
    rw [(φ.f (n - 1)).map_add, (B.obj (n - 1)).add_assoc, hstep,
        (B.obj (n - 1)).add_comm (u.1 i), ← (B.obj (n - 1)).add_assoc,
        (B.obj (n - 1)).add_neg, v_zero_add]
  -- Step 2: find w1
  let x1' : Fin Γ.r1 → (A.obj (n - 1)).V :=
    fun j => (A.obj (n - 1)).add (Γ.d0 (A.obj (n - 1)) w0 j) ((A.obj (n - 1)).neg (x.2.1 j))
  have hx1'_d : ∀ j, (A.d (n - 1)).fn (x1' j) = (A.obj (n - 1 + 1)).zero := by
    intro j
    simp only [x1']
    rw [(A.d (n - 1)).map_add, lin_map_neg (A.d (n - 1)).toLinHom, Γ.d0_nat (A.d (n - 1))]
    have hfun : (fun i => (A.d (n - 1)).fn (w0 i)) =
        (fun i => cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel n 1).symm) (x.1 i)) :=
      funext hw0_d
    rw [hfun, cast_obj_d0, hx1 j, cast_obj_trans, cast_obj_rfl (h := by omega), (A.obj (n - 1 + 1)).add_neg] <;> try omega
  let u1' : Fin Γ.r1 → (B.obj (n - 1 - 1)).V :=
    fun j => (B.obj (n - 1 - 1)).add (u.2.1 j) ((B.obj (n - 1 - 1)).neg (Γ.d0 (B.obj (n - 1 - 1)) v0 j))
  have hu1'_d : ∀ j, (B.d (n - 1 - 1)).fn (u1' j) =
      cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1).symm)
        ((φ.f (n - 1)).fn (x1' j)) := by
    intro j
    have hstep : cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
        ((B.d (n - 1 - 1)).fn (u1' j)) = (φ.f (n - 1)).fn (x1' j) := by
      simp only [u1', x1']
      rw [(B.d (n - 1 - 1)).map_add, lin_map_neg (B.d (n - 1 - 1)).toLinHom,
          cast_obj_add, cast_obj_neg, (φ.f (n - 1)).map_add, lin_map_neg (φ.f (n - 1)).toLinHom,
          Γ.d0_nat (φ.f (n - 1)), Γ.d0_nat (B.d (n - 1 - 1)), ← cast_obj_d0] <;> try omega
      have hdu1 : cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1))
          ((B.d (n - 1 - 1)).fn (u.2.1 j)) =
          (B.obj (n - 1)).add (Γ.d0 (B.obj (n - 1)) u.1 j)
            ((B.obj (n - 1)).neg ((φ.f (n - 1)).fn (x.2.1 j))) := by
        apply v_add_right_cancel (B.obj (n - 1)).toVec (z := (φ.f (n - 1)).fn (x.2.1 j))
        rw [(B.obj (n - 1)).add_assoc, v_neg_add, (B.obj (n - 1)).add_zero, ← hu1 j,
            (B.obj (n - 1)).add_comm (Γ.d0 (B.obj (n - 1)) u.1 j),
            ← (B.obj (n - 1)).add_assoc, (B.obj (n - 1)).add_neg, v_zero_add]
      rw [hdu1]
      have hd0u : Γ.d0 (B.obj (n - 1)) u.1 j =
          (B.obj (n - 1)).add (Γ.d0 (B.obj (n - 1)) (fun i => (φ.f (n - 1)).fn (w0 i)) j)
            (Γ.d0 (B.obj (n - 1)) (fun i => cast (congrArg (fun k => (B.obj k).V)
              (Int.sub_add_cancel (n - 1) 1)) ((B.d (n - 1 - 1)).fn (v0 i))) j) := by
        rw [← Γ.d0_add]; congr 1; funext i; exact hv0_eq i
      rw [hd0u, (B.obj (n - 1)).add_assoc (Γ.d0 (B.obj (n - 1)) (fun i => (φ.f (n - 1)).fn (w0 i)) j),
          (B.obj (n - 1)).add_comm _ ((B.obj (n - 1)).neg ((φ.f (n - 1)).fn (x.2.1 j))),
          ← (B.obj (n - 1)).add_assoc, v_add_neg_cancel_right]
    have := congrArg (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1) 1).symm)) hstep
    rw [cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega)] at this
    exact this
  have hex1_0 : ∀ j, ∃ w : (A.obj (n - 1 - 1)).V,
      (A.d (n - 1 - 1)).fn w =
        cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel (n - 1) 1).symm) (x1' j) :=
    fun j => hφ.2 (n - 1) (x1' j) (u1' j) (hx1'_d j) (hu1'_d j)
  rcases fin_choose hex1_0 with ⟨w1_0, hw1_0⟩
  let u1'' : Fin Γ.r1 → (B.obj (n - 1 - 1)).V :=
    fun j => (B.obj (n - 1 - 1)).add (u1' j) ((B.obj (n - 1 - 1)).neg ((φ.f (n - 1 - 1)).fn (w1_0 j)))
  have hu1''_d : ∀ j, (B.d (n - 1 - 1)).fn (u1'' j) = (B.obj (n - 1 - 1 + 1)).zero := by
    intro j
    simp only [u1'']
    rw [(B.d (n - 1 - 1)).map_add, lin_map_neg (B.d (n - 1 - 1)).toLinHom, ← φ.comm (n - 1 - 1),
        hw1_0 j, cast_obj_f, hu1'_d j, (B.obj (n - 1 - 1 + 1)).add_neg] <;> try omega
  have hex1_1 : ∀ j, ∃ p : (A.obj (n - 1 - 1)).V × (B.obj (n - 1 - 1 - 1)).V,
      (A.d (n - 1 - 1)).fn p.1 = (A.obj (n - 1 - 1 + 1)).zero ∧
      (B.obj (n - 1 - 1)).add ((φ.f (n - 1 - 1)).fn p.1)
        (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1 - 1) 1))
          ((B.d (n - 1 - 1 - 1)).fn p.2)) = u1'' j := by
    intro j
    rcases hφ.1 (n - 1 - 1) (u1'' j) (hu1''_d j) with ⟨wj, vj, hwj, hvj⟩
    exact ⟨(wj, vj), hwj, hvj⟩
  rcases fin_choose hex1_1 with ⟨q1, hq1⟩
  let w1 : Fin Γ.r1 → (A.obj (n - 1 - 1)).V := fun j => (A.obj (n - 1 - 1)).add (w1_0 j) (q1 j).1
  let v1 : Fin Γ.r1 → (B.obj (n - 1 - 1 - 1)).V := fun j => (q1 j).2
  have hw1_d : ∀ j, (A.d (n - 1 - 1)).fn (w1 j) =
      cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel (n - 1) 1).symm) (x1' j) := by
    intro j; simp only [w1]
    rw [(A.d (n - 1 - 1)).map_add, hw1_0 j, (hq1 j).1, (A.obj (n - 1 - 1 + 1)).add_zero]
  have hv1_eq : ∀ j, u.2.1 j =
      (B.obj (n - 1 - 1)).add ((φ.f (n - 1 - 1)).fn (w1 j))
        ((B.obj (n - 1 - 1)).add (Γ.d0 (B.obj (n - 1 - 1)) v0 j)
          (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 1 - 1) 1))
            ((B.d (n - 1 - 1 - 1)).fn (v1 j)))) := by
    intro j
    have hstep := (hq1 j).2
    simp only [u1'', u1'] at hstep
    simp only [w1, v1]
    rw [(φ.f (n - 1 - 1)).map_add,
        (B.obj (n - 1 - 1)).add_comm (Γ.d0 (B.obj (n - 1 - 1)) v0 j),
        ← (B.obj (n - 1 - 1)).add_assoc, (B.obj (n - 1 - 1)).add_assoc ((φ.f (n - 1 - 1)).fn (w1_0 j)),
        hstep]
    rw [(B.obj (n - 1 - 1)).add_comm ((φ.f (n - 1 - 1)).fn (w1_0 j)),
        (B.obj (n - 1 - 1)).add_assoc _ ((B.obj (n - 1 - 1)).neg ((φ.f (n - 1 - 1)).fn (w1_0 j))),
        v_neg_add, (B.obj (n - 1 - 1)).add_zero,
        (B.obj (n - 1 - 1)).add_assoc, v_neg_add, (B.obj (n - 1 - 1)).add_zero]
  -- Step 3: find w2
  have h12 : n - 1 - 1 = n - 2 := by omega
  let w1c : Fin Γ.r1 → (A.obj (n - 2)).V :=
    fun j => cast (congrArg (fun k => (A.obj k).V) h12) (w1 j)
  let x2' : Fin Γ.r2 → (A.obj (n - 2)).V :=
    fun l => (A.obj (n - 2)).add (x.2.2 l) ((A.obj (n - 2)).neg (Γ.d1 (A.obj (n - 2)) w1c l))
  have hx2'_d : ∀ l, (A.d (n - 2)).fn (x2' l) = (A.obj (n - 2 + 1)).zero := by
    intro l
    have hstep : cast (congrArg (fun k => (A.obj k).V) (by omega : n - 2 + 1 = n - 1))
        ((A.d (n - 2)).fn (x2' l)) = (A.obj (n - 1)).zero := by
      simp only [x2']
      rw [(A.d (n - 2)).map_add, lin_map_neg (A.d (n - 2)).toLinHom, cast_obj_add, cast_obj_neg,
          Γ.d1_nat (A.d (n - 2)), ← cast_obj_d1] <;> try omega
      have hfun : (fun j => cast (congrArg (fun k => (A.obj k).V) (by omega : n - 2 + 1 = n - 1))
          ((A.d (n - 2)).fn (w1c j))) = x1' := by
        funext j; simp only [w1c]
        rw [cast_obj_d, hw1_d j, cast_obj_trans, cast_obj_trans, cast_obj_rfl (h := by omega)] <;> try omega
      rw [hfun]
      have hd1x1' : Γ.d1 (A.obj (n - 1)) x1' l = (A.obj (n - 1)).neg (Γ.d1 (A.obj (n - 1)) x.2.1 l) := by
        simp only [x1']
        rw [Γ.d1_add, Γ.d1_d0, v_zero_add, d1_neg]
      rw [hd1x1', v_neg_neg, (A.obj (n - 1)).add_comm, hx2 l]
    have := congrArg (cast (congrArg (fun k => (A.obj k).V) (by omega : n - 1 = n - 2 + 1))) hstep
    rw [cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega), cast_obj_zero (h := by omega)] at this
    exact this
  let u2' : Fin Γ.r2 → (B.obj (n - 2 - 1)).V :=
    fun l => (B.obj (n - 2 - 1)).add
      (cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 - 2 = n - 2 - 1)) (u.2.2 l))
      (Γ.d1 (B.obj (n - 2 - 1)) (fun j => cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 - 1 - 1 = n - 2 - 1)) (v1 j)) l)
  have hu2'_d : ∀ l, (B.d (n - 2 - 1)).fn (u2' l) =
      cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 2) 1).symm)
        ((φ.f (n - 2)).fn (x2' l)) := by
    intro l
    have hstep : cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 2) 1))
        ((B.d (n - 2 - 1)).fn (u2' l)) = (φ.f (n - 2)).fn (x2' l) := by
      simp only [u2', x2']
      rw [(B.d (n - 2 - 1)).map_add, cast_obj_add, cast_obj_d, cast_obj_trans,
          Γ.d1_nat (B.d (n - 2 - 1)), ← cast_obj_d1,
          (φ.f (n - 2)).map_add, lin_map_neg (φ.f (n - 2)).toLinHom, Γ.d1_nat (φ.f (n - 2))] <;> try omega
      have hdu2 : cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 - 2 + 1 = n - 2))
          ((B.d (n - 1 - 2)).fn (u.2.2 l)) =
          (B.obj (n - 2)).add ((φ.f (n - 2)).fn (x.2.2 l))
            ((B.obj (n - 2)).neg (Γ.d1 (B.obj (n - 2))
              (fun j => cast (congrArg (fun k => (B.obj k).V) h12) (u.2.1 j)) l)) := by
        apply v_add_left_cancel (B.obj (n - 2)).toVec
          (z := Γ.d1 (B.obj (n - 2)) (fun j => cast (congrArg (fun k => (B.obj k).V) h12) (u.2.1 j)) l)
        rw [hu2 l, (B.obj (n - 2)).add_comm ((φ.f (n - 2)).fn (x.2.2 l)),
            ← (B.obj (n - 2)).add_assoc, (B.obj (n - 2)).add_neg, v_zero_add]
      rw [hdu2]
      have hd1u : Γ.d1 (B.obj (n - 2)) (fun j => cast (congrArg (fun k => (B.obj k).V) h12) (u.2.1 j)) l =
          (B.obj (n - 2)).add (Γ.d1 (B.obj (n - 2)) (fun j => (φ.f (n - 2)).fn (w1c j)) l)
            (Γ.d1 (B.obj (n - 2)) (fun j => cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 2) 1))
              ((B.d (n - 2 - 1)).fn (cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 - 1 - 1 = n - 2 - 1)) (v1 j)))) l) := by
        rw [← Γ.d1_add]
        have hfun : (fun j => cast (congrArg (fun k => (B.obj k).V) h12) (u.2.1 j)) =
            fun j => (B.obj (n - 2)).add ((φ.f (n - 2)).fn (w1c j))
              ((B.obj (n - 2)).add (Γ.d0 (B.obj (n - 2))
                (fun i => cast (congrArg (fun k => (B.obj k).V) h12) (v0 i)) j)
                (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 2) 1))
                  ((B.d (n - 2 - 1)).fn (cast (congrArg (fun k => (B.obj k).V) (by omega : n - 1 - 1 - 1 = n - 2 - 1)) (v1 j))))) := by
          funext j
          rw [hv1_eq j, cast_obj_add, cast_obj_add] <;> try omega
          congr 1
          · simp only [w1c]; rw [cast_obj_f (h := by omega)]
          · congr 1
            · rw [cast_obj_d0 (h := by omega)]
            · rw [cast_obj_d (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega)]
        rw [hfun, Γ.d1_add, Γ.d1_add, Γ.d1_d0, v_zero_add, ← Γ.d1_add]
      rw [hd1u, v_neg_add_rev, (B.obj (n - 2)).add_assoc ((φ.f (n - 2)).fn (x.2.2 l)),
          (B.obj (n - 2)).add_assoc ((B.obj (n - 2)).neg (Γ.d1 (B.obj (n - 2)) (fun j => (φ.f (n - 2)).fn (w1c j)) l)),
          v_neg_add, (B.obj (n - 2)).add_zero]
    have := congrArg (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel (n - 2) 1).symm)) hstep
    rw [cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega)] at this
    exact this
  have hex2 : ∀ l, ∃ w : (A.obj (n - 2 - 1)).V,
      (A.d (n - 2 - 1)).fn w =
        cast (congrArg (fun k => (A.obj k).V) (Int.sub_add_cancel (n - 2) 1).symm) (x2' l) :=
    fun l => hφ.2 (n - 2) (x2' l) (u2' l) (hx2'_d l) (hu2'_d l)
  rcases fin_choose hex2 with ⟨w2_raw, hw2_raw⟩
  let w2 : Fin Γ.r2 → (A.obj (n - 1 - 2)).V :=
    fun l => cast (congrArg (fun k => (A.obj k).V) (by omega : n - 2 - 1 = n - 1 - 2)) (w2_raw l)
  refine ⟨(w0, w1, w2), ?_⟩
  rw [cast_totSpace_components (h := by omega)]
  apply totSpace_ext
  · intro i; exact hw0_d i
  · intro j
    simp only [totDiff]
    rw [hw1_d j, cast_obj_trans] <;> try omega
    have hstep : cast (congrArg (fun k => (A.obj k).V) (Int.add_sub_cancel (n - 1) 1).symm)
        ((A.obj (n - 1)).add (Γ.d0 (A.obj (n - 1)) w0 j) ((A.obj (n - 1)).neg (x1' j))) =
        cast (congrArg (fun k => (A.obj k).V) (congrArg (· - 1) (Int.sub_add_cancel n 1).symm)) (x.2.1 j) := by
      simp only [x1']
      rw [v_neg_add_rev, v_neg_neg, ← (A.obj (n - 1)).add_assoc, (A.obj (n - 1)).add_neg, v_zero_add]
    rw [cast_obj_add (h := by omega), cast_obj_neg (h := by omega)] at hstep
    exact hstep
  · intro l
    simp only [totDiff, w2]
    rw [cast_obj_d, hw2_raw l, cast_obj_trans, cast_obj_trans] <;> try omega
    have hstep : cast (congrArg (fun k => (A.obj k).V) (by omega : n - 2 = n - 1 + 1 - 2))
        ((A.obj (n - 2)).add (Γ.d1 (A.obj (n - 2)) w1c l) (x2' l)) =
        cast (congrArg (fun k => (A.obj k).V) (congrArg (· - 2) (Int.sub_add_cancel n 1).symm)) (x.2.2 l) := by
      simp only [x2']
      rw [(A.obj (n - 2)).add_comm (x.2.2 l), ← (A.obj (n - 2)).add_assoc,
          (A.obj (n - 2)).add_neg, v_zero_add]
    rw [cast_obj_add (h := by omega)] at hstep
    have hc1 : cast (congrArg (fun k => (A.obj k).V) (by omega : n - 2 = n - 1 + 1 - 2))
        (Γ.d1 (A.obj (n - 2)) w1c l) =
        cast (congrArg (fun k => (A.obj k).V) (Int.add_sub_assoc (n - 1) 1 2).symm)
          (Γ.d1 (A.obj (n - 1 - 1)) w1 l) := by
      simp only [w1c]; rw [cast_obj_d1 (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega)]
    rw [hc1] at hstep
    exact hstep

private lemma hyperMap_bijective_of_quasiIso (Γ : CellRes2 F G) {A B : CochainCpx F G}
    (φ : CochainHom A B) (hφ : IsQuasiIso φ) (n : Int) :
    Function.Bijective (hyperMap Γ φ n).fn := by
  constructor
  · intro x1 x2 h12
    refine Quot.inductionOn x1 (fun a => Quot.inductionOn x2 (fun b => ?_)) h12
    intro h
    have hrel := hyperRel_of_quot_eq Γ B n h
    rcases hrel with ⟨u, hu⟩
    have hx_diff : totDiff Γ A n (totAdd Γ A n a.1 (totNeg Γ A n b.1)) = totZero Γ A (n + 1) := by
      rw [totDiff_add, totDiff_neg, a.2, b.2]
      exact totSpace_ext (fun _ => by simp [totAdd, totNeg, totZero, v_neg_zero, (A.obj (n + 1)).add_zero])
        (fun _ => by simp [totAdd, totNeg, totZero, v_neg_zero, (A.obj (n + 1 - 1)).add_zero])
        (fun _ => by simp [totAdd, totNeg, totZero, v_neg_zero, (A.obj (n + 1 - 2)).add_zero])
    rw [← totMap_neg, ← totMap_add] at hu
    rcases totMap_quasiIso_inj Γ φ hφ n (totAdd Γ A n a.1 (totNeg Γ A n b.1)) hx_diff u hu with ⟨w, hw⟩
    exact Quot.sound ⟨w, hw⟩
  · intro y
    refine Quot.inductionOn y (fun b => ?_)
    rcases totMap_quasiIso_surj Γ φ hφ n b.1 b.2 with ⟨x, u, hx, hxu⟩
    refine ⟨Quot.mk _ ⟨x, hx⟩, ?_⟩
    apply Quot.sound
    refine ⟨totNeg Γ B (n - 1) u, ?_⟩
    rw [totDiff_neg]
    have h1 := congrArg (cast (congrArg (TotSpace Γ B) (Int.sub_add_cancel n 1).symm)) hxu
    rw [cast_totAdd (h := (Int.sub_add_cancel n 1).symm)] at h1
    have h2 := cast_tot_symm_cancel Γ B (Int.sub_add_cancel n 1) (totDiff Γ B (n - 1) u)
    rw [h2] at h1
    rw [cast_totAdd (h := (Int.sub_add_cancel n 1).symm),
        cast_totNeg (h := (Int.sub_add_cancel n 1).symm), ← h1, totNeg_add_rev,
        ← totAdd_assoc, totAdd_neg, totAdd_comm, totAdd_zero]

private lemma hyperVec_linIsoEquiv_of_derivedIso (Γ : CellRes2 F G) {A B : CochainCpx F G}
    (h : DerivedIso A B) (n : Int) :
    LinIsoEquiv (HyperVec Γ A n) (HyperVec Γ B n) := by
  induction h with
  | refl A => exact LinIsoEquiv.refl _
  | fwd φ hφ => exact LinIsoEquiv.fwd (hyperMap Γ φ n) (hyperMap_bijective_of_quasiIso Γ φ hφ n)
  | bwd φ hφ => exact LinIsoEquiv.bwd (hyperMap Γ φ n) (hyperMap_bijective_of_quasiIso Γ φ hφ n)
  | trans _ _ ih1 ih2 => exact LinIsoEquiv.trans ih1 ih2

private def twistHom (χ : Char1 F G) {A B : CochainCpx F G} (φ : CochainHom A B) :
    CochainHom (twistCpx χ A) (twistCpx χ B) where
  f := fun n =>
    { toLinHom := (φ.f n).toLinHom
      map_act := fun g x => by
        change (φ.f n).fn ((A.obj n).smul (χ.chi g) ((A.obj n).act g x)) =
          (B.obj n).smul (χ.chi g) ((B.obj n).act g ((φ.f n).fn x))
        rw [(φ.f n).map_smul]
        exact congrArg ((B.obj n).smul (χ.chi g)) ((φ.f n).map_act g x) }
  comm := φ.comm

private lemma twistHom_quasiIso (χ : Char1 F G) {A B : CochainCpx F G} (φ : CochainHom A B)
    (hφ : IsQuasiIso φ) : IsQuasiIso (twistHom χ φ) := hφ

private lemma derivedIso_twist (χ : Char1 F G) {A B : CochainCpx F G} (h : DerivedIso A B) :
    DerivedIso (twistCpx χ A) (twistCpx χ B) := by
  induction h with
  | refl A => exact DerivedIso.refl _
  | fwd φ hφ => exact DerivedIso.fwd (twistHom χ φ) (twistHom_quasiIso χ φ hφ)
  | bwd φ hφ => exact DerivedIso.bwd (twistHom χ φ) (twistHom_quasiIso χ φ hφ)
  | trans _ _ ih1 ih2 => exact DerivedIso.trans ih1 ih2

/-- Part 2: Twisted hypercohomology invariance under DerivedIso. -/
private theorem part2_proof (F : FieldF) (G : Grp) (Γ : CellRes2 F G) (χ : Char1 F G)
    (A B : CochainCpx F G) (n : Int) (WA WB : Vec F)
    (φA : HyperType Γ (twistCpx χ A) n → WA.V)
    (φB : HyperType Γ (twistCpx χ B) n → WB.V)
    (hAB : DerivedIso A B)
    (hφA_lin : IsHyperLinMap Γ (twistCpx χ A) n WA φA) (hφA_bij : Function.Bijective φA)
    (hφB_lin : IsHyperLinMap Γ (twistCpx χ B) n WB φB) (hφB_bij : Function.Bijective φB) :
    LinIsoEquiv WA WB := by
  have h1 : LinIsoEquiv WA (HyperVec Γ (twistCpx χ A) n) :=
    LinIsoEquiv.bwd (linHomOfHyperLinMap Γ (twistCpx χ A) n WA φA hφA_lin) hφA_bij
  have h2 : LinIsoEquiv (HyperVec Γ (twistCpx χ A) n) (HyperVec Γ (twistCpx χ B) n) :=
    hyperVec_linIsoEquiv_of_derivedIso Γ (derivedIso_twist χ hAB) n
  have h3 : LinIsoEquiv (HyperVec Γ (twistCpx χ B) n) WB :=
    LinIsoEquiv.fwd (linHomOfHyperLinMap Γ (twistCpx χ B) n WB φB hφB_lin) hφB_bij
  exact LinIsoEquiv.trans h1 (LinIsoEquiv.trans h2 h3)

end TotSpaceSection

-- ============================================================================
-- Section 3: Part 1 — Deligne's Splitting Criterion (IsFormalSplit -> LerayDegeneratesAtE2)
-- ============================================================================

section Part1Section

variable {F : FieldF} {G : Grp}

private lemma isInTruncLe_zero (C : CochainCpx F G) (q n : Int) :
    IsInTruncLe C q n (C.obj n).zero :=
  ⟨fun _ => (C.d n).map_zero, fun _ => rfl⟩

private lemma isInTruncLe_add (C : CochainCpx F G) (q n : Int) {x y : (C.obj n).V}
    (hx : IsInTruncLe C q n x) (hy : IsInTruncLe C q n y) :
    IsInTruncLe C q n ((C.obj n).add x y) :=
  ⟨fun h => by rw [(C.d n).map_add, hx.1 h, hy.1 h, (C.obj (n + 1)).add_zero],
   fun h => by rw [hx.2 h, hy.2 h, (C.obj n).add_zero]⟩

private lemma isInTruncLe_neg (C : CochainCpx F G) (q n : Int) {x : (C.obj n).V}
    (hx : IsInTruncLe C q n x) :
    IsInTruncLe C q n ((C.obj n).neg x) :=
  ⟨fun h => by rw [lin_map_neg (C.d n).toLinHom, hx.1 h, v_neg_zero],
   fun h => by rw [hx.2 h, v_neg_zero]⟩

private lemma isInTruncLe_smul (C : CochainCpx F G) (q n : Int) (c : F.K) {x : (C.obj n).V}
    (hx : IsInTruncLe C q n x) :
    IsInTruncLe C q n ((C.obj n).smul c x) :=
  ⟨fun h => by rw [(C.d n).map_smul, hx.1 h, v_smul_zero],
   fun h => by rw [hx.2 h, v_smul_zero]⟩

private lemma isInTruncLe_act (C : CochainCpx F G) (q n : Int) (g : G.G) {x : (C.obj n).V}
    (hx : IsInTruncLe C q n x) :
    IsInTruncLe C q n ((C.obj n).act g x) :=
  ⟨fun h => by rw [(C.d n).map_act, hx.1 h, (C.obj (n + 1)).act_zero],
   fun h => by rw [hx.2 h, (C.obj n).act_zero]⟩

private lemma isInTruncLe_d (C : CochainCpx F G) (q n : Int) {x : (C.obj n).V}
    (hx : IsInTruncLe C q n x) :
    IsInTruncLe C q (n + 1) ((C.d n).fn x) := by
  constructor
  · intro _; exact C.d_sq n x
  · intro hlt
    by_cases heq : n = q
    · exact hx.1 heq
    · have hlt' : q < n := by omega
      rw [hx.2 hlt', (C.d n).map_zero]

private lemma isInTruncLe_mono (C : CochainCpx F G) {q1 q2 n : Int} (hq : q1 ≤ q2)
    {x : (C.obj n).V} (hx : IsInTruncLe C q1 n x) :
    IsInTruncLe C q2 n x := by
  constructor
  · intro h
    by_cases hlt : q1 < n
    · rw [hx.2 hlt, (C.d n).map_zero]
    · exact hx.1 (by omega)
  · intro h; exact hx.2 (by omega)

private lemma isInTruncLe_map {A B : CochainCpx F G} (φ : CochainHom A B) (q n : Int)
    {x : (A.obj n).V} (hx : IsInTruncLe A q n x) :
    IsInTruncLe B q n ((φ.f n).fn x) :=
  ⟨fun h => by rw [← φ.comm n, hx.1 h, (φ.f (n + 1)).map_zero],
   fun h => by rw [hx.2 h, (φ.f n).map_zero]⟩

private lemma isInTruncLe_cast (C : CochainCpx F G) (q : Int) {a b : Int} {h : a = b}
    {x : (C.obj a).V} (hx : IsInTruncLe C q a x) :
    IsInTruncLe C q b (cast (congrArg (fun k => (C.obj k).V) h) x) := by
  subst h; exact hx

/-- Canonical truncation subcomplex tau_{<= q} C. -/
private def truncLeRep (C : CochainCpx F G) (q n : Int) : Rep F G where
  V := { x : (C.obj n).V // IsInTruncLe C q n x }
  zero := ⟨(C.obj n).zero, isInTruncLe_zero C q n⟩
  add := fun x y => ⟨(C.obj n).add x.1 y.1, isInTruncLe_add C q n x.2 y.2⟩
  neg := fun x => ⟨(C.obj n).neg x.1, isInTruncLe_neg C q n x.2⟩
  smul := fun c x => ⟨(C.obj n).smul c x.1, isInTruncLe_smul C q n c x.2⟩
  add_assoc := fun x y z => Subtype.ext ((C.obj n).add_assoc x.1 y.1 z.1)
  add_comm := fun x y => Subtype.ext ((C.obj n).add_comm x.1 y.1)
  add_zero := fun x => Subtype.ext ((C.obj n).add_zero x.1)
  add_neg := fun x => Subtype.ext ((C.obj n).add_neg x.1)
  smul_add := fun c x y => Subtype.ext ((C.obj n).smul_add c x.1 y.1)
  add_smul := fun c d x => Subtype.ext ((C.obj n).add_smul c d x.1)
  mul_smul := fun c d x => Subtype.ext ((C.obj n).mul_smul c d x.1)
  one_smul := fun x => Subtype.ext ((C.obj n).one_smul x.1)
  act := fun g x => ⟨(C.obj n).act g x.1, isInTruncLe_act C q n g x.2⟩
  act_one := fun x => Subtype.ext ((C.obj n).act_one x.1)
  act_mul := fun g h x => Subtype.ext ((C.obj n).act_mul g h x.1)
  act_zero := fun g => Subtype.ext ((C.obj n).act_zero g)
  act_add := fun g x y => Subtype.ext ((C.obj n).act_add g x.1 y.1)
  act_smul := fun g c x => Subtype.ext ((C.obj n).act_smul g c x.1)

private def truncLeIncl (C : CochainCpx F G) (q n : Int) :
    RepHom (truncLeRep C q n) (C.obj n) where
  fn := Subtype.val
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun _ _ => rfl

private def truncLeCpx (C : CochainCpx F G) (q : Int) : CochainCpx F G where
  obj := fun n => truncLeRep C q n
  d := fun n =>
    { fn := fun x => ⟨(C.d n).fn x.1, isInTruncLe_d C q n x.2⟩
      map_zero := Subtype.ext (C.d n).map_zero
      map_add := fun x y => Subtype.ext ((C.d n).map_add x.1 y.1)
      map_smul := fun c x => Subtype.ext ((C.d n).map_smul c x.1)
      map_act := fun g x => Subtype.ext ((C.d n).map_act g x.1) }
  d_sq := fun n x => Subtype.ext (C.d_sq n x.1)

private def truncLeInclHom (C : CochainCpx F G) (q : Int) :
    CochainHom (truncLeCpx C q) C where
  f := fun n => truncLeIncl C q n
  comm := fun _ _ => rfl

private def truncLeHom {A B : CochainCpx F G} (φ : CochainHom A B) (q : Int) :
    CochainHom (truncLeCpx A q) (truncLeCpx B q) where
  f := fun n =>
    { fn := fun x => ⟨(φ.f n).fn x.1, isInTruncLe_map φ q n x.2⟩
      map_zero := Subtype.ext (φ.f n).map_zero
      map_add := fun x y => Subtype.ext ((φ.f n).map_add x.1 y.1)
      map_smul := fun c x => Subtype.ext ((φ.f n).map_smul c x.1)
      map_act := fun g x => Subtype.ext ((φ.f n).map_act g x.1) }
  comm := fun n x => Subtype.ext (φ.comm n x.1)

private lemma truncLe_val_cast (C : CochainCpx F G) (q : Int) {a b : Int} {h : a = b}
    (x : ((truncLeCpx C q).obj a).V) :
    (cast (congrArg (fun k => ((truncLeCpx C q).obj k).V) h) x).1 =
    cast (congrArg (fun k => (C.obj k).V) h) x.1 := by
  subst h; rfl

private lemma truncLeHom_quasiIso {A B : CochainCpx F G} (φ : CochainHom A B)
    (hφ : IsQuasiIso φ) (q : Int) : IsQuasiIso (truncLeHom φ q) := by
  constructor
  · intro n y hy
    by_cases hgt : q < n
    · refine ⟨((truncLeCpx A q).obj n).zero, ((truncLeCpx B q).obj (n - 1)).zero,
        ((truncLeCpx A q).d n).map_zero, ?_⟩
      apply Subtype.ext
      rw [y.2.2 hgt]
      change (B.obj n).add ((φ.f n).fn (A.obj n).zero)
        (cast (congrArg (fun k => ((truncLeCpx B q).obj k).V) (Int.sub_add_cancel n 1))
          (((truncLeCpx B q).d (n - 1)).fn ((truncLeCpx B q).obj (n - 1)).zero)).1 = (B.obj n).zero
      rw [truncLe_val_cast (h := Int.sub_add_cancel n 1), (φ.f n).map_zero]
      change (B.obj n).add (B.obj n).zero (cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1)) ((B.d (n - 1)).fn (B.obj (n - 1)).zero)) = (B.obj n).zero
      rw [(B.d (n - 1)).map_zero, cast_obj_zero (h := Int.sub_add_cancel n 1), (B.obj n).add_zero]
    · have hy_val : (B.d n).fn y.1 = (B.obj (n + 1)).zero := congrArg Subtype.val hy
      rcases hφ.1 n y.1 hy_val with ⟨x, z, hx, hxz⟩
      have hx_tr : IsInTruncLe A q n x := ⟨fun _ => hx, fun h => absurd h hgt⟩
      have hz_tr : IsInTruncLe B q (n - 1) z := ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      refine ⟨⟨x, hx_tr⟩, ⟨z, hz_tr⟩, Subtype.ext hx, Subtype.ext ?_⟩
      change (B.obj n).add ((φ.f n).fn x)
        (cast (congrArg (fun k => ((truncLeCpx B q).obj k).V) (Int.sub_add_cancel n 1))
          ⟨(B.d (n - 1)).fn z, isInTruncLe_d B q (n - 1) hz_tr⟩).1 = y.1
      erw [truncLe_val_cast B q (h := Int.sub_add_cancel n 1)]
      exact hxz
  · intro n x z hx hz
    by_cases hgt : q < n
    · refine ⟨((truncLeCpx A q).obj (n - 1)).zero, Subtype.ext ?_⟩
      rw [truncLe_val_cast, x.2.2 hgt, cast_obj_zero] <;> try omega
      exact (A.d (n - 1)).map_zero
    · have hx_val : (A.d n).fn x.1 = (A.obj (n + 1)).zero := congrArg Subtype.val hx
      have hz_val : (B.d (n - 1)).fn z.1 =
          cast (congrArg (fun k => (B.obj k).V) (Int.sub_add_cancel n 1).symm) ((φ.f n).fn x.1) := by
        have := congrArg Subtype.val hz
        rw [truncLe_val_cast] at this <;> try omega
        exact this
      rcases hφ.2 n x.1 z.1 hx_val hz_val with ⟨w, hw⟩
      have hw_tr : IsInTruncLe A q (n - 1) w := ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      refine ⟨⟨w, hw_tr⟩, Subtype.ext ?_⟩
      rw [truncLe_val_cast] <;> try omega
      exact hw

/-- Quotient complex tau_{<= q} C / tau_{<= q-1} C. -/
private def TruncQuotRel (C : CochainCpx F G) (q n : Int)
    (x y : (truncLeRep C q n).V) : Prop :=
  IsInTruncLe C (q - 1) n ((C.obj n).add x.1 ((C.obj n).neg y.1))

private lemma truncQuotRel_refl (C : CochainCpx F G) (q n : Int) (x : (truncLeRep C q n).V) :
    TruncQuotRel C q n x x := by
  simp only [TruncQuotRel, (C.obj n).add_neg]
  exact isInTruncLe_zero C (q - 1) n

private lemma truncQuotRel_symm (C : CochainCpx F G) (q n : Int) {x y : (truncLeRep C q n).V}
    (h : TruncQuotRel C q n x y) : TruncQuotRel C q n y x := by
  have h1 := isInTruncLe_neg C (q - 1) n h
  rw [v_neg_add_rev, v_neg_neg, (C.obj n).add_comm] at h1
  exact h1

private lemma truncQuotRel_trans (C : CochainCpx F G) (q n : Int) {x y z : (truncLeRep C q n).V}
    (h1 : TruncQuotRel C q n x y) (h2 : TruncQuotRel C q n y z) : TruncQuotRel C q n x z := by
  have h3 := isInTruncLe_add C (q - 1) n h1 h2
  rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg y.1), v_neg_add, v_zero_add] at h3
  exact h3

private lemma truncQuotRel_of_quot_eq (C : CochainCpx F G) (q n : Int) {x y : (truncLeRep C q n).V}
    (h : Quot.mk (TruncQuotRel C q n) x = Quot.mk (TruncQuotRel C q n) y) :
    TruncQuotRel C q n x y := by
  let P : Quot (TruncQuotRel C q n) → Prop :=
    Quot.lift (fun z => TruncQuotRel C q n x z)
      (fun z1 z2 hz => propext ⟨fun h1 => truncQuotRel_trans C q n h1 hz,
        fun h2 => truncQuotRel_trans C q n h2 (truncQuotRel_symm C q n hz)⟩)
  exact (congrArg P h).mp (truncQuotRel_refl C q n x)

private def truncQuotRep (C : CochainCpx F G) (q n : Int) : Rep F G where
  V := Quot (TruncQuotRel C q n)
  zero := Quot.mk _ (truncLeRep C q n).zero
  add := fun a b =>
    Quot.liftOn₂ a b (fun x y => Quot.mk _ ((truncLeRep C q n).add x y))
      (fun x y1 y2 hy => Quot.sound (by
        change IsInTruncLe C (q - 1) n ((C.obj n).add ((C.obj n).add x.1 y1.1) ((C.obj n).neg ((C.obj n).add x.1 y2.1)))
        rw [v_neg_add_rev, v_add_four, (C.obj n).add_neg, v_zero_add]
        exact hy))
      (fun x1 x2 y hx => Quot.sound (by
        change IsInTruncLe C (q - 1) n ((C.obj n).add ((C.obj n).add x1.1 y.1) ((C.obj n).neg ((C.obj n).add x2.1 y.1)))
        rw [v_neg_add_rev, v_add_four, (C.obj n).add_neg, (C.obj n).add_zero]
        exact hx))
  neg := fun a =>
    Quot.liftOn a (fun x => Quot.mk _ ((truncLeRep C q n).neg x))
      (fun x y hxy => Quot.sound (by
        change IsInTruncLe C (q - 1) n ((C.obj n).add ((C.obj n).neg x.1) ((C.obj n).neg ((C.obj n).neg y.1)))
        rw [← v_neg_add_rev]
        exact isInTruncLe_neg C (q - 1) n hxy))
  smul := fun c a =>
    Quot.liftOn a (fun x => Quot.mk _ ((truncLeRep C q n).smul c x))
      (fun x y hxy => Quot.sound (by
        change IsInTruncLe C (q - 1) n ((C.obj n).add ((C.obj n).smul c x.1) ((C.obj n).neg ((C.obj n).smul c y.1)))
        rw [← v_smul_neg, ← (C.obj n).smul_add]
        exact isInTruncLe_smul C (q - 1) n c hxy))
  add_assoc := fun a b c => Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c (fun z =>
    congrArg (Quot.mk _) ((truncLeRep C q n).add_assoc x y z))))
  add_comm := fun a b => Quot.inductionOn a (fun x => Quot.inductionOn b (fun y =>
    congrArg (Quot.mk _) ((truncLeRep C q n).add_comm x y)))
  add_zero := fun a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeRep C q n).add_zero x))
  add_neg := fun a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeRep C q n).add_neg x))
  smul_add := fun c a b => Quot.inductionOn a (fun x => Quot.inductionOn b (fun y =>
    congrArg (Quot.mk _) ((truncLeRep C q n).smul_add c x y)))
  add_smul := fun c d a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeRep C q n).add_smul c d x))
  mul_smul := fun c d a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeRep C q n).mul_smul c d x))
  one_smul := fun a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeRep C q n).one_smul x))
  act := fun g a =>
    Quot.liftOn a (fun x => Quot.mk _ ((truncLeRep C q n).act g x))
      (fun x y hxy => Quot.sound (by
        change IsInTruncLe C (q - 1) n ((C.obj n).add ((C.obj n).act g x.1) ((C.obj n).neg ((C.obj n).act g y.1)))
        rw [← rep_act_neg, ← (C.obj n).act_add]
        exact isInTruncLe_act C (q - 1) n g hxy))
  act_one := fun a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeRep C q n).act_one x))
  act_mul := fun g h a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeRep C q n).act_mul g h x))
  act_zero := fun g => congrArg (Quot.mk _) ((truncLeRep C q n).act_zero g)
  act_add := fun g a b => Quot.inductionOn a (fun x => Quot.inductionOn b (fun y =>
    congrArg (Quot.mk _) ((truncLeRep C q n).act_add g x y)))
  act_smul := fun g c a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeRep C q n).act_smul g c x))

private def truncQuotCpx (C : CochainCpx F G) (q : Int) : CochainCpx F G where
  obj := fun n => truncQuotRep C q n
  d := fun n =>
    { fn := Quot.lift (fun x => Quot.mk _ (((truncLeCpx C q).d n).fn x))
        (fun x y hxy => Quot.sound (by
          change IsInTruncLe C (q - 1) (n + 1)
            ((C.obj (n + 1)).add ((C.d n).fn x.1) ((C.obj (n + 1)).neg ((C.d n).fn y.1)))
          rw [← lin_map_neg (C.d n).toLinHom, ← (C.d n).map_add]
          exact isInTruncLe_d C (q - 1) n hxy))
      map_zero := congrArg (Quot.mk _) ((truncLeCpx C q).d n).map_zero
      map_add := fun a b => Quot.inductionOn a (fun x => Quot.inductionOn b (fun y =>
        congrArg (Quot.mk _) (((truncLeCpx C q).d n).map_add x y)))
      map_smul := fun c a => Quot.inductionOn a (fun x =>
        congrArg (Quot.mk _) (((truncLeCpx C q).d n).map_smul c x))
      map_act := fun g a => Quot.inductionOn a (fun x =>
        congrArg (Quot.mk _) (((truncLeCpx C q).d n).map_act g x)) }
  d_sq := fun n a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeCpx C q).d_sq n x))

private def truncQuotProj (C : CochainCpx F G) (q : Int) :
    CochainHom (truncLeCpx C q) (truncQuotCpx C q) where
  f := fun _ =>
    { fn := Quot.mk _
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  comm := fun _ _ => rfl

private def truncQuotHom {A B : CochainCpx F G} (φ : CochainHom A B) (q : Int) :
    CochainHom (truncQuotCpx A q) (truncQuotCpx B q) where
  f := fun n =>
    { fn := Quot.lift (fun x => Quot.mk _ (((truncLeHom φ q).f n).fn x))
        (fun x y hxy => Quot.sound (by
          change IsInTruncLe B (q - 1) n
            ((B.obj n).add ((φ.f n).fn x.1) ((B.obj n).neg ((φ.f n).fn y.1)))
          rw [← lin_map_neg (φ.f n).toLinHom, ← (φ.f n).map_add]
          exact isInTruncLe_map φ (q - 1) n hxy))
      map_zero := congrArg (Quot.mk _) ((truncLeHom φ q).f n).map_zero
      map_add := fun a b => Quot.inductionOn a (fun x => Quot.inductionOn b (fun y =>
        congrArg (Quot.mk _) (((truncLeHom φ q).f n).map_add x y)))
      map_smul := fun c a => Quot.inductionOn a (fun x =>
        congrArg (Quot.mk _) (((truncLeHom φ q).f n).map_smul c x))
      map_act := fun g a => Quot.inductionOn a (fun x =>
        congrArg (Quot.mk _) (((truncLeHom φ q).f n).map_act g x)) }
  comm := fun n a => Quot.inductionOn a (fun x =>
    congrArg (Quot.mk _) ((truncLeHom φ q).comm n x))

private lemma truncQuot_mk_cast (C : CochainCpx F G) (q : Int) {a b : Int} {h : a = b}
    (x : ((truncLeCpx C q).obj a).V) :
    cast (congrArg (fun k => ((truncQuotCpx C q).obj k).V) h) (Quot.mk _ x) =
    Quot.mk _ (cast (congrArg (fun k => ((truncLeCpx C q).obj k).V) h) x) := by
  subst h; rfl

private lemma truncQuotHom_quasiIso {A B : CochainCpx F G} (φ : CochainHom A B)
    (hφ : IsQuasiIso φ) (q : Int) : IsQuasiIso (truncQuotHom φ q) := by
  constructor
  · intro n y hy
    refine Quot.inductionOn y (fun y0 hy0 => ?_) hy
    by_cases hnq : n = q
    · -- Degree q: y0.1 is a cocycle in B^q
      have hy0_d : (B.d n).fn y0.1 = (B.obj (n + 1)).zero := y0.2.1 hnq
      rcases hφ.1 n y0.1 hy0_d with ⟨x, z, hx, hxz⟩
      have hx_tr : IsInTruncLe A q n x := ⟨fun _ => hx, fun h => absurd h (by omega)⟩
      have hz_tr : IsInTruncLe B q (n - 1) z := ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      refine ⟨Quot.mk _ ⟨x, hx_tr⟩, Quot.mk _ ⟨z, hz_tr⟩, ?_, ?_⟩
      · apply Quot.sound
        change IsInTruncLe A (q - 1) (n + 1) ((A.obj (n + 1)).add ((A.d n).fn x) ((A.obj (n + 1)).neg (A.obj (n + 1)).zero))
        rw [hx, v_neg_zero, (A.obj (n + 1)).add_zero]
        exact isInTruncLe_zero A (q - 1) (n + 1)
      · change ((truncQuotCpx B q).obj n).add (Quot.mk _ ⟨(φ.f n).fn x, _⟩)
          (cast (congrArg (fun k => ((truncQuotCpx B q).obj k).V) (Int.sub_add_cancel n 1))
            (Quot.mk _ ⟨(B.d (n - 1)).fn z, isInTruncLe_d B q (n - 1) hz_tr⟩)) = Quot.mk _ y0
        erw [truncQuot_mk_cast (h := Int.sub_add_cancel n 1)]
        apply Quot.sound
        change IsInTruncLe B (q - 1) n ((B.obj n).add ((B.obj n).add ((φ.f n).fn x)
          (cast (congrArg (fun k => ((truncLeCpx B q).obj k).V) (Int.sub_add_cancel n 1))
            ⟨(B.d (n - 1)).fn z, isInTruncLe_d B q (n - 1) hz_tr⟩).1) ((B.obj n).neg y0.1))
        erw [truncLe_val_cast (h := Int.sub_add_cancel n 1), hxz, (B.obj n).add_neg]
        exact isInTruncLe_zero B (q - 1) n
    · -- Degree n != q: y0 is already 0 in truncQuotCpx!
      refine ⟨((truncQuotCpx A q).obj n).zero, ((truncQuotCpx B q).obj (n - 1)).zero,
        ((truncQuotCpx A q).d n).map_zero, ?_⟩
      rw [((truncQuotHom φ q).f n).map_zero, ((truncQuotCpx B q).d (n - 1)).map_zero,
          cast_obj_zero, ((truncQuotCpx B q).obj n).add_zero] <;> try omega
      apply Quot.sound
      have hy0_tr : IsInTruncLe B (q - 1) n y0.1 := by
        constructor
        · intro h
          have hrel := truncQuotRel_of_quot_eq B q (n + 1) hy0
          change IsInTruncLe B (q - 1) (n + 1)
            ((B.obj (n + 1)).add ((B.d n).fn y0.1) ((B.obj (n + 1)).neg (B.obj (n + 1)).zero)) at hrel
          rw [v_neg_zero, (B.obj (n + 1)).add_zero] at hrel
          exact hrel.2 (by omega)
        · intro h
          exact y0.2.2 (by omega)
      change IsInTruncLe B (q - 1) n ((B.obj n).add (B.obj n).zero ((B.obj n).neg y0.1))
      rw [v_zero_add]
      exact isInTruncLe_neg B (q - 1) n hy0_tr
  · intro n x z hx hz
    refine Quot.inductionOn x (fun x0 hx0 hz0 => ?_) hx hz
    refine Quot.inductionOn z (fun z0 hz0' => ?_) hz0
    by_cases hnq : n = q
    · have hx0_d : (A.d n).fn x0.1 = (A.obj (n + 1)).zero := x0.2.1 hnq
      erw [truncQuot_mk_cast B q (h := (Int.sub_add_cancel n 1).symm)] at hz0'
      have hrel := truncQuotRel_of_quot_eq B q (n - 1 + 1) hz0'
      change IsInTruncLe B (q - 1) (n - 1 + 1)
        ((B.obj (n - 1 + 1)).add ((B.d (n - 1)).fn z0.1)
          ((B.obj (n - 1 + 1)).neg (cast (congrArg (fun k => ((truncLeCpx B q).obj k).V)
            (Int.sub_add_cancel n 1).symm) (((truncLeHom φ q).f n).fn x0)).1)) at hrel
      rw [truncLe_val_cast] at hrel <;> try omega
      have h0 : (B.obj (n - 1 + 1)).add ((B.d (n - 1)).fn z0.1)
          ((B.obj (n - 1 + 1)).neg (cast (congrArg (fun k => (B.obj k).V)
            (Int.sub_add_cancel n 1).symm) ((φ.f n).fn x0.1))) = (B.obj (n - 1 + 1)).zero :=
        hrel.2 (by omega)
      have hz_eq := v_eq_of_add_neg_eq_zero (B.obj (n - 1 + 1)).toVec h0
      rcases hφ.2 n x0.1 z0.1 hx0_d hz_eq with ⟨w, hw⟩
      have hw_tr : IsInTruncLe A q (n - 1) w := ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      refine ⟨Quot.mk _ ⟨w, hw_tr⟩, ?_⟩
      erw [truncQuot_mk_cast A q (h := (Int.sub_add_cancel n 1).symm)]
      apply Quot.sound
      change IsInTruncLe A (q - 1) (n - 1 + 1)
        ((A.obj (n - 1 + 1)).add ((A.d (n - 1)).fn w)
          ((A.obj (n - 1 + 1)).neg (cast (congrArg (fun k => ((truncLeCpx A q).obj k).V)
            (Int.sub_add_cancel n 1).symm) x0).1))
      erw [truncLe_val_cast A q (h := (Int.sub_add_cancel n 1).symm)]; rw [hw, (A.obj (n - 1 + 1)).add_neg]
      exact isInTruncLe_zero A (q - 1) (n - 1 + 1)
    · refine ⟨((truncQuotCpx A q).obj (n - 1)).zero, ?_⟩
      rw [((truncQuotCpx A q).d (n - 1)).map_zero]
      erw [truncQuot_mk_cast A q (h := (Int.sub_add_cancel n 1).symm)]
      apply Quot.sound
      have hx0_tr : IsInTruncLe A (q - 1) n x0.1 := by
        constructor
        · intro h
          have hrel := truncQuotRel_of_quot_eq A q (n + 1) hx0
          change IsInTruncLe A (q - 1) (n + 1)
            ((A.obj (n + 1)).add ((A.d n).fn x0.1) ((A.obj (n + 1)).neg (A.obj (n + 1)).zero)) at hrel
          rw [v_neg_zero, (A.obj (n + 1)).add_zero] at hrel
          exact hrel.2 (by omega)
        · intro h
          exact x0.2.2 (by omega)
      change IsInTruncLe A (q - 1) (n - 1 + 1)
        ((A.obj (n - 1 + 1)).add (A.obj (n - 1 + 1)).zero
          ((A.obj (n - 1 + 1)).neg (cast (congrArg (fun k => ((truncLeCpx A q).obj k).V)
            (Int.sub_add_cancel n 1).symm) x0).1))
      rw [v_zero_add]; erw [truncLe_val_cast A q (h := (Int.sub_add_cancel n 1).symm)]
      exact isInTruncLe_neg A (q - 1) (n - 1 + 1) (isInTruncLe_cast A (q - 1) (h := (Int.sub_add_cancel n 1).symm) hx0_tr)

/-- Helper: lift a TotSpace in truncQuotCpx to a TotSpace in truncLeCpx constructively. -/
private lemma totQuot_exists_rep (Γ : CellRes2 F G) (C : CochainCpx F G) (q n : Int)
    (t : TotSpace Γ (truncQuotCpx C q) n) :
    ∃ s : TotSpace Γ (truncLeCpx C q) n, totMap Γ (truncQuotProj C q) n s = t := by
  rcases fin_choose (fun i => Quot.exists_rep (t.1 i)) with ⟨s1, hs1⟩
  rcases fin_choose (fun j => Quot.exists_rep (t.2.1 j)) with ⟨s2, hs2⟩
  rcases fin_choose (fun l => Quot.exists_rep (t.2.2 l)) with ⟨s3, hs3⟩
  exact ⟨(s1, s2, s3), totSpace_ext hs1 hs2 hs3⟩

private lemma leray_iff_of_quasiIso (Γ : CellRes2 F G) {A B : CochainCpx F G}
    (φ : CochainHom A B) (hφ : IsQuasiIso φ) :
    LerayDegeneratesAtE2 Γ A ↔ LerayDegeneratesAtE2 Γ B := by
  constructor
  · -- Forward: LerayDegeneratesAtE2 Γ A -> LerayDegeneratesAtE2 Γ B
    intro hA q n t ht1 ht2 ht3 hdt1 hdt2 hdt3
    let tLe : TotSpace Γ (truncLeCpx B q) n :=
      (fun i => ⟨t.1 i, ht1 i⟩, fun j => ⟨t.2.1 j, ht2 j⟩, fun l => ⟨t.2.2 l, ht3 l⟩)
    let tQ : TotSpace Γ (truncQuotCpx B q) n := totMap Γ (truncQuotProj B q) n tLe
    have htQ_diff : totDiff Γ (truncQuotCpx B q) n tQ = totZero Γ (truncQuotCpx B q) (n + 1) := by
      simp only [tQ]; rw [← totMap_diff]
      apply totSpace_ext
      · intro i
        apply Quot.sound
        change IsInTruncLe B (q - 1) (n + 1)
          ((B.obj (n + 1)).add ((totDiff Γ B n t).1 i) ((B.obj (n + 1)).neg (B.obj (n + 1)).zero))
        rw [v_neg_zero, (B.obj (n + 1)).add_zero]; exact hdt1 i
      · intro j
        apply Quot.sound
        have hval : ((totDiff Γ (truncLeCpx B q) n tLe).2.1 j).1 = (totDiff Γ B n t).2.1 j := by
          have := congrFun (congrArg (fun p => p.2.1) (totMap_diff Γ (truncLeInclHom B q) n tLe)) j
          exact this
        change IsInTruncLe B (q - 1) (n + 1 - 1)
          ((B.obj (n + 1 - 1)).add ((totDiff Γ (truncLeCpx B q) n tLe).2.1 j).1
            ((B.obj (n + 1 - 1)).neg (B.obj (n + 1 - 1)).zero))
        rw [hval, v_neg_zero, (B.obj (n + 1 - 1)).add_zero]; exact hdt2 j
      · intro l
        apply Quot.sound
        have hval : ((totDiff Γ (truncLeCpx B q) n tLe).2.2 l).1 = (totDiff Γ B n t).2.2 l := by
          have := congrFun (congrArg (fun p => p.2.2) (totMap_diff Γ (truncLeInclHom B q) n tLe)) l
          exact this
        change IsInTruncLe B (q - 1) (n + 1 - 2)
          ((B.obj (n + 1 - 2)).add ((totDiff Γ (truncLeCpx B q) n tLe).2.2 l).1
            ((B.obj (n + 1 - 2)).neg (B.obj (n + 1 - 2)).zero))
        rw [hval, v_neg_zero, (B.obj (n + 1 - 2)).add_zero]; exact hdt3 l
    rcases totMap_quasiIso_surj Γ (truncQuotHom φ q) (truncQuotHom_quasiIso φ hφ q) n tQ htQ_diff with
      ⟨xQ, uQ, hxQ, hxuQ⟩
    rcases totQuot_exists_rep Γ A q n xQ with ⟨xLe, hxLe⟩
    rcases totQuot_exists_rep Γ B q (n - 1) uQ with ⟨uLe, huLe⟩
    let xA : TotSpace Γ A n := totMap Γ (truncLeInclHom A q) n xLe
    have hxA_dt : ∀ i, IsInTruncLe A (q - 1) (n + 1) ((totDiff Γ A n xA).1 i) := by
      intro i
      have h1 := congrFun (congrArg Prod.fst hxQ) i
      rw [← hxLe, ← totMap_diff] at h1
      have hrel := truncQuotRel_of_quot_eq A q (n + 1) h1
      have hval : ((totDiff Γ (truncLeCpx A q) n xLe).1 i).1 = (totDiff Γ A n xA).1 i :=
        congrFun (congrArg Prod.fst (totMap_diff Γ (truncLeInclHom A q) n xLe)) i
      change IsInTruncLe A (q - 1) (n + 1)
        ((A.obj (n + 1)).add ((totDiff Γ (truncLeCpx A q) n xLe).1 i).1
          ((A.obj (n + 1)).neg (A.obj (n + 1)).zero)) at hrel
      rw [hval, v_neg_zero, (A.obj (n + 1)).add_zero] at hrel; exact hrel
    have hxA_dt2 : ∀ j, IsInTruncLe A (q - 1) (n + 1 - 1) ((totDiff Γ A n xA).2.1 j) := by
      intro j
      have h1 := congrFun (congrArg (fun p => p.2.1) hxQ) j
      rw [← hxLe, ← totMap_diff] at h1
      have hrel := truncQuotRel_of_quot_eq A q (n + 1 - 1) h1
      have hval : ((totDiff Γ (truncLeCpx A q) n xLe).2.1 j).1 = (totDiff Γ A n xA).2.1 j :=
        congrFun (congrArg (fun p => p.2.1) (totMap_diff Γ (truncLeInclHom A q) n xLe)) j
      change IsInTruncLe A (q - 1) (n + 1 - 1)
        ((A.obj (n + 1 - 1)).add ((totDiff Γ (truncLeCpx A q) n xLe).2.1 j).1
          ((A.obj (n + 1 - 1)).neg (A.obj (n + 1 - 1)).zero)) at hrel
      rw [hval, v_neg_zero, (A.obj (n + 1 - 1)).add_zero] at hrel; exact hrel
    have hxA_dt3 : ∀ l, IsInTruncLe A (q - 1) (n + 1 - 2) ((totDiff Γ A n xA).2.2 l) := by
      intro l
      have h1 := congrFun (congrArg (fun p => p.2.2) hxQ) l
      rw [← hxLe, ← totMap_diff] at h1
      have hrel := truncQuotRel_of_quot_eq A q (n + 1 - 2) h1
      have hval : ((totDiff Γ (truncLeCpx A q) n xLe).2.2 l).1 = (totDiff Γ A n xA).2.2 l :=
        congrFun (congrArg (fun p => p.2.2) (totMap_diff Γ (truncLeInclHom A q) n xLe)) l
      change IsInTruncLe A (q - 1) (n + 1 - 2)
        ((A.obj (n + 1 - 2)).add ((totDiff Γ (truncLeCpx A q) n xLe).2.2 l).1
          ((A.obj (n + 1 - 2)).neg (A.obj (n + 1 - 2)).zero)) at hrel
      rw [hval, v_neg_zero, (A.obj (n + 1 - 2)).add_zero] at hrel; exact hrel
    rcases hA q n xA (fun i => (xLe.1 i).2) (fun j => (xLe.2.1 j).2) (fun l => (xLe.2.2 l).2)
      hxA_dt hxA_dt2 hxA_dt3 with ⟨sA, ⟨hsA_diff, hsA1, hsA2, hsA3⟩, hdiff1, hdiff2, hdiff3⟩
    let uB : TotSpace Γ B (n - 1) := totMap Γ (truncLeInclHom B q) (n - 1) uLe
    let duB : TotSpace Γ B n :=
      cast (congrArg (TotSpace Γ B) (Int.sub_add_cancel n 1)) (totDiff Γ B (n - 1) uB)
    let sB : TotSpace Γ B n := totAdd Γ B n (totMap Γ φ n sA) duB
    have hduB_val : duB = totMap Γ (truncLeInclHom B q) n
        (cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx B q) (n - 1) uLe)) := by
      simp only [duB, uB]
      rw [cast_totMap, totMap_diff] <;> try omega
    have hduB_diff : totDiff Γ B n duB = totZero Γ B (n + 1) := by
      have hsq := totDiff_sq Γ B (n - 1) uB
      have hcast : ∀ {a b : Int} {h : a = b} (z : TotSpace Γ B a),
          totDiff Γ B b (cast (congrArg (TotSpace Γ B) h) z) =
          cast (congrArg (TotSpace Γ B) (congrArg (· + 1) h)) (totDiff Γ B a z) := by
        intro a b h z; subst h; rfl
      simp only [duB]
      rw [hcast, hsq, cast_totZero] <;> try omega
    refine ⟨sB, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [sB]
      rw [totDiff_add, ← totMap_diff, hsA_diff, totMap_zero, hduB_diff, totAdd_zero]
    · intro i; simp only [sB, totAdd, totMap]; rw [hduB_val]
      exact isInTruncLe_add B q n (isInTruncLe_map φ q n (hsA1 i))
        (((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).1 i).2)
    · intro j; simp only [sB, totAdd, totMap]; rw [hduB_val]
      exact isInTruncLe_add B q (n - 1) (isInTruncLe_map φ q (n - 1) (hsA2 j))
        (((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).2.1 j).2)
    · intro l; simp only [sB, totAdd, totMap]; rw [hduB_val]
      exact isInTruncLe_add B q (n - 2) (isInTruncLe_map φ q (n - 2) (hsA3 l))
        (((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).2.2 l).2)
    · intro i
      have hq_i := congrFun (congrArg Prod.fst hxuQ) i
      rw [← hxLe, ← huLe] at hq_i
      have hq_i' : Quot.mk (TruncQuotRel B q n)
          (((truncLeCpx B q).obj n).add (((truncLeHom φ q).f n).fn (xLe.1 i))
            ((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
              (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).1 i)) =
          Quot.mk (TruncQuotRel B q n) (tLe.1 i) := by
        have hcomp : totMap Γ (truncQuotHom φ q) n (totMap Γ (truncQuotProj A q) n xLe) =
            totMap Γ (truncQuotProj B q) n (totMap Γ (truncLeHom φ q) n xLe) := rfl
        rw [hcomp, ← totMap_diff, ← cast_totMap, ← totMap_add] at hq_i <;> try omega
        exact hq_i
      have hrel := truncQuotRel_symm B q n (truncQuotRel_of_quot_eq B q n hq_i')
      change IsInTruncLe B (q - 1) n ((B.obj n).add (t.1 i)
        ((B.obj n).neg ((B.obj n).add ((φ.f n).fn (xA.1 i))
          (((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
            (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).1 i).1)))) at hrel
      have hmap := isInTruncLe_map φ (q - 1) n (hdiff1 i)
      rw [(φ.f n).map_add, lin_map_neg (φ.f n).toLinHom] at hmap
      have hsum := isInTruncLe_add B (q - 1) n hrel hmap
      have hdu_i : duB.1 i = ((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).1 i).1 :=
        congrFun (congrArg Prod.fst hduB_val) i
      simp only [sB, totAdd, totMap]
      rw [hdu_i]
      rw [v_telescope (B.obj n).toVec (t.1 i) ((φ.f n).fn (xA.1 i))]; exact hsum
    · intro j
      have hq_j := congrFun (congrArg (fun p => p.2.1) hxuQ) j
      rw [← hxLe, ← huLe] at hq_j
      have hq_j' : Quot.mk (TruncQuotRel B q (n - 1))
          (((truncLeCpx B q).obj (n - 1)).add (((truncLeHom φ q).f (n - 1)).fn (xLe.2.1 j))
            ((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
              (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).2.1 j)) =
          Quot.mk (TruncQuotRel B q (n - 1)) (tLe.2.1 j) := by
        have hcomp : totMap Γ (truncQuotHom φ q) n (totMap Γ (truncQuotProj A q) n xLe) =
            totMap Γ (truncQuotProj B q) n (totMap Γ (truncLeHom φ q) n xLe) := rfl
        rw [hcomp, ← totMap_diff, ← cast_totMap, ← totMap_add] at hq_j <;> try omega
        exact hq_j
      have hrel := truncQuotRel_symm B q (n - 1) (truncQuotRel_of_quot_eq B q (n - 1) hq_j')
      change IsInTruncLe B (q - 1) (n - 1) ((B.obj (n - 1)).add (t.2.1 j)
        ((B.obj (n - 1)).neg ((B.obj (n - 1)).add ((φ.f (n - 1)).fn (xA.2.1 j))
          (((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
            (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).2.1 j).1)))) at hrel
      have hmap := isInTruncLe_map φ (q - 1) (n - 1) (hdiff2 j)
      rw [(φ.f (n - 1)).map_add, lin_map_neg (φ.f (n - 1)).toLinHom] at hmap
      have hsum := isInTruncLe_add B (q - 1) (n - 1) hrel hmap
      have hdu_j : duB.2.1 j = ((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).2.1 j).1 :=
        congrFun (congrArg (fun p => p.2.1) hduB_val) j
      simp only [sB, totAdd, totMap]
      rw [hdu_j]
      rw [v_telescope (B.obj (n - 1)).toVec (t.2.1 j) ((φ.f (n - 1)).fn (xA.2.1 j))]; exact hsum
    · intro l
      have hq_l := congrFun (congrArg (fun p => p.2.2) hxuQ) l
      rw [← hxLe, ← huLe] at hq_l
      have hq_l' : Quot.mk (TruncQuotRel B q (n - 2))
          (((truncLeCpx B q).obj (n - 2)).add (((truncLeHom φ q).f (n - 2)).fn (xLe.2.2 l))
            ((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
              (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).2.2 l)) =
          Quot.mk (TruncQuotRel B q (n - 2)) (tLe.2.2 l) := by
        have hcomp : totMap Γ (truncQuotHom φ q) n (totMap Γ (truncQuotProj A q) n xLe) =
            totMap Γ (truncQuotProj B q) n (totMap Γ (truncLeHom φ q) n xLe) := rfl
        rw [hcomp, ← totMap_diff, ← cast_totMap, ← totMap_add] at hq_l <;> try omega
        exact hq_l
      have hrel := truncQuotRel_symm B q (n - 2) (truncQuotRel_of_quot_eq B q (n - 2) hq_l')
      change IsInTruncLe B (q - 1) (n - 2) ((B.obj (n - 2)).add (t.2.2 l)
        ((B.obj (n - 2)).neg ((B.obj (n - 2)).add ((φ.f (n - 2)).fn (xA.2.2 l))
          (((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
            (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).2.2 l).1)))) at hrel
      have hmap := isInTruncLe_map φ (q - 1) (n - 2) (hdiff3 l)
      rw [(φ.f (n - 2)).map_add, lin_map_neg (φ.f (n - 2)).toLinHom] at hmap
      have hsum := isInTruncLe_add B (q - 1) (n - 2) hrel hmap
      have hdu_l : duB.2.2 l = ((cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx B q) (n - 1) uLe)).2.2 l).1 :=
        congrFun (congrArg (fun p => p.2.2) hduB_val) l
      simp only [sB, totAdd, totMap]
      rw [hdu_l]
      rw [v_telescope (B.obj (n - 2)).toVec (t.2.2 l) ((φ.f (n - 2)).fn (xA.2.2 l))]; exact hsum
  · -- Backward: LerayDegeneratesAtE2 Γ B -> LerayDegeneratesAtE2 Γ A
    intro hB q n t ht1 ht2 ht3 hdt1 hdt2 hdt3
    let φt : TotSpace Γ B n := totMap Γ φ n t
    have hφt_dt1 : ∀ i, IsInTruncLe B (q - 1) (n + 1) ((totDiff Γ B n φt).1 i) := by
      intro i; rw [← totMap_diff]; exact isInTruncLe_map φ (q - 1) (n + 1) (hdt1 i)
    have hφt_dt2 : ∀ j, IsInTruncLe B (q - 1) (n + 1 - 1) ((totDiff Γ B n φt).2.1 j) := by
      intro j; rw [← totMap_diff]; exact isInTruncLe_map φ (q - 1) (n + 1 - 1) (hdt2 j)
    have hφt_dt3 : ∀ l, IsInTruncLe B (q - 1) (n + 1 - 2) ((totDiff Γ B n φt).2.2 l) := by
      intro l; rw [← totMap_diff]; exact isInTruncLe_map φ (q - 1) (n + 1 - 2) (hdt3 l)
    rcases hB q n φt (fun i => isInTruncLe_map φ q n (ht1 i))
      (fun j => isInTruncLe_map φ q (n - 1) (ht2 j))
      (fun l => isInTruncLe_map φ q (n - 2) (ht3 l))
      hφt_dt1 hφt_dt2 hφt_dt3 with ⟨sB, ⟨hsB_diff, hsB1, hsB2, hsB3⟩, hbd1, hbd2, hbd3⟩
    let sBLe : TotSpace Γ (truncLeCpx B q) n :=
      (fun i => ⟨sB.1 i, hsB1 i⟩, fun j => ⟨sB.2.1 j, hsB2 j⟩, fun l => ⟨sB.2.2 l, hsB3 l⟩)
    have hsBLe_diff : totDiff Γ (truncLeCpx B q) n sBLe = totZero Γ (truncLeCpx B q) (n + 1) := by
      apply totSpace_ext
      · intro i; exact Subtype.ext (congrFun (congrArg Prod.fst hsB_diff) i)
      · intro j
        apply Subtype.ext
        have h1 := congrFun (congrArg (fun p => p.2.1) (totMap_diff Γ (truncLeInclHom B q) n sBLe)) j
        have h2 := congrFun (congrArg (fun p => p.2.1) hsB_diff) j
        exact h1.trans h2
      · intro l
        apply Subtype.ext
        have h1 := congrFun (congrArg (fun p => p.2.2) (totMap_diff Γ (truncLeInclHom B q) n sBLe)) l
        have h2 := congrFun (congrArg (fun p => p.2.2) hsB_diff) l
        exact h1.trans h2
    rcases totMap_quasiIso_surj Γ (truncLeHom φ q) (truncLeHom_quasiIso φ hφ q) n sBLe hsBLe_diff with
      ⟨sALe, uBLe, hsALe_diff, hsuB⟩
    let tLe : TotSpace Γ (truncLeCpx A q) n :=
      (fun i => ⟨t.1 i, ht1 i⟩, fun j => ⟨t.2.1 j, ht2 j⟩, fun l => ⟨t.2.2 l, ht3 l⟩)
    let diffLe : TotSpace Γ (truncLeCpx A q) n := totAdd Γ (truncLeCpx A q) n tLe (totNeg Γ (truncLeCpx A q) n sALe)
    let diffQ : TotSpace Γ (truncQuotCpx A q) n := totMap Γ (truncQuotProj A q) n diffLe
    have hdiffQ_d : totDiff Γ (truncQuotCpx A q) n diffQ = totZero Γ (truncQuotCpx A q) (n + 1) := by
      simp only [diffQ, diffLe]
      rw [← totMap_diff, totDiff_add, totDiff_neg, hsALe_diff]
      apply totSpace_ext
      · intro i; apply Quot.sound
        change IsInTruncLe A (q - 1) (n + 1)
          ((A.obj (n + 1)).add ((A.obj (n + 1)).add ((totDiff Γ A n t).1 i) ((A.obj (n + 1)).neg (A.obj (n + 1)).zero))
            ((A.obj (n + 1)).neg (A.obj (n + 1)).zero))
        rw [v_neg_zero, (A.obj (n + 1)).add_zero, (A.obj (n + 1)).add_zero]; exact hdt1 i
      · intro j; apply Quot.sound
        have hval : ((totDiff Γ (truncLeCpx A q) n tLe).2.1 j).1 = (totDiff Γ A n t).2.1 j :=
          congrFun (congrArg (fun p => p.2.1) (totMap_diff Γ (truncLeInclHom A q) n tLe)) j
        change IsInTruncLe A (q - 1) (n + 1 - 1)
          ((A.obj (n + 1 - 1)).add ((A.obj (n + 1 - 1)).add ((totDiff Γ (truncLeCpx A q) n tLe).2.1 j).1
            ((A.obj (n + 1 - 1)).neg (A.obj (n + 1 - 1)).zero))
            ((A.obj (n + 1 - 1)).neg (A.obj (n + 1 - 1)).zero))
        rw [hval, v_neg_zero, (A.obj (n + 1 - 1)).add_zero, (A.obj (n + 1 - 1)).add_zero]; exact hdt2 j
      · intro l; apply Quot.sound
        have hval : ((totDiff Γ (truncLeCpx A q) n tLe).2.2 l).1 = (totDiff Γ A n t).2.2 l :=
          congrFun (congrArg (fun p => p.2.2) (totMap_diff Γ (truncLeInclHom A q) n tLe)) l
        change IsInTruncLe A (q - 1) (n + 1 - 2)
          ((A.obj (n + 1 - 2)).add ((A.obj (n + 1 - 2)).add ((totDiff Γ (truncLeCpx A q) n tLe).2.2 l).1
            ((A.obj (n + 1 - 2)).neg (A.obj (n + 1 - 2)).zero))
            ((A.obj (n + 1 - 2)).neg (A.obj (n + 1 - 2)).zero))
        rw [hval, v_neg_zero, (A.obj (n + 1 - 2)).add_zero, (A.obj (n + 1 - 2)).add_zero]; exact hdt3 l
    let uBQ : TotSpace Γ (truncQuotCpx B q) (n - 1) := totMap Γ (truncQuotProj B q) (n - 1) uBLe
    have huBQ_eq : totDiff Γ (truncQuotCpx B q) (n - 1) uBQ =
        cast (congrArg (TotSpace Γ (truncQuotCpx B q)) (Int.sub_add_cancel n 1).symm)
          (totMap Γ (truncQuotHom φ q) n diffQ) := by
      have h1 : totMap Γ (truncQuotHom φ q) n diffQ =
          totMap Γ (truncQuotProj B q) n
            (totAdd Γ (truncLeCpx B q) n (totMap Γ (truncLeHom φ q) n tLe)
              (totNeg Γ (truncLeCpx B q) n (totMap Γ (truncLeHom φ q) n sALe))) := by
        simp only [diffQ, diffLe]
        have hcomp : ∀ z, totMap Γ (truncQuotHom φ q) n (totMap Γ (truncQuotProj A q) n z) =
            totMap Γ (truncQuotProj B q) n (totMap Γ (truncLeHom φ q) n z) := fun _ => rfl
        rw [hcomp, totMap_add, totMap_neg]
      rw [h1]
      have h2 : totMap Γ (truncQuotProj B q) n
          (totAdd Γ (truncLeCpx B q) n (totMap Γ (truncLeHom φ q) n tLe)
            (totNeg Γ (truncLeCpx B q) n (totMap Γ (truncLeHom φ q) n sALe))) =
          totMap Γ (truncQuotProj B q) n
            (cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
              (totDiff Γ (truncLeCpx B q) (n - 1) uBLe)) := by
        have hsub : totAdd Γ (truncLeCpx B q) n sBLe (totNeg Γ (truncLeCpx B q) n (totMap Γ (truncLeHom φ q) n sALe)) =
            cast (congrArg (TotSpace Γ (truncLeCpx B q)) (Int.sub_add_cancel n 1))
              (totDiff Γ (truncLeCpx B q) (n - 1) uBLe) := by
          rw [← hsuB, totAdd_comm (Γ := Γ) (C := truncLeCpx B q) n (totMap Γ (truncLeHom φ q) n sALe),
              totAdd_assoc, totAdd_neg, totAdd_zero]
        rw [← hsub]
        apply totSpace_ext
        · intro i; apply Quot.sound
          change IsInTruncLe B (q - 1) n
            ((B.obj n).add ((B.obj n).add ((φ.f n).fn (t.1 i)) ((B.obj n).neg ((φ.f n).fn (sALe.1 i).1)))
              ((B.obj n).neg ((B.obj n).add (sB.1 i) ((B.obj n).neg ((φ.f n).fn (sALe.1 i).1)))))
          rw [v_neg_add_rev, v_neg_neg, v_add_four, v_neg_add, (B.obj n).add_zero]
          exact hbd1 i
        · intro j; apply Quot.sound
          change IsInTruncLe B (q - 1) (n - 1)
            ((B.obj (n - 1)).add ((B.obj (n - 1)).add ((φ.f (n - 1)).fn (t.2.1 j)) ((B.obj (n - 1)).neg ((φ.f (n - 1)).fn (sALe.2.1 j).1)))
              ((B.obj (n - 1)).neg ((B.obj (n - 1)).add (sB.2.1 j) ((B.obj (n - 1)).neg ((φ.f (n - 1)).fn (sALe.2.1 j).1)))))
          rw [v_neg_add_rev, v_neg_neg, v_add_four, v_neg_add, (B.obj (n - 1)).add_zero]
          exact hbd2 j
        · intro l; apply Quot.sound
          change IsInTruncLe B (q - 1) (n - 2)
            ((B.obj (n - 2)).add ((B.obj (n - 2)).add ((φ.f (n - 2)).fn (t.2.2 l)) ((B.obj (n - 2)).neg ((φ.f (n - 2)).fn (sALe.2.2 l).1)))
              ((B.obj (n - 2)).neg ((B.obj (n - 2)).add (sB.2.2 l) ((B.obj (n - 2)).neg ((φ.f (n - 2)).fn (sALe.2.2 l).1)))))
          rw [v_neg_add_rev, v_neg_neg, v_add_four, v_neg_add, (B.obj (n - 2)).add_zero]
          exact hbd3 l
      rw [h2, cast_totMap] <;> try omega
      have hcc := cast_tot_symm_cancel Γ (truncQuotCpx B q) (Int.sub_add_cancel n 1)
        (totMap Γ (truncQuotProj B q) (n - 1 + 1) (totDiff Γ (truncLeCpx B q) (n - 1) uBLe))
      rw [hcc, totMap_diff]
    rcases totMap_quasiIso_inj Γ (truncQuotHom φ q) (truncQuotHom_quasiIso φ hφ q) n diffQ hdiffQ_d uBQ huBQ_eq with
      ⟨wQ, hwQ⟩
    rcases totQuot_exists_rep Γ A q (n - 1) wQ with ⟨wLe, hwLe⟩
    let sALe' : TotSpace Γ (truncLeCpx A q) n :=
      totAdd Γ (truncLeCpx A q) n sALe
        (cast (congrArg (TotSpace Γ (truncLeCpx A q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx A q) (n - 1) wLe))
    let sA' : TotSpace Γ A n := totMap Γ (truncLeInclHom A q) n sALe'
    have hsALe'_diff : totDiff Γ (truncLeCpx A q) n sALe' = totZero Γ (truncLeCpx A q) (n + 1) := by
      simp only [sALe']
      rw [totDiff_add, hsALe_diff]
      have hcast : ∀ {a b : Int} {h : a = b} (z : TotSpace Γ (truncLeCpx A q) a),
          totDiff Γ (truncLeCpx A q) b (cast (congrArg (TotSpace Γ (truncLeCpx A q)) h) z) =
          cast (congrArg (TotSpace Γ (truncLeCpx A q)) (congrArg (· + 1) h)) (totDiff Γ (truncLeCpx A q) a z) := by
        intro a b h z; subst h; rfl
      rw [hcast, totDiff_sq, cast_totZero, totAdd_zero] <;> try omega
    have hq_eq : totMap Γ (truncQuotProj A q) n
        (cast (congrArg (TotSpace Γ (truncLeCpx A q)) (Int.sub_add_cancel n 1))
          (totDiff Γ (truncLeCpx A q) (n - 1) wLe)) =
        totMap Γ (truncQuotProj A q) n diffLe := by
      rw [← hwLe, ← totMap_diff] at hwQ
      have h3 := congrArg (cast (congrArg (TotSpace Γ (truncQuotCpx A q)) (Int.sub_add_cancel n 1))) hwQ
      have hcc := cast_tot_symm_cancel Γ (truncQuotCpx A q) (Int.sub_add_cancel n 1).symm diffQ
      rw [hcc, ← cast_totMap (h := Int.sub_add_cancel n 1)] at h3
      exact h3
    refine ⟨sA', ⟨?_, fun i => (sALe'.1 i).2, fun j => (sALe'.2.1 j).2, fun l => (sALe'.2.2 l).2⟩, ?_, ?_, ?_⟩
    · simp only [sA']; rw [← totMap_diff, hsALe'_diff, totMap_zero]
    · intro i
      have hrel := truncQuotRel_symm A q n (truncQuotRel_of_quot_eq A q n (congrFun (congrArg Prod.fst hq_eq) i))
      change IsInTruncLe A (q - 1) n
        ((A.obj n).add ((A.obj n).add (t.1 i) ((A.obj n).neg (sALe.1 i).1))
          ((A.obj n).neg ((cast (congrArg (TotSpace Γ (truncLeCpx A q)) (Int.sub_add_cancel n 1))
            (totDiff Γ (truncLeCpx A q) (n - 1) wLe)).1 i).1)) at hrel
      simp only [sA', sALe', totMap, totAdd, truncLeInclHom, truncLeIncl, truncLeCpx, truncLeRep]
      rw [v_neg_add_rev, ← (A.obj n).add_assoc]
      exact hrel
    · intro j
      have hrel := truncQuotRel_symm A q (n - 1) (truncQuotRel_of_quot_eq A q (n - 1) (congrFun (congrArg (fun p => p.2.1) hq_eq) j))
      change IsInTruncLe A (q - 1) (n - 1)
        ((A.obj (n - 1)).add ((A.obj (n - 1)).add (t.2.1 j) ((A.obj (n - 1)).neg (sALe.2.1 j).1))
          ((A.obj (n - 1)).neg ((cast (congrArg (TotSpace Γ (truncLeCpx A q)) (Int.sub_add_cancel n 1))
            (totDiff Γ (truncLeCpx A q) (n - 1) wLe)).2.1 j).1)) at hrel
      simp only [sA', sALe', totMap, totAdd, truncLeInclHom, truncLeIncl, truncLeCpx, truncLeRep]
      rw [v_neg_add_rev, ← (A.obj (n - 1)).add_assoc]
      exact hrel
    · intro l
      have hrel := truncQuotRel_symm A q (n - 2) (truncQuotRel_of_quot_eq A q (n - 2) (congrFun (congrArg (fun p => p.2.2) hq_eq) l))
      change IsInTruncLe A (q - 1) (n - 2)
        ((A.obj (n - 2)).add ((A.obj (n - 2)).add (t.2.2 l) ((A.obj (n - 2)).neg (sALe.2.2 l).1))
          ((A.obj (n - 2)).neg ((cast (congrArg (TotSpace Γ (truncLeCpx A q)) (Int.sub_add_cancel n 1))
            (totDiff Γ (truncLeCpx A q) (n - 1) wLe)).2.2 l).1)) at hrel
      simp only [sA', sALe', totMap, totAdd, truncLeInclHom, truncLeIncl, truncLeCpx, truncLeRep]
      rw [v_neg_add_rev, ← (A.obj (n - 2)).add_assoc]
      exact hrel

private lemma leray_of_zero_diff (Γ : CellRes2 F G) (D : CochainCpx F G)
    (hD : ∀ n x, (D.d n).fn x = (D.obj (n + 1)).zero) :
    LerayDegeneratesAtE2 Γ D := by
  intro q n t ht1 ht2 ht3 _ hdt2 hdt3
  let s : TotSpace Γ D n :=
    (fun i => if n = q then t.1 i else (D.obj n).zero,
     fun j => if n - 1 = q then t.2.1 j else (D.obj (n - 1)).zero,
     fun l => if n - 2 = q then t.2.2 l else (D.obj (n - 2)).zero)
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply totSpace_ext
    · intro i; exact hD n (s.1 i)
    · intro j
      simp only [totDiff, totZero, s]
      rw [hD (n - 1), cast_obj_zero (h := by omega), v_neg_zero, (D.obj (n + 1 - 1)).add_zero]
      by_cases hnq : n = q
      · simp only [hnq, ite_true]
        have h0 := (hdt2 j).2 (by omega)
        simp only [totDiff] at h0
        rw [hD (n - 1), cast_obj_zero (h := by omega), v_neg_zero, (D.obj (n + 1 - 1)).add_zero] at h0
        exact h0
      · simp only [hnq, ite_false, Γ.d0_zero]; exact cast_obj_zero D (h := by omega)
    · intro l
      simp only [totDiff, totZero, s]
      rw [hD (n - 2), cast_obj_zero (h := by omega), (D.obj (n + 1 - 2)).add_zero]
      by_cases hnq : n - 1 = q
      · simp only [hnq, ite_true]
        have h0 := (hdt3 l).2 (by omega)
        simp only [totDiff] at h0
        rw [hD (n - 2), cast_obj_zero (h := by omega), (D.obj (n + 1 - 2)).add_zero] at h0
        exact h0
      · simp only [hnq, ite_false, Γ.d1_zero]; exact cast_obj_zero D (h := by omega)
  · intro i; simp only [s]; by_cases hnq : n = q <;> simp [hnq, ht1 i, isInTruncLe_zero]
  · intro j; simp only [s]; by_cases hnq : n - 1 = q <;> simp [hnq, ht2 j, isInTruncLe_zero]
  · intro l; simp only [s]; by_cases hnq : n - 2 = q <;> simp [hnq, ht3 l, isInTruncLe_zero]
  · intro i
    refine ⟨fun _ => hD n _, fun hlt => ?_⟩
    simp only [s]
    by_cases hnq : n = q
    · simp only [hnq, ite_true, (D.obj n).add_neg]
    · simp only [hnq, ite_false, v_neg_zero, (D.obj n).add_zero]
      exact (ht1 i).2 (by omega)
  · intro j
    refine ⟨fun _ => hD (n - 1) _, fun hlt => ?_⟩
    simp only [s]
    by_cases hnq : n - 1 = q
    · simp only [hnq, ite_true, (D.obj (n - 1)).add_neg]
    · simp only [hnq, ite_false, v_neg_zero, (D.obj (n - 1)).add_zero]
      exact (ht2 j).2 (by omega)
  · intro l
    refine ⟨fun _ => hD (n - 2) _, fun hlt => ?_⟩
    simp only [s]
    by_cases hnq : n - 2 = q
    · simp only [hnq, ite_true, (D.obj (n - 2)).add_neg]
    · simp only [hnq, ite_false, v_neg_zero, (D.obj (n - 2)).add_zero]
      exact (ht3 l).2 (by omega)

/-- Part 1: IsFormalSplit C -> LerayDegeneratesAtE2 Γ C. -/
private theorem part1_proof (F : FieldF) (G : Grp) (Γ : CellRes2 F G) (C : CochainCpx F G)
    (h : IsFormalSplit C) : LerayDegeneratesAtE2 Γ C := by
  rcases h with ⟨D, hD_zero, hCD⟩
  have hiff : LerayDegeneratesAtE2 Γ C ↔ LerayDegeneratesAtE2 Γ D := by
    clear hD_zero
    induction hCD with
    | refl _ => exact Iff.rfl
    | fwd φ hφ => exact leray_iff_of_quasiIso Γ φ hφ
    | bwd φ hφ => exact (leray_iff_of_quasiIso Γ φ hφ).symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hiff.mpr (leray_of_zero_diff Γ D hD_zero)

end Part1Section

-- ============================================================================
-- Section 4: Cohomology Rep Invariance & Zero-Differential Splitting
-- ============================================================================

section CohomRepSection

variable {F : FieldF} {G : Grp}

/-- Zigzag of bijective RepHoms (constructive G-representation isomorphism). -/
private inductive RepIsoEquiv : Rep F G → Rep F G → Prop
  | refl (M : Rep F G) : RepIsoEquiv M M
  | fwd {M N : Rep F G} (f : RepHom M N) (hf : Function.Bijective f.fn) : RepIsoEquiv M N
  | bwd {M N : Rep F G} (f : RepHom N M) (hf : Function.Bijective f.fn) : RepIsoEquiv M N
  | trans {M N P : Rep F G} : RepIsoEquiv M N → RepIsoEquiv N P → RepIsoEquiv M P

private lemma repIsoEquiv_symm {M N : Rep F G} (h : RepIsoEquiv M N) : RepIsoEquiv N M := by
  induction h with
  | refl M => exact RepIsoEquiv.refl M
  | fwd f hf => exact RepIsoEquiv.bwd f hf
  | bwd f hf => exact RepIsoEquiv.fwd f hf
  | trans _ _ ih1 ih2 => exact RepIsoEquiv.trans ih2 ih1

private def CohomRel (C : CochainCpx F G) (n : Int)
    (a b : { x : (C.obj n).V // (C.d n).fn x = (C.obj (n + 1)).zero }) : Prop :=
  ∃ w : (C.obj (n - 1)).V,
    (C.d (n - 1)).fn w =
      cast (congrArg (fun k => (C.obj k).V) (Int.sub_add_cancel n 1).symm)
        ((C.obj n).add a.1 ((C.obj n).neg b.1))

private lemma cohomRel_refl (C : CochainCpx F G) (n : Int)
    (a : { x : (C.obj n).V // (C.d n).fn x = (C.obj (n + 1)).zero }) :
    CohomRel C n a a := by
  refine ⟨(C.obj (n - 1)).zero, ?_⟩
  rw [(C.d (n - 1)).map_zero, (C.obj n).add_neg, cast_obj_zero] <;> try omega

private lemma cohomRel_symm (C : CochainCpx F G) (n : Int)
    {a b : { x : (C.obj n).V // (C.d n).fn x = (C.obj (n + 1)).zero }}
    (h : CohomRel C n a b) : CohomRel C n b a := by
  rcases h with ⟨w, hw⟩
  refine ⟨(C.obj (n - 1)).neg w, ?_⟩
  rw [lin_map_neg (C.d (n - 1)).toLinHom, hw, ← cast_obj_neg (h := (Int.sub_add_cancel n 1).symm), v_neg_add_rev, v_neg_neg, (C.obj n).add_comm]

private lemma cohomRel_trans (C : CochainCpx F G) (n : Int)
    {a b c : { x : (C.obj n).V // (C.d n).fn x = (C.obj (n + 1)).zero }}
    (h1 : CohomRel C n a b) (h2 : CohomRel C n b c) : CohomRel C n a c := by
  rcases h1 with ⟨w1, hw1⟩
  rcases h2 with ⟨w2, hw2⟩
  refine ⟨(C.obj (n - 1)).add w1 w2, ?_⟩
  rw [(C.d (n - 1)).map_add, hw1, hw2, ← cast_obj_add (h := (Int.sub_add_cancel n 1).symm)]
  congr 1
  rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg b.1), v_neg_add, v_zero_add]

private lemma cohomRel_of_quot_eq (C : CochainCpx F G) (n : Int)
    {a b : { x : (C.obj n).V // (C.d n).fn x = (C.obj (n + 1)).zero }}
    (h : Quot.mk (CohomRel C n) a = Quot.mk (CohomRel C n) b) :
    CohomRel C n a b := by
  let P : Quot (CohomRel C n) → Prop :=
    Quot.lift (fun c => CohomRel C n a c)
      (fun c1 c2 hc => propext ⟨fun h1 => cohomRel_trans C n h1 hc,
        fun h2 => cohomRel_trans C n h2 (cohomRel_symm C n hc)⟩)
  exact (congrArg P h).mp (cohomRel_refl C n a)

/-- Cohomology representation H^n(C) as a Rep F G. -/
private def CohomRep (C : CochainCpx F G) (n : Int) : Rep F G where
  V := Quot (CohomRel C n)
  zero := Quot.mk _ ⟨(C.obj n).zero, (C.d n).map_zero⟩
  add := fun x y =>
    Quot.liftOn₂ x y
      (fun a b => Quot.mk _ ⟨(C.obj n).add a.1 b.1, by rw [(C.d n).map_add, a.2, b.2, (C.obj (n + 1)).add_zero]⟩)
      (fun a b1 b2 hb => Quot.sound (by
        rcases hb with ⟨w, hw⟩; refine ⟨w, ?_⟩; rw [hw]; congr 1
        rw [v_neg_add_rev, v_add_four, (C.obj n).add_neg, v_zero_add]))
      (fun a1 a2 b ha => Quot.sound (by
        rcases ha with ⟨w, hw⟩; refine ⟨w, ?_⟩; rw [hw]; congr 1
        rw [v_neg_add_rev, v_add_four, (C.obj n).add_neg, (C.obj n).add_zero]))
  neg := fun x =>
    Quot.liftOn x
      (fun a => Quot.mk _ ⟨(C.obj n).neg a.1, by rw [lin_map_neg (C.d n).toLinHom, a.2, v_neg_zero]⟩)
      (fun a b hab => Quot.sound (by
        rcases hab with ⟨w, hw⟩; refine ⟨(C.obj (n - 1)).neg w, ?_⟩
        rw [lin_map_neg (C.d (n - 1)).toLinHom, hw, ← cast_obj_neg (h := (Int.sub_add_cancel n 1).symm), v_neg_add_rev]))
  smul := fun c x =>
    Quot.liftOn x
      (fun a => Quot.mk _ ⟨(C.obj n).smul c a.1, by rw [(C.d n).map_smul, a.2, v_smul_zero]⟩)
      (fun a b hab => Quot.sound (by
        rcases hab with ⟨w, hw⟩; refine ⟨(C.obj (n - 1)).smul c w, ?_⟩
        rw [(C.d (n - 1)).map_smul, hw, ← cast_obj_smul (h := (Int.sub_add_cancel n 1).symm), (C.obj n).smul_add, v_smul_neg]))
  add_assoc := fun x y z => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).add_assoc a.1 b.1 c.1)))))
  add_comm := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).add_comm a.1 b.1))))
  add_zero := fun x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).add_zero a.1)))
  add_neg := fun x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).add_neg a.1)))
  smul_add := fun c x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).smul_add c a.1 b.1))))
  add_smul := fun c d x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).add_smul c d a.1)))
  mul_smul := fun c d x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).mul_smul c d a.1)))
  one_smul := fun x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).one_smul a.1)))
  act := fun g x =>
    Quot.liftOn x
      (fun a => Quot.mk _ ⟨(C.obj n).act g a.1, by rw [(C.d n).map_act, a.2, (C.obj (n + 1)).act_zero]⟩)
      (fun a b hab => Quot.sound (by
        rcases hab with ⟨w, hw⟩; refine ⟨(C.obj (n - 1)).act g w, ?_⟩
        rw [(C.d (n - 1)).map_act, hw]
        have hcast_act : ∀ {p q : Int} (h : p = q) (z : (C.obj p).V),
            (C.obj q).act g (cast (congrArg (fun k => (C.obj k).V) h) z) =
            cast (congrArg (fun k => (C.obj k).V) h) ((C.obj p).act g z) := by
          intro p q h z; subst h; rfl
        rw [hcast_act (h := (Int.sub_add_cancel n 1).symm), (C.obj n).act_add, rep_act_neg]))
  act_one := fun x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).act_one a.1)))
  act_mul := fun g h x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).act_mul g h a.1)))
  act_zero := fun g => congrArg (Quot.mk _) (Subtype.ext ((C.obj n).act_zero g))
  act_add := fun g x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).act_add g a.1 b.1))))
  act_smul := fun g c x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((C.obj n).act_smul g c a.1)))

private def cohomMap {A B : CochainCpx F G} (φ : CochainHom A B) (n : Int) :
    RepHom (CohomRep A n) (CohomRep B n) where
  fn := Quot.lift
    (fun a => Quot.mk _ ⟨(φ.f n).fn a.1, by rw [← φ.comm n, a.2, (φ.f (n + 1)).map_zero]⟩)
    (fun a b hab => Quot.sound (by
      rcases hab with ⟨w, hw⟩
      refine ⟨(φ.f (n - 1)).fn w, ?_⟩
      rw [← φ.comm (n - 1), hw, cast_obj_f (h := (Int.sub_add_cancel n 1).symm), (φ.f n).map_add, lin_map_neg (φ.f n).toLinHom]))
  map_zero := congrArg (Quot.mk _) (Subtype.ext (φ.f n).map_zero)
  map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b =>
    congrArg (Quot.mk _) (Subtype.ext ((φ.f n).map_add a.1 b.1))))
  map_smul := fun c x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((φ.f n).map_smul c a.1)))
  map_act := fun g x => Quot.inductionOn x (fun a =>
    congrArg (Quot.mk _) (Subtype.ext ((φ.f n).map_act g a.1)))

private lemma cohomMap_bijective {A B : CochainCpx F G} (φ : CochainHom A B)
    (hφ : IsQuasiIso φ) (n : Int) : Function.Bijective (cohomMap φ n).fn := by
  constructor
  · intro x1 x2 h12
    refine Quot.inductionOn x1 (fun a => Quot.inductionOn x2 (fun b => ?_)) h12
    intro h
    rcases cohomRel_of_quot_eq B n h with ⟨z, hz⟩
    rw [← lin_map_neg (φ.f n).toLinHom, ← (φ.f n).map_add] at hz
    have had : (A.d n).fn ((A.obj n).add a.1 ((A.obj n).neg b.1)) = (A.obj (n + 1)).zero := by
      rw [(A.d n).map_add, lin_map_neg (A.d n).toLinHom, a.2, b.2, v_neg_zero, (A.obj (n + 1)).add_zero]
    rcases hφ.2 n ((A.obj n).add a.1 ((A.obj n).neg b.1)) z had hz with ⟨w, hw⟩
    exact Quot.sound ⟨w, hw⟩
  · intro y
    refine Quot.inductionOn y (fun b => ?_)
    rcases hφ.1 n b.1 b.2 with ⟨x, z, hx, hxz⟩
    refine ⟨Quot.mk _ ⟨x, hx⟩, Quot.sound ⟨(B.obj (n - 1)).neg z, ?_⟩⟩
    dsimp only
    rw [lin_map_neg (B.d (n - 1)).toLinHom, ← hxz, v_neg_add_rev,
        ← (B.obj n).add_assoc, (B.obj n).add_neg, v_zero_add,
        cast_obj_neg (h := by omega), cast_obj_trans (h1 := by omega) (h2 := by omega), cast_obj_rfl (h := by omega)]

private lemma cohomRep_iso_of_derivedIso {A B : CochainCpx F G} (h : DerivedIso A B) (n : Int) :
    RepIsoEquiv (CohomRep A n) (CohomRep B n) := by
  induction h with
  | refl A => exact RepIsoEquiv.refl _
  | fwd φ hφ => exact RepIsoEquiv.fwd (cohomMap φ n) (cohomMap_bijective φ hφ n)
  | bwd φ hφ => exact RepIsoEquiv.bwd (cohomMap φ n) (cohomMap_bijective φ hφ n)
  | trans _ _ ih1 ih2 => exact RepIsoEquiv.trans ih1 ih2

private lemma cohomRep_iso_of_zero_diff (D : CochainCpx F G)
    (hD : ∀ n x, (D.d n).fn x = (D.obj (n + 1)).zero) (n : Int) :
    RepIsoEquiv (D.obj n) (CohomRep D n) := by
  refine RepIsoEquiv.fwd
    { fn := fun x => Quot.mk _ ⟨x, hD n x⟩
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun _ _ => rfl } ?_
  constructor
  · intro x y hxy
    rcases cohomRel_of_quot_eq D n hxy with ⟨w, hw⟩
    rw [hD (n - 1) w] at hw
    have h0 := congrArg (cast (congrArg (fun k => (D.obj k).V) (Int.sub_add_cancel n 1))) hw
    rw [cast_obj_zero, cast_obj_trans, cast_obj_rfl (h := by omega)] at h0 <;> try omega
    exact v_eq_of_add_neg_eq_zero (D.obj n).toVec h0.symm
  · intro y
    refine Quot.inductionOn y (fun a => ⟨a.1, rfl⟩)

/-- Single-representation complex M[0] concentrated in degree 0. -/
private def zeroRep (F : FieldF) (G : Grp) : Rep F G where
  V := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl
  act := fun _ _ => PUnit.unit
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_zero := fun _ => rfl
  act_add := fun _ _ _ => rfl
  act_smul := fun _ _ _ => rfl

private def singleCpx (M : Rep F G) : CochainCpx F G where
  obj := fun k => if k = 0 then M else zeroRep F G
  d := fun k =>
    { fn := fun _ => (if k + 1 = 0 then M else zeroRep F G).zero
      map_zero := rfl
      map_add := fun _ _ => by by_cases h : k + 1 = 0 <;> simp [h, Vec.add_zero]
      map_smul := fun _ _ => by by_cases h : k + 1 = 0 <;> simp [h, v_smul_zero]
      map_act := fun _ _ => by by_cases h : k + 1 = 0 <;> simp [h, Rep.act_zero] }
  d_sq := fun _ _ => rfl

private def singleHom {M N : Rep F G} (f : RepHom M N) :
    CochainHom (singleCpx M) (singleCpx N) where
  f := fun k =>
    if hk : k = 0 then
      { fn := fun x => cast (by simp [singleCpx, hk]) (f.fn (cast (by simp [singleCpx, hk]) x))
        map_zero := by subst hk; exact f.map_zero
        map_add := fun x y => by subst hk; exact f.map_add x y
        map_smul := fun c x => by subst hk; exact f.map_smul c x
        map_act := fun g x => by subst hk; exact f.map_act g x }
    else
      { fn := fun _ => ((singleCpx N).obj k).zero
        map_zero := rfl
        map_add := fun _ _ => by
          have : ∀ a b : ((singleCpx N).obj k).V, a = b := by dsimp only [singleCpx]; rw [if_neg hk]; intro a b; cases a; cases b; rfl
          exact this _ _
        map_smul := fun _ _ => by
          have : ∀ a b : ((singleCpx N).obj k).V, a = b := by dsimp only [singleCpx]; rw [if_neg hk]; intro a b; cases a; cases b; rfl
          exact this _ _
        map_act := fun _ _ => by
          have : ∀ a b : ((singleCpx N).obj k).V, a = b := by dsimp only [singleCpx]; rw [if_neg hk]; intro a b; cases a; cases b; rfl
          exact this _ _ }
  comm := fun k _ => by
    by_cases hk : k + 1 = 0
    · simp only [hk, dite_true]
      have h1 : k = -1 := by omega
      subst h1
      exact f.map_zero
    · simp only [hk, dite_false]
      rfl

private lemma singleHom_quasiIso {M N : Rep F G} (f : RepHom M N) (hf : Function.Bijective f.fn) :
    IsQuasiIso (singleHom f) := by
  constructor
  · intro n y _
    by_cases hn : n = 0
    · subst hn
      rcases hf.2 y with ⟨x, hx⟩
      refine ⟨x, PUnit.unit, rfl, ?_⟩
      change N.add (f.fn x) N.zero = y
      rw [hx]; exact N.add_zero y
    · refine ⟨((singleCpx M).obj n).zero, ((singleCpx N).obj (n - 1)).zero, rfl, ?_⟩
      have hunit : ∀ a b : ((singleCpx N).obj n).V, a = b := by
        dsimp only [singleCpx]; rw [if_neg hn]; intro a b; cases a; cases b; rfl
      exact hunit _ _
  · intro n x z _ hz
    by_cases hn : n = 0
    · subst hn
      refine ⟨PUnit.unit, ?_⟩
      change M.zero = x
      have hz' : N.zero = f.fn x := hz
      exact (hf.1 (hz'.symm.trans f.map_zero.symm)).symm
    · refine ⟨((singleCpx M).obj (n - 1)).zero, ?_⟩
      have hne : n - 1 + 1 ≠ 0 := by omega
      have hunit : ∀ a b : ((singleCpx M).obj (n - 1 + 1)).V, a = b := by
        dsimp only [singleCpx]; rw [if_neg hne]; intro a b; cases a; cases b; rfl
      exact hunit _ _

private lemma hyperVec_single_linIsoEquiv (Γ : CellRes2 F G) (χ : Char1 F G)
    {M N : Rep F G} (h : RepIsoEquiv M N) (p : Int) :
    LinIsoEquiv (HyperVec Γ (twistCpx χ (singleCpx M)) p)
                (HyperVec Γ (twistCpx χ (singleCpx N)) p) := by
  have hd : DerivedIso (singleCpx M) (singleCpx N) := by
    induction h with
    | refl _ => exact DerivedIso.refl _
    | fwd f hf => exact DerivedIso.fwd (singleHom f) (singleHom_quasiIso f hf)
    | bwd f hf => exact DerivedIso.bwd (singleHom f) (singleHom_quasiIso f hf)
    | trans _ _ ih1 ih2 => exact DerivedIso.trans ih1 ih2
  exact hyperVec_linIsoEquiv_of_derivedIso Γ (derivedIso_twist χ hd) p

/-- For any zero-differential complex D, H^2(Γ, χ ⊗ D) splits as
    H^0(Γ, χ ⊗ D^2) x H^1(Γ, χ ⊗ D^1) x H^2(Γ, χ ⊗ D^0). -/
private lemma hyperVec2_split_of_zero_diff (Γ : CellRes2 F G) (χ : Char1 F G)
    (D : CochainCpx F G) (hD : ∀ n x, (D.d n).fn x = (D.obj (n + 1)).zero) :
    LinIsoEquiv (HyperVec Γ (twistCpx χ D) 2)
      (vecProd (HyperVec Γ (twistCpx χ (singleCpx (D.obj 2))) 0)
        (vecProd (HyperVec Γ (twistCpx χ (singleCpx (D.obj 1))) 1)
                 (HyperVec Γ (twistCpx χ (singleCpx (D.obj 0))) 2))) := by
  let D' := twistCpx χ D
  let S2 := twistCpx χ (singleCpx (D.obj 2))
  let S1 := twistCpx χ (singleCpx (D.obj 1))
  let S0 := twistCpx χ (singleCpx (D.obj 0))
  have hD' : ∀ n x, (D'.d n).fn x = (D'.obj (n + 1)).zero := hD
  have hD_tw : ∀ n x, ((twistCpx χ D).d n).fn x = ((twistCpx χ D).obj (n + 1)).zero := hD
  let proj : HyperType Γ D' 2 →
      HyperType Γ S2 0 × (HyperType Γ S1 1 × HyperType Γ S0 2) :=
    Quot.lift
      (fun a =>
        (Quot.mk _ ⟨(a.1.1, fun _ => PUnit.unit, fun _ => PUnit.unit), by
          apply totSpace_ext
          · intro _; rfl
          · intro j
            have hj := congrFun (congrArg (fun p => p.2.1) a.2) j
            simp only [totDiff, totZero] at hj ⊢
            rw [hD' (2 - 1), cast_obj_zero D' (h := by omega), v_neg_zero, (D'.obj (2 + 1 - 1)).add_zero] at hj
            change (S2.obj 0).add (Γ.d0 (S2.obj 0) a.1.1 j) ((S2.obj 0).neg (S2.obj 0).zero) = (S2.obj 0).zero
            rw [v_neg_zero, (S2.obj 0).add_zero]
            exact hj
          · intro _; rfl⟩,
         Quot.mk _ ⟨(fun _ => PUnit.unit, a.1.2.1, fun _ => PUnit.unit), by
          apply totSpace_ext
          · intro _; rfl
          · intro _; rfl
          · intro l
            have hl := congrFun (congrArg (fun p => p.2.2) a.2) l
            simp only [totDiff, totZero] at hl ⊢
            rw [hD' (2 - 2), cast_obj_zero D' (h := by omega), (D'.obj (2 + 1 - 2)).add_zero] at hl
            change (S1.obj 0).add (Γ.d1 (S1.obj 0) a.1.2.1 l) (S1.obj 0).zero = (S1.obj 0).zero
            rw [(S1.obj 0).add_zero]
            exact hl⟩,
         Quot.mk _ ⟨(fun _ => PUnit.unit, fun _ => PUnit.unit, a.1.2.2), by
          apply totSpace_ext <;> intro _ <;> rfl⟩))
      (fun a b hab => by
        rcases hab with ⟨s, hs⟩
        have hs1 : ∀ i, (D'.obj 2).add (a.1.1 i) ((D'.obj 2).neg (b.1.1 i)) = (D'.obj 2).zero := by
          intro i
          have h := congrFun (congrArg Prod.fst hs) i
          simp only [totDiff] at h
          rw [hD' (2 - 1)] at h
          exact h.symm
        have hs2 : ∀ j, Γ.d0 (D'.obj 1) s.1 j = (D'.obj 1).add (a.1.2.1 j) ((D'.obj 1).neg (b.1.2.1 j)) := by
          intro j
          have h := congrFun (congrArg (fun p => p.2.1) hs) j
          simp only [totDiff] at h
          rw [hD' (2 - 1 - 1), cast_obj_zero D' (h := by omega), v_neg_zero, (D'.obj (2 - 1 + 1 - 1)).add_zero] at h
          exact h
        have hs3 : ∀ l, Γ.d1 (D'.obj 0) s.2.1 l = (D'.obj 0).add (a.1.2.2 l) ((D'.obj 0).neg (b.1.2.2 l)) := by
          intro l
          have h := congrFun (congrArg (fun p => p.2.2) hs) l
          simp only [totDiff] at h
          rw [hD' (2 - 1 - 2), cast_obj_zero D' (h := by omega), (D'.obj (2 - 1 + 1 - 2)).add_zero] at h
          exact h
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · apply Quot.sound
          refine ⟨totZero Γ S2 (0 - 1), ?_⟩
          apply totSpace_ext
          · intro i; exact (hs1 i).symm
          · intro _; rfl
          · intro _; rfl
        · apply Quot.sound
          refine ⟨(s.1, fun _ => PUnit.unit, fun _ => PUnit.unit), ?_⟩
          apply totSpace_ext
          · intro _; rfl
          · intro j
            change (S1.obj 0).add (Γ.d0 (S1.obj 0) s.1 j) ((S1.obj 0).neg (S1.obj 0).zero) =
              (S1.obj 0).add (a.1.2.1 j) ((S1.obj 0).neg (b.1.2.1 j))
            rw [v_neg_zero, (S1.obj 0).add_zero]
            exact hs2 j
          · intro _; rfl
        · apply Quot.sound
          refine ⟨(fun _ => PUnit.unit, s.2.1, fun _ => PUnit.unit), ?_⟩
          apply totSpace_ext
          · intro _; rfl
          · intro _; rfl
          · intro l
            change (S0.obj 0).add (Γ.d1 (S0.obj 0) s.2.1 l) (S0.obj 0).zero =
              (S0.obj 0).add (a.1.2.2 l) ((S0.obj 0).neg (b.1.2.2 l))
            rw [(S0.obj 0).add_zero]
            exact hs3 l)
  refine LinIsoEquiv.fwd
    { fn := proj
      map_zero := rfl
      map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => rfl))
      map_smul := fun c x => Quot.inductionOn x (fun a => rfl) } ?_
  constructor
  · intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
    intro h
    have h0 := hyperRel_of_quot_eq Γ S2 0 (congrArg Prod.fst h)
    have h1 := hyperRel_of_quot_eq Γ S1 1 (congrArg (fun p => p.2.1) h)
    have h2 := hyperRel_of_quot_eq Γ S0 2 (congrArg (fun p => p.2.2) h)
    rcases h0 with ⟨_, h0⟩
    rcases h1 with ⟨s1, hs1⟩
    rcases h2 with ⟨s2, hs2⟩
    apply Quot.sound
    refine ⟨(s1.1, s2.2.1, fun _ => (D'.obj (2 - 1 - 2)).zero), ?_⟩
    apply totSpace_ext
    · intro i
      have hi := congrFun (congrArg Prod.fst h0) i
      change (D'.d 1).fn (s1.1 i) = (D'.obj 2).add (a.1.1 i) ((D'.obj 2).neg (b.1.1 i))
      erw [hD' 1]
      exact hi
    · intro j
      have hj := congrFun (congrArg (fun p => p.2.1) hs1) j
      change (S1.obj 0).add (Γ.d0 (S1.obj 0) s1.1 j) ((S1.obj 0).neg (S1.obj 0).zero) =
        (S1.obj 0).add (a.1.2.1 j) ((S1.obj 0).neg (b.1.2.1 j)) at hj
      rw [v_neg_zero, (S1.obj 0).add_zero] at hj
      change (D'.obj 1).add (Γ.d0 (D'.obj 1) s1.1 j) ((D'.obj 1).neg ((D'.d 0).fn (s2.2.1 j))) =
        (D'.obj 1).add (a.1.2.1 j) ((D'.obj 1).neg (b.1.2.1 j))
      erw [hD_tw 0, v_neg_zero, (D'.obj 1).add_zero]
      exact hj
    · intro l
      have hl := congrFun (congrArg (fun p => p.2.2) hs2) l
      change (S0.obj 0).add (Γ.d1 (S0.obj 0) s2.2.1 l) (S0.obj 0).zero =
        (S0.obj 0).add (a.1.2.2 l) ((S0.obj 0).neg (b.1.2.2 l)) at hl
      rw [(S0.obj 0).add_zero] at hl
      change (D'.obj 0).add (Γ.d1 (D'.obj 0) s2.2.1 l) ((D'.d (-1)).fn (D'.obj (-1)).zero) =
        (D'.obj 0).add (a.1.2.2 l) ((D'.obj 0).neg (b.1.2.2 l))
      erw [hD_tw (-1), (D'.obj 0).add_zero]
      exact hl
  · intro ⟨q2, q1, q0⟩
    refine Quot.inductionOn q2 (fun a2 => Quot.inductionOn q1 (fun a1 => Quot.inductionOn q0 (fun a0 => ?_)))
    refine ⟨Quot.mk _ ⟨(a2.1.1, a1.1.2.1, a0.1.2.2), ?_⟩, rfl⟩
    apply totSpace_ext
    · intro i; exact hD' 2 (a2.1.1 i)
    · intro j
      have hj := congrFun (congrArg (fun p => p.2.1) a2.2) j
      change (S2.obj 0).add (Γ.d0 (S2.obj 0) a2.1.1 j) ((S2.obj 0).neg (S2.obj 0).zero) = (S2.obj 0).zero at hj
      rw [v_neg_zero, (S2.obj 0).add_zero] at hj
      change (D'.obj 2).add (Γ.d0 (D'.obj 2) a2.1.1 j) ((D'.obj 2).neg ((D'.d 1).fn (a1.1.2.1 j))) = (D'.obj 2).zero
      erw [hD_tw 1, v_neg_zero, (D'.obj 2).add_zero]
      exact hj
    · intro l
      have hl := congrFun (congrArg (fun p => p.2.2) a1.2) l
      change (S1.obj 0).add (Γ.d1 (S1.obj 0) a1.1.2.1 l) (S1.obj 0).zero = (S1.obj 0).zero at hl
      rw [(S1.obj 0).add_zero] at hl
      change (D'.obj 1).add (Γ.d1 (D'.obj 1) a1.1.2.1 l) ((D'.d 0).fn (a0.1.2.2 l)) = (D'.obj 1).zero
      erw [hD_tw 0, (D'.obj 1).add_zero]
      exact hl

end CohomRepSection

-- ============================================================================
-- Section 5: Part 3 — Klein Bottle Counterexample & Positive Witness
-- ============================================================================

section KleinBottleSection

/-- Parity sign (-1)^m in Int. -/
private def kSign (m : Int) : Int := if m % 2 = 0 then 1 else -1

private lemma kSign_zero : kSign 0 = 1 := rfl

private lemma kSign_one : kSign 1 = -1 := rfl

private lemma kSign_neg (m : Int) : kSign (-m) = kSign m := by
  simp only [kSign]
  by_cases h : m % 2 = 0
  · have h2 : (-m) % 2 = 0 := by omega
    simp [h, h2]
  · have h2 : (-m) % 2 ≠ 0 := by omega
    simp only [h, h2, ite_false]

private lemma kSign_add (m1 m2 : Int) : kSign (m1 + m2) = kSign m1 * kSign m2 := by
  simp only [kSign]
  by_cases h1 : m1 % 2 = 0 <;> by_cases h2 : m2 % 2 = 0
  · have h3 : (m1 + m2) % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (m1 + m2) % 2 ≠ 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (m1 + m2) % 2 ≠ 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (m1 + m2) % 2 = 0 := by omega
    simp [h1, h2, h3]

private lemma kSign_sq (m : Int) : kSign m * kSign m = 1 := by
  simp only [kSign]; split <;> decide

/-- Fundamental group pi_1(K) = Z rtimes Z = <a, b | a b a^{-1} = b^{-1}>. -/
private def kleinGrp : Grp where
  G := Int × Int
  one := (0, 0)
  mul := fun g h => (g.1 + h.1, g.2 + kSign g.1 * h.2)
  inv := fun g => (-g.1, -(kSign g.1 * g.2))
  mul_assoc := fun g h k => by
    apply Prod.ext
    · omega
    · simp only [kSign_add]
      have hdist : kSign g.1 * (h.2 + kSign h.1 * k.2) =
          kSign g.1 * h.2 + kSign g.1 * kSign h.1 * k.2 := by
        rw [Int.mul_add, Int.mul_assoc]
      rw [hdist, Int.add_assoc]
  one_mul := fun g => by
    apply Prod.ext
    · omega
    · simp [kSign_zero]
  mul_one := fun g => by
    apply Prod.ext
    · omega
    · simp
  mul_inv := fun g => by
    apply Prod.ext
    · dsimp only; omega
    · dsimp only
      have h1 : kSign g.1 * -(kSign g.1 * g.2) = -(kSign g.1 * kSign g.1 * g.2) := by
        rw [Int.mul_neg, Int.mul_assoc]
      rw [h1, kSign_sq, Int.one_mul, Int.add_right_neg]
  inv_mul := fun g => by
    apply Prod.ext
    · dsimp only; omega
    · dsimp only; rw [kSign_neg, Int.add_left_neg]

/-- Integer cast into a field F. -/
private def fNatCast (F : FieldF) : Nat → F.K
  | 0 => F.zero
  | n + 1 => F.add (fNatCast F n) F.one

private def fIntCast (F : FieldF) : Int → F.K
  | Int.ofNat n => fNatCast F n
  | Int.negSucc n => F.neg (fNatCast F (n + 1))

private lemma fNatCast_add (F : FieldF) (a b : Nat) :
    fNatCast F (a + b) = F.add (fNatCast F a) (fNatCast F b) := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (F.add_zero _).symm
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [fNatCast]
    rw [ih, F.add_assoc]

private lemma fIntCast_zero (F : FieldF) : fIntCast F 0 = F.zero := rfl

private lemma fIntCast_one (F : FieldF) : fIntCast F 1 = F.one := by
  simp only [fIntCast, fNatCast, f_zero_add]

private lemma fIntCast_neg_one (F : FieldF) : fIntCast F (-1) = F.neg F.one := by
  change F.neg (F.add F.zero F.one) = F.neg F.one
  rw [f_zero_add]

private lemma fIntCast_neg (F : FieldF) (a : Int) : fIntCast F (-a) = F.neg (fIntCast F a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact (f_neg_zero F).symm
    | succ n => rfl
  | negSucc n =>
    change fNatCast F (n + 1) = F.neg (F.neg (fNatCast F (n + 1)))
    exact (f_neg_neg F _).symm

private lemma fIntCast_add_one (F : FieldF) (a : Int) :
    fIntCast F (a + 1) = F.add (fIntCast F a) F.one := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change F.zero = F.add (F.neg (F.add F.zero F.one)) F.one
      rw [f_zero_add, f_neg_add]
    | succ n =>
      change F.neg (fNatCast F (n + 1)) = F.add (F.neg (F.add (fNatCast F (n + 1)) F.one)) F.one
      rw [f_neg_add_rev, F.add_assoc, f_neg_add, F.add_zero]

private lemma fIntCast_sub_one (F : FieldF) (a : Int) :
    fIntCast F (a - 1) = F.add (fIntCast F a) (F.neg F.one) := by
  have h1 := fIntCast_add_one F (a - 1)
  rw [Int.sub_add_cancel] at h1
  apply f_add_right_cancel F (c := F.one)
  rw [← h1, F.add_assoc, f_neg_add, F.add_zero]

private lemma fIntCast_add (F : FieldF) (a b : Int) :
    fIntCast F (a + b) = F.add (fIntCast F a) (fIntCast F b) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      change fIntCast F (a + 0) = F.add (fIntCast F a) F.zero
      rw [Int.add_zero, F.add_zero]
    | succ n ih =>
      have h1 : a + Int.ofNat (n + 1) = (a + Int.ofNat n) + 1 := by
        change a + ((n : Int) + 1) = (a + (n : Int)) + 1; omega
      rw [h1, fIntCast_add_one, ih, F.add_assoc]
      rfl
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : a + Int.negSucc 0 = a - 1 := by omega
      rw [h1, fIntCast_sub_one]
      change F.add (fIntCast F a) (F.neg F.one) = F.add (fIntCast F a) (F.neg (F.add F.zero F.one))
      rw [f_zero_add]
    | succ n ih =>
      have h1 : a + Int.negSucc (n + 1) = (a + Int.negSucc n) - 1 := by omega
      rw [h1, fIntCast_sub_one, ih, F.add_assoc]
      congr 1
      change F.add (F.neg (fNatCast F (n + 1))) (F.neg F.one) = F.neg (F.add (fNatCast F (n + 1)) F.one)
      exact (f_neg_add_rev F _ _).symm

private lemma fIntCast_mul_kSign (F : FieldF) (m n : Int) :
    fIntCast F (kSign m * n) = F.mul (fIntCast F (kSign m)) (fIntCast F n) := by
  simp only [kSign]
  split
  · rw [Int.one_mul, fIntCast_one, f_one_mul]
  · rw [Int.neg_one_mul, fIntCast_neg, fIntCast_neg_one, f_neg_mul, f_one_mul]

/-- Orientation character or_K : pi_1(K) -> F*. -/
private def kleinOrChar (F : FieldF) : Char1 F kleinGrp where
  chi := fun g => fIntCast F (kSign g.1)
  chi_one := fIntCast_one F
  chi_mul := fun g h => by
    change fIntCast F (kSign (g.1 + h.1)) = F.mul (fIntCast F (kSign g.1)) (fIntCast F (kSign h.1))
    rw [kSign_add, fIntCast_mul_kSign]

private abbrev kA : kleinGrp.G := (1, 0)
private abbrev kB : kleinGrp.G := (0, 1)
private abbrev kBinv : kleinGrp.G := (0, -1)

/-- 2-cell resolution functor Gamma_K for the Klein bottle K. -/
private abbrev kleinCellRes (F : FieldF) : CellRes2 F kleinGrp where
  r0 := 1
  r1 := 2
  r2 := 1
  d0 := fun M x j =>
    if j.val = 0 then M.add (M.act kA (x 0)) (M.neg (x 0))
    else M.add (M.act kB (x 0)) (M.neg (x 0))
  d1 := fun M y _ =>
    M.add
      (M.add (y 0) (M.neg (M.act kBinv (y 0))))
      (M.add (M.act kA (y 1)) (M.act kBinv (y 1)))
  d0_zero := fun M j => by
    dsimp only; split <;> rw [M.act_zero, v_neg_zero, M.add_zero]
  d0_add := fun M x y j => by
    dsimp only; split <;> rw [M.act_add, v_neg_add_rev, v_add_four]
  d0_smul := fun M c x j => by
    dsimp only; split <;> rw [M.smul_add, M.act_smul, v_smul_neg]
  d0_nat := fun f x j => by
    dsimp only; split <;> rw [f.map_add, lin_map_neg f.toLinHom, f.map_act]
  d1_zero := fun M _ => by
    dsimp only; rw [M.act_zero, M.act_zero, v_neg_zero, M.add_zero, M.add_zero]
  d1_add := fun M x y _ => by
    dsimp only
    rw [M.act_add, M.act_add, M.act_add, v_neg_add_rev,
        v_add_four M.toVec (x 0) (y 0), v_add_four M.toVec (M.act kA (x 1)) (M.act kA (y 1)), v_add_four M.toVec]
  d1_smul := fun M c x _ => by
    dsimp only; rw [M.smul_add, M.smul_add, M.smul_add, M.act_smul, M.act_smul, M.act_smul, v_smul_neg]
  d1_nat := fun f x _ => by
    dsimp only; rw [f.map_add, f.map_add, f.map_add, lin_map_neg f.toLinHom, f.map_act, f.map_act, f.map_act]
  d1_d0 := fun M x _ => by
    have h0 : (0 : Fin 2).val = 0 := rfl
    have h1 : (1 : Fin 2).val ≠ 0 := by decide
    simp only [h0, h1, ite_true, ite_false]
    rw [M.act_add, rep_act_neg, M.act_add, rep_act_neg, M.act_add, rep_act_neg,
        ← M.act_mul, ← M.act_mul, ← M.act_mul]
    have hab : kleinGrp.mul kA kB = kleinGrp.mul kBinv kA := by
      simp [kleinGrp, kSign, kA, kB, kBinv]
    have hbb : kleinGrp.mul kBinv kB = kleinGrp.one := by
      simp [kleinGrp, kSign, kB, kBinv]
    rw [hab, hbb, M.act_one]
    let v := x 0
    let av := M.act kA v
    let bv := M.act kBinv v
    let bav := M.act (kleinGrp.mul kBinv kA) v
    change M.add
      (M.add (M.add av (M.neg v)) (M.neg (M.add bav (M.neg bv))))
      (M.add (M.add bav (M.neg av)) (M.add v (M.neg bv))) = M.zero
    rw [v_neg_add_rev, v_neg_neg]
    have step1 : M.add (M.add av (M.neg v)) (M.add (M.neg bav) bv) =
        M.add (M.add av (M.neg bav)) (M.add (M.neg v) bv) := v_add_four M.toVec _ _ _ _
    have step2 : M.add (M.add bav (M.neg av)) (M.add v (M.neg bv)) =
        M.add (M.neg (M.add av (M.neg bav))) (M.neg (M.add (M.neg v) bv)) := by
      rw [v_neg_add_rev, v_neg_neg, M.add_comm (M.neg av), v_neg_add_rev, v_neg_neg]
    rw [step1, step2, ← v_neg_add_rev, M.add_neg]

/-- Trivial 1-dimensional representation F_triv of pi_1(K). -/
private def trivRep (F : FieldF) : Rep F kleinGrp where
  toVec := vecF1 F
  act := fun _ x => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_zero := fun _ => rfl
  act_add := fun _ _ _ => rfl
  act_smul := fun _ _ _ => rfl

/-- Orientation 1-dimensional representation or_K of pi_1(K). -/
private def orRep (F : FieldF) : Rep F kleinGrp :=
  twistRep (kleinOrChar F) (trivRep F)

/-- 2-dimensional representation M1: (m, n) . (x, y) = (x + m*y, y). -/
private def kleinM1 (F : FieldF) : Rep F kleinGrp where
  toVec := vecF2 F
  act := fun g p => (F.add p.1 (F.mul (fIntCast F g.1) p.2), p.2)
  act_one := fun p => Prod.ext (by simp [kleinGrp, fIntCast_zero, f_zero_mul, F.add_zero]) rfl
  act_mul := fun g h p => Prod.ext (by
    change F.add p.1 (F.mul (fIntCast F (g.1 + h.1)) p.2) =
      F.add (F.add p.1 (F.mul (fIntCast F h.1) p.2)) (F.mul (fIntCast F g.1) p.2)
    rw [fIntCast_add, f_right_distrib, F.add_comm (F.mul (fIntCast F g.1) p.2), F.add_assoc]) rfl
  act_zero := fun g => Prod.ext (by simp [vecF2, f_mul_zero, F.add_zero]) rfl
  act_add := fun g p q => Prod.ext (by
    change F.add (F.add p.1 q.1) (F.mul (fIntCast F g.1) (F.add p.2 q.2)) =
      F.add (F.add p.1 (F.mul (fIntCast F g.1) p.2)) (F.add q.1 (F.mul (fIntCast F g.1) q.2))
    rw [F.left_distrib, f_add_four]) rfl
  act_smul := fun g c p => Prod.ext (by
    change F.add (F.mul c p.1) (F.mul (fIntCast F g.1) (F.mul c p.2)) =
      F.mul c (F.add p.1 (F.mul (fIntCast F g.1) p.2))
    rw [F.left_distrib, ← F.mul_assoc, F.mul_comm (fIntCast F g.1) c, F.mul_assoc]) rfl

/-- 2-dimensional representation M0: (m, n) . (u, v) = (u + (n * s(m)) * v, s(m) * v). -/
private def kleinM0 (F : FieldF) : Rep F kleinGrp where
  toVec := vecF2 F
  act := fun g p =>
    (F.add p.1 (F.mul (F.mul (fIntCast F g.2) (fIntCast F (kSign g.1))) p.2),
     F.mul (fIntCast F (kSign g.1)) p.2)
  act_one := fun p => Prod.ext
    (by simp [kleinGrp, kSign_zero, fIntCast_zero, fIntCast_one, f_zero_mul, F.add_zero])
    (by simp [kleinGrp, kSign_zero, fIntCast_one, f_one_mul])
  act_mul := fun g h p => by
    apply Prod.ext
    · change F.add p.1 (F.mul (F.mul (fIntCast F (g.2 + kSign g.1 * h.2))
        (fIntCast F (kSign (g.1 + h.1)))) p.2) =
        F.add (F.add p.1 (F.mul (F.mul (fIntCast F h.2) (fIntCast F (kSign h.1))) p.2))
          (F.mul (F.mul (fIntCast F g.2) (fIntCast F (kSign g.1))) (F.mul (fIntCast F (kSign h.1)) p.2))
      rw [fIntCast_add, fIntCast_mul_kSign, kSign_add, fIntCast_mul_kSign]
      have hsq : F.mul (fIntCast F (kSign g.1)) (fIntCast F (kSign g.1)) = F.one := by
        rw [← fIntCast_mul_kSign, kSign_sq, fIntCast_one]
      have hcoeff : F.mul (F.add (fIntCast F g.2) (F.mul (fIntCast F (kSign g.1)) (fIntCast F h.2)))
          (F.mul (fIntCast F (kSign g.1)) (fIntCast F (kSign h.1))) =
          F.add (F.mul (fIntCast F h.2) (fIntCast F (kSign h.1)))
                (F.mul (F.mul (fIntCast F g.2) (fIntCast F (kSign g.1))) (fIntCast F (kSign h.1))) := by
        rw [f_right_distrib, F.add_comm]
        congr 1
        · rw [← F.mul_assoc, F.mul_assoc (fIntCast F (kSign g.1)) (fIntCast F h.2),
              F.mul_comm (fIntCast F h.2) (fIntCast F (kSign g.1)),
              ← F.mul_assoc (fIntCast F (kSign g.1)) (fIntCast F (kSign g.1)), hsq, f_one_mul]
        · rw [F.mul_assoc]
      rw [hcoeff, f_right_distrib, F.add_assoc, F.mul_assoc (F.mul (fIntCast F g.2) (fIntCast F (kSign g.1)))]
    · change F.mul (fIntCast F (kSign (g.1 + h.1))) p.2 =
        F.mul (fIntCast F (kSign g.1)) (F.mul (fIntCast F (kSign h.1)) p.2)
      rw [kSign_add, fIntCast_mul_kSign, F.mul_assoc]
  act_zero := fun g => Prod.ext (by simp [vecF2, f_mul_zero, F.add_zero]) (by simp [vecF2, f_mul_zero])
  act_add := fun g p q => Prod.ext
    (by change F.add (F.add p.1 q.1) (F.mul _ (F.add p.2 q.2)) =
          F.add (F.add p.1 (F.mul _ p.2)) (F.add q.1 (F.mul _ q.2))
        rw [F.left_distrib, f_add_four])
    (by exact F.left_distrib _ p.2 q.2)
  act_smul := fun g c p => Prod.ext
    (by change F.add (F.mul c p.1) (F.mul _ (F.mul c p.2)) = F.mul c (F.add p.1 (F.mul _ p.2))
        rw [F.left_distrib, ← F.mul_assoc, F.mul_comm _ c, F.mul_assoc])
    (by change F.mul _ (F.mul c p.2) = F.mul c (F.mul _ p.2)
        rw [← F.mul_assoc, F.mul_comm _ c, F.mul_assoc])

/-- Non-split 2-term complex C: M1 --(x,y) |-> (y,0)--> M0 in degrees 0, 1. -/
private def kleinNonSplitCpx (F : FieldF) : CochainCpx F kleinGrp where
  obj := fun k =>
    if k = 0 then kleinM1 F
    else if k = 1 then kleinM0 F
    else zeroRep F kleinGrp
  d := fun k =>
    if hk : k = 0 then
      { fn := fun p => cast (by subst hk; rfl) ((cast (by subst hk; rfl) p : F.K × F.K).2, F.zero)
        map_zero := by subst hk; rfl
        map_add := fun x y => by subst hk; exact Prod.ext rfl (F.add_zero F.zero).symm
        map_smul := fun c x => by subst hk; exact Prod.ext rfl (f_mul_zero F c).symm
        map_act := fun g x => by
          subst hk
          apply Prod.ext
          · change x.2 = F.add x.2 (F.mul (F.mul (fIntCast F g.2) (fIntCast F (kSign g.1))) F.zero)
            rw [f_mul_zero, F.add_zero]
          · change F.zero = F.mul (fIntCast F (kSign g.1)) F.zero
            exact (f_mul_zero F _).symm }
    else
      { fn := fun _ => (if k + 1 = 0 then kleinM1 F else if k + 1 = 1 then kleinM0 F else zeroRep F kleinGrp).zero
        map_zero := rfl
        map_add := fun _ _ => by simp only [Vec.add_zero]
        map_smul := fun _ _ => by simp only [v_smul_zero]
        map_act := fun _ _ => by simp only [Rep.act_zero] }
  d_sq := fun k x => by
    by_cases hk : k = 0
    · subst hk; rfl
    · by_cases hk1 : k + 1 = 0
      · have : k = -1 := by omega
        subst this
        change (F.zero, F.zero) = (F.zero, F.zero)
        rfl
      · simp only [hk1, dite_false]

/-- Split 2-term complex D = F_triv[0] + or_K[-1] with zero differentials. -/
private def kleinSplitCpx (F : FieldF) : CochainCpx F kleinGrp where
  obj := fun k =>
    if k = 0 then trivRep F
    else if k = 1 then orRep F
    else zeroRep F kleinGrp
  d := fun k =>
    { fn := fun _ => (if k + 1 = 0 then trivRep F else if k + 1 = 1 then orRep F else zeroRep F kleinGrp).zero
      map_zero := rfl
      map_add := fun _ _ => by simp only [Vec.add_zero]
      map_smul := fun _ _ => by simp only [v_smul_zero]
      map_act := fun _ _ => by simp only [Rep.act_zero] }
  d_sq := fun _ _ => rfl

/-- Helper: 1 + 1 != 0 implies neg(x + x) = 0 -> x = 0 and x + x = 0 -> x = 0. -/
private lemma eq_zero_of_add_self_eq_zero (F : FieldF) (h2 : F.add F.one F.one ≠ F.zero)
    {x : F.K} (hx : F.add x x = F.zero) : x = F.zero := by
  have hmul : F.mul (F.add F.one F.one) x = F.zero := by
    rw [f_right_distrib, f_one_mul, hx]
  exact f_eq_zero_of_mul_eq_zero F h2 hmul

/-- LerayDegeneratesAtE2 holds for the non-split Klein bottle complex C. -/
private lemma leray_kleinNonSplit (F : FieldF) (h2 : F.add F.one F.one ≠ F.zero) :
    LerayDegeneratesAtE2 (kleinCellRes F) (kleinNonSplitCpx F) := by
  let Γ := kleinCellRes F
  let C := kleinNonSplitCpx F
  intro q n t ht1 ht2 ht3 hdt1 hdt2 hdt3
  -- Helper: if k != 0 and k != 1 then any element of C.obj k is zero
  have hzero_other : ∀ (k : Int), k ≠ 0 → k ≠ 1 → ∀ x : (C.obj k).V, x = (C.obj k).zero := by
    intro k h0 h1; dsimp only [C, kleinNonSplitCpx]; rw [if_neg h0, if_neg h1]; intro x; cases x; rfl
  -- Helper: if q >= 2 then t is already in tau_{<= q-1}
  by_cases hq2 : 2 ≤ q
  · refine ⟨totZero Γ C n, ⟨totDiff_zero Γ C n, fun _ => isInTruncLe_zero C q n,
      fun _ => isInTruncLe_zero C q (n - 1), fun _ => isInTruncLe_zero C q (n - 2)⟩, ?_, ?_, ?_⟩
    · intro i
      simp only [totZero]; rw [v_neg_zero, (C.obj n).add_zero]
      refine ⟨fun hn => ?_, fun hlt => hzero_other n (by omega) (by omega) _⟩
      by_cases h0 : n = 0
      · omega
      · simp only [kleinNonSplitCpx, h0, dite_false]
    · intro j
      simp only [totZero]; rw [v_neg_zero, (C.obj (n - 1)).add_zero]
      refine ⟨fun hn => ?_, fun hlt => hzero_other (n - 1) (by omega) (by omega) _⟩
      by_cases h0 : n - 1 = 0
      · omega
      · simp only [kleinNonSplitCpx, h0, dite_false]
    · intro l
      simp only [totZero]; rw [v_neg_zero, (C.obj (n - 2)).add_zero]
      refine ⟨fun hn => ?_, fun hlt => hzero_other (n - 2) (by omega) (by omega) _⟩
      by_cases h0 : n - 2 = 0
      · omega
      · simp only [kleinNonSplitCpx, h0, dite_false]
  by_cases hq1 : q = 1
  · subst hq1
    by_cases hn1 : n = 1
    · -- The only nontrivial case: q = 1, n = 1!
      subst hn1
      have hdt2_0 := (hdt2 0).2 (by omega)
      simp only [totDiff] at hdt2_0
      have hv_eq : F.add (F.mul (F.neg F.one) (t.1 0).2) (F.neg (t.1 0).2) = F.zero := by
        have h2nd := congrArg Prod.snd hdt2_0
        change F.add (F.add (F.mul (fIntCast F (kSign 1)) (t.1 0).2) (F.neg (t.1 0).2)) (F.neg F.zero) = F.zero at h2nd
        rw [kSign_one, fIntCast_neg_one, f_neg_zero, F.add_zero] at h2nd
        exact h2nd
      rw [f_neg_mul, f_one_mul, ← f_neg_add_rev] at hv_eq
      have hv0 : (t.1 0).2 = F.zero := by
        apply eq_zero_of_add_self_eq_zero F h2
        have := congrArg F.neg hv_eq
        rw [f_neg_neg, f_neg_zero] at this
        exact this
      have hd0_t0 : ∀ j : Fin 2, Γ.d0 (C.obj 1) t.1 j = (C.obj 1).zero := by
        intro j
        rcases j with ⟨_ | _ | j, hj⟩
        · apply Prod.ext
          · change F.add (F.add (t.1 0).1 (F.mul (F.mul (fIntCast F 0) (fIntCast F (kSign 1))) (t.1 0).2)) (F.neg (t.1 0).1) = F.zero
            rw [fIntCast_zero, f_zero_mul, f_zero_mul, F.add_zero, F.add_neg]
          · change F.add (F.mul (fIntCast F (kSign 1)) (t.1 0).2) (F.neg (t.1 0).2) = F.zero
            rw [hv0, f_mul_zero, f_neg_zero, F.add_zero]
        · apply Prod.ext
          · change F.add (F.add (t.1 0).1 (F.mul (F.mul (fIntCast F 1) (fIntCast F (kSign 0))) (t.1 0).2)) (F.neg (t.1 0).1) = F.zero
            rw [hv0, f_mul_zero, F.add_zero, F.add_neg]
          · change F.add (F.mul (fIntCast F (kSign 0)) (t.1 0).2) (F.neg (t.1 0).2) = F.zero
            rw [hv0, f_mul_zero, f_neg_zero, F.add_zero]
        · omega
      have hdt1_ker : ∀ j : Fin 2, (C.d (1 - 1)).fn (t.2.1 j) = (C.obj (1 - 1 + 1)).zero := by
        intro j
        have hj := (hdt2 j).2 (by omega)
        simp only [totDiff] at hj
        have hd0j := hd0_t0 j
        change (C.obj 1).add (Γ.d0 (C.obj 1) t.1 j) ((C.obj 1).neg ((C.d 0).fn (t.2.1 j))) = (C.obj 1).zero at hj
        rw [hd0j, v_zero_add] at hj
        have := congrArg (C.obj 1).neg hj
        rw [v_neg_neg, v_neg_zero] at this
        exact this
      let s : TotSpace Γ C 1 := (t.1, fun _ => (C.obj (1 - 1)).zero, fun _ => (C.obj (1 - 2)).zero)
      refine ⟨s, ⟨?_, ht1, fun _ => isInTruncLe_zero C 1 (1 - 1), fun _ => isInTruncLe_zero C 1 (1 - 2)⟩, ?_, ?_, ?_⟩
      · apply totSpace_ext
        · intro _; rfl
        · intro j
          simp only [totDiff, totZero, s]
          change (C.obj 1).add (Γ.d0 (C.obj 1) t.1 j) ((C.obj 1).neg ((C.d 0).fn (C.obj 0).zero)) = (C.obj 1).zero
          rw [hd0_t0 j, (C.d 0).map_zero]
          change (C.obj 1).add (C.obj 1).zero ((C.obj 1).neg (C.obj 1).zero) = (C.obj 1).zero
          rw [v_neg_zero, (C.obj 1).add_zero]
        · intro l
          simp only [totDiff, totZero, s]
          change (C.obj 0).add (Γ.d1 (C.obj 0) (fun _ => (C.obj 0).zero) l) ((C.d (-1)).fn (C.obj (-1)).zero) = (C.obj 0).zero
          rw [Γ.d1_zero, (C.d (-1)).map_zero]
          change (C.obj 0).add (C.obj 0).zero (C.obj 0).zero = (C.obj 0).zero
          exact (C.obj 0).add_zero _
      · intro i
        simp only [s]; rw [(C.obj 1).add_neg]
        exact isInTruncLe_zero C (1 - 1) 1
      · intro j
        simp only [s]; rw [v_neg_zero, (C.obj (1 - 1)).add_zero]
        exact ⟨fun _ => hdt1_ker j, fun hlt => absurd hlt (by omega)⟩
      · intro l
        simp only [s]; rw [v_neg_zero, (C.obj (1 - 2)).add_zero]
        exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · by_cases hn23 : n = 2 ∨ n = 3
      · -- n = 2 or n = 3: totDiff t = 0 already, pick s = t!
        refine ⟨t, ⟨?_, ht1, ht2, ht3⟩, ?_, ?_, ?_⟩
        · apply totSpace_ext
          · intro i; exact hzero_other (n + 1) (by omega) (by omega) _
          · intro j; exact hzero_other (n + 1 - 1) (by omega) (by omega) _
          · intro l
            rcases hn23 with rfl | rfl
            · exact (hdt3 l).2 (by omega)
            · exact hzero_other (3 + 1 - 2) (by omega) (by omega) _
        · intro i; rw [(C.obj n).add_neg]; exact isInTruncLe_zero C (1 - 1) n
        · intro j; rw [(C.obj (n - 1)).add_neg]; exact isInTruncLe_zero C (1 - 1) (n - 1)
        · intro l; rw [(C.obj (n - 2)).add_neg]; exact isInTruncLe_zero C (1 - 1) (n - 2)
      · -- n <= 0 or n >= 4: t is already in tau_{<= 0}, pick s = 0!
        refine ⟨totZero Γ C n, ⟨totDiff_zero Γ C n, fun _ => isInTruncLe_zero C 1 n,
          fun _ => isInTruncLe_zero C 1 (n - 1), fun _ => isInTruncLe_zero C 1 (n - 2)⟩, ?_, ?_, ?_⟩
        · intro i
          simp only [totZero]; rw [v_neg_zero, (C.obj n).add_zero]
          refine ⟨fun hn => ?_, fun hlt => hzero_other n (by omega) (by omega) _⟩
          have h1 := (hdt1 i).2 (by omega)
          exact h1
        · intro j
          simp only [totZero]; rw [v_neg_zero, (C.obj (n - 1)).add_zero]
          refine ⟨fun hn => absurd hn (by omega), fun hlt => hzero_other (n - 1) (by omega) (by omega) _⟩
        · intro l
          simp only [totZero]; rw [v_neg_zero, (C.obj (n - 2)).add_zero]
          refine ⟨fun hn => absurd hn (by omega), fun hlt => hzero_other (n - 2) (by omega) (by omega) _⟩
  · -- q <= 0: t is only possibly nonzero in degree 0 where d = 0, so totDiff t = 0 when q = 0 and t = 0 when q < 0!
    by_cases hq0 : q = 0
    · subst hq0
      -- In tau_{<= 0} C, only degree 0 is nonzero (and in ker d_0).
      -- Check if t is already a cocycle? Wait: for n = 0, totDiff t has component 1 in degree 0: d0(t.1).
      -- Wait! In tau_{<= 0}, degree 0 is ker(d_0) = F_triv, so d0(t.1) = 0!!
      have hd0_triv : ∀ (x : Fin 1 → (C.obj 0).V), (∀ i, (C.d 0).fn (x i) = (C.obj 1).zero) →
          ∀ j, Γ.d0 (C.obj 0) x j = (C.obj 0).zero := by
        intro x hx j
        have hy0 : (x 0).2 = F.zero := congrArg Prod.fst (hx 0)
        rcases j with ⟨_ | _ | j, hj⟩
        · apply Prod.ext
          · change F.add (F.add (x 0).1 (F.mul (fIntCast F 1) (x 0).2)) (F.neg (x 0).1) = F.zero
            rw [hy0, f_mul_zero, F.add_zero, F.add_neg]
          · change F.add (x 0).2 (F.neg (x 0).2) = F.zero
            exact F.add_neg _
        · apply Prod.ext
          · change F.add (F.add (x 0).1 (F.mul (fIntCast F 0) (x 0).2)) (F.neg (x 0).1) = F.zero
            rw [hy0, f_mul_zero, F.add_zero, F.add_neg]
          · change F.add (x 0).2 (F.neg (x 0).2) = F.zero
            exact F.add_neg _
        · dsimp only [Γ, kleinCellRes] at hj; omega
      have hd1_triv : ∀ (x : Fin 2 → (C.obj 0).V), (∀ j, (C.d 0).fn (x j) = (C.obj 1).zero) →
          ∀ l, Γ.d1 (C.obj 0) x l = (C.obj 0).zero → True := fun _ _ _ _ => trivial
      -- Wait: for n = 1, t.2.1 is in degree 0, and (totDiff t).2.2 = d1(t.2.1) is in degree 0,
      -- which by hdt3 is in tau_{<= -1} C^0 = 0! So d1(t.2.1) = 0!
      refine ⟨t, ⟨?_, ht1, ht2, ht3⟩, ?_, ?_, ?_⟩
      · apply totSpace_ext
        · intro i
          by_cases hn0 : n = 0
          · subst hn0; exact (ht1 i).1 rfl
          · by_cases hgt : 0 < n
            · simp only [totDiff, totZero]; rw [(ht1 i).2 hgt, (C.d n).map_zero]
            · simp only [totDiff, totZero]; rw [hzero_other n (by omega) (by omega) (t.1 i), (C.d n).map_zero]
        · intro j
          simp only [totDiff, totZero]
          by_cases hn0 : n = 0
          · subst hn0
            change (C.obj 0).add (Γ.d0 (C.obj 0) t.1 j) ((C.obj 0).neg ((C.d (0 - 1)).fn (t.2.1 j))) = (C.obj 0).zero
            rw [hd0_triv t.1 (fun i => (ht1 i).1 rfl) j]
            have h0 : t.2.1 j = (C.obj (0 - 1)).zero := hzero_other (0 - 1) (by omega) (by omega) (t.2.1 j)
            rw [h0, (C.d (0 - 1)).map_zero]
            change (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg (C.obj 0).zero) = (C.obj 0).zero
            rw [v_neg_zero, (C.obj 0).add_zero]
          · by_cases hgt : 0 < n
            · exact (hdt2 j).2 (by omega)
            · exact hzero_other (n + 1 - 1) (by omega) (by omega) _
        · intro l
          by_cases hgt : -1 < n + 1 - 2
          · exact (hdt3 l).2 (by omega)
          · exact hzero_other (n + 1 - 2) (by omega) (by omega) _
      · intro i; rw [(C.obj n).add_neg]; exact isInTruncLe_zero C (0 - 1) n
      · intro j; rw [(C.obj (n - 1)).add_neg]; exact isInTruncLe_zero C (0 - 1) (n - 1)
      · intro l; rw [(C.obj (n - 2)).add_neg]; exact isInTruncLe_zero C (0 - 1) (n - 2)
    · -- q < 0: every component of t is 0!
      have ht_zero : t = totZero Γ C n := by
        apply totSpace_ext
        · intro i
          by_cases h : q < n
          · exact (ht1 i).2 h
          · exact hzero_other n (by omega) (by omega) _
        · intro j
          by_cases h : q < n - 1
          · exact (ht2 j).2 h
          · exact hzero_other (n - 1) (by omega) (by omega) _
        · intro l
          by_cases h : q < n - 2
          · exact (ht3 l).2 h
          · exact hzero_other (n - 2) (by omega) (by omega) _
      refine ⟨totZero Γ C n, ⟨totDiff_zero Γ C n, fun _ => isInTruncLe_zero C q n,
        fun _ => isInTruncLe_zero C q (n - 1), fun _ => isInTruncLe_zero C q (n - 2)⟩, ?_, ?_, ?_⟩
      · intro i; rw [ht_zero, (C.obj n).add_neg]; exact isInTruncLe_zero C (q - 1) n
      · intro j; rw [ht_zero, (C.obj (n - 1)).add_neg]; exact isInTruncLe_zero C (q - 1) (n - 1)
      · intro l; rw [ht_zero, (C.obj (n - 2)).add_neg]; exact isInTruncLe_zero C (q - 1) (n - 2)

/-- Explicit bijection H^2(Gamma_K, or_K tensor C) -> F^1 given by t |-> (t.2.1 0).2. -/
private lemma twisted_H2_kleinNonSplit (F : FieldF) (h2 : F.add F.one F.one ≠ F.zero) :
    ∃ φ : HyperType (kleinCellRes F) (twistCpx (kleinOrChar F) (kleinNonSplitCpx F)) 2 → (vecF1 F).V,
      IsHyperLinMap (kleinCellRes F) (twistCpx (kleinOrChar F) (kleinNonSplitCpx F)) 2 (vecF1 F) φ ∧
      Function.Bijective φ := by
  let Γ := kleinCellRes F
  let CT := twistCpx (kleinOrChar F) (kleinNonSplitCpx F)
  -- Helper: compute d0 on or_K tensor M0 and d1 on or_K tensor M1 and or_K tensor M0
  have hd0_M0_0 : ∀ (s0 : Fin 1 → (CT.obj 1).V),
      (Γ.d0 (CT.obj 1) s0 0).2 = F.zero := by
    intro s0
    change F.add (F.mul (fIntCast F (kSign 1)) (F.mul (fIntCast F (kSign 1)) (s0 0).2)) (F.neg (s0 0).2) = F.zero
    rw [kSign_one, fIntCast_neg_one, f_neg_mul, f_one_mul, f_neg_mul, f_one_mul, f_neg_neg, F.add_neg]
  have hd0_M0_0_fst : ∀ (s0 : Fin 1 → (CT.obj 1).V),
      (Γ.d0 (CT.obj 1) s0 0).1 = F.neg (F.add (s0 0).1 (s0 0).1) := by
    intro s0
    change F.add (F.mul (fIntCast F (kSign 1))
      (F.add (s0 0).1 (F.mul (F.mul (fIntCast F 0) (fIntCast F (kSign 1))) (s0 0).2))) (F.neg (s0 0).1) = _
    rw [kSign_one, fIntCast_zero, f_zero_mul, f_zero_mul, F.add_zero,
        fIntCast_neg_one, f_neg_mul, f_one_mul, f_neg_add_rev]
  have hd0_M0_1 : ∀ (s0 : Fin 1 → (CT.obj 1).V),
      Γ.d0 (CT.obj 1) s0 1 = ((s0 0).2, F.zero) := by
    intro s0
    apply Prod.ext
    · change F.add (F.mul (fIntCast F (kSign 0))
        (F.add (s0 0).1 (F.mul (F.mul (fIntCast F 1) (fIntCast F (kSign 0))) (s0 0).2))) (F.neg (s0 0).1) = (s0 0).2
      rw [kSign_zero, fIntCast_one, f_one_mul, f_one_mul, f_one_mul, F.add_comm (s0 0).1, f_add_neg_cancel_right]
    · change F.add (F.mul (fIntCast F (kSign 0)) (F.mul (fIntCast F (kSign 0)) (s0 0).2)) (F.neg (s0 0).2) = F.zero
      rw [kSign_zero, fIntCast_one, f_one_mul, f_one_mul, F.add_neg]
  have hd1_M0 : ∀ (t1 : Fin 2 → (CT.obj 1).V),
      Γ.d1 (CT.obj 1) t1 0 = (F.add (t1 0).2 (F.neg (t1 1).2), F.add (t1 1).2 (t1 1).2) := by
    intro t1
    apply Prod.ext
    · change F.add
        (F.add (t1 0).1 (F.neg (F.mul (fIntCast F (kSign 0))
          (F.add (t1 0).1 (F.mul (F.mul (fIntCast F (-1)) (fIntCast F (kSign 0))) (t1 0).2)))))
        (F.add (F.mul (fIntCast F (kSign 1))
          (F.add (t1 1).1 (F.mul (F.mul (fIntCast F 0) (fIntCast F (kSign 1))) (t1 1).2)))
          (F.mul (fIntCast F (kSign 0))
            (F.add (t1 1).1 (F.mul (F.mul (fIntCast F (-1)) (fIntCast F (kSign 0))) (t1 1).2)))) =
        F.add (t1 0).2 (F.neg (t1 1).2)
      rw [kSign_zero, kSign_one, fIntCast_zero, fIntCast_one, fIntCast_neg_one,
          f_zero_mul, f_zero_mul, F.add_zero, f_one_mul, f_one_mul, F.mul_one,
          f_neg_mul, f_one_mul, f_neg_mul, f_one_mul, f_neg_add_rev, f_neg_neg,
          ← F.add_assoc (t1 0).1, F.add_neg, f_zero_add,
          ← F.add_assoc (F.neg (t1 1).1), f_neg_add, f_zero_add, f_neg_mul, f_one_mul]
    · change F.add
        (F.add (t1 0).2 (F.neg (F.mul (fIntCast F (kSign 0)) (F.mul (fIntCast F (kSign 0)) (t1 0).2))))
        (F.add (F.mul (fIntCast F (kSign 1)) (F.mul (fIntCast F (kSign 1)) (t1 1).2))
          (F.mul (fIntCast F (kSign 0)) (F.mul (fIntCast F (kSign 0)) (t1 1).2))) =
        F.add (t1 1).2 (t1 1).2
      rw [kSign_zero, kSign_one, fIntCast_one, fIntCast_neg_one,
          f_one_mul, f_one_mul, f_neg_mul, f_one_mul, f_neg_mul, f_one_mul, f_neg_neg,
          f_one_mul, F.add_neg, f_zero_add]
  have hd1_M1 : ∀ (s1 : Fin 2 → (CT.obj 0).V),
      Γ.d1 (CT.obj 0) s1 0 = (F.neg (s1 1).2, F.zero) := by
    intro s1
    apply Prod.ext
    · change F.add
        (F.add (s1 0).1 (F.neg (F.mul (fIntCast F (kSign 0))
          (F.add (s1 0).1 (F.mul (fIntCast F 0) (s1 0).2)))))
        (F.add (F.mul (fIntCast F (kSign 1))
          (F.add (s1 1).1 (F.mul (fIntCast F 1) (s1 1).2)))
          (F.mul (fIntCast F (kSign 0))
            (F.add (s1 1).1 (F.mul (fIntCast F 0) (s1 1).2)))) = F.neg (s1 1).2
      rw [kSign_zero, kSign_one, fIntCast_zero, fIntCast_one, fIntCast_neg_one,
          f_zero_mul, F.add_zero, f_zero_mul, F.add_zero, f_one_mul, f_one_mul, f_one_mul,
          f_neg_mul, f_one_mul, F.add_neg, f_zero_add, f_neg_add_rev, F.add_comm (F.neg (s1 1).1),
          F.add_assoc, f_neg_add, F.add_zero]
    · change F.add
        (F.add (s1 0).2 (F.neg (F.mul (fIntCast F (kSign 0)) (s1 0).2)))
        (F.add (F.mul (fIntCast F (kSign 1)) (s1 1).2)
          (F.mul (fIntCast F (kSign 0)) (s1 1).2)) = F.zero
      rw [kSign_zero, kSign_one, fIntCast_one, fIntCast_neg_one,
          f_one_mul, f_neg_mul, f_one_mul, F.add_neg, f_neg_add, F.add_zero]
  let φ : HyperType Γ CT 2 → F.K :=
    Quot.lift (fun a => (a.1.2.1 0).2) (fun a b hab => by
      rcases hab with ⟨s, hs⟩
      have h1 := congrFun (congrArg (fun p => p.2.1) hs) 0
      simp only [totDiff, totAdd, totNeg] at h1
      have h2nd := congrArg Prod.snd h1
      change F.add (Γ.d0 (CT.obj 1) s.1 0).2 (F.neg F.zero) =
        F.add (a.1.2.1 0).2 (F.neg (b.1.2.1 0).2) at h2nd
      rw [hd0_M0_0, f_neg_zero, F.add_zero] at h2nd
      exact f_eq_of_add_neg_eq_zero F h2nd.symm)
  refine ⟨φ, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · -- Injectivity
    intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
    intro h
    have h' : (a.1.2.1 0).2 = (b.1.2.1 0).2 := h
    have hv0 : F.add (a.1.2.1 0).2 (F.neg (b.1.2.1 0).2) = F.zero := by
      rw [h', F.add_neg]
    -- Cocycle condition for a and b gives (a.1.2.1 1).2 = 0, (b.1.2.1 1).2 = 0,
    -- and (a.1.2.2 0).2 = -(a.1.2.1 0).2, (b.1.2.2 0).2 = -(b.1.2.1 0).2
    have hcoc : ∀ (c : { t : TotSpace Γ CT 2 // totDiff Γ CT 2 t = totZero Γ CT 3 }),
        (c.1.2.1 1).2 = F.zero ∧ (c.1.2.2 0).2 = F.neg (c.1.2.1 0).2 := by
      intro c
      have hl := congrFun (congrArg (fun p => p.2.2) c.2) 0
      simp only [totDiff, totZero] at hl
      change (CT.obj 1).add (Γ.d1 (CT.obj 1) c.1.2.1 0) ((c.1.2.2 0).2, F.zero) = (F.zero, F.zero) at hl
      rw [hd1_M0] at hl
      have h2nd : F.add (c.1.2.1 1).2 (c.1.2.1 1).2 = F.zero := by
        have := congrArg Prod.snd hl
        change F.add (F.add (c.1.2.1 1).2 (c.1.2.1 1).2) F.zero = F.zero at this
        rw [F.add_zero] at this; exact this
      have hc1 : (c.1.2.1 1).2 = F.zero := eq_zero_of_add_self_eq_zero F h2 h2nd
      have h1st := congrArg Prod.fst hl
      change F.add (F.add (c.1.2.1 0).2 (F.neg (c.1.2.1 1).2)) (c.1.2.2 0).2 = F.zero at h1st
      rw [hc1, f_neg_zero, F.add_zero] at h1st
      refine ⟨hc1, ?_⟩
      apply f_add_left_cancel F (c := (c.1.2.1 0).2)
      rw [h1st, F.add_neg]
    rcases hcoc a with ⟨ha1, ha2⟩
    rcases hcoc b with ⟨hb1, hb2⟩
    let du0 := F.add (a.1.2.1 0).1 (F.neg (b.1.2.1 0).1)
    let du1 := F.add (a.1.2.1 1).1 (F.neg (b.1.2.1 1).1)
    let dx2 := F.add (a.1.2.2 0).1 (F.neg (b.1.2.2 0).1)
    -- Choose s = (s0, s1, unit) with s0 0 = (0, du1 - dx2), s1 0 = (0, -du0), s1 1 = (0, -dx2)
    let s0 : Fin 1 → (CT.obj 1).V := fun _ => (F.zero, F.add du1 (F.neg dx2))
    let s1 : Fin 2 → (CT.obj 0).V := fun j => if j.val = 0 then (F.zero, F.neg du0) else (F.zero, F.neg dx2)
    apply Quot.sound
    refine ⟨(s0, s1, fun _ => PUnit.unit), ?_⟩
    apply totSpace_ext
    · intro _; rfl
    · intro j
      rcases j with ⟨_ | _ | j, hj⟩
      · apply Prod.ext
        · change F.add (Γ.d0 (CT.obj 1) s0 0).1 (F.neg (s1 0).2) = du0
          rw [hd0_M0_0_fst]
          change F.add (F.neg (F.add F.zero F.zero)) (F.neg (F.neg du0)) = du0
          rw [F.add_zero, f_neg_zero, f_zero_add, f_neg_neg]
        · change F.add (Γ.d0 (CT.obj 1) s0 0).2 (F.neg F.zero) = F.add (a.1.2.1 0).2 (F.neg (b.1.2.1 0).2)
          rw [hd0_M0_0, f_neg_zero, F.add_zero, hv0]
      · apply Prod.ext
        · change F.add (Γ.d0 (CT.obj 1) s0 1).1 (F.neg (s1 1).2) = du1
          rw [hd0_M0_1]
          change F.add (F.add du1 (F.neg dx2)) (F.neg (F.neg dx2)) = du1
          rw [f_neg_neg, F.add_assoc, f_neg_add, F.add_zero]
        · change F.add (Γ.d0 (CT.obj 1) s0 1).2 (F.neg F.zero) = F.add (a.1.2.1 1).2 (F.neg (b.1.2.1 1).2)
          rw [hd0_M0_1, ha1, hb1, f_neg_zero, F.add_zero]
      · dsimp only [Γ, kleinCellRes] at hj; omega
    · intro l
      rcases l with ⟨_ | l, hl⟩
      · apply Prod.ext
        · change F.add (Γ.d1 (CT.obj 0) s1 0).1 F.zero = dx2
          rw [hd1_M1, F.add_zero]
          change F.neg (F.neg dx2) = dx2
          exact f_neg_neg F dx2
        · change F.add (Γ.d1 (CT.obj 0) s1 0).2 F.zero = F.add (a.1.2.2 0).2 (F.neg (b.1.2.2 0).2)
          rw [hd1_M1, F.add_zero, ha2, hb2, h', F.add_neg]
      · dsimp only [Γ, kleinCellRes] at hl; omega
  · -- Surjectivity
    intro c
    let t1 : Fin 2 → (CT.obj 1).V := fun j => if j.val = 0 then (F.zero, c) else (F.zero, F.zero)
    let t2 : Fin 1 → (CT.obj 0).V := fun _ => (F.zero, F.neg c)
    refine ⟨Quot.mk _ ⟨(fun _ => PUnit.unit, t1, t2), ?_⟩, rfl⟩
    apply totSpace_ext
    · intro _; rfl
    · intro _; rfl
    · intro l
      rcases l with ⟨_ | l, hl⟩
      · change (CT.obj 1).add (Γ.d1 (CT.obj 1) t1 0) ((t2 0).2, F.zero) = (F.zero, F.zero)
        rw [hd1_M0]
        apply Prod.ext
        · change F.add (F.add c (F.neg F.zero)) (F.neg c) = F.zero
          erw [f_neg_zero, F.add_zero, F.add_neg]
        · change F.add (F.add F.zero F.zero) F.zero = F.zero
          rw [F.add_zero, F.add_zero]
      · dsimp only [Γ, kleinCellRes] at hl; omega

/-- Explicit bijection H^2(Gamma_K, or_K tensor D) -> F^2 given by t |-> (t.2.1 0, t.2.2 0). -/
private lemma twisted_H2_kleinSplit (F : FieldF) (h2 : F.add F.one F.one ≠ F.zero) :
    ∃ ψ : HyperType (kleinCellRes F) (twistCpx (kleinOrChar F) (kleinSplitCpx F)) 2 → (vecF2 F).V,
      IsHyperLinMap (kleinCellRes F) (twistCpx (kleinOrChar F) (kleinSplitCpx F)) 2 (vecF2 F) ψ ∧
      Function.Bijective ψ := by
  let Γ := kleinCellRes F
  let DT := twistCpx (kleinOrChar F) (kleinSplitCpx F)
  -- DT.obj 1 = or_K tensor or_K = F_triv, DT.obj 0 = or_K tensor F_triv = or_K
  have hd0_triv : ∀ (s0 : Fin 1 → (DT.obj 1).V) (j : Fin 2), Γ.d0 (DT.obj 1) s0 j = F.zero := by
    intro s0 j
    rcases j with ⟨_ | _ | j, hj⟩
    · change F.add (F.mul (fIntCast F (kSign 1)) (F.mul (fIntCast F (kSign 1)) (s0 0))) (F.neg (s0 0)) = F.zero
      erw [kSign_one, fIntCast_neg_one, f_neg_mul, f_one_mul, f_neg_mul, f_one_mul, f_neg_neg, F.add_neg]
    · change F.add (F.mul (fIntCast F (kSign 0)) (F.mul (fIntCast F (kSign 0)) (s0 0))) (F.neg (s0 0)) = F.zero
      erw [kSign_zero, fIntCast_one, f_one_mul, f_one_mul, F.add_neg]
    · omega
  have hd1_triv : ∀ (t1 : Fin 2 → (DT.obj 1).V),
      Γ.d1 (DT.obj 1) t1 0 = F.add (t1 1) (t1 1) := by
    intro t1
    change F.add
      (F.add (t1 0) (F.neg (F.mul (fIntCast F (kSign 0)) (F.mul (fIntCast F (kSign 0)) (t1 0)))))
      (F.add (F.mul (fIntCast F (kSign 1)) (F.mul (fIntCast F (kSign 1)) (t1 1)))
        (F.mul (fIntCast F (kSign 0)) (F.mul (fIntCast F (kSign 0)) (t1 1)))) = F.add (t1 1) (t1 1)
    erw [kSign_zero, kSign_one, fIntCast_one, fIntCast_neg_one,
        f_one_mul, f_one_mul, f_neg_mul, f_one_mul, f_neg_mul, f_one_mul, f_neg_neg,
        f_one_mul, F.add_neg, f_zero_add]
  have hd1_or : ∀ (s1 : Fin 2 → (DT.obj 0).V), Γ.d1 (DT.obj 0) s1 0 = F.zero := by
    intro s1
    change F.add
      (F.add (s1 0) (F.neg (F.mul (fIntCast F (kSign 0)) (s1 0))))
      (F.add (F.mul (fIntCast F (kSign 1)) (s1 1)) (F.mul (fIntCast F (kSign 0)) (s1 1))) = F.zero
    erw [kSign_zero, kSign_one, fIntCast_one, fIntCast_neg_one,
        f_one_mul, f_neg_mul, f_one_mul, F.add_neg, f_neg_add, F.add_zero]
  let ψ : HyperType Γ DT 2 → F.K × F.K :=
    Quot.lift (fun a => (a.1.2.1 0, a.1.2.2 0)) (fun a b hab => by
      rcases hab with ⟨s, hs⟩
      apply Prod.ext
      · have h1 := congrFun (congrArg (fun p => p.2.1) hs) 0
        change F.add (Γ.d0 (DT.obj 1) s.1 0) (F.neg F.zero) = F.add (a.1.2.1 0) (F.neg (b.1.2.1 0)) at h1
        rw [hd0_triv, f_neg_zero, F.add_zero] at h1
        exact f_eq_of_add_neg_eq_zero F h1.symm
      · have h2 := congrFun (congrArg (fun p => p.2.2) hs) 0
        change F.add (Γ.d1 (DT.obj 0) s.2.1 0) F.zero = F.add (a.1.2.2 0) (F.neg (b.1.2.2 0)) at h2
        rw [hd1_or, F.add_zero] at h2
        exact f_eq_of_add_neg_eq_zero F h2.symm)
  refine ⟨ψ, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
    intro h
    have hfst : a.1.2.1 0 = b.1.2.1 0 := congrArg Prod.fst h
    have hsnd : a.1.2.2 0 = b.1.2.2 0 := congrArg Prod.snd h
    have hcoc1 : ∀ (c : { t : TotSpace Γ DT 2 // totDiff Γ DT 2 t = totZero Γ DT 3 }),
        c.1.2.1 1 = F.zero := by
      intro c
      have hl := congrFun (congrArg (fun p => p.2.2) c.2) 0
      change F.add (Γ.d1 (DT.obj 1) c.1.2.1 0) F.zero = F.zero at hl
      rw [hd1_triv, F.add_zero] at hl
      exact eq_zero_of_add_self_eq_zero F h2 hl
    apply Quot.sound
    refine ⟨totZero Γ DT (2 - 1), ?_⟩
    rw [totDiff_zero]
    apply totSpace_ext
    · intro _; rfl
    · intro j
      rcases j with ⟨_ | _ | j, hj⟩
      · change F.zero = F.add (a.1.2.1 0) (F.neg (b.1.2.1 0))
        erw [hfst, F.add_neg]
      · change F.zero = F.add (a.1.2.1 1) (F.neg (b.1.2.1 1))
        erw [hcoc1 a, hcoc1 b, f_neg_zero, F.add_zero]
      · dsimp only [Γ, kleinCellRes] at hj; omega
    · intro l
      rcases l with ⟨_ | l, hl⟩
      · change F.zero = F.add (a.1.2.2 0) (F.neg (b.1.2.2 0))
        erw [hsnd, F.add_neg]
      · dsimp only [Γ, kleinCellRes] at hl; omega
  · intro ⟨u, v⟩
    let t1 : Fin 2 → (DT.obj 1).V := fun j => if j.val = 0 then u else F.zero
    let t2 : Fin 1 → (DT.obj 0).V := fun _ => v
    refine ⟨Quot.mk _ ⟨(fun _ => PUnit.unit, t1, t2), ?_⟩, rfl⟩
    apply totSpace_ext
    · intro _; rfl
    · intro _; rfl
    · intro l
      rcases l with ⟨_ | l, hl⟩
      · change F.add (Γ.d1 (DT.obj 1) t1 0) F.zero = F.zero
        rw [hd1_triv]
        change F.add (F.add F.zero F.zero) F.zero = F.zero
        rw [F.add_zero, F.add_zero]
      · dsimp only [Γ, kleinCellRes] at hl; omega

/-- Non-degenerate positive witness: untwisted hypercohomology H^n(Gamma_K, D) ~= F^1 for n = 0,1,2,3. -/
private lemma untwisted_H_kleinSplit (F : FieldF) (h2 : F.add F.one F.one ≠ F.zero) :
    ∀ n : Int, (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) →
      ∃ η : HyperType (kleinCellRes F) (kleinSplitCpx F) n → (vecF1 F).V,
        IsHyperLinMap (kleinCellRes F) (kleinSplitCpx F) n (vecF1 F) η ∧
        Function.Bijective η := by
  let Γ := kleinCellRes F
  let D := kleinSplitCpx F
  have hd0_triv : ∀ (x : Fin 1 → (D.obj 0).V) (j : Fin 2), Γ.d0 (D.obj 0) x j = F.zero := by
    intro x j; rcases j with ⟨_ | _ | j, hj⟩; · exact F.add_neg (x 0)
    · exact F.add_neg (x 0)
    · omega
  have hd1_triv : ∀ (y : Fin 2 → (D.obj 0).V), Γ.d1 (D.obj 0) y 0 = F.add (y 1) (y 1) := by
    intro y
    change F.add (F.add (y 0) (F.neg (y 0))) (F.add (y 1) (y 1)) = F.add (y 1) (y 1)
    erw [F.add_neg, f_zero_add]
  have hd0_or_0 : ∀ (x : Fin 1 → (D.obj 1).V), Γ.d0 (D.obj 1) x 0 = F.neg (F.add (x 0) (x 0)) := by
    intro x
    change F.add (F.mul (fIntCast F (kSign 1)) (x 0)) (F.neg (x 0)) = F.neg (F.add (x 0) (x 0))
    erw [kSign_one, fIntCast_neg_one, f_neg_mul, f_one_mul, f_neg_add_rev]
  have hd0_or_1 : ∀ (x : Fin 1 → (D.obj 1).V), Γ.d0 (D.obj 1) x 1 = F.zero := by
    intro x
    change F.add (F.mul (fIntCast F (kSign 0)) (x 0)) (F.neg (x 0)) = F.zero
    erw [kSign_zero, fIntCast_one, f_one_mul, F.add_neg]
  have hd1_or : ∀ (y : Fin 2 → (D.obj 1).V), Γ.d1 (D.obj 1) y 0 = F.zero := by
    intro y
    change F.add (F.add (y 0) (F.neg (F.mul (fIntCast F (kSign 0)) (y 0))))
      (F.add (F.mul (fIntCast F (kSign 1)) (y 1)) (F.mul (fIntCast F (kSign 0)) (y 1))) = F.zero
    erw [kSign_zero, kSign_one, fIntCast_one, fIntCast_neg_one,
        f_one_mul, f_neg_mul, f_one_mul, F.add_neg, f_neg_add, F.add_zero]
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl
  · -- n = 0: eta(t) = t.1 0
    let η : HyperType Γ D 0 → F.K :=
      Quot.lift (fun a => a.1.1 0) (fun a b hab => by
        rcases hab with ⟨s, hs⟩
        have h0 := congrFun (congrArg Prod.fst hs) 0
        exact f_eq_of_add_neg_eq_zero F h0.symm)
    refine ⟨η, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
    · intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
      intro h
      apply Quot.sound
      refine ⟨totZero Γ D (0 - 1), ?_⟩
      rw [totDiff_zero]
      apply totSpace_ext
      · intro i; rcases i with ⟨_ | i, hi⟩; · change F.zero = F.add (a.1.1 0) (F.neg (b.1.1 0)); have h' : a.1.1 0 = b.1.1 0 := h; erw [h', F.add_neg]
        · dsimp only [Γ, kleinCellRes] at hi; omega
      · intro _; rfl
      · intro _; rfl
    · intro c
      refine ⟨Quot.mk _ ⟨(fun _ => c, fun _ => PUnit.unit, fun _ => PUnit.unit), ?_⟩, rfl⟩
      apply totSpace_ext
      · intro _; rfl
      · intro j; change F.add (Γ.d0 (D.obj 0) (fun _ => c) j) (F.neg F.zero) = F.zero
        erw [hd0_triv, f_neg_zero, F.add_zero]
      · intro _; rfl
  · -- n = 1: eta(t) = t.2.1 0
    let η : HyperType Γ D 1 → F.K :=
      Quot.lift (fun a => a.1.2.1 0) (fun a b hab => by
        rcases hab with ⟨s, hs⟩
        have h1 := congrFun (congrArg (fun p => p.2.1) hs) 0
        change F.add (Γ.d0 (D.obj 0) s.1 0) (F.neg F.zero) = F.add (a.1.2.1 0) (F.neg (b.1.2.1 0)) at h1
        rw [hd0_triv, f_neg_zero, F.add_zero] at h1
        exact f_eq_of_add_neg_eq_zero F h1.symm)
    refine ⟨η, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
    · intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
      intro h
      have hcoc : ∀ (c : { t : TotSpace Γ D 1 // totDiff Γ D 1 t = totZero Γ D 2 }),
          c.1.1 0 = F.zero ∧ c.1.2.1 1 = F.zero := by
        intro c
        constructor
        · have hj := congrFun (congrArg (fun p => p.2.1) c.2) 0
          change F.add (Γ.d0 (D.obj 1) c.1.1 0) (F.neg F.zero) = F.zero at hj
          rw [hd0_or_0, f_neg_zero, F.add_zero] at hj
          apply eq_zero_of_add_self_eq_zero F h2
          have := congrArg F.neg hj; rw [f_neg_neg, f_neg_zero] at this; exact this
        · have hl := congrFun (congrArg (fun p => p.2.2) c.2) 0
          change F.add (Γ.d1 (D.obj 0) c.1.2.1 0) F.zero = F.zero at hl
          rw [hd1_triv, F.add_zero] at hl
          exact eq_zero_of_add_self_eq_zero F h2 hl
      apply Quot.sound
      refine ⟨totZero Γ D (1 - 1), ?_⟩
      rw [totDiff_zero]
      apply totSpace_ext
      · intro i; rcases i with ⟨_ | i, hi⟩
        · change F.zero = F.add (a.1.1 0) (F.neg (b.1.1 0))
          erw [(hcoc a).1, (hcoc b).1, f_neg_zero, F.add_zero]
        · dsimp only [Γ, kleinCellRes] at hi; omega
      · intro j; rcases j with ⟨_ | _ | j, hj⟩
        · change F.zero = F.add (a.1.2.1 0) (F.neg (b.1.2.1 0)); have h' : a.1.2.1 0 = b.1.2.1 0 := h; erw [h', F.add_neg]
        · change F.zero = F.add (a.1.2.1 1) (F.neg (b.1.2.1 1))
          erw [(hcoc a).2, (hcoc b).2, f_neg_zero, F.add_zero]
        · dsimp only [Γ, kleinCellRes] at hj; omega
      · intro _; rfl
    · intro c
      let t1 : Fin 2 → (D.obj 0).V := fun j => if j.val = 0 then c else F.zero
      refine ⟨Quot.mk _ ⟨(fun _ => F.zero, t1, fun _ => PUnit.unit), ?_⟩, rfl⟩
      apply totSpace_ext
      · intro _; rfl
      · intro j
        change F.add (Γ.d0 (D.obj 1) (fun _ => F.zero) j) (F.neg F.zero) = F.zero
        erw [Γ.d0_zero, f_neg_zero, F.add_zero]; rfl
      · intro l; rcases l with ⟨_ | l, hl⟩
        · change F.add (Γ.d1 (D.obj 0) t1 0) F.zero = F.zero
          rw [hd1_triv]; change F.add (F.add F.zero F.zero) F.zero = F.zero
          rw [F.add_zero, F.add_zero]
        · dsimp only [Γ, kleinCellRes] at hl; omega
  · -- n = 2: eta(t) = t.2.1 1
    let η : HyperType Γ D 2 → F.K :=
      Quot.lift (fun a => a.1.2.1 1) (fun a b hab => by
        rcases hab with ⟨s, hs⟩
        have h1 := congrFun (congrArg (fun p => p.2.1) hs) 1
        change F.add (Γ.d0 (D.obj 1) s.1 1) (F.neg F.zero) = F.add (a.1.2.1 1) (F.neg (b.1.2.1 1)) at h1
        rw [hd0_or_1, f_neg_zero, F.add_zero] at h1
        exact f_eq_of_add_neg_eq_zero F h1.symm)
    refine ⟨η, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
    · intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
      intro h
      let two := F.add F.one F.one
      let inv2 := F.inv two
      have hmul2 : ∀ z : F.K, F.add (F.mul inv2 z) (F.mul inv2 z) = z := by
        intro z
        have h2z : F.mul two (F.mul inv2 z) = F.add (F.mul inv2 z) (F.mul inv2 z) := by
          rw [f_right_distrib, f_one_mul]
        rw [← h2z, ← F.mul_assoc, F.mul_inv two h2, f_one_mul]
      let s0 : Fin 1 → (D.obj 1).V :=
        fun _ => F.neg (F.mul inv2 (F.add (a.1.2.1 0) (F.neg (b.1.2.1 0))))
      let s1 : Fin 2 → (D.obj 0).V :=
        fun j => if j.val = 0 then F.zero else F.mul inv2 (F.add (a.1.2.2 0) (F.neg (b.1.2.2 0)))
      apply Quot.sound
      refine ⟨(s0, s1, fun _ => PUnit.unit), ?_⟩
      apply totSpace_ext
      · intro _; rfl
      · intro j; rcases j with ⟨_ | _ | j, hj⟩
        · change F.add (Γ.d0 (D.obj 1) s0 0) (F.neg F.zero) = F.add (a.1.2.1 0) (F.neg (b.1.2.1 0))
          rw [hd0_or_0, f_neg_zero, F.add_zero]
          change F.neg (F.add (F.neg _) (F.neg _)) = _
          rw [← f_neg_add_rev, f_neg_neg, hmul2]
        · change F.add (Γ.d0 (D.obj 1) s0 1) (F.neg F.zero) = F.add (a.1.2.1 1) (F.neg (b.1.2.1 1))
          have h' : a.1.2.1 1 = b.1.2.1 1 := h
          erw [hd0_or_1, f_neg_zero, F.add_zero, h', F.add_neg]
        · dsimp only [Γ, kleinCellRes] at hj; omega
      · intro l; rcases l with ⟨_ | l, hl⟩
        · change F.add (Γ.d1 (D.obj 0) s1 0) F.zero = F.add (a.1.2.2 0) (F.neg (b.1.2.2 0))
          rw [hd1_triv, F.add_zero]
          exact hmul2 _
        · dsimp only [Γ, kleinCellRes] at hl; omega
    · intro c
      let t1 : Fin 2 → (D.obj 1).V := fun j => if j.val = 0 then F.zero else c
      refine ⟨Quot.mk _ ⟨(fun _ => PUnit.unit, t1, fun _ => F.zero), ?_⟩, rfl⟩
      apply totSpace_ext
      · intro _; rfl
      · intro _; rfl
      · intro l; rcases l with ⟨_ | l, hl⟩
        · change F.add (Γ.d1 (D.obj 1) t1 0) F.zero = F.zero
          rw [hd1_or, F.add_zero]
        · dsimp only [Γ, kleinCellRes] at hl; omega
  · -- n = 3: eta(t) = t.2.2 0
    let η : HyperType Γ D 3 → F.K :=
      Quot.lift (fun a => a.1.2.2 0) (fun a b hab => by
        rcases hab with ⟨s, hs⟩
        have h2 := congrFun (congrArg (fun p => p.2.2) hs) 0
        change F.add (Γ.d1 (D.obj 1) s.2.1 0) F.zero = F.add (a.1.2.2 0) (F.neg (b.1.2.2 0)) at h2
        rw [hd1_or, F.add_zero] at h2
        exact f_eq_of_add_neg_eq_zero F h2.symm)
    refine ⟨η, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
    · intro x y hxy
      refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
      intro h
      apply Quot.sound
      refine ⟨totZero Γ D (3 - 1), ?_⟩
      rw [totDiff_zero]
      apply totSpace_ext
      · intro _; rfl
      · intro _; rfl
      · intro l; rcases l with ⟨_ | l, hl⟩
        · change F.zero = F.add (a.1.2.2 0) (F.neg (b.1.2.2 0)); have h' : a.1.2.2 0 = b.1.2.2 0 := h; erw [h', F.add_neg]
        · dsimp only [Γ, kleinCellRes] at hl; omega
    · intro c
      refine ⟨Quot.mk _ ⟨(fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => c), ?_⟩, rfl⟩
      apply totSpace_ext <;> intro _ <;> rfl

/-- Explicit cohomology representations of kleinNonSplitCpx:
    H^0(C) ~= F_triv, H^1(C) ~= or_K, H^2(C) ~= 0. -/
private lemma cohomRep_kleinNonSplit_0 (F : FieldF) :
    RepIsoEquiv (CohomRep (kleinNonSplitCpx F) 0) (trivRep F) := by
  let C := kleinNonSplitCpx F
  refine RepIsoEquiv.fwd
    { fn := Quot.lift (fun a => a.1.1) (fun a b hab => by
        rcases hab with ⟨w, hw⟩
        have h1 := congrArg Prod.fst hw
        exact f_eq_of_add_neg_eq_zero F h1.symm)
      map_zero := rfl
      map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => rfl))
      map_smul := fun c x => Quot.inductionOn x (fun a => rfl)
      map_act := fun g x => Quot.inductionOn x (fun a => by
        have hy0 : a.1.2 = F.zero := congrArg Prod.fst a.2
        change F.add a.1.1 (F.mul (fIntCast F g.1) a.1.2) = a.1.1
        rw [hy0, f_mul_zero, F.add_zero]) } ?_
  constructor
  · intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
    intro h
    have ha2 : a.1.2 = F.zero := congrArg Prod.fst a.2
    have hb2 : b.1.2 = F.zero := congrArg Prod.fst b.2
    apply Quot.sound
    refine ⟨PUnit.unit, Prod.ext ?_ ?_⟩
    · change a.1.1 = b.1.1 at h; change F.zero = F.add a.1.1 (F.neg b.1.1); rw [h, F.add_neg]
    · change F.zero = F.add a.1.2 (F.neg b.1.2); rw [ha2, hb2, f_neg_zero, F.add_zero]
  · intro c
    refine ⟨Quot.mk _ ⟨(c, F.zero), rfl⟩, rfl⟩

private lemma cohomRep_kleinNonSplit_1 (F : FieldF) :
    RepIsoEquiv (CohomRep (kleinNonSplitCpx F) 1) (orRep F) := by
  let C := kleinNonSplitCpx F
  refine RepIsoEquiv.fwd
    { fn := Quot.lift (fun a => a.1.2) (fun a b hab => by
        rcases hab with ⟨w, hw⟩
        have h2 := congrArg Prod.snd hw
        exact f_eq_of_add_neg_eq_zero F h2.symm)
      map_zero := rfl
      map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => rfl))
      map_smul := fun c x => Quot.inductionOn x (fun a => rfl)
      map_act := fun g x => Quot.inductionOn x (fun a => rfl) } ?_
  constructor
  · intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
    intro h
    apply Quot.sound
    refine ⟨(F.zero, F.add a.1.1 (F.neg b.1.1)), Prod.ext rfl ?_⟩
    change a.1.2 = b.1.2 at h; change F.zero = F.add a.1.2 (F.neg b.1.2); rw [h, F.add_neg]
  · intro c
    refine ⟨Quot.mk _ ⟨(F.zero, c), rfl⟩, rfl⟩

private lemma cohomRep_kleinNonSplit_2 (F : FieldF) :
    RepIsoEquiv (CohomRep (kleinNonSplitCpx F) 2) (zeroRep F kleinGrp) := by
  refine RepIsoEquiv.fwd
    { fn := fun _ => PUnit.unit
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun _ _ => rfl } ?_
  constructor
  · intro x y _
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    have ha : a.1 = PUnit.unit := rfl
    have hb : b.1 = PUnit.unit := rfl
    congr 1; exact Subtype.ext (ha.trans hb.symm)
  · intro u
    cases u
    exact ⟨Quot.mk _ ⟨PUnit.unit, rfl⟩, rfl⟩

/-- Non-formality of kleinNonSplitCpx: ¬ IsFormalSplit (kleinNonSplitCpx F). -/
private lemma not_formal_kleinNonSplit (F : FieldF) (h2 : F.add F.one F.one ≠ F.zero) :
    ¬ IsFormalSplit (kleinNonSplitCpx F) := by
  intro ⟨D', hD'_zero, hCD'⟩
  let Γ := kleinCellRes F
  let χ := kleinOrChar F
  let C := kleinNonSplitCpx F
  let D := kleinSplitCpx F
  rcases twisted_H2_kleinNonSplit F h2 with ⟨φC, hφC_lin, hφC_bij⟩
  rcases twisted_H2_kleinSplit F h2 with ⟨ψD, hψD_lin, hψD_bij⟩
  -- Step 1: vecF1 F ~ HyperVec Γ (χ ⊗ C) 2 ~ HyperVec Γ (χ ⊗ D') 2
  have h1 : LinIsoEquiv (vecF1 F) (HyperVec Γ (twistCpx χ C) 2) :=
    LinIsoEquiv.bwd (linHomOfHyperLinMap Γ (twistCpx χ C) 2 (vecF1 F) φC hφC_lin) hφC_bij
  have h2_iso : LinIsoEquiv (HyperVec Γ (twistCpx χ C) 2) (HyperVec Γ (twistCpx χ D') 2) :=
    hyperVec_linIsoEquiv_of_derivedIso Γ (derivedIso_twist χ hCD') 2
  -- Step 2: D'.obj k ~ CohomRep D' k ~ CohomRep C k ~ D.obj k for k = 0, 1, 2
  have hrep0 : RepIsoEquiv (D'.obj 0) (D.obj 0) :=
    RepIsoEquiv.trans (cohomRep_iso_of_zero_diff D' hD'_zero 0)
      (RepIsoEquiv.trans (repIsoEquiv_symm (cohomRep_iso_of_derivedIso hCD' 0))
        (cohomRep_kleinNonSplit_0 F))
  have hrep1 : RepIsoEquiv (D'.obj 1) (D.obj 1) :=
    RepIsoEquiv.trans (cohomRep_iso_of_zero_diff D' hD'_zero 1)
      (RepIsoEquiv.trans (repIsoEquiv_symm (cohomRep_iso_of_derivedIso hCD' 1))
        (cohomRep_kleinNonSplit_1 F))
  have hrep2 : RepIsoEquiv (D'.obj 2) (D.obj 2) :=
    RepIsoEquiv.trans (cohomRep_iso_of_zero_diff D' hD'_zero 2)
      (RepIsoEquiv.trans (repIsoEquiv_symm (cohomRep_iso_of_derivedIso hCD' 2))
        (cohomRep_kleinNonSplit_2 F))
  -- Step 3: HyperVec Γ (χ ⊗ D') 2 ~ prod ~ HyperVec Γ (χ ⊗ D) 2 ~ vecF2 F
  have hsplitD' := hyperVec2_split_of_zero_diff Γ χ D' hD'_zero
  have hsplitD := hyperVec2_split_of_zero_diff Γ χ D (fun _ _ => rfl)
  have hprod : LinIsoEquiv
      (vecProd (HyperVec Γ (twistCpx χ (singleCpx (D'.obj 2))) 0)
        (vecProd (HyperVec Γ (twistCpx χ (singleCpx (D'.obj 1))) 1)
                 (HyperVec Γ (twistCpx χ (singleCpx (D'.obj 0))) 2)))
      (vecProd (HyperVec Γ (twistCpx χ (singleCpx (D.obj 2))) 0)
        (vecProd (HyperVec Γ (twistCpx χ (singleCpx (D.obj 1))) 1)
                 (HyperVec Γ (twistCpx χ (singleCpx (D.obj 0))) 2))) :=
    linIsoEquiv_prod (hyperVec_single_linIsoEquiv Γ χ hrep2 0)
      (linIsoEquiv_prod (hyperVec_single_linIsoEquiv Γ χ hrep1 1)
        (hyperVec_single_linIsoEquiv Γ χ hrep0 2))
  have h3 : LinIsoEquiv (HyperVec Γ (twistCpx χ D) 2) (vecF2 F) :=
    LinIsoEquiv.fwd (linHomOfHyperLinMap Γ (twistCpx χ D) 2 (vecF2 F) ψD hψD_lin) hψD_bij
  have hF1F2 : LinIsoEquiv (vecF1 F) (vecF2 F) :=
    LinIsoEquiv.trans h1 (LinIsoEquiv.trans h2_iso
      (LinIsoEquiv.trans hsplitD' (LinIsoEquiv.trans hprod
        (LinIsoEquiv.trans (linIsoEquiv_symm hsplitD) h3))))
  exact not_hasDim1_vecF2 F (hasDim1_of_linIsoEquiv hF1F2 (hasDim1_vecF1 F))

/-- Part 3: Klein bottle counterexample and non-degenerate positive witness. -/
private theorem part3_proof (F : FieldF) (h2 : F.add F.one F.one ≠ F.zero) :
    ∃ (G : Grp) (Γ : CellRes2 F G) (χ : Char1 F G) (C : CochainCpx F G),
      LerayDegeneratesAtE2 Γ C ∧
      ¬ IsFormalSplit C ∧
      (∃ φ : HyperType Γ (twistCpx χ C) 2 → (vecF1 F).V,
        IsHyperLinMap Γ (twistCpx χ C) 2 (vecF1 F) φ ∧ Function.Bijective φ) ∧
      (∃ D : CochainCpx F G,
        (∀ n x, (D.d n).fn x = (D.obj (n + 1)).zero) ∧
        IsFormalSplit D ∧
        LerayDegeneratesAtE2 Γ D ∧
        (∃ ψ : HyperType Γ (twistCpx χ D) 2 → (vecF2 F).V,
          IsHyperLinMap Γ (twistCpx χ D) 2 (vecF2 F) ψ ∧ Function.Bijective ψ) ∧
        (∀ n : Int, (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) →
          ∃ η : HyperType Γ D n → (vecF1 F).V,
            IsHyperLinMap Γ D n (vecF1 F) η ∧ Function.Bijective η)) := by
  refine ⟨kleinGrp, kleinCellRes F, kleinOrChar F, kleinNonSplitCpx F,
    leray_kleinNonSplit F h2, not_formal_kleinNonSplit F h2,
    twisted_H2_kleinNonSplit F h2, ?_⟩
  refine ⟨kleinSplitCpx F, fun _ _ => rfl,
    ⟨kleinSplitCpx F, fun _ _ => rfl, DerivedIso.refl _⟩,
    leray_of_zero_diff (kleinCellRes F) (kleinSplitCpx F) (fun _ _ => rfl),
    twisted_H2_kleinSplit F h2, untwisted_H_kleinSplit F h2⟩

/-- Main proof combining Parts 1, 2, and 3. -/
theorem main_proof :
    (∀ (F : FieldF) (G : Grp) (Γ : CellRes2 F G) (C : CochainCpx F G),
      IsFormalSplit C → LerayDegeneratesAtE2 Γ C) ∧
    (∀ (F : FieldF) (G : Grp) (Γ : CellRes2 F G) (χ : Char1 F G)
       (A B : CochainCpx F G) (n : Int) (WA WB : Vec F)
       (φA : HyperType Γ (twistCpx χ A) n → WA.V)
       (φB : HyperType Γ (twistCpx χ B) n → WB.V),
      DerivedIso A B →
      IsHyperLinMap Γ (twistCpx χ A) n WA φA → Function.Bijective φA →
      IsHyperLinMap Γ (twistCpx χ B) n WB φB → Function.Bijective φB →
      LinIsoEquiv WA WB) ∧
    (∀ (F : FieldF), F.add F.one F.one ≠ F.zero →
      ∃ (G : Grp) (Γ : CellRes2 F G) (χ : Char1 F G) (C : CochainCpx F G),
        LerayDegeneratesAtE2 Γ C ∧
        ¬ IsFormalSplit C ∧
        (∃ φ : HyperType Γ (twistCpx χ C) 2 → (vecF1 F).V,
          IsHyperLinMap Γ (twistCpx χ C) 2 (vecF1 F) φ ∧ Function.Bijective φ) ∧
        (∃ D : CochainCpx F G,
          (∀ n x, (D.d n).fn x = (D.obj (n + 1)).zero) ∧
          IsFormalSplit D ∧
          LerayDegeneratesAtE2 Γ D ∧
          (∃ ψ : HyperType Γ (twistCpx χ D) 2 → (vecF2 F).V,
            IsHyperLinMap Γ (twistCpx χ D) 2 (vecF2 F) ψ ∧ Function.Bijective ψ) ∧
          (∀ n : Int, (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) →
            ∃ η : HyperType Γ D n → (vecF1 F).V,
              IsHyperLinMap Γ D n (vecF1 F) η ∧ Function.Bijective η))) :=
  ⟨part1_proof, part2_proof, part3_proof⟩

end KleinBottleSection

end OMA.P_mo_349222

theorem OMA.solution : type_of% @OMA.S_mo_349222.main :=
  OMA.P_mo_349222.main_proof
