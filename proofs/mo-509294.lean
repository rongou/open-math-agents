import OMAStatements.S_mo_509294

namespace OMA.P_mo_509294

open OMA.S_mo_509294

/-! ### Section 1: Elementary Abelian Group & Quotient Lemmas -/

private theorem neg_add_self (G : AbGroup) (x : G.A) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem add_right_cancel (G : AbGroup) {x y z : G.A} (h : G.add x z = G.add y z) :
    x = y := by
  have h1 := congrArg (fun t => G.add t (G.neg z)) h
  rw [G.add_assoc, G.add_assoc, G.add_neg, G.add_zero, G.add_zero] at h1
  exact h1

private theorem neg_unique (G : AbGroup) {x y : G.A} (h : G.add x y = G.zero) :
    y = G.neg x := by
  apply add_right_cancel G (z := x)
  rw [G.add_comm y x, h, neg_add_self]

private theorem neg_zero (G : AbGroup) : G.neg G.zero = G.zero :=
  (neg_unique G (G.add_zero G.zero)).symm

private theorem neg_neg (G : AbGroup) (x : G.A) : G.neg (G.neg x) = x :=
  (neg_unique G (neg_add_self G x)).symm

private theorem neg_add (G : AbGroup) (x y : G.A) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply neg_unique G
  calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
      = G.add x (G.add y (G.add (G.neg x) (G.neg y))) := G.add_assoc _ _ _
    _ = G.add x (G.add (G.add y (G.neg x)) (G.neg y)) := by rw [← G.add_assoc y]
    _ = G.add x (G.add (G.add (G.neg x) y) (G.neg y)) := by rw [G.add_comm y (G.neg x)]
    _ = G.add x (G.add (G.neg x) (G.add y (G.neg y))) := by rw [G.add_assoc (G.neg x)]
    _ = G.add x (G.add (G.neg x) G.zero) := by rw [G.add_neg]
    _ = G.add x (G.neg x) := by rw [G.add_zero]
    _ = G.zero := G.add_neg x

private theorem add_sub_add (G : AbGroup) (a b c d : G.A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add b c) d) := by rw [← G.add_assoc b]
    _ = G.add a (G.add (G.add c b) d) := by rw [G.add_comm b c]
    _ = G.add a (G.add c (G.add b d)) := by rw [G.add_assoc c]
    _ = G.add (G.add a c) (G.add b d) := (G.add_assoc _ _ _).symm

private theorem sub_add_sub (G : AbGroup) (x y z : G.A) :
    G.add (G.add x (G.neg y)) (G.add y (G.neg z)) = G.add x (G.neg z) := by
  calc G.add (G.add x (G.neg y)) (G.add y (G.neg z))
      = G.add x (G.add (G.neg y) (G.add y (G.neg z))) := G.add_assoc _ _ _
    _ = G.add x (G.add (G.add (G.neg y) y) (G.neg z)) := by rw [← G.add_assoc (G.neg y)]
    _ = G.add x (G.add G.zero (G.neg z)) := by rw [neg_add_self]
    _ = G.add x (G.neg z) := by rw [G.zero_add]

private theorem sub_eq_zero_iff (G : AbGroup) (x y : G.A) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := neg_unique G h
    have h2 := congrArg G.neg h1
    rw [neg_neg, neg_neg] at h2
    exact h2.symm
  · intro h; subst h; exact G.add_neg x

private theorem quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x)
    (hsym : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  have hf : ∀ x y, r x y → (r a x) = (r a y) :=
    fun _ _ hxy => propext ⟨fun h => htrans h hxy, fun h => htrans h (hsym hxy)⟩
  have heq : r a a = r a b := congrArg (Quot.lift (fun y => r a y) hf) h
  exact heq ▸ hrefl a

/-! ### Section 2: Total Complex Helpers -/

private def totM1Zero (K : DoubleComplex3) : TotM1 K where
  x_m2 := (K.obj_m2 1).zero
  x_m1 := (K.obj_m1 0).zero

private def totM1Add {K : DoubleComplex3} (u v : TotM1 K) : TotM1 K where
  x_m2 := (K.obj_m2 1).add u.x_m2 v.x_m2
  x_m1 := (K.obj_m1 0).add u.x_m1 v.x_m1

private def totM1Neg {K : DoubleComplex3} (u : TotM1 K) : TotM1 K where
  x_m2 := (K.obj_m2 1).neg u.x_m2
  x_m1 := (K.obj_m1 0).neg u.x_m1

private theorem totDiffM1_zero (K : DoubleComplex3) :
    totDiffM1 K (totM1Zero K) = totZero K 0 := by
  unfold totDiffM1 totM1Zero totZero
  simp only [AbHom.map_zero, AbGroup.add_zero]

private theorem totDiffM1_add (K : DoubleComplex3) (u v : TotM1 K) :
    totDiffM1 K (totM1Add u v) = totAdd (totDiffM1 K u) (totDiffM1 K v) := by
  unfold totDiffM1 totM1Add totAdd
  simp only [AbHom.map_add]
  congr 1
  exact add_sub_add (K.obj_m1 1) _ _ _ _

private theorem totDiffM1_neg (K : DoubleComplex3) (u : TotM1 K) :
    totDiffM1 K (totM1Neg u) = totNeg (totDiffM1 K u) := by
  unfold totDiffM1 totM1Neg totNeg
  simp only [AbHom.map_neg]
  congr 1
  exact (neg_add (K.obj_m1 1) _ _).symm

private theorem totAdd_neg_self {K : DoubleComplex3} {n : Nat} (u : TotElem K n) :
    totAdd u (totNeg u) = totZero K n := by
  unfold totAdd totNeg totZero
  simp only [AbGroup.add_neg]

private theorem totNeg_add {K : DoubleComplex3} {n : Nat} (u v : TotElem K n) :
    totNeg (totAdd u v) = totAdd (totNeg u) (totNeg v) := by
  unfold totNeg totAdd
  simp only [neg_add]

private theorem totNeg_neg {K : DoubleComplex3} {n : Nat} (u : TotElem K n) :
    totNeg (totNeg u) = u := by
  cases u
  unfold totNeg
  simp only [neg_neg]

private theorem totAdd_comm {K : DoubleComplex3} {n : Nat} (u v : TotElem K n) :
    totAdd u v = totAdd v u := by
  unfold totAdd
  simp only [AbGroup.add_comm]

private theorem totAdd_assoc {K : DoubleComplex3} {n : Nat} (u v w : TotElem K n) :
    totAdd (totAdd u v) w = totAdd u (totAdd v w) := by
  unfold totAdd
  simp only [AbGroup.add_assoc]

private theorem totSub_add_sub {K : DoubleComplex3} {n : Nat} (u v w : TotElem K n) :
    totAdd (totAdd u (totNeg v)) (totAdd v (totNeg w)) = totAdd u (totNeg w) := by
  unfold totAdd totNeg
  simp only [sub_add_sub]

private theorem totDiff_sq_m1 (K : DoubleComplex3) (y : TotM1 K) :
    totDiff K 0 (totDiffM1 K y) = totZero K 1 := by
  unfold totDiff totDiffM1 totZero
  congr 1
  · exact K.dv_m2_sq 1 y.x_m2
  · rw [(K.dv_m1 1).map_add, K.dv_m1_sq 0 y.x_m1, (K.obj_m1 2).add_zero]
    exact K.anticomm_m2 1 y.x_m2
  · rw [(K.dh_m1 1).map_add, K.dh_sq 1 y.x_m2, (K.obj_0 1).zero_add]
    exact K.anticomm_m1 0 y.x_m1

private theorem totDiff_add (K : DoubleComplex3) (n : Nat) (u v : TotElem K n) :
    totDiff K n (totAdd u v) = totAdd (totDiff K n u) (totDiff K n v) := by
  unfold totDiff totAdd
  simp only [AbHom.map_add]
  congr 1
  · exact add_sub_add (K.obj_m1 (n + 2)) _ _ _ _
  · exact add_sub_add (K.obj_0 (n + 1)) _ _ _ _

private theorem totDiff_neg (K : DoubleComplex3) (n : Nat) (u : TotElem K n) :
    totDiff K n (totNeg u) = totNeg (totDiff K n u) := by
  unfold totDiff totNeg
  simp only [AbHom.map_neg]
  congr 1
  · exact (neg_add (K.obj_m1 (n + 2)) _ _).symm
  · exact (neg_add (K.obj_0 (n + 1)) _ _).symm

/-! ### Section 3: Equivalence Relations for All Spectral Sequence Quotients -/

private theorem h0Rel_refl (K : DoubleComplex3) (u : Z0Tot K) : h0Rel K u u :=
  ⟨totM1Zero K, by rw [totDiffM1_zero, totAdd_neg_self]⟩

private theorem h0Rel_symm (K : DoubleComplex3) {u v : Z0Tot K} (h : h0Rel K u v) :
    h0Rel K v u := by
  rcases h with ⟨y, hy⟩
  refine ⟨totM1Neg y, ?_⟩
  rw [totDiffM1_neg, hy, totNeg_add, totNeg_neg, totAdd_comm]

private theorem h0Rel_trans (K : DoubleComplex3) {u v w : Z0Tot K}
    (h1 : h0Rel K u v) (h2 : h0Rel K v w) : h0Rel K u w := by
  rcases h1 with ⟨y1, hy1⟩
  rcases h2 with ⟨y2, hy2⟩
  refine ⟨totM1Add y1 y2, ?_⟩
  rw [totDiffM1_add, hy1, hy2, totSub_add_sub]

private theorem h0Rel_exact (K : DoubleComplex3) {u v : Z0Tot K}
    (h : h0Mk K u = h0Mk K v) : h0Rel K u v :=
  quot_exact_of_equiv (h0Rel_refl K) (h0Rel_symm K) (h0Rel_trans K) h

private theorem inImDv0_zero (K : DoubleComplex3) (q : Nat) :
    InImDv0 K q (K.obj_0 q).zero := by
  cases q with
  | zero => rfl
  | succ q => exact ⟨(K.obj_0 q).zero, (K.dv_0 q).map_zero⟩

private theorem inImDv0_add (K : DoubleComplex3) (q : Nat) {a b : (K.obj_0 q).A}
    (ha : InImDv0 K q a) (hb : InImDv0 K q b) : InImDv0 K q ((K.obj_0 q).add a b) := by
  cases q with
  | zero =>
    change a = (K.obj_0 0).zero at ha
    change b = (K.obj_0 0).zero at hb
    subst ha; subst hb; exact (K.obj_0 0).add_zero _
  | succ q =>
    rcases ha with ⟨za, hza⟩
    rcases hb with ⟨zb, hzb⟩
    exact ⟨(K.obj_0 q).add za zb, by rw [(K.dv_0 q).map_add, hza, hzb]⟩

private theorem inImDv0_neg (K : DoubleComplex3) (q : Nat) {a : (K.obj_0 q).A}
    (ha : InImDv0 K q a) : InImDv0 K q ((K.obj_0 q).neg a) := by
  cases q with
  | zero =>
    change a = (K.obj_0 0).zero at ha
    subst ha; exact neg_zero (K.obj_0 0)
  | succ q =>
    rcases ha with ⟨za, hza⟩
    exact ⟨(K.obj_0 q).neg za, by rw [(K.dv_0 q).map_neg, hza]⟩

private theorem e2_0Rel_refl (K : DoubleComplex3) (q : Nat) (x : Zv0 K q) :
    e2_0Rel K q x x :=
  ⟨(K.obj_0 q).zero, (K.obj_m1 q).zero, inImDv0_zero K q, (K.dv_m1 q).map_zero, by
    rw [(K.dh_m1 q).map_zero, (K.obj_0 q).add_zero, (K.obj_0 q).add_neg]⟩

private theorem e2_0Rel_symm (K : DoubleComplex3) (q : Nat) {x y : Zv0 K q}
    (h : e2_0Rel K q x y) : e2_0Rel K q y x := by
  rcases h with ⟨v, w, hv, hw, heq⟩
  refine ⟨(K.obj_0 q).neg v, (K.obj_m1 q).neg w, inImDv0_neg K q hv, ?_, ?_⟩
  · rw [(K.dv_m1 q).map_neg, hw, neg_zero]
  · rw [(K.dh_m1 q).map_neg, ← neg_add (K.obj_0 q), heq, neg_add (K.obj_0 q), neg_neg,
      (K.obj_0 q).add_comm]

private theorem e2_0Rel_trans (K : DoubleComplex3) (q : Nat) {x y z : Zv0 K q}
    (h1 : e2_0Rel K q x y) (h2 : e2_0Rel K q y z) : e2_0Rel K q x z := by
  rcases h1 with ⟨v1, w1, hv1, hw1, heq1⟩
  rcases h2 with ⟨v2, w2, hv2, hw2, heq2⟩
  refine ⟨(K.obj_0 q).add v1 v2, (K.obj_m1 q).add w1 w2, inImDv0_add K q hv1 hv2, ?_, ?_⟩
  · rw [(K.dv_m1 q).map_add, hw1, hw2, (K.obj_m1 (q + 1)).add_zero]
  · rw [(K.dh_m1 q).map_add, ← add_sub_add (K.obj_0 q), heq1, heq2, sub_add_sub]

private theorem e2_0Rel_exact (K : DoubleComplex3) (q : Nat) {x y : Zv0 K q}
    (h : e2_0Mk K q x = e2_0Mk K q y) : e2_0Rel K q x y :=
  quot_exact_of_equiv (e2_0Rel_refl K q) (e2_0Rel_symm K q) (e2_0Rel_trans K q) h

private theorem e2_m2Rel_refl (K : DoubleComplex3) (q : Nat) (x : Z2_m2 K q) :
    e2_m2Rel K q x x :=
  ⟨(K.obj_m2 q).zero, by rw [(K.dv_m2 q).map_zero, (K.obj_m2 (q + 1)).add_neg]⟩

private theorem e2_m2Rel_symm (K : DoubleComplex3) (q : Nat) {x y : Z2_m2 K q}
    (h : e2_m2Rel K q x y) : e2_m2Rel K q y x := by
  rcases h with ⟨z, hz⟩
  refine ⟨(K.obj_m2 q).neg z, ?_⟩
  rw [(K.dv_m2 q).map_neg, hz, neg_add, neg_neg, (K.obj_m2 (q + 1)).add_comm]

private theorem e2_m2Rel_trans (K : DoubleComplex3) (q : Nat) {x y z : Z2_m2 K q}
    (h1 : e2_m2Rel K q x y) (h2 : e2_m2Rel K q y z) : e2_m2Rel K q x z := by
  rcases h1 with ⟨z1, hz1⟩
  rcases h2 with ⟨z2, hz2⟩
  refine ⟨(K.obj_m2 q).add z1 z2, ?_⟩
  rw [(K.dv_m2 q).map_add, hz1, hz2, sub_add_sub]

private theorem e2_m2Rel_exact (K : DoubleComplex3) (q : Nat) {x y : Z2_m2 K q}
    (h : e2_m2Mk K q x = e2_m2Mk K q y) : e2_m2Rel K q x y :=
  quot_exact_of_equiv (e2_m2Rel_refl K q) (e2_m2Rel_symm K q) (e2_m2Rel_trans K q) h

private theorem e2_m11Rel_refl (K : DoubleComplex3) (x : Z2_m11 K) :
    e2_m11Rel K x x :=
  ⟨(K.obj_m1 0).zero, (K.obj_m2 1).zero, (K.dv_m2 1).map_zero, by
    rw [(K.dv_m1 0).map_zero, (K.dh_m2 1).map_zero, (K.obj_m1 1).add_zero, (K.obj_m1 1).add_neg]⟩

private theorem e2_m11Rel_symm (K : DoubleComplex3) {x y : Z2_m11 K}
    (h : e2_m11Rel K x y) : e2_m11Rel K y x := by
  rcases h with ⟨z, w, hw, heq⟩
  refine ⟨(K.obj_m1 0).neg z, (K.obj_m2 1).neg w, ?_, ?_⟩
  · rw [(K.dv_m2 1).map_neg, hw, neg_zero]
  · rw [(K.dv_m1 0).map_neg, (K.dh_m2 1).map_neg, ← neg_add (K.obj_m1 1), heq,
      neg_add (K.obj_m1 1), neg_neg, (K.obj_m1 1).add_comm]

private theorem e2_m11Rel_trans (K : DoubleComplex3) {x y z : Z2_m11 K}
    (h1 : e2_m11Rel K x y) (h2 : e2_m11Rel K y z) : e2_m11Rel K x z := by
  rcases h1 with ⟨z1, w1, hw1, heq1⟩
  rcases h2 with ⟨z2, w2, hw2, heq2⟩
  refine ⟨(K.obj_m1 0).add z1 z2, (K.obj_m2 1).add w1 w2, ?_, ?_⟩
  · rw [(K.dv_m2 1).map_add, hw1, hw2, (K.obj_m2 2).add_zero]
  · rw [(K.dv_m1 0).map_add, (K.dh_m2 1).map_add, ← add_sub_add (K.obj_m1 1),
      heq1, heq2, sub_add_sub]

private theorem e2_m11Rel_exact (K : DoubleComplex3) {x y : Z2_m11 K}
    (h : e2_m11Mk K x = e2_m11Mk K y) : e2_m11Rel K x y :=
  quot_exact_of_equiv (e2_m11Rel_refl K) (e2_m11Rel_symm K) (e2_m11Rel_trans K) h

/-! ### Section 4: Part (1) Filtration Inclusions & Part (2) Transgression `d_2` -/

private theorem filtration_inclusions (K : DoubleComplex3) :
    (∀ c, InF1 K c → InF0 K c) ∧
    (∀ c, InF0 K c → InFm1 K c) ∧
    (∀ c, InFm1 K c → InFm2 K c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    exact ⟨⟨totZero K 0, by unfold totDiff totZero; simp only [AbHom.map_zero, AbGroup.add_zero]⟩,
      hc, rfl, rfl⟩
  · intro c hc
    rcases hc with ⟨u, hu, hm2, _⟩
    exact ⟨u, hu, hm2⟩
  · intro _ _; trivial

private theorem dv0_of_dh_m1_lift (K : DoubleComplex3) (q : Nat)
    (x : (K.obj_m2 (q + 1)).A) (u : (K.obj_m1 q).A)
    (h : (K.obj_m1 (q + 1)).add ((K.dh_m2 (q + 1)).fn x) ((K.dv_m1 q).fn u) =
      (K.obj_m1 (q + 1)).zero) :
    (K.dv_0 q).fn ((K.dh_m1 q).fn u) = (K.obj_0 (q + 1)).zero := by
  have h1 := congrArg (K.dh_m1 (q + 1)).fn h
  rw [(K.dh_m1 (q + 1)).map_add, K.dh_sq (q + 1) x, (K.obj_0 (q + 1)).zero_add,
    (K.dh_m1 (q + 1)).map_zero] at h1
  have h2 := K.anticomm_m1 q u
  rw [h1, (K.obj_0 (q + 1)).zero_add] at h2
  exact h2

private theorem d2_total (K : DoubleComplex3) (q : Nat) (a : E2_m2 K q) :
    ∃ b : E2_0 K q, D2Graph K q a b := by
  induction a using Quot.ind with
  | _ x =>
    rcases x.2.2 with ⟨w, hw⟩
    let u := (K.obj_m1 q).neg w
    have hsum : (K.obj_m1 (q + 1)).add ((K.dh_m2 (q + 1)).fn x.1) ((K.dv_m1 q).fn u) =
        (K.obj_m1 (q + 1)).zero := by
      rw [hw, (K.dv_m1 q).map_neg, (K.obj_m1 (q + 1)).add_neg]
    let z : Zv0 K q := ⟨(K.dh_m1 q).fn u, dv0_of_dh_m1_lift K q x.1 u hsum⟩
    exact ⟨e2_0Mk K q z, x, u, z, rfl, rfl, hsum, rfl⟩

private theorem d2_unique (K : DoubleComplex3) (q : Nat) (a : E2_m2 K q) (b1 b2 : E2_0 K q)
    (h1 : D2Graph K q a b1) (h2 : D2Graph K q a b2) : b1 = b2 := by
  rcases h1 with ⟨x1, u1, w1, ha1, hb1, hsum1, hw1⟩
  rcases h2 with ⟨x2, u2, w2, ha2, hb2, hsum2, hw2⟩
  subst hb1; subst hb2
  have hxrel : e2_m2Rel K q x1 x2 := e2_m2Rel_exact K q (ha1.symm.trans ha2)
  rcases hxrel with ⟨z, hz⟩
  apply Quot.sound
  -- Consider u_diff = u1 - u2 - dh_m2(z) in K^{-1, q}; show dv_m1(u_diff) = 0 and dh_m1(u_diff) = w1 - w2
  let udiff := (K.obj_m1 q).add ((K.obj_m1 q).add u1 ((K.obj_m1 q).neg u2))
    ((K.obj_m1 q).neg ((K.dh_m2 q).fn z))
  refine ⟨(K.obj_0 q).zero, udiff, inImDv0_zero K q, ?_, ?_⟩
  · have hdv_z : (K.dv_m1 q).fn ((K.dh_m2 q).fn z) =
        (K.obj_m1 (q + 1)).neg ((K.dh_m2 (q + 1)).fn ((K.dv_m2 q).fn z)) :=
      neg_unique (K.obj_m1 (q + 1)) (K.anticomm_m2 q z)
    have hdv_u1 : (K.dv_m1 q).fn u1 = (K.obj_m1 (q + 1)).neg ((K.dh_m2 (q + 1)).fn x1.1) :=
      neg_unique (K.obj_m1 (q + 1)) hsum1
    have hdv_u2 : (K.dv_m1 q).fn u2 = (K.obj_m1 (q + 1)).neg ((K.dh_m2 (q + 1)).fn x2.1) :=
      neg_unique (K.obj_m1 (q + 1)) hsum2
    rw [(K.dv_m1 q).map_add, (K.dv_m1 q).map_add, (K.dv_m1 q).map_neg, (K.dv_m1 q).map_neg]
    rw [hdv_u1, hdv_u2, hdv_z, hz, neg_neg, (K.dh_m2 (q + 1)).map_add,
      (K.dh_m2 (q + 1)).map_neg, neg_neg]
    calc (K.obj_m1 (q + 1)).add
          ((K.obj_m1 (q + 1)).add ((K.obj_m1 (q + 1)).neg ((K.dh_m2 (q + 1)).fn x1.1))
            ((K.dh_m2 (q + 1)).fn x2.1))
          ((K.obj_m1 (q + 1)).add ((K.dh_m2 (q + 1)).fn x1.1)
            ((K.obj_m1 (q + 1)).neg ((K.dh_m2 (q + 1)).fn x2.1)))
        = (K.obj_m1 (q + 1)).add
            ((K.obj_m1 (q + 1)).add ((K.obj_m1 (q + 1)).neg ((K.dh_m2 (q + 1)).fn x1.1))
              ((K.dh_m2 (q + 1)).fn x1.1))
            ((K.obj_m1 (q + 1)).add ((K.dh_m2 (q + 1)).fn x2.1)
              ((K.obj_m1 (q + 1)).neg ((K.dh_m2 (q + 1)).fn x2.1))) :=
          add_sub_add (K.obj_m1 (q + 1)) _ _ _ _
      _ = (K.obj_m1 (q + 1)).zero := by
          rw [neg_add_self, (K.obj_m1 (q + 1)).add_neg, (K.obj_m1 (q + 1)).add_zero]
  · rw [(K.obj_0 q).zero_add, (K.dh_m1 q).map_add, (K.dh_m1 q).map_add,
      (K.dh_m1 q).map_neg, (K.dh_m1 q).map_neg, K.dh_sq q z, neg_zero,
      (K.obj_0 q).add_zero, hw1, hw2]

private theorem d2_add (K : DoubleComplex3) (q : Nat)
    (x1 x2 x12 : Z2_m2 K q) (y1 y2 y12 : Zv0 K q)
    (hx : x12.1 = (K.obj_m2 (q + 1)).add x1.1 x2.1)
    (hy : y12.1 = (K.obj_0 q).add y1.1 y2.1)
    (h1 : D2Graph K q (e2_m2Mk K q x1) (e2_0Mk K q y1))
    (h2 : D2Graph K q (e2_m2Mk K q x2) (e2_0Mk K q y2)) :
    D2Graph K q (e2_m2Mk K q x12) (e2_0Mk K q y12) := by
  rcases h1 with ⟨x1', u1, w1, hx1, hy1, hsum1, hw1⟩
  rcases h2 with ⟨x2', u2, w2, hx2, hy2, hsum2, hw2⟩
  -- Build a lift for x1 + x2 from x1' + x2'
  have hx1_rel := e2_m2Rel_exact K q hx1
  have hx2_rel := e2_m2Rel_exact K q hx2
  let x12' : Z2_m2 K q := ⟨(K.obj_m2 (q + 1)).add x1'.1 x2'.1,
    by rw [(K.dv_m2 (q + 1)).map_add, x1'.2.1, x2'.2.1, (K.obj_m2 (q + 2)).add_zero],
    by
      rcases x1'.2.2 with ⟨t1, ht1⟩
      rcases x2'.2.2 with ⟨t2, ht2⟩
      exact ⟨(K.obj_m1 q).add t1 t2, by rw [(K.dh_m2 (q + 1)).map_add, (K.dv_m1 q).map_add, ht1, ht2]⟩⟩
  have hx12_eq : e2_m2Mk K q x12 = e2_m2Mk K q x12' := by
    apply Quot.sound
    rcases hx1_rel with ⟨z1, hz1⟩
    rcases hx2_rel with ⟨z2, hz2⟩
    refine ⟨(K.obj_m2 q).add z1 z2, ?_⟩
    rw [(K.dv_m2 q).map_add, hz1, hz2, hx, neg_add (K.obj_m2 (q + 1))]
    exact add_sub_add (K.obj_m2 (q + 1)) _ _ _ _
  have hsum12 : (K.obj_m1 (q + 1)).add ((K.dh_m2 (q + 1)).fn x12'.1)
      ((K.dv_m1 q).fn ((K.obj_m1 q).add u1 u2)) = (K.obj_m1 (q + 1)).zero := by
    rw [(K.dh_m2 (q + 1)).map_add, (K.dv_m1 q).map_add, add_sub_add (K.obj_m1 (q + 1)),
      hsum1, hsum2, (K.obj_m1 (q + 1)).add_zero]
  let w12 : Zv0 K q := ⟨(K.dh_m1 q).fn ((K.obj_m1 q).add u1 u2),
    dv0_of_dh_m1_lift K q x12'.1 ((K.obj_m1 q).add u1 u2) hsum12⟩
  have hy12_eq : e2_0Mk K q y12 = e2_0Mk K q w12 := by
    apply Quot.sound
    have hr1 := e2_0Rel_exact K q hy1
    have hr2 := e2_0Rel_exact K q hy2
    rcases hr1 with ⟨v1, p1, hv1, hp1, heq1⟩
    rcases hr2 with ⟨v2, p2, hv2, hp2, heq2⟩
    refine ⟨(K.obj_0 q).add v1 v2, (K.obj_m1 q).add p1 p2, inImDv0_add K q hv1 hv2, ?_, ?_⟩
    · rw [(K.dv_m1 q).map_add, hp1, hp2, (K.obj_m1 (q + 1)).add_zero]
    · rw [(K.dh_m1 q).map_add, ← add_sub_add (K.obj_0 q), heq1, heq2, hy]
      have hw12 : w12.1 = (K.obj_0 q).add w1.1 w2.1 := by
        show (K.dh_m1 q).fn ((K.obj_m1 q).add u1 u2) = (K.obj_0 q).add w1.1 w2.1
        rw [(K.dh_m1 q).map_add, hw1, hw2]
      rw [hw12, neg_add (K.obj_0 q)]
      exact add_sub_add (K.obj_0 q) _ _ _ _
  exact ⟨x12', (K.obj_m1 q).add u1 u2, w12, hx12_eq, hy12_eq, hsum12, rfl⟩

/-! ### Section 5: Part (3) & (4) — `E_∞^{0, 0} ≅ F^0` and `E_1^{0, 0} ↠ E_∞^{0, 0}` -/

private def embedCol0 (K : DoubleComplex3) (x : Zv0 K 0) : Z0Tot K :=
  ⟨⟨(K.obj_m2 2).zero, (K.obj_m1 1).zero, x.1⟩, by
    unfold totDiff totZero
    simp only [AbHom.map_zero, AbGroup.add_zero, x.2]⟩

private theorem e3_00Rel_iff_h0Rel (K : DoubleComplex3) (x y : Zv0 K 0) :
    e3_00Rel K x y ↔ h0Rel K (embedCol0 K x) (embedCol0 K y) := by
  constructor
  · rintro ⟨a, z, hz, hd2⟩
    rcases hd2 with ⟨x2, u, w, _, hzw, hsum, hw⟩
    have hrel := e2_0Rel_exact K 0 hzw
    rcases hrel with ⟨v0, p, hv0, hp, heq⟩
    change v0 = (K.obj_0 0).zero at hv0
    rw [hv0, (K.obj_0 0).zero_add, hz, hw] at heq
    -- heq : dh_m1(p) = (x - y) - dh_m1(u), so dh_m1(u + p) = x - y
    let ym1 : TotM1 K := ⟨x2.1, (K.obj_m1 0).add u p⟩
    refine ⟨ym1, ?_⟩
    unfold totDiffM1 totAdd totNeg embedCol0
    simp only [ym1]
    congr 1
    · rw [x2.2.1, neg_zero, (K.obj_m2 2).add_zero]
    · rw [(K.dv_m1 0).map_add, hp, (K.obj_m1 1).add_zero, hsum, neg_zero, (K.obj_m1 1).add_zero]
    · rw [(K.dh_m1 0).map_add, heq]
      calc (K.obj_0 0).add ((K.dh_m1 0).fn u)
            ((K.obj_0 0).add ((K.obj_0 0).add x.1 ((K.obj_0 0).neg y.1))
              ((K.obj_0 0).neg ((K.dh_m1 0).fn u)))
          = (K.obj_0 0).add ((K.obj_0 0).add x.1 ((K.obj_0 0).neg y.1))
              ((K.obj_0 0).add ((K.dh_m1 0).fn u) ((K.obj_0 0).neg ((K.dh_m1 0).fn u))) := by
            rw [(K.obj_0 0).add_comm ((K.dh_m1 0).fn u), (K.obj_0 0).add_assoc,
              (K.obj_0 0).add_comm ((K.obj_0 0).neg ((K.dh_m1 0).fn u))]
        _ = (K.obj_0 0).add x.1 ((K.obj_0 0).neg y.1) := by
            rw [(K.obj_0 0).add_neg, (K.obj_0 0).add_zero]
  · rintro ⟨ym1, hym1⟩
    have hm2 : (K.dv_m2 1).fn ym1.x_m2 = (K.obj_m2 2).zero := by
      have := congrArg TotElem.x_m2 hym1
      dsimp only [totDiffM1, totAdd, totNeg, embedCol0] at this
      rw [neg_zero, (K.obj_m2 2).add_zero] at this
      exact this
    have hm1 : (K.obj_m1 1).add ((K.dh_m2 1).fn ym1.x_m2) ((K.dv_m1 0).fn ym1.x_m1) =
        (K.obj_m1 1).zero := by
      have := congrArg TotElem.x_m1 hym1
      dsimp only [totDiffM1, totAdd, totNeg, embedCol0] at this
      rw [neg_zero, (K.obj_m1 1).add_zero] at this
      exact this
    have h0 : (K.dh_m1 0).fn ym1.x_m1 = (K.obj_0 0).add x.1 ((K.obj_0 0).neg y.1) := by
      have := congrArg TotElem.x_0 hym1
      exact this
    have hlift : (K.dh_m2 1).fn ym1.x_m2 = (K.dv_m1 0).fn ((K.obj_m1 0).neg ym1.x_m1) := by
      rw [(K.dv_m1 0).map_neg]
      have := neg_unique (K.obj_m1 1) (by rw [(K.obj_m1 1).add_comm]; exact hm1)
      exact this
    let x2 : Z2_m2 K 0 := ⟨ym1.x_m2, hm2, ⟨(K.obj_m1 0).neg ym1.x_m1, hlift⟩⟩
    let z : Zv0 K 0 := ⟨(K.obj_0 0).add x.1 ((K.obj_0 0).neg y.1), by
      rw [(K.dv_0 0).map_add, (K.dv_0 0).map_neg, x.2, y.2, neg_zero, (K.obj_0 1).add_zero]⟩
    exact ⟨e2_m2Mk K 0 x2, z, rfl, x2, ym1.x_m1, z, rfl, rfl, hm1, h0.symm⟩

private theorem e3_00Rel_exact (K : DoubleComplex3) {x y : Zv0 K 0}
    (h : e3_00Mk K x = e3_00Mk K y) : e3_00Rel K x y :=
  quot_exact_of_equiv
    (fun a => (e3_00Rel_iff_h0Rel K a a).mpr (h0Rel_refl K _))
    (fun hab => (e3_00Rel_iff_h0Rel K _ _).mpr (h0Rel_symm K ((e3_00Rel_iff_h0Rel K _ _).mp hab)))
    (fun h1 h2 => (e3_00Rel_iff_h0Rel K _ _).mpr
      (h0Rel_trans K ((e3_00Rel_iff_h0Rel K _ _).mp h1) ((e3_00Rel_iff_h0Rel K _ _).mp h2)))
    h

private theorem part_phi0 (K : DoubleComplex3) :
    ∃ (φ0 : E3_00 K → { c : H0Tot K // InF0 K c }),
      Function.Bijective φ0 ∧
      (∀ (x : Zv0 K 0) (u : Z0Tot K),
        u.1 = ⟨(K.obj_m2 2).zero, (K.obj_m1 1).zero, x.1⟩ →
        (φ0 (e3_00Mk K x)).1 = h0Mk K u) := by
  let f : Zv0 K 0 → { c : H0Tot K // InF0 K c } :=
    fun x => ⟨h0Mk K (embedCol0 K x), ⟨embedCol0 K x, rfl, rfl, rfl⟩⟩
  have hf : ∀ x y : Zv0 K 0, e3_00Rel K x y → f x = f y := by
    intro x y hxy
    apply Subtype.ext
    exact Quot.sound ((e3_00Rel_iff_h0Rel K x y).mp hxy)
  let φ0 : E3_00 K → { c : H0Tot K // InF0 K c } := Quot.lift f hf
  refine ⟨φ0, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        have hmk : h0Mk K (embedCol0 K x) = h0Mk K (embedCol0 K y) := congrArg Subtype.val hab
        exact Quot.sound ((e3_00Rel_iff_h0Rel K x y).mpr (h0Rel_exact K hmk))
  · rintro ⟨c, ⟨u, hc, hm2, hm1⟩⟩
    have hdv0 : (K.dv_0 0).fn u.1.x_0 = (K.obj_0 1).zero := by
      have := congrArg TotElem.x_0 u.2
      dsimp only [totDiff, totZero] at this
      rw [hm1, (K.dh_m1 1).map_zero, (K.obj_0 1).zero_add] at this
      exact this
    let x : Zv0 K 0 := ⟨u.1.x_0, hdv0⟩
    refine ⟨e3_00Mk K x, ?_⟩
    apply Subtype.ext
    have hu_eq : embedCol0 K x = u := by
      apply Subtype.ext
      cases u1 : u.1
      dsimp only [embedCol0, x]
      rw [u1] at hm2 hm1
      dsimp only at hm2 hm1
      rw [hm2, hm1, u1]
    show h0Mk K (embedCol0 K x) = c
    rw [hu_eq, hc]
  · intro x u hu
    have heq : embedCol0 K x = u := Subtype.ext hu.symm
    show h0Mk K (embedCol0 K x) = h0Mk K u
    rw [heq]

private theorem part_pi0 (K : DoubleComplex3) :
    ∃ (π0 : E1_00 K → E3_00 K),
      Function.Surjective π0 ∧ ∀ x : Zv0 K 0, π0 x = e3_00Mk K x := by
  refine ⟨e3_00Mk K, ?_, fun _ => rfl⟩
  intro a
  induction a using Quot.ind with
  | _ x => exact ⟨x, rfl⟩

/-! ### Section 6: Part (5) — `F^{-1} / F^0 ≅ E_2^{-1, 1} = E_∞^{-1, 1}` -/

private def projColM1 (K : DoubleComplex3) (u : Z0Fm1 K) : Z2_m11 K :=
  ⟨u.1.1.x_m1,
    by
      have h1 := congrArg TotElem.x_m1 u.1.2
      dsimp only [totDiff, totZero] at h1
      rw [u.2, (K.dh_m2 2).map_zero, (K.obj_m1 2).zero_add] at h1
      exact h1,
    by
      have h0 := congrArg TotElem.x_0 u.1.2
      dsimp only [totDiff, totZero] at h0
      refine ⟨(K.obj_0 0).neg u.1.1.x_0, ?_⟩
      rw [(K.dv_0 0).map_neg]
      exact neg_unique (K.obj_0 1) (by rw [(K.obj_0 1).add_comm]; exact h0)⟩

private theorem fm1ModF0Rel_iff_e2_m11Rel (K : DoubleComplex3) (u v : Z0Fm1 K) :
    fm1ModF0Rel K u v ↔ e2_m11Rel K (projColM1 K u) (projColM1 K v) := by
  constructor
  · rintro ⟨y, w0, _, hy⟩
    have hm2 : (K.dv_m2 1).fn y.x_m2 = (K.obj_m2 2).zero := by
      have := congrArg TotElem.x_m2 hy
      dsimp only [totDiffM1, totAdd, totNeg] at this
      rw [u.2, v.2, neg_zero, (K.obj_m2 2).add_zero, (K.obj_m2 2).add_zero] at this
      exact this
    have hm1 : (K.obj_m1 1).add ((K.dh_m2 1).fn y.x_m2) ((K.dv_m1 0).fn y.x_m1) =
        (K.obj_m1 1).add u.1.1.x_m1 ((K.obj_m1 1).neg v.1.1.x_m1) := by
      have := congrArg TotElem.x_m1 hy
      dsimp only [totDiffM1, totAdd, totNeg] at this
      rw [(K.obj_m1 1).add_zero] at this
      exact this
    exact ⟨y.x_m1, y.x_m2, hm2, by rw [(K.obj_m1 1).add_comm]; exact hm1⟩
  · rintro ⟨z, w, hw, heq⟩
    dsimp only [projColM1] at heq
    let y : TotM1 K := ⟨w, z⟩
    let diff0 := (K.obj_0 0).add u.1.1.x_0 ((K.obj_0 0).neg v.1.1.x_0)
    let w0 := (K.obj_0 0).add diff0 ((K.obj_0 0).neg ((K.dh_m1 0).fn z))
    have hdv_w0 : (K.dv_0 0).fn w0 = (K.obj_0 1).zero := by
      have hu0 : (K.obj_0 1).add ((K.dh_m1 1).fn u.1.1.x_m1) ((K.dv_0 0).fn u.1.1.x_0) =
          (K.obj_0 1).zero := congrArg TotElem.x_0 u.1.2
      have hv0 : (K.obj_0 1).add ((K.dh_m1 1).fn v.1.1.x_m1) ((K.dv_0 0).fn v.1.1.x_0) =
          (K.obj_0 1).zero := congrArg TotElem.x_0 v.1.2
      have hdv_diff : (K.dv_0 0).fn diff0 =
          (K.obj_0 1).neg ((K.dh_m1 1).fn ((K.obj_m1 1).add u.1.1.x_m1 ((K.obj_m1 1).neg v.1.1.x_m1))) := by
        apply neg_unique (K.obj_0 1)
        rw [(K.dh_m1 1).map_add, (K.dh_m1 1).map_neg, (K.dv_0 0).map_add, (K.dv_0 0).map_neg,
          add_sub_add (K.obj_0 1), hu0, ← neg_add (K.obj_0 1), hv0, neg_zero, (K.obj_0 1).add_zero]
      have hdv_dhz : (K.dv_0 0).fn ((K.dh_m1 0).fn z) =
          (K.obj_0 1).neg ((K.dh_m1 1).fn ((K.dv_m1 0).fn z)) :=
        neg_unique (K.obj_0 1) (K.anticomm_m1 0 z)
      rw [(K.dv_0 0).map_add, (K.dv_0 0).map_neg, hdv_diff, hdv_dhz, neg_neg, ← heq,
        (K.dh_m1 1).map_add, K.dh_sq 1 w, (K.obj_0 1).add_zero, neg_add_self]
    refine ⟨y, w0, hdv_w0, ?_⟩
    unfold totDiffM1 totAdd totNeg
    simp only [y]
    congr 1
    · rw [hw, u.2, v.2, neg_zero, (K.obj_m2 2).add_zero, (K.obj_m2 2).add_zero]
    · rw [(K.obj_m1 1).add_comm, heq, (K.obj_m1 1).add_zero]
    · simp only [w0, diff0]
      rw [neg_add (K.obj_0 0), neg_neg, ← (K.obj_0 0).add_assoc, (K.obj_0 0).add_neg,
        (K.obj_0 0).zero_add]

private theorem part_phim1 (K : DoubleComplex3) :
    ∃ (φm1 : Fm1ModF0 K → E2_m11 K),
      Function.Bijective φm1 ∧
      (∀ (u : Z0Fm1 K) (x : Z2_m11 K),
        x.1 = u.1.1.x_m1 → φm1 (fm1ModF0Mk K u) = e2_m11Mk K x) := by
  let f : Z0Fm1 K → E2_m11 K := fun u => e2_m11Mk K (projColM1 K u)
  have hf : ∀ u v : Z0Fm1 K, fm1ModF0Rel K u v → f u = f v := by
    intro u v huv
    exact Quot.sound ((fm1ModF0Rel_iff_e2_m11Rel K u v).mp huv)
  let φm1 : Fm1ModF0 K → E2_m11 K := Quot.lift f hf
  refine ⟨φm1, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    induction a using Quot.ind with
    | _ u =>
      induction b using Quot.ind with
      | _ v =>
        exact Quot.sound ((fm1ModF0Rel_iff_e2_m11Rel K u v).mpr (e2_m11Rel_exact K hab))
  · intro b
    induction b using Quot.ind with
    | _ x =>
      rcases x.2.2 with ⟨w0, hw0⟩
      let u0 : TotElem K 0 := ⟨(K.obj_m2 2).zero, x.1, (K.obj_0 0).neg w0⟩
      have hu0 : totDiff K 0 u0 = totZero K 1 := by
        unfold totDiff totZero u0
        congr 1
        · exact (K.dv_m2 2).map_zero
        · rw [(K.dh_m2 2).map_zero, (K.obj_m1 2).zero_add, x.2.1]
        · rw [(K.dv_0 0).map_neg, hw0, (K.obj_0 1).add_neg]
      let u : Z0Fm1 K := ⟨⟨u0, hu0⟩, rfl⟩
      refine ⟨fm1ModF0Mk K u, ?_⟩
      show e2_m11Mk K (projColM1 K u) = e2_m11Mk K x
      have hx : projColM1 K u = x := Subtype.ext rfl
      rw [hx]
  · intro u x hx
    show e2_m11Mk K (projColM1 K u) = e2_m11Mk K x
    have heq : projColM1 K u = x := Subtype.ext hx.symm
    rw [heq]

/-! ### Section 7: Part (6) — `H^0(Tot(K)) / F^{-1} ≅ ker(d_2^{-2, 2}) = E_∞^{-2, 2}` -/

private def projColM2 (K : DoubleComplex3) (u : Z0Tot K) : Z2_m2 K 1 :=
  ⟨u.1.x_m2,
    congrArg TotElem.x_m2 u.2,
    by
      have h1 : (K.obj_m1 2).add ((K.dh_m2 2).fn u.1.x_m2) ((K.dv_m1 1).fn u.1.x_m1) =
          (K.obj_m1 2).zero := congrArg TotElem.x_m1 u.2
      refine ⟨(K.obj_m1 1).neg u.1.x_m1, ?_⟩
      rw [(K.dv_m1 1).map_neg]
      exact neg_unique (K.obj_m1 2) (by rw [(K.obj_m1 2).add_comm]; exact h1)⟩

private theorem projColM2_in_kerD2 (K : DoubleComplex3) (u : Z0Tot K) :
    D2Graph K 1 (e2_m2Mk K 1 (projColM2 K u)) (e2_0Zero K 1) := by
  have h1 : (K.obj_m1 2).add ((K.dh_m2 2).fn u.1.x_m2) ((K.dv_m1 1).fn u.1.x_m1) =
      (K.obj_m1 2).zero := congrArg TotElem.x_m1 u.2
  have h0 : (K.obj_0 1).add ((K.dh_m1 1).fn u.1.x_m1) ((K.dv_0 0).fn u.1.x_0) =
      (K.obj_0 1).zero := congrArg TotElem.x_0 u.2
  let w : Zv0 K 1 := ⟨(K.dh_m1 1).fn u.1.x_m1, dv0_of_dh_m1_lift K 1 u.1.x_m2 u.1.x_m1 h1⟩
  have heq_zero : e2_0Zero K 1 = e2_0Mk K 1 w := by
    apply Quot.sound
    refine ⟨(K.dv_0 0).fn u.1.x_0, (K.obj_m1 1).zero, ⟨u.1.x_0, rfl⟩, (K.dv_m1 1).map_zero, ?_⟩
    rw [(K.dh_m1 1).map_zero, (K.obj_0 1).add_zero, (K.obj_0 1).zero_add]
    exact neg_unique (K.obj_0 1) h0
  exact ⟨projColM2 K u, u.1.x_m1, w, rfl, heq_zero, h1, rfl⟩

private theorem h0ModFm1Rel_iff_e2_m2Rel (K : DoubleComplex3) (u v : Z0Tot K) :
    h0ModFm1Rel K u v ↔ e2_m2Rel K 1 (projColM2 K u) (projColM2 K v) := by
  constructor
  · rintro ⟨y, w, hy⟩
    have hm2 := congrArg TotElem.x_m2 hy
    dsimp only [totDiffM1, totAdd, totNeg] at hm2
    rw [w.2, neg_zero, (K.obj_m2 2).add_zero] at hm2
    exact ⟨y.x_m2, hm2⟩
  · rintro ⟨z, hz⟩
    dsimp only [projColM2] at hz
    let y : TotM1 K := ⟨z, (K.obj_m1 0).zero⟩
    let w1 : TotElem K 0 := totAdd (totAdd u.1 (totNeg v.1)) (totNeg (totDiffM1 K y))
    have hw1_cocyc : totDiff K 0 w1 = totZero K 1 := by
      unfold w1
      rw [totDiff_add, totDiff_add, totDiff_neg, totDiff_neg, u.2, v.2, totDiff_sq_m1]
      unfold totAdd totNeg totZero
      simp only [neg_zero, AbGroup.add_zero]
    have hw1_m2 : w1.x_m2 = (K.obj_m2 2).zero := by
      dsimp only [w1, totAdd, totNeg, totDiffM1, y]
      rw [hz, (K.obj_m2 2).add_neg]
    let w : Z0Fm1 K := ⟨⟨w1, hw1_cocyc⟩, hw1_m2⟩
    refine ⟨y, w, ?_⟩
    show totDiffM1 K y = totAdd (totAdd u.1 (totNeg v.1)) (totNeg w1)
    unfold w1
    rw [totNeg_add, totNeg_neg, ← totAdd_assoc, totAdd_neg_self]
    unfold totAdd totZero
    simp only [AbGroup.zero_add]

private theorem part_phim2 (K : DoubleComplex3) :
    ∃ (φm2 : H0ModFm1 K → E3_m22 K),
      Function.Bijective φm2 ∧
      (∀ (u : Z0Tot K) (x : Z2_m2 K 1),
        x.1 = u.1.x_m2 → (φm2 (h0ModFm1Mk K u)).1 = e2_m2Mk K 1 x) := by
  let f : Z0Tot K → E3_m22 K :=
    fun u => ⟨e2_m2Mk K 1 (projColM2 K u), projColM2_in_kerD2 K u⟩
  have hf : ∀ u v : Z0Tot K, h0ModFm1Rel K u v → f u = f v := by
    intro u v huv
    apply Subtype.ext
    exact Quot.sound ((h0ModFm1Rel_iff_e2_m2Rel K u v).mp huv)
  let φm2 : H0ModFm1 K → E3_m22 K := Quot.lift f hf
  refine ⟨φm2, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    induction a using Quot.ind with
    | _ u =>
      induction b using Quot.ind with
      | _ v =>
        have hm2 : e2_m2Mk K 1 (projColM2 K u) = e2_m2Mk K 1 (projColM2 K v) :=
          congrArg Subtype.val hab
        exact Quot.sound ((h0ModFm1Rel_iff_e2_m2Rel K u v).mpr (e2_m2Rel_exact K 1 hm2))
  · rintro ⟨a, ha⟩
    rcases ha with ⟨x, u1, w, hax, hzero, hsum, hw⟩
    have hrel := e2_0Rel_exact K 1 hzero
    rcases hrel with ⟨v0, p, hv0, hp, heq⟩
    rcases hv0 with ⟨x0, hx0⟩
    rw [(K.obj_0 1).zero_add, ← hx0, hw] at heq
    -- heq : dv_0(x0) + dh_m1(p) = -dh_m1(u1), so dh_m1(u1 + p) + dv_0(x0) = 0!
    let xm1 := (K.obj_m1 1).add u1 p
    have hcocyc : totDiff K 0 ⟨x.1, xm1, x0⟩ = totZero K 1 := by
      unfold totDiff totZero
      congr 1
      · exact x.2.1
      · simp only [xm1]
        rw [(K.dv_m1 1).map_add, hp, (K.obj_m1 2).add_zero, hsum]
      · simp only [xm1]
        rw [(K.dh_m1 1).map_add, (K.obj_0 1).add_assoc,
          (K.obj_0 1).add_comm ((K.dh_m1 1).fn p), heq, (K.obj_0 1).add_neg]
    let u : Z0Tot K := ⟨⟨x.1, xm1, x0⟩, hcocyc⟩
    refine ⟨h0ModFm1Mk K u, ?_⟩
    apply Subtype.ext
    show e2_m2Mk K 1 (projColM2 K u) = a
    have hx_eq : projColM2 K u = x := Subtype.ext rfl
    rw [hx_eq, hax]
  · intro u x hx
    show e2_m2Mk K 1 (projColM2 K u) = e2_m2Mk K 1 x
    have heq : projColM2 K u = x := Subtype.ext hx.symm
    rw [heq]

/-! ### Section 8: Parts (7) & (8) — Beilinson Acyclicity Consequences -/

private theorem part_acyclic_m1 (K : DoubleComplex3) (hacyc : IsAcyclicM1 K)
    (a : E2_m2 K 0) (hd2 : D2Graph K 0 a (e2_0Zero K 0)) : a = e2_m2Zero K 0 := by
  rcases hd2 with ⟨x, u, w, hax, hzero, hsum, hw⟩
  have hrel := e2_0Rel_exact K 0 hzero
  rcases hrel with ⟨v0, p, hv0, hp, heq⟩
  change v0 = (K.obj_0 0).zero at hv0
  rw [hv0, (K.obj_0 0).zero_add, (K.obj_0 0).zero_add, hw] at heq
  -- heq : dh_m1(p) = -dh_m1(u), so dh_m1(u + p) = 0
  let tm1 : TotM1 K := ⟨x.1, (K.obj_m1 0).add u p⟩
  have htm1 : totDiffM1 K tm1 = totZero K 0 := by
    unfold totDiffM1 totZero
    simp only [tm1]
    congr 1
    · exact x.2.1
    · rw [(K.dv_m1 0).map_add, hp, (K.obj_m1 1).add_zero, hsum]
    · rw [(K.dh_m1 0).map_add, heq, (K.obj_0 0).add_neg]
  rcases hacyc tm1 htm1 with ⟨y, hy⟩
  have hym2 : (K.dv_m2 0).fn y = x.1 := congrArg TotM1.x_m2 hy
  rw [hax]
  apply Quot.sound
  refine ⟨y, ?_⟩
  rw [hym2, neg_zero, (K.obj_m2 1).add_zero]

private theorem part_acyclic_1 (K : DoubleComplex3) (hacyc : IsAcyclic1 K)
    (b : E2_0 K 1) : ∃ a : E2_m2 K 1, D2Graph K 1 a b := by
  induction b using Quot.ind with
  | _ w =>
    let t1 : TotElem K 1 := ⟨(K.obj_m2 3).zero, (K.obj_m1 2).zero, w.1⟩
    have ht1 : totDiff K 1 t1 = totZero K 2 := by
      unfold totDiff totZero t1
      simp only [AbHom.map_zero, AbGroup.add_zero, w.2]
    rcases hacyc t1 ht1 with ⟨y, hy⟩
    have hm2 : (K.dv_m2 2).fn y.x_m2 = (K.obj_m2 3).zero := congrArg TotElem.x_m2 hy
    have hm1 : (K.obj_m1 2).add ((K.dh_m2 2).fn y.x_m2) ((K.dv_m1 1).fn y.x_m1) =
        (K.obj_m1 2).zero := congrArg TotElem.x_m1 hy
    have h0 : (K.obj_0 1).add ((K.dh_m1 1).fn y.x_m1) ((K.dv_0 0).fn y.x_0) = w.1 :=
      congrArg TotElem.x_0 hy
    have hlift : (K.dh_m2 2).fn y.x_m2 = (K.dv_m1 1).fn ((K.obj_m1 1).neg y.x_m1) := by
      rw [(K.dv_m1 1).map_neg]
      exact neg_unique (K.obj_m1 2) (by rw [(K.obj_m1 2).add_comm]; exact hm1)
    let x : Z2_m2 K 1 := ⟨y.x_m2, hm2, ⟨(K.obj_m1 1).neg y.x_m1, hlift⟩⟩
    let w' : Zv0 K 1 := ⟨(K.dh_m1 1).fn y.x_m1, dv0_of_dh_m1_lift K 1 y.x_m2 y.x_m1 hm1⟩
    have hbw : e2_0Mk K 1 w = e2_0Mk K 1 w' := by
      apply Quot.sound
      refine ⟨(K.dv_0 0).fn y.x_0, (K.obj_m1 1).zero, ⟨y.x_0, rfl⟩, (K.dv_m1 1).map_zero, ?_⟩
      rw [(K.dh_m1 1).map_zero, (K.obj_0 1).add_zero]
      show (K.dv_0 0).fn y.x_0 = (K.obj_0 1).add w.1 ((K.obj_0 1).neg ((K.dh_m1 1).fn y.x_m1))
      rw [← h0, (K.obj_0 1).add_comm ((K.dh_m1 1).fn y.x_m1), (K.obj_0 1).add_assoc,
        (K.obj_0 1).add_neg, (K.obj_0 1).add_zero]
    exact ⟨e2_m2Mk K 1 x, x, y.x_m1, w', rfl, hbw, hm1, rfl⟩

/-! ### Section 9: Part IV — Concrete Strict 3-Step Example with Nontrivial `d_2` -/

private abbrev abUnit : AbGroup where
  A := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

private abbrev abInt : AbGroup where
  A := Int
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  add_assoc := fun x y z => by omega
  zero_add := fun x => by omega
  add_zero := fun x => by omega
  add_neg := fun x => by omega
  add_comm := fun x y => by omega

private abbrev abInt2 : AbGroup where
  A := Int × Int
  zero := (0, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  add_assoc := fun x y z => Prod.ext (by omega) (by omega)
  zero_add := fun x => Prod.ext (by omega) (by omega)
  add_zero := fun x => Prod.ext (by omega) (by omega)
  add_neg := fun x => Prod.ext (by omega) (by omega)
  add_comm := fun x y => Prod.ext (by omega) (by omega)

private abbrev zeroHom (G H : AbGroup) : AbHom G H where
  fn := fun _ => H.zero
  map_zero := rfl
  map_add := fun _ _ => (H.add_zero H.zero).symm
  map_neg := fun _ => (neg_zero H).symm

private abbrev inlHom : AbHom abInt abInt2 where
  fn := fun a => (a, 0)
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

private abbrev negInlHom : AbHom abInt abInt2 where
  fn := fun a => (-a, 0)
  map_zero := rfl
  map_add := fun _ _ => Prod.ext Int.neg_add rfl
  map_neg := fun _ => rfl

private abbrev exDC : DoubleComplex3 where
  obj_m2
    | 1 => abInt
    | 2 => abInt
    | _ => abUnit
  obj_m1
    | 0 => abInt
    | 1 => abInt2
    | _ => abUnit
  obj_0
    | 0 => abInt2
    | _ => abUnit
  dv_m2 := fun _ => zeroHom _ _
  dv_m1
    | 0 => negInlHom
    | _ + 1 => zeroHom _ _
  dv_0 := fun _ => zeroHom _ _
  dh_m2
    | 1 => inlHom
    | 0 => zeroHom _ _
    | _ + 2 => zeroHom _ _
  dh_m1
    | 0 => inlHom
    | _ + 1 => zeroHom _ _
  dv_m2_sq := fun _ _ => rfl
  dv_m1_sq := fun q _ => by cases q <;> rfl
  dv_0_sq := fun _ _ => rfl
  dh_sq := fun q _ => by
    match q with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  anticomm_m2 := fun q _ => by
    match q with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  anticomm_m1 := fun q _ => by
    match q with
    | 0 => rfl
    | _ + 1 => rfl

private theorem exDC_acyclicM1 : IsAcyclicM1 exDC := by
  intro u hu
  cases u with
  | mk xm2 xm1 =>
    let a : Int := xm2
    let b : Int := xm1
    have hm1 : (a + -b, (0 : Int) + 0) = ((0 : Int), (0 : Int)) := congrArg TotElem.x_m1 hu
    have h0 : (b, (0 : Int)) = ((0 : Int), (0 : Int)) := congrArg TotElem.x_0 hu
    have hb : b = 0 := congrArg Prod.fst h0
    have ha : a = 0 := by
      have hfst : a + -b = 0 := congrArg Prod.fst hm1
      omega
    refine ⟨(), ?_⟩
    change @TotM1.mk exDC (0 : Int) (0 : Int) = @TotM1.mk exDC a b
    rw [ha, hb]

private theorem exDC_acyclic1 : IsAcyclic1 exDC := by
  intro u _
  refine ⟨totZero exDC 0, ?_⟩
  cases u with
  | mk a b c =>
    cases a; cases b; cases c
    rfl

private theorem exDC_strict_filtration_and_d2 :
    (∃ c0 : H0Tot exDC, InF0 exDC c0 ∧ ¬ InF1 exDC c0) ∧
    (∃ cm1 : H0Tot exDC, InFm1 exDC cm1 ∧ ¬ InF0 exDC cm1) ∧
    (∃ cm2 : H0Tot exDC, InFm2 exDC cm2 ∧ ¬ InFm1 exDC cm2) ∧
    (∃ (a : E2_m2 exDC 0) (b : E2_0 exDC 0), D2Graph exDC 0 a b ∧ b ≠ e2_0Zero exDC 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let u0 : Z0Tot exDC := ⟨⟨(0 : Int), ((0 : Int), (0 : Int)), ((0 : Int), (1 : Int))⟩, rfl⟩
    refine ⟨h0Mk exDC u0, ⟨u0, rfl, rfl, rfl⟩, ?_⟩
    intro h
    rcases h0Rel_exact exDC h with ⟨y, hy⟩
    have h0 : (0 : Int) = (1 : Int) + -(0 : Int) := congrArg (fun t => (t.x_0 : Int × Int).2) hy
    omega
  · let um1 : Z0Tot exDC := ⟨⟨(0 : Int), ((0 : Int), (1 : Int)), ((0 : Int), (0 : Int))⟩, rfl⟩
    refine ⟨h0Mk exDC um1, ⟨um1, rfl, rfl⟩, ?_⟩
    rintro ⟨v, hv, _, hvm1⟩
    rcases h0Rel_exact exDC hv with ⟨y, hy⟩
    let v1 : Int × Int := v.1.x_m1
    have hm1 : (0 : Int) + 0 = (1 : Int) + -v1.2 :=
      congrArg (fun t => (t.x_m1 : Int × Int).2) hy
    have hv2 : v1.2 = 0 := congrArg Prod.snd hvm1
    rw [hv2] at hm1
    omega
  · let um2 : Z0Tot exDC := ⟨⟨(1 : Int), ((0 : Int), (0 : Int)), ((0 : Int), (0 : Int))⟩, rfl⟩
    refine ⟨h0Mk exDC um2, trivial, ?_⟩
    rintro ⟨v, hv, hvm2⟩
    rcases h0Rel_exact exDC hv with ⟨y, hy⟩
    let v2 : Int := v.1.x_m2
    have hm2 : (0 : Int) = (1 : Int) + -v2 := congrArg TotElem.x_m2 hy
    have hvm2' : v2 = 0 := hvm2
    rw [hvm2'] at hm2
    omega
  · let x : Z2_m2 exDC 0 := ⟨(1 : Int), rfl, ⟨(-1 : Int), Prod.ext (Int.neg_neg 1).symm rfl⟩⟩
    let w : Zv0 exDC 0 := ⟨((1 : Int), (0 : Int)), rfl⟩
    refine ⟨e2_m2Mk exDC 0 x, e2_0Mk exDC 0 w, ?_, ?_⟩
    · refine ⟨x, (1 : Int), w, rfl, rfl, ?_, rfl⟩
      exact Prod.ext (Int.add_right_neg 1) rfl
    · intro heq
      rcases e2_0Rel_exact exDC 0 heq with ⟨v0, p, hv0, hp, hsum⟩
      let v0' : Int × Int := v0
      let p' : Int := p
      have hv0_eq : v0' = ((0 : Int), (0 : Int)) := hv0
      have hp0 : p' = 0 := by
        have h1 : -p' = (0 : Int) := congrArg Prod.fst hp
        omega
      have h1 : v0'.1 + p' = (1 : Int) + -(0 : Int) := congrArg Prod.fst hsum
      rw [hv0_eq, hp0] at h1
      dsimp only at h1
      omega

end OMA.P_mo_509294

theorem OMA.solution : type_of% @OMA.S_mo_509294.main := by
  refine ⟨?_, ?_⟩
  · intro K
    exact ⟨
      (OMA.P_mo_509294.filtration_inclusions K).1,
      (OMA.P_mo_509294.filtration_inclusions K).2.1,
      (OMA.P_mo_509294.filtration_inclusions K).2.2,
      fun q => ⟨
        OMA.P_mo_509294.d2_total K q,
        OMA.P_mo_509294.d2_unique K q,
        OMA.P_mo_509294.d2_add K q⟩,
      OMA.P_mo_509294.part_phi0 K,
      OMA.P_mo_509294.part_pi0 K,
      OMA.P_mo_509294.part_phim1 K,
      OMA.P_mo_509294.part_phim2 K,
      OMA.P_mo_509294.part_acyclic_m1 K,
      OMA.P_mo_509294.part_acyclic_1 K⟩
  · exact ⟨
      OMA.P_mo_509294.exDC,
      OMA.P_mo_509294.exDC_acyclicM1,
      OMA.P_mo_509294.exDC_acyclic1,
      OMA.P_mo_509294.exDC_strict_filtration_and_d2.1,
      OMA.P_mo_509294.exDC_strict_filtration_and_d2.2.1,
      OMA.P_mo_509294.exDC_strict_filtration_and_d2.2.2.1,
      OMA.P_mo_509294.exDC_strict_filtration_and_d2.2.2.2⟩
