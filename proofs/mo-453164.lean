import OMAStatements.S_mo_453164

namespace OMA.Proof_mo_453164

open OMA.S_mo_453164

-- ============================================================================
-- Section 1: Basic Abelian Group & Homomorphism Lemmas
-- ============================================================================

private theorem ab_zero_add (G : AbGrp) (x : G.A) : G.add G.zero x = x := by
  rw [G.add_comm, G.add_zero]

private theorem ab_neg_add (G : AbGrp) (x : G.A) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_add_neg_cancel_right (G : AbGrp) (x y : G.A) :
    G.add (G.add x y) (G.neg y) = x := by
  rw [G.add_assoc, G.add_neg, G.add_zero]

private theorem ab_neg_add_cancel_left (G : AbGrp) (x y : G.A) :
    G.add (G.neg x) (G.add x y) = y := by
  rw [← G.add_assoc, ab_neg_add, ab_zero_add]

private theorem ab_neg_unique (G : AbGrp) (x y : G.A) (h : G.add x y = G.zero) :
    y = G.neg x := by
  have h1 := congrArg (G.add (G.neg x)) h
  rw [ab_neg_add_cancel_left, G.add_zero] at h1
  exact h1

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero :=
  (ab_neg_unique G G.zero G.zero (G.add_zero G.zero)).symm

private theorem ab_neg_neg (G : AbGrp) (x : G.A) : G.neg (G.neg x) = x :=
  (ab_neg_unique G (G.neg x) x (ab_neg_add G x)).symm

private theorem ab_neg_add_distr (G : AbGrp) (x y : G.A) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply ab_neg_unique
  calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
      = G.add x (G.add y (G.add (G.neg y) (G.neg x))) := by
          rw [G.add_assoc, G.add_comm (G.neg x) (G.neg y)]
    _ = G.add x (G.add (G.add y (G.neg y)) (G.neg x)) := by
          rw [G.add_assoc]
    _ = G.add x (G.neg x) := by
          rw [G.add_neg, ab_zero_add]
    _ = G.zero := G.add_neg x

private theorem ab_sub_eq_zero_iff (G : AbGrp) (x y : G.A) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => G.add z y) h
    simp only [ab_zero_add] at h1
    rw [G.add_assoc, ab_neg_add, G.add_zero] at h1
    exact h1
  · intro h
    subst h
    exact G.add_neg x

private theorem ab_sub_add_sub (G : AbGrp) (x y z : G.A) :
    G.add (G.add x (G.neg y)) (G.add y (G.neg z)) = G.add x (G.neg z) := by
  rw [G.add_assoc, ← G.add_assoc (G.neg y), ab_neg_add, ab_zero_add]

private theorem ab_neg_sub (G : AbGrp) (x y : G.A) :
    G.neg (G.add x (G.neg y)) = G.add y (G.neg x) := by
  rw [ab_neg_add_distr, ab_neg_neg, G.add_comm]

private theorem abHom_map_neg {G H : AbGrp} (f : AbHom G H) (x : G.A) :
    f.fn (G.neg x) = H.neg (f.fn x) := by
  apply ab_neg_unique
  rw [← f.map_add, G.add_neg, f.map_zero]

private theorem abHom_map_sub {G H : AbGrp} (f : AbHom G H) (x y : G.A) :
    f.fn (G.add x (G.neg y)) = H.add (f.fn x) (H.neg (f.fn y)) := by
  rw [f.map_add, abHom_map_neg]

private theorem abEqCast_refl (G : AbGrp) (x : G.A) :
    (abEqCast (rfl : G = G)).fn x = x := rfl

private theorem abEqCast_trans {G H K : AbGrp} (h1 : G = H) (h2 : H = K) (x : G.A) :
    (abEqCast h2).fn ((abEqCast h1).fn x) = (abEqCast (h1.trans h2)).fn x := by
  subst h1; subst h2; rfl

private theorem abEqCast_symm_left {G H : AbGrp} (h : G = H) (x : G.A) :
    (abEqCast h.symm).fn ((abEqCast h).fn x) = x := by
  subst h; rfl

private theorem abEqCast_symm_right {G H : AbGrp} (h : G = H) (y : H.A) :
    (abEqCast h).fn ((abEqCast h.symm).fn y) = y := by
  subst h; rfl

private theorem abEqCast_inj {G H : AbGrp} (h : G = H) {x y : G.A}
    (hxy : (abEqCast h).fn x = (abEqCast h).fn y) : x = y := by
  subst h; exact hxy

private theorem abEqCast_eq_zero_iff {G H : AbGrp} (h : G = H) (x : G.A) :
    (abEqCast h).fn x = H.zero ↔ x = G.zero := by
  subst h; rfl

private theorem abHom_eq_zero_of_exact {G H K : AbGrp} {f : AbHom G H} {g : AbHom H K}
    (hex : IsExact f g) (x : G.A) : g.fn (f.fn x) = K.zero :=
  (hex (f.fn x)).mpr ⟨x, rfl⟩

private theorem abHom_inj_of_exact_zero {G H K : AbGrp} {f : AbHom G H} {g : AbHom H K}
    (hex : IsExact f g) (hG : ∀ x : G.A, x = G.zero) : Function.Injective g.fn := by
  intro y1 y2 hy
  have hsub : g.fn (H.add y1 (H.neg y2)) = K.zero := by
    rw [abHom_map_sub, hy, K.add_neg]
  rcases (hex _).mp hsub with ⟨x, hx⟩
  rw [hG x, f.map_zero] at hx
  exact (ab_sub_eq_zero_iff H y1 y2).mp hx.symm

-- ============================================================================
-- Section 2: Coordinate Arithmetic & Iterated i-Map Bridge Lemmas
-- ============================================================================

private theorem iterPQ_fst (p q : Int) : ∀ m : Nat, (iterPQ p q m).1 = p + m
  | 0 => (Int.add_zero p).symm
  | m + 1 => by
      simp only [iterPQ, iterPQ_fst p q m]
      omega

private theorem iterPQ_snd (p q : Int) : ∀ m : Nat, (iterPQ p q m).2 = q - m
  | 0 => (Int.sub_zero q).symm
  | m + 1 => by
      simp only [iterPQ, iterPQ_snd p q m]
      omega

private theorem iterPQDown_fst (p q : Int) : ∀ m : Nat, (iterPQDown p q m).1 = p - m
  | 0 => (Int.sub_zero p).symm
  | m + 1 => by
      simp only [iterPQDown, iterPQDown_fst p q m]
      omega

private theorem iterPQDown_snd (p q : Int) : ∀ m : Nat, (iterPQDown p q m).2 = q + m
  | 0 => (Int.add_zero q).symm
  | m + 1 => by
      simp only [iterPQDown, iterPQDown_snd p q m]
      omega

private theorem i_cast (C : ExactCouple) {p1 q1 p2 q2 : Int}
    (hp : p1 = p2) (hq : q1 = q2) (y : (C.D (p1 + 1) (q1 - 1)).A) :
    (abEqCast (congr (congrArg C.D hp) hq)).fn ((C.i p1 q1).fn y) =
      (C.i p2 q2).fn ((abEqCast (congr (congrArg C.D (congrArg (· + 1) hp)) (congrArg (· - 1) hq))).fn y) := by
  subst hp; subst hq; rfl

private theorem iDown_eq_i_cast (C : ExactCouple) (p q : Int)
    (y : (C.D (p + 1) (q - 1)).A)
    (h : C.D ((p + 1) - 1) ((q - 1) + 1) = C.D p q) :
    (abEqCast h).fn ((C.iDown (p + 1) (q - 1)).fn y) = (C.i p q).fn y := by
  have h1 : (p + 1) - 1 = p := Int.add_sub_cancel p 1
  have h2 : (q - 1) + 1 = q := Int.sub_add_cancel q 1
  unfold ExactCouple.iDown abComp
  dsimp only
  rw [i_cast C h1 h2, abEqCast_trans, abEqCast_refl]

private theorem iDown_step_cast (C : ExactCouple) {p1 q1 p2 q2 : Int}
    (hp : p1 = p2) (hq : q1 = q2) (y : (C.D p1 q1).A) :
    (abEqCast (congr (congrArg C.D (congrArg (· - 1) hp)) (congrArg (· + 1) hq))).fn
      ((C.iDown p1 q1).fn y) =
    (C.iDown p2 q2).fn ((abEqCast (congr (congrArg C.D hp) hq)).fn y) := by
  subst hp; subst hq; rfl

private theorem iterIDown_cast (C : ExactCouple) {p1 q1 p2 q2 : Int}
    (hp : p1 = p2) (hq : q1 = q2) (m : Nat) (y : (C.D p1 q1).A) :
    (abEqCast (congr (congrArg C.D (congrArg (fun a => (iterPQDown a q1 m).1) hp |>.trans
      (congrArg (fun b => (iterPQDown p2 b m).1) hq)))
      (congrArg (fun a => (iterPQDown a q1 m).2) hp |>.trans
      (congrArg (fun b => (iterPQDown p2 b m).2) hq)))).fn
      ((iterIDown C p1 q1 m).fn y) =
    (iterIDown C p2 q2 m).fn ((abEqCast (congr (congrArg C.D hp) hq)).fn y) := by
  subst hp; subst hq; rfl

private theorem iterIDown_succ_left (C : ExactCouple) (p q : Int) :
    ∀ (m : Nat) (y : (C.D p q).A)
      (h : C.D (iterPQDown (p - 1) (q + 1) m).1 (iterPQDown (p - 1) (q + 1) m).2 =
           C.D (iterPQDown p q (m + 1)).1 (iterPQDown p q (m + 1)).2),
      (abEqCast h).fn ((iterIDown C (p - 1) (q + 1) m).fn ((C.iDown p q).fn y)) =
        (iterIDown C p q (m + 1)).fn y
  | 0, y, h => by
      simp only [iterIDown, abId, abComp]
      rfl
  | m + 1, y, h => by
      have hp : (iterPQDown (p - 1) (q + 1) m).1 = (iterPQDown p q (m + 1)).1 := by
        rw [iterPQDown_fst, iterPQDown_fst]; omega
      have hq : (iterPQDown (p - 1) (q + 1) m).2 = (iterPQDown p q (m + 1)).2 := by
        rw [iterPQDown_snd, iterPQDown_snd]; omega
      have h_mid : C.D (iterPQDown (p - 1) (q + 1) m).1 (iterPQDown (p - 1) (q + 1) m).2 =
                   C.D (iterPQDown p q (m + 1)).1 (iterPQDown p q (m + 1)).2 :=
        congr (congrArg C.D hp) hq
      have ih := iterIDown_succ_left C p q m y h_mid
      simp only [iterIDown, abComp] at ih ⊢
      rw [← ih]
      have hstep := iDown_step_cast C hp hq ((iterIDown C (p - 1) (q + 1) m).fn ((C.iDown p q).fn y))
      exact hstep

private theorem iterIDown_add (C : ExactCouple) (p q : Int) (m : Nat) :
    ∀ (k : Nat) (y : (C.D p q).A)
      (h : C.D (iterPQDown (iterPQDown p q m).1 (iterPQDown p q m).2 k).1
               (iterPQDown (iterPQDown p q m).1 (iterPQDown p q m).2 k).2 =
           C.D (iterPQDown p q (m + k)).1 (iterPQDown p q (m + k)).2),
      (abEqCast h).fn ((iterIDown C (iterPQDown p q m).1 (iterPQDown p q m).2 k).fn
        ((iterIDown C p q m).fn y)) =
      (iterIDown C p q (m + k)).fn y
  | 0, y, h => by
      simp only [iterIDown, abId]
      rfl
  | k + 1, y, h => by
      have hp : (iterPQDown (iterPQDown p q m).1 (iterPQDown p q m).2 k).1 =
                (iterPQDown p q (m + k)).1 := by
        rw [iterPQDown_fst, iterPQDown_fst, iterPQDown_fst]; omega
      have hq : (iterPQDown (iterPQDown p q m).1 (iterPQDown p q m).2 k).2 =
                (iterPQDown p q (m + k)).2 := by
        rw [iterPQDown_snd, iterPQDown_snd, iterPQDown_snd]; omega
      have h_mid : C.D (iterPQDown (iterPQDown p q m).1 (iterPQDown p q m).2 k).1
                       (iterPQDown (iterPQDown p q m).1 (iterPQDown p q m).2 k).2 =
                   C.D (iterPQDown p q (m + k)).1 (iterPQDown p q (m + k)).2 :=
        congr (congrArg C.D hp) hq
      have ih := iterIDown_add C p q m k y h_mid
      change (abEqCast h).fn ((C.iDown (iterPQDown (iterPQDown p q m).1 (iterPQDown p q m).2 k).1
          (iterPQDown (iterPQDown p q m).1 (iterPQDown p q m).2 k).2).fn
          ((iterIDown C (iterPQDown p q m).1 (iterPQDown p q m).2 k).fn ((iterIDown C p q m).fn y))) =
        (C.iDown (iterPQDown p q (m + k)).1 (iterPQDown p q (m + k)).2).fn ((iterIDown C p q (m + k)).fn y)
      rw [← ih]
      exact iDown_step_cast C hp hq _

private theorem iterIDown_eq_cast_iterI (C : ExactCouple) (p q : Int) :
    ∀ (m : Nat) (y : (C.D (iterPQ p q m).1 (iterPQ p q m).2).A)
      (h : C.D (iterPQDown (iterPQ p q m).1 (iterPQ p q m).2 m).1
               (iterPQDown (iterPQ p q m).1 (iterPQ p q m).2 m).2 = C.D p q),
      (abEqCast h).fn ((iterIDown C (iterPQ p q m).1 (iterPQ p q m).2 m).fn y) =
        (iterI C p q m).fn y
  | 0, y, h => by
      simp only [iterIDown, iterI, abId]
      rfl
  | m + 1, y, h => by
      let pm := (iterPQ p q m).1
      let qm := (iterPQ p q m).2
      have h_down : C.D (iterPQDown ((pm + 1) - 1) ((qm - 1) + 1) m).1
                        (iterPQDown ((pm + 1) - 1) ((qm - 1) + 1) m).2 =
                    C.D (iterPQDown (pm + 1) (qm - 1) (m + 1)).1
                        (iterPQDown (pm + 1) (qm - 1) (m + 1)).2 := by
        apply congr (congrArg C.D _) _
        · rw [iterPQDown_fst, iterPQDown_fst]; omega
        · rw [iterPQDown_snd, iterPQDown_snd]; omega
      have h_step := iterIDown_succ_left C (pm + 1) (qm - 1) m y h_down
      have hp : (pm + 1) - 1 = pm := Int.add_sub_cancel pm 1
      have hq : (qm - 1) + 1 = qm := Int.sub_add_cancel qm 1
      have h_ic : C.D (iterPQDown pm qm m).1 (iterPQDown pm qm m).2 = C.D p q := by
        apply congr (congrArg C.D _) _
        · rw [iterPQDown_fst]; dsimp only [pm]; rw [iterPQ_fst]; omega
        · rw [iterPQDown_snd]; dsimp only [qm]; rw [iterPQ_snd]; omega
      have h_cast := iterIDown_cast C hp hq m ((C.iDown (pm + 1) (qm - 1)).fn y)
      have h_i := iDown_eq_i_cast C pm qm y (congr (congrArg C.D hp) hq)
      have ih := iterIDown_eq_cast_iterI C p q m ((C.i pm qm).fn y) h_ic
      simp only [iterI, abComp] at ih ⊢
      change (abEqCast h).fn ((iterIDown C (pm + 1) (qm - 1) (m + 1)).fn y) = _
      rw [← ih, ← h_i, ← h_cast, ← h_step]
      rw [abEqCast_trans]; exact abEqCast_trans h_down h _

private theorem iterIDown_zero_iff_iterI_zero (C : ExactCouple) (p q : Int) (m : Nat)
    (y : (C.D (iterPQ p q m).1 (iterPQ p q m).2).A) :
    (iterIDown C (iterPQ p q m).1 (iterPQ p q m).2 m).fn y =
      (C.D (iterPQDown (iterPQ p q m).1 (iterPQ p q m).2 m).1
           (iterPQDown (iterPQ p q m).1 (iterPQ p q m).2 m).2).zero ↔
    (iterI C p q m).fn y = (C.D p q).zero := by
  have h : C.D (iterPQDown (iterPQ p q m).1 (iterPQ p q m).2 m).1
               (iterPQDown (iterPQ p q m).1 (iterPQ p q m).2 m).2 = C.D p q := by
    apply congr (congrArg C.D _) _
    · rw [iterPQDown_fst, iterPQ_fst]; omega
    · rw [iterPQDown_snd, iterPQ_snd]; omega
  rw [← iterIDown_eq_cast_iterI C p q m y h, abEqCast_eq_zero_iff]

private theorem exact_k_iDown (C : ExactCouple) (p q : Int) :
    IsExact (C.k (p - 1) q)
      (abComp (C.iDown p q) (abEqCast (congrArg (fun a => C.D a q) (Int.sub_add_cancel p 1)))) := by
  intro y
  have h_ex := C.exact_D' (p - 1) q
  have hp : (p - 1) + 1 = p := Int.sub_add_cancel p 1
  unfold ExactCouple.iDown abComp at *
  dsimp only at *
  have h_eq : (C.i (p - 1) (q + 1)).fn
      ((abEqCast (congr (congrArg C.D (Int.sub_add_cancel p 1).symm)
                        (Int.add_sub_cancel q 1).symm)).fn
        ((abEqCast (congrArg (fun a => C.D a q) (Int.sub_add_cancel p 1))).fn y)) =
      (C.i (p - 1) (q + 1)).fn
      ((abEqCast (congrArg (C.D ((p - 1) + 1)) (Int.add_sub_cancel q 1).symm)).fn y) := by
    congr 1
    rw [abEqCast_trans]
  rw [h_eq]
  exact h_ex y

private theorem i_cast_left (C : ExactCouple) {p1 p2 : Int} (hp : p1 = p2) (q : Int)
    (y : (C.D (p1 + 1) (q - 1)).A) :
    (abEqCast (congrArg (fun a => C.D a q) hp)).fn ((C.i p1 q).fn y) =
      (C.i p2 q).fn ((abEqCast (congrArg (fun a => C.D (a + 1) (q - 1)) hp)).fn y) := by
  subst hp; rfl

private theorem iDown_k_zero (C : ExactCouple) (p q : Int) (x : (C.E p q).A) :
    (C.iDown (p + 1) q).fn ((C.k p q).fn x) = (C.D ((p + 1) - 1) (q + 1)).zero := by
  have h_ex := C.exact_D' p q
  have h0 : (abComp (C.i p (q + 1))
      (abEqCast (congrArg (C.D (p + 1)) (Int.add_sub_cancel q 1).symm))).fn ((C.k p q).fn x) =
      (C.D p (q + 1)).zero := (h_ex ((C.k p q).fn x)).mpr ⟨x, rfl⟩
  have hp : (p + 1) - 1 = p := Int.add_sub_cancel p 1
  have h_cast : C.D ((p + 1) - 1) (q + 1) = C.D p (q + 1) :=
    congrArg (fun a => C.D a (q + 1)) hp
  rw [← abEqCast_eq_zero_iff h_cast]
  unfold ExactCouple.iDown abComp at h0 ⊢
  dsimp only at h0 ⊢
  rw [i_cast_left C hp (q + 1), abEqCast_trans]
  exact h0

private theorem exists_k_of_iDown_zero (C : ExactCouple) (p q : Int) (y : (C.D p q).A)
    (hy : (C.iDown p q).fn y = (C.D (p - 1) (q + 1)).zero) :
    ∃ x : (C.E (p - 1) q).A,
      (abEqCast (congrArg (fun a => C.D a q) (Int.sub_add_cancel p 1))).fn ((C.k (p - 1) q).fn x) = y := by
  have h_ex := exact_k_iDown C p q
  have h1 := (h_ex ((abEqCast (congrArg (fun a => C.D a q) (Int.sub_add_cancel p 1).symm)).fn y)).mp
  have h2 : (abComp (C.iDown p q)
      (abEqCast (congrArg (fun a => C.D a q) (Int.sub_add_cancel p 1)))).fn
      ((abEqCast (congrArg (fun a => C.D a q) (Int.sub_add_cancel p 1).symm)).fn y) =
      (C.D (p - 1) (q + 1)).zero := by
    unfold abComp; dsimp only
    rw [abEqCast_symm_right]
    exact hy
  rcases h1 h2 with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [hx, abEqCast_symm_right]

-- ============================================================================
-- Section 3: Subquotient & PageObj Equivalence Lemmas
-- ============================================================================

private theorem zCycle_zero (C : ExactCouple) (m : Nat) (p q : Int) :
    ZCycle C m p q (C.E p q).zero :=
  ⟨(C.D _ _).zero, Eq.trans (iterI C (p + 1) q m).map_zero (C.k p q).map_zero.symm⟩

private theorem zCycle_of_k_zero (C : ExactCouple) (m : Nat) (p q : Int) (x : (C.E p q).A)
    (hk : (C.k p q).fn x = (C.D (p + 1) q).zero) : ZCycle C m p q x :=
  ⟨(C.D _ _).zero, Eq.trans (iterI C (p + 1) q m).map_zero hk.symm⟩

private theorem zCycle_of_j (C : ExactCouple) (m : Nat) (p q : Int) (w : (C.D p q).A) :
    ZCycle C m p q ((C.j p q).fn w) :=
  zCycle_of_k_zero C m p q _ (abHom_eq_zero_of_exact (C.exact_E p q) w)

private theorem bBoundary_zero (C : ExactCouple) (m : Nat) (p q : Int) :
    BBoundary C m p q (C.E p q).zero :=
  ⟨(C.D p q).zero, (C.j p q).map_zero, (iterIDown C p q m).map_zero⟩

private theorem bBoundary_add (C : ExactCouple) (m : Nat) (p q : Int) {x y : (C.E p q).A}
    (hx : BBoundary C m p q x) (hy : BBoundary C m p q y) :
    BBoundary C m p q ((C.E p q).add x y) := by
  rcases hx with ⟨wx, hwx, hwx0⟩
  rcases hy with ⟨wy, hwy, hwy0⟩
  refine ⟨(C.D p q).add wx wy, ?_, ?_⟩
  · rw [(C.j p q).map_add, hwx, hwy]
  · rw [(iterIDown C p q m).map_add, hwx0, hwy0, (C.D _ _).add_zero]

private theorem bBoundary_neg (C : ExactCouple) (m : Nat) (p q : Int) {x : (C.E p q).A}
    (hx : BBoundary C m p q x) :
    BBoundary C m p q ((C.E p q).neg x) := by
  rcases hx with ⟨w, hw, hw0⟩
  refine ⟨(C.D p q).neg w, ?_, ?_⟩
  · rw [abHom_map_neg, hw]
  · rw [abHom_map_neg, hw0, ab_neg_zero]

private theorem bBoundary_mono (C : ExactCouple) (m : Nat) (p q : Int) {x : (C.E p q).A}
    (hx : BBoundary C m p q x) : BBoundary C (m + 1) p q x := by
  rcases hx with ⟨w, hw, hw0⟩
  refine ⟨w, hw, ?_⟩
  simp only [iterIDown, abComp]
  rw [hw0, (C.iDown _ _).map_zero]
  rfl

private theorem subquot_eq_iff (G : AbGrp) (Z B : G.A → Prop)
    (hB0 : B G.zero)
    (hBadd : ∀ {x y}, B x → B y → B (G.add x y))
    (hBneg : ∀ {x}, B x → B (G.neg x))
    (a b : Subtype Z) :
    (Quot.mk (SubquotRel G Z B) a = Quot.mk (SubquotRel G Z B) b) ↔ SubquotRel G Z B a b := by
  constructor
  · intro heq
    let P : Subquot G Z B → Prop :=
      Quot.lift (fun c => SubquotRel G Z B a c) (by
        intro c d hcd
        apply propext
        constructor
        · intro hac
          show B (G.add a.1 (G.neg d.1))
          rw [← ab_sub_add_sub G a.1 c.1 d.1]
          exact hBadd hac hcd
        · intro had
          show B (G.add a.1 (G.neg c.1))
          rw [← ab_sub_add_sub G a.1 d.1 c.1]
          have hdc : B (G.add d.1 (G.neg c.1)) := by
            rw [← ab_neg_sub G c.1 d.1]
            exact hBneg hcd
          exact hBadd had hdc)
    have hPa : P (Quot.mk _ a) := by
      show B (G.add a.1 (G.neg a.1))
      rw [G.add_neg]
      exact hB0
    exact (congrArg P heq).mp hPa
  · intro hrel
    exact Quot.sound hrel

private theorem pageMk_eq_iff (C : ExactCouple) (m : Nat) (p q : Int)
    (x y : (C.E p q).A) (hx : ZCycle C m p q x) (hy : ZCycle C m p q y) :
    pageMk C m p q x hx = pageMk C m p q y hy ↔
      BBoundary C m p q ((C.E p q).add x ((C.E p q).neg y)) :=
  subquot_eq_iff (C.E p q) (ZCycle C m p q) (BBoundary C m p q)
    (bBoundary_zero C m p q) (bBoundary_add C m p q) (bBoundary_neg C m p q) ⟨x, hx⟩ ⟨y, hy⟩

private theorem pageMk_eq_zero_iff (C : ExactCouple) (m : Nat) (p q : Int)
    (x : (C.E p q).A) (hx : ZCycle C m p q x) :
    pageMk C m p q x hx = pageZero C m p q ↔ BBoundary C m p q x := by
  have h := pageMk_eq_iff C m p q x (C.E p q).zero hx (zCycle_zero C m p q)
  rw [ab_neg_zero, (C.E p q).add_zero] at h
  exact h

private theorem pageMk_proof_irrel (C : ExactCouple) (m : Nat) (p q : Int)
    (x : (C.E p q).A) (hx1 hx2 : ZCycle C m p q x) :
    pageMk C m p q x hx1 = pageMk C m p q x hx2 := rfl

-- ============================================================================
-- Section 4: Part 1 — Exact Couple from a Filtered Triangulated Tower
-- ============================================================================

private def exactCoupleOfTower (T : FilteredTriTower) : ExactCouple where
  D := fun p q => T.HX p (p + q)
  E := fun p q => T.HC p (p + q)
  i := fun p q =>
    abComp (T.u p (p + q))
      (abEqCast (congrArg (T.HX (p + 1)) (by omega : (p + 1) + (q - 1) = p + q)))
  j := fun p q => T.v p (p + q)
  k := fun p q =>
    abComp (abEqCast (congrArg (T.HX (p + 1)) (by omega : (p + q) + 1 = (p + 1) + q)))
      (T.w p (p + q))
  exact_D := fun p q y => by
    have hex := T.exact_X p (p + q) y
    rw [hex]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(abEqCast (congrArg (T.HX (p + 1)) (by omega : p + q = (p + 1) + (q - 1)))).fn x, ?_⟩
      unfold abComp; dsimp only
      rw [abEqCast_trans, abEqCast_refl]
      exact hx
    · rintro ⟨x, hx⟩
      exact ⟨(abEqCast (congrArg (T.HX (p + 1)) (by omega : (p + 1) + (q - 1) = p + q))).fn x, hx⟩
  exact_E := fun p q y => by
    have hex := T.exact_C p (p + q) y
    unfold abComp; dsimp only
    rw [abEqCast_eq_zero_iff]
    exact hex
  exact_D' := fun p q y => by
    have hex := T.exact_X' p (p + q)
      ((abEqCast (congrArg (T.HX (p + 1)) (by omega : (p + 1) + q = (p + q) + 1))).fn y)
    have h_ucast : ∀ {n1 n2 : Int} (hn : n1 = n2) (z : (T.HX (p + 1) n1).A),
        (T.u p n2).fn ((abEqCast (congrArg (T.HX (p + 1)) hn)).fn z) =
        (abEqCast (congrArg (T.HX p) hn)).fn ((T.u p n1).fn z) := by
      intro n1 n2 hn z; subst hn; rfl
    have h_lhs :
      (abComp
        (abComp (T.u p (p + (q + 1)))
          (abEqCast (congrArg (T.HX (p + 1)) (by omega : (p + 1) + (q + 1 - 1) = p + (q + 1)))))
        (abEqCast (congrArg (fun a => T.HX (p + 1) ((p + 1) + a)) (Int.add_sub_cancel q 1).symm))).fn y =
      (abEqCast (congrArg (T.HX p) (by omega : (p + q) + 1 = p + (q + 1)))).fn
        ((T.u p ((p + q) + 1)).fn
          ((abEqCast (congrArg (T.HX (p + 1)) (by omega : (p + 1) + q = (p + q) + 1))).fn y)) := by
      unfold abComp; dsimp only
      rw [← h_ucast (by omega : (p + q) + 1 = p + (q + 1)), abEqCast_trans, abEqCast_trans]
    rw [h_lhs, abEqCast_eq_zero_iff, hex]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      unfold abComp; dsimp only
      rw [hx, abEqCast_trans, abEqCast_refl]
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [← hx]
      unfold abComp; dsimp only
      rw [abEqCast_trans, abEqCast_refl]

theorem part1_tower_to_couple (T : FilteredTriTower) :
    ∃ C : ExactCouple,
      (∀ p q, C.D p q = T.HX p (p + q)) ∧
      (∀ p q, C.E p q = T.HC p (p + q)) :=
  ⟨exactCoupleOfTower T, fun _ _ => rfl, fun _ _ => rfl⟩

-- ============================================================================
-- Section 5: Part 2 — Verdier Differential & Homology Isomorphism
-- ============================================================================

private theorem verdier_diff_well_defined (C : ExactCouple) (m : Nat) (p q : Int)
    {x1 x2 : (C.E p q).A}
    (hrel : BBoundary C m p q ((C.E p q).add x1 ((C.E p q).neg x2)))
    {y1 y2 : (C.D (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2).A}
    (hy1 : (iterI C (p + 1) q m).fn y1 = (C.k p q).fn x1)
    (hy2 : (iterI C (p + 1) q m).fn y2 = (C.k p q).fn x2) :
    pageMk C m _ _ ((C.j _ _).fn y1) (zCycle_of_j C m _ _ y1) =
      pageMk C m _ _ ((C.j _ _).fn y2) (zCycle_of_j C m _ _ y2) := by
  rw [pageMk_eq_iff]
  rcases hrel with ⟨w, hw, _⟩
  have hk_sub : (C.k p q).fn ((C.E p q).add x1 ((C.E p q).neg x2)) = (C.D (p + 1) q).zero := by
    rw [← hw]
    exact abHom_eq_zero_of_exact (C.exact_E p q) w
  have hi_sub : (iterI C (p + 1) q m).fn ((C.D _ _).add y1 ((C.D _ _).neg y2)) =
      (C.D (p + 1) q).zero := by
    rw [abHom_map_sub, hy1, hy2, ← abHom_map_sub, hk_sub]
  have hid_sub := (iterIDown_zero_iff_iterI_zero C (p + 1) q m _).mpr hi_sub
  refine ⟨(C.D _ _).add y1 ((C.D _ _).neg y2), ?_, hid_sub⟩
  exact abHom_map_sub (C.j _ _) y1 y2

private noncomputable def verdierDiff (C : ExactCouple) (m : Nat) (p q : Int) :
    PageObj C m p q → PageObj C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2 :=
  Quot.lift
    (fun a =>
      let y := Classical.choose a.2
      pageMk C m _ _ ((C.j _ _).fn y) (zCycle_of_j C m _ _ y))
    (fun a b hab =>
      verdier_diff_well_defined C m p q hab (Classical.choose_spec a.2) (Classical.choose_spec b.2))

private theorem verdierDiff_isVerdierDiff (C : ExactCouple) (m : Nat) :
    IsVerdierDiff C m (verdierDiff C m) := by
  intro p q x hx y hy
  refine ⟨zCycle_of_j C m _ _ y, ?_⟩
  change pageMk C m _ _ ((C.j _ _).fn (Classical.choose hx)) _ =
    pageMk C m _ _ ((C.j _ _).fn y) _
  have hrel : BBoundary C m p q ((C.E p q).add x ((C.E p q).neg x)) := by
    rw [(C.E p q).add_neg]
    exact bBoundary_zero C m p q
  exact verdier_diff_well_defined C m p q hrel (Classical.choose_spec hx) hy

private theorem verdierDiff_unique (C : ExactCouple) (m : Nat)
    (d' : ∀ p q, PageObj C m p q → PageObj C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2)
    (hd' : IsVerdierDiff C m d') (p q : Int) (u : PageObj C m p q) :
    d' p q u = verdierDiff C m p q u := by
  refine Quot.inductionOn u ?_
  intro ⟨x, hx⟩
  change d' p q (pageMk C m p q x hx) = verdierDiff C m p q (pageMk C m p q x hx)
  have ⟨y, hy⟩ := hx
  rcases hd' p q x hx y hy with ⟨hz1, h1⟩
  rcases verdierDiff_isVerdierDiff C m p q x hx y hy with ⟨hz2, h2⟩
  rw [h1, h2]

private theorem verdierDiff_sq_zero (C : ExactCouple) (m : Nat) (p q : Int) (u : PageObj C m p q) :
    verdierDiff C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2 (verdierDiff C m p q u) =
      pageZero C m _ _ := by
  refine Quot.inductionOn u ?_
  intro ⟨x, hx⟩
  change verdierDiff C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2
    (verdierDiff C m p q (pageMk C m p q x hx)) = pageZero C m _ _
  have ⟨y, hy⟩ := hx
  rcases verdierDiff_isVerdierDiff C m p q x hx y hy with ⟨hz, h1⟩
  rw [h1]
  have h0 : (iterI C ((iterPQ (p + 1) q m).1 + 1) (iterPQ (p + 1) q m).2 m).fn (C.D _ _).zero =
      (C.k _ _).fn ((C.j _ _).fn y) := by
    rw [(iterI _ _ _ m).map_zero, abHom_eq_zero_of_exact (C.exact_E _ _) y]
  rcases verdierDiff_isVerdierDiff C m _ _ _ hz _ h0 with ⟨hz0, h2⟩
  rw [h2, pageMk_eq_zero_iff, (C.j _ _).map_zero]
  exact bBoundary_zero C m _ _

private theorem verdierDiff_page1 (C : ExactCouple)
    (d1 : ∀ p q, PageObj C 0 p q → PageObj C 0 (p + 1) q)
    (hd1 : IsVerdierDiff C 0 d1) (p q : Int) (x : (C.E p q).A)
    (hx : ZCycle C 0 p q x)
    (hy : ZCycle C 0 (p + 1) q ((C.j (p + 1) q).fn ((C.k p q).fn x))) :
    d1 p q (pageMk C 0 p q x hx) =
      pageMk C 0 (p + 1) q ((C.j (p + 1) q).fn ((C.k p q).fn x)) hy := by
  rcases hd1 p q x hx ((C.k p q).fn x) rfl with ⟨hz, h⟩
  exact h

private theorem zCycle_succ_of_d_zero (C : ExactCouple) (m : Nat) (p q : Int)
    (x : (C.E p q).A) (hx : ZCycle C m p q x)
    (hd0 : verdierDiff C m p q (pageMk C m p q x hx) = pageZero C m _ _) :
    ZCycle C (m + 1) p q x := by
  rcases hx with ⟨y, hy⟩
  rcases verdierDiff_isVerdierDiff C m p q x ⟨y, hy⟩ y hy with ⟨hz, hdy⟩
  rw [hdy, pageMk_eq_zero_iff] at hd0
  rcases hd0 with ⟨w, hw, hw0⟩
  have hj_sub : (C.j _ _).fn ((C.D _ _).add y ((C.D _ _).neg w)) = (C.E _ _).zero := by
    rw [abHom_map_sub, hw, (C.E _ _).add_neg]
  rcases (C.exact_D _ _ _).mp hj_sub with ⟨z, hz_eq⟩
  have hiw0 : (iterI C (p + 1) q m).fn w = (C.D (p + 1) q).zero :=
    (iterIDown_zero_iff_iterI_zero C (p + 1) q m w).mp hw0
  refine ⟨z, ?_⟩
  simp only [iterI, abComp]
  rw [hz_eq, abHom_map_sub, hy, hiw0, ab_neg_zero, (C.D (p + 1) q).add_zero]

private theorem zCycle_prev_of_succ (C : ExactCouple) (m : Nat) (p q : Int)
    (x : (C.E p q).A) (hx1 : ZCycle C (m + 1) p q x) :
    ZCycle C m p q x := by
  rcases hx1 with ⟨z, hz⟩
  exact ⟨(C.i _ _).fn z, hz⟩

private theorem d_zero_of_zCycle_succ (C : ExactCouple) (m : Nat) (p q : Int)
    (x : (C.E p q).A) (hx1 : ZCycle C (m + 1) p q x) (hx : ZCycle C m p q x) :
    verdierDiff C m p q (pageMk C m p q x hx) = pageZero C m _ _ := by
  rcases hx1 with ⟨z, hz⟩
  rcases verdierDiff_isVerdierDiff C m p q x hx ((C.i _ _).fn z) hz with ⟨hjz, h1⟩
  rw [h1, pageMk_eq_zero_iff, abHom_eq_zero_of_exact (C.exact_D _ _) z]
  exact bBoundary_zero C m _ _

private theorem k_cast (C : ExactCouple) {p1 q1 p2 q2 : Int}
    (hp : p1 = p2) (hq : q1 = q2) (x : (C.E p1 q1).A) :
    (abEqCast (congr (congrArg C.D (congrArg (· + 1) hp)) hq)).fn ((C.k p1 q1).fn x) =
      (C.k p2 q2).fn ((abEqCast (congr (congrArg C.E hp) hq)).fn x) := by
  subst hp; subst hq; rfl

private theorem pageMk_j_cast (C : ExactCouple) (m : Nat) {p1 q1 p2 q2 : Int}
    (hp : p1 = p2) (hq : q1 = q2) (w : (C.D p2 q2).A) (x : (C.E p2 q2).A)
    (hw : (C.j p2 q2).fn w = x) (hx : ZCycle C m p2 q2 x)
    (hz : ZCycle C m p1 q1 ((C.j p1 q1).fn ((abEqCast (congr (congrArg C.D hp.symm) hq.symm)).fn w))) :
    pageMk C m p1 q1 ((C.j p1 q1).fn ((abEqCast (congr (congrArg C.D hp.symm) hq.symm)).fn w)) hz =
      hp ▸ hq ▸ pageMk C m p2 q2 x hx := by
  subst hp; subst hq
  rw [pageMk_eq_iff, abEqCast_refl, hw, (C.E p1 q1).add_neg]
  exact bBoundary_zero C m p1 q1

private theorem part2_homology (C : ExactCouple) (m : Nat) (p q : Int) :
    ∃ ψ : { u : PageObj C m p q // verdierDiff C m p q u = pageZero C m _ _ } →
          PageObj C (m + 1) p q,
      Function.Surjective ψ ∧
      (∀ x (hx1 : ZCycle C (m + 1) p q x) (hx : ZCycle C m p q x)
         (hd0 : verdierDiff C m p q (pageMk C m p q x hx) = pageZero C m _ _),
        ψ ⟨pageMk C m p q x hx, hd0⟩ = pageMk C (m + 1) p q x hx1) ∧
      (∀ u : { u : PageObj C m p q // verdierDiff C m p q u = pageZero C m _ _ },
        ψ u = pageZero C (m + 1) p q ↔
          ∃ (p' q' : Int)
            (hp : (iterPQ (p' + 1) q' m).1 = p)
            (hq : (iterPQ (p' + 1) q' m).2 = q)
            (v : PageObj C m p' q'),
            verdierDiff C m p' q' v = hp ▸ hq ▸ u.1) := by
  let ψ : { u : PageObj C m p q // verdierDiff C m p q u = pageZero C m _ _ } →
      PageObj C (m + 1) p q := fun u =>
    let a := Classical.choose (Quot.exists_rep u.1)
    have ha : Quot.mk _ a = u.1 := Classical.choose_spec (Quot.exists_rep u.1)
    have hd0 : verdierDiff C m p q (pageMk C m p q a.1 a.2) = pageZero C m _ _ := by
      rw [pageMk, ha]; exact u.2
    pageMk C (m + 1) p q a.1 (zCycle_succ_of_d_zero C m p q a.1 a.2 hd0)
  have hψ_mk : ∀ x (hx1 : ZCycle C (m + 1) p q x) (hx : ZCycle C m p q x)
      (hd0 : verdierDiff C m p q (pageMk C m p q x hx) = pageZero C m _ _),
      ψ ⟨pageMk C m p q x hx, hd0⟩ = pageMk C (m + 1) p q x hx1 := by
    intro x hx1 hx hd0
    dsimp only [ψ]
    let a := Classical.choose (Quot.exists_rep (pageMk C m p q x hx))
    have ha : pageMk C m p q a.1 a.2 = pageMk C m p q x hx :=
      Classical.choose_spec (Quot.exists_rep (pageMk C m p q x hx))
    rw [pageMk_eq_iff] at ha ⊢
    exact bBoundary_mono C m p q ha
  refine ⟨ψ, ?_, hψ_mk, ?_⟩
  · intro w
    refine Quot.inductionOn w ?_
    intro ⟨x, hx1⟩
    have hx := zCycle_prev_of_succ C m p q x hx1
    have hd0 := d_zero_of_zCycle_succ C m p q x hx1 hx
    exact ⟨⟨pageMk C m p q x hx, hd0⟩, hψ_mk x hx1 hx hd0⟩
  · rintro ⟨u, hu⟩
    rcases Quot.exists_rep u with ⟨⟨x, hx⟩, rfl⟩
    have hu' : verdierDiff C m p q (pageMk C m p q x hx) = pageZero C m _ _ := hu
    have hx1 := zCycle_succ_of_d_zero C m p q x hx hu'
    change ψ ⟨pageMk C m p q x hx, hu'⟩ = pageZero C (m + 1) p q ↔
      ∃ (p' q' : Int)
        (hp : (iterPQ (p' + 1) q' m).1 = p)
        (hq : (iterPQ (p' + 1) q' m).2 = q)
        (v : PageObj C m p' q'),
        verdierDiff C m p' q' v = hp ▸ hq ▸ pageMk C m p q x hx
    rw [hψ_mk x hx1 hx hu', pageMk_eq_zero_iff]
    constructor
    · rintro ⟨w, hw, hw0⟩
      let p' : Int := p - m - 1
      let q' : Int := q + m
      have hp : (iterPQ (p' + 1) q' m).1 = p := by
        rw [iterPQ_fst]; omega
      have hq : (iterPQ (p' + 1) q' m).2 = q := by
        rw [iterPQ_snd]; omega
      have h_id_eq : (C.iDown (iterPQDown p q m).1 (iterPQDown p q m).2).fn
          ((iterIDown C p q m).fn w) = (C.D _ _).zero := hw0
      rcases exists_k_of_iDown_zero C (iterPQDown p q m).1 (iterPQDown p q m).2
          ((iterIDown C p q m).fn w) h_id_eq with ⟨v0, hv0⟩
      have hp' : (iterPQDown p q m).1 - 1 = p' := by
        rw [iterPQDown_fst]
      have hq' : (iterPQDown p q m).2 = q' := by
        rw [iterPQDown_snd]
      let v1 : (C.E p' q').A :=
        (abEqCast (congr (congrArg C.E hp') hq')).fn v0
      let w1 : (C.D (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2).A :=
        (abEqCast (congr (congrArg C.D hp.symm) hq.symm)).fn w
      have h_lift : (iterI C (p' + 1) q' m).fn w1 = (C.k p' q').fn v1 := by
        have h_bridge : C.D (iterPQDown (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2 m).1
                            (iterPQDown (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2 m).2 =
                        C.D (p' + 1) q' := by
          apply congr (congrArg C.D _) _
          · rw [iterPQDown_fst, iterPQ_fst]; omega
          · rw [iterPQDown_snd, iterPQ_snd]; omega
        rw [← iterIDown_eq_cast_iterI C (p' + 1) q' m w1 h_bridge]
        dsimp only [w1, v1]
        have h_cd : C.D (iterPQDown p q m).1 (iterPQDown p q m).2 = C.D (p' + 1) q' := by
          apply congr (congrArg C.D _) _
          · rw [iterPQDown_fst]; omega
          · rw [iterPQDown_snd]
        have h_step := iterIDown_cast C hp.symm hq.symm m w
        have h_eq1 : (abEqCast h_bridge).fn
            ((iterIDown C (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2 m).fn
              ((abEqCast (congr (congrArg C.D hp.symm) hq.symm)).fn w)) =
            (abEqCast h_cd).fn ((iterIDown C p q m).fn w) := by
          rw [← h_step, abEqCast_trans]
        rw [h_eq1, ← hv0, abEqCast_trans]
        exact k_cast C hp' hq' v0
      have hv1z : ZCycle C m p' q' v1 := ⟨w1, h_lift⟩
      refine ⟨p', q', hp, hq, pageMk C m p' q' v1 hv1z, ?_⟩
      rcases verdierDiff_isVerdierDiff C m p' q' v1 hv1z w1 h_lift with ⟨hz, hdv⟩
      rw [hdv]
      exact pageMk_j_cast C m hp hq w x hw hx hz
    · rintro ⟨p', q', hp, hq, v, hv⟩
      rcases Quot.exists_rep v with ⟨⟨v0, hv0⟩, rfl⟩
      have ⟨y, hy⟩ := hv0
      rcases verdierDiff_isVerdierDiff C m p' q' v0 hv0 y hy with ⟨hjy, hdv⟩
      change verdierDiff C m p' q' (pageMk C m p' q' v0 hv0) = hp ▸ hq ▸ pageMk C m p q x hx at hv
      rw [hdv] at hv
      subst hp; subst hq
      rw [pageMk_eq_iff] at hv
      have h_jy_B : BBoundary C (m + 1) (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2
          ((C.j _ _).fn y) := by
        refine ⟨y, rfl, ?_⟩
        simp only [iterIDown, abComp]
        have h_bridge : C.D (iterPQDown (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2 m).1
                            (iterPQDown (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2 m).2 =
                        C.D (p' + 1) q' := by
          apply congr (congrArg C.D _) _
          · rw [iterPQDown_fst, iterPQ_fst]; omega
          · rw [iterPQDown_snd, iterPQ_snd]; omega
        have h_eq := iterIDown_eq_cast_iterI C (p' + 1) q' m y h_bridge
        rw [hy] at h_eq
        have h_id_fst : (iterPQDown (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2 m).1 = p' + 1 := by
          rw [iterPQDown_fst, iterPQ_fst]; omega
        have h_id_snd : (iterPQDown (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2 m).2 = q' := by
          rw [iterPQDown_snd, iterPQ_snd]; omega
        have h_cast_step := iDown_step_cast C h_id_fst h_id_snd
          ((iterIDown C (iterPQ (p' + 1) q' m).1 (iterPQ (p' + 1) q' m).2 m).fn y)
        rw [h_eq, iDown_k_zero] at h_cast_step
        exact (abEqCast_eq_zero_iff _ _).mp h_cast_step
      have hv_succ := bBoundary_mono C m _ _ hv
      have h_sub : (C.E _ _).add ((C.j _ _).fn y)
          ((C.E _ _).neg ((C.E _ _).add ((C.j _ _).fn y) ((C.E _ _).neg x))) = x := by
        rw [ab_neg_sub, (C.E _ _).add_comm x, ← (C.E _ _).add_assoc, (C.E _ _).add_neg, ab_zero_add]
      rw [← h_sub]
      exact bBoundary_add C (m + 1) _ _ h_jy_B (bBoundary_neg C (m + 1) _ _ hv_succ)

theorem part2_main (C : ExactCouple) (m : Nat) :
    ∃ (d : ∀ p q, PageObj C m p q → PageObj C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2),
      IsVerdierDiff C m d ∧
      (∀ d', IsVerdierDiff C m d' → ∀ p q u, d' p q u = d p q u) ∧
      (∀ p q u,
        d (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2 (d p q u) = pageZero C m _ _) ∧
      (∀ (d1 : ∀ p q, PageObj C 0 p q → PageObj C 0 (p + 1) q),
        IsVerdierDiff C 0 d1 →
        ∀ p q (x : (C.E p q).A) (hx : ZCycle C 0 p q x)
          (hy : ZCycle C 0 (p + 1) q ((C.j (p + 1) q).fn ((C.k p q).fn x))),
          d1 p q (pageMk C 0 p q x hx) =
            pageMk C 0 (p + 1) q ((C.j (p + 1) q).fn ((C.k p q).fn x)) hy) ∧
      (∀ p q,
        ∃ ψ : { u : PageObj C m p q // d p q u = pageZero C m _ _ } → PageObj C (m + 1) p q,
          Function.Surjective ψ ∧
          (∀ x (hx1 : ZCycle C (m + 1) p q x) (hx : ZCycle C m p q x)
             (hd0 : d p q (pageMk C m p q x hx) = pageZero C m _ _),
            ψ ⟨pageMk C m p q x hx, hd0⟩ = pageMk C (m + 1) p q x hx1) ∧
          (∀ u : { u : PageObj C m p q // d p q u = pageZero C m _ _ },
            ψ u = pageZero C (m + 1) p q ↔
              ∃ (p' q' : Int)
                (hp : (iterPQ (p' + 1) q' m).1 = p)
                (hq : (iterPQ (p' + 1) q' m).2 = q)
                (v : PageObj C m p' q'),
                d p' q' v = hp ▸ hq ▸ u.1)) :=
  ⟨verdierDiff C m,
   verdierDiff_isVerdierDiff C m,
   verdierDiff_unique C m,
   verdierDiff_sq_zero C m,
   verdierDiff_page1 C,
   part2_homology C m⟩

-- ============================================================================
-- Section 6: Part 3 — Bounded Filtration Degeneration & Convergence
-- ============================================================================

private theorem filtSub_zero (C : ExactCouple) (n : Int) (p : Nat) :
    FiltSub C n p (C.D 0 n).zero :=
  ⟨(C.D _ _).zero, (iterI C 0 n p).map_zero⟩

private theorem filtSub_add (C : ExactCouple) (n : Int) (p : Nat) {x y : (C.D 0 n).A}
    (hx : FiltSub C n p x) (hy : FiltSub C n p y) :
    FiltSub C n p ((C.D 0 n).add x y) := by
  rcases hx with ⟨yx, hyx⟩
  rcases hy with ⟨yy, hyy⟩
  exact ⟨(C.D _ _).add yx yy, by rw [(iterI C 0 n p).map_add, hyx, hyy]⟩

private theorem filtSub_neg (C : ExactCouple) (n : Int) (p : Nat) {x : (C.D 0 n).A}
    (hx : FiltSub C n p x) : FiltSub C n p ((C.D 0 n).neg x) := by
  rcases hx with ⟨y, hy⟩
  exact ⟨(C.D _ _).neg y, by rw [abHom_map_neg, hy]⟩

private theorem iDown_inj_of_E_zero (C : ExactCouple) (r s : Int)
    (hE : ∀ x : (C.E (r - 1) s).A, x = (C.E (r - 1) s).zero) :
    Function.Injective (C.iDown r s).fn := by
  have h1 := abHom_inj_of_exact_zero (exact_k_iDown C r s) hE
  intro y1 y2 hy
  have h_eq : (abComp (C.iDown r s)
      (abEqCast (congrArg (fun a => C.D a s) (Int.sub_add_cancel r 1)))).fn
      ((abEqCast (congrArg (fun a => C.D a s) (Int.sub_add_cancel r 1).symm)).fn y1) =
      (abComp (C.iDown r s)
      (abEqCast (congrArg (fun a => C.D a s) (Int.sub_add_cancel r 1)))).fn
      ((abEqCast (congrArg (fun a => C.D a s) (Int.sub_add_cancel r 1).symm)).fn y2) := by
    unfold abComp; dsimp only
    rw [abEqCast_symm_right, abEqCast_symm_right]
    exact hy
  exact abEqCast_inj _ (h1 h_eq)

private theorem iterIDown_inj_of_le_zero (C : ExactCouple)
    (hE : ∀ p q, p < 0 → ∀ x : (C.E p q).A, x = (C.E p q).zero) :
    ∀ (k : Nat) (r s : Int), r ≤ 0 → Function.Injective (iterIDown C r s k).fn
  | 0, _, _, _ => fun _ _ h => h
  | k + 1, r, s, hr => by
      intro y1 y2 hy
      simp only [iterIDown, abComp] at hy
      have hrk : (iterPQDown r s k).1 - 1 < 0 := by
        rw [iterPQDown_fst]; omega
      have h_inj_step := iDown_inj_of_E_zero C (iterPQDown r s k).1 (iterPQDown r s k).2
        (hE _ _ hrk)
      exact iterIDown_inj_of_le_zero C hE k r s hr (h_inj_step hy)

theorem part3_bounded (C : ExactCouple) (N : Nat) (hB : IsBoundedCouple C N) :
    (∀ (m : Nat)
       (d : ∀ p q, PageObj C m p q → PageObj C m (iterPQ (p + 1) q m).1 (iterPQ (p + 1) q m).2),
      IsVerdierDiff C m d → N ≤ m → ∀ p q u, d p q u = pageZero C m _ _) ∧
    (∀ (n : Int) (p : Nat),
      p ≤ N →
      ∃ Θ : AssocGraded C n p → PageObj C N (iterPQ 0 n p).1 (iterPQ 0 n p).2,
        Function.Bijective Θ ∧
        (∀ (y : (C.D (iterPQ 0 n p).1 (iterPQ 0 n p).2).A)
           (hz : ZCycle C N (iterPQ 0 n p).1 (iterPQ 0 n p).2 ((C.j _ _).fn y)),
          Θ (Quot.mk _ ⟨(iterI C 0 n p).fn y, ⟨y, rfl⟩⟩) =
            pageMk C N _ _ ((C.j _ _).fn y) hz)) := by
  constructor
  · intro m d hd hNm p q u
    refine Quot.inductionOn u ?_
    intro ⟨x, hx⟩
    change d p q (pageMk C m p q x hx) = pageZero C m _ _
    by_cases hp : p < 0
    · have hx0 : x = (C.E p q).zero := hB.2 p q hp x
      have h0 : (iterI C (p + 1) q m).fn (C.D _ _).zero = (C.k p q).fn x := by
        rw [hx0, (iterI _ _ _ m).map_zero, (C.k p q).map_zero]
      rcases hd p q x hx _ h0 with ⟨hz, h1⟩
      rw [h1, pageMk_eq_zero_iff, (C.j _ _).map_zero]
      exact bBoundary_zero C m _ _
    · have ⟨y, hy⟩ := hx
      have hpN : (N : Int) < (iterPQ (p + 1) q m).1 := by
        rw [iterPQ_fst]; omega
      have hy0 : y = (C.D _ _).zero := hB.1 _ _ hpN y
      rcases hd p q x hx y hy with ⟨hz, h1⟩
      rw [h1, pageMk_eq_zero_iff, hy0, (C.j _ _).map_zero]
      exact bBoundary_zero C m _ _
  · intro n p hpN
    have h_ker_eq : ∀ y : (C.D (iterPQ 0 n p).1 (iterPQ 0 n p).2).A,
        (iterIDown C (iterPQ 0 n p).1 (iterPQ 0 n p).2 N).fn y = (C.D _ _).zero ↔
        (iterI C 0 n p).fn y = (C.D 0 n).zero := by
      intro y
      have hN : p + (N - p) = N := Nat.add_sub_cancel' hpN
      have h_add_eq : C.D (iterPQDown (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 p).1
                                      (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 p).2 (N - p)).1
                          (iterPQDown (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 p).1
                                      (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 p).2 (N - p)).2 =
                      C.D (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 (p + (N - p))).1
                          (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 (p + (N - p))).2 := by
        apply congr (congrArg C.D _) _
        · rw [iterPQDown_fst, iterPQDown_fst, iterPQDown_fst]; omega
        · rw [iterPQDown_snd, iterPQDown_snd, iterPQDown_snd]; omega
      have h_add := iterIDown_add C (iterPQ 0 n p).1 (iterPQ 0 n p).2 p (N - p) y h_add_eq
      have h_r0 : (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 p).1 ≤ 0 := by
        rw [iterPQDown_fst, iterPQ_fst]; omega
      have h_inj := iterIDown_inj_of_le_zero C hB.2 (N - p) (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 p).1 (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 p).2 h_r0
      have h_eqN :
          (iterIDown C (iterPQ 0 n p).1 (iterPQ 0 n p).2 N).fn y = (C.D _ _).zero ↔
          (iterIDown C (iterPQ 0 n p).1 (iterPQ 0 n p).2 (p + (N - p))).fn y = (C.D _ _).zero :=
        Iff.of_eq (congrArg (fun M =>
          (iterIDown C (iterPQ 0 n p).1 (iterPQ 0 n p).2 M).fn y =
            (C.D (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 M).1
                 (iterPQDown (iterPQ 0 n p).1 (iterPQ 0 n p).2 M).2).zero) hN.symm)
      rw [h_eqN, ← h_add, abEqCast_eq_zero_iff]
      constructor
      · intro h0
        have h1 : (iterIDown C (iterPQ 0 n p).1 (iterPQ 0 n p).2 p).fn y = (C.D _ _).zero :=
          h_inj (h0.trans (iterIDown _ _ _ (N - p)).map_zero.symm)
        exact (iterIDown_zero_iff_iterI_zero C 0 n p y).mp h1
      · intro h0
        have h1 := (iterIDown_zero_iff_iterI_zero C 0 n p y).mpr h0
        rw [h1, (iterIDown _ _ _ (N - p)).map_zero]
    have h_wd : ∀ (y1 y2 : (C.D (iterPQ 0 n p).1 (iterPQ 0 n p).2).A),
        FiltSub C n (p + 1) ((C.D 0 n).add ((iterI C 0 n p).fn y1) ((C.D 0 n).neg ((iterI C 0 n p).fn y2))) ↔
        BBoundary C N (iterPQ 0 n p).1 (iterPQ 0 n p).2
          ((C.E _ _).add ((C.j _ _).fn y1) ((C.E _ _).neg ((C.j _ _).fn y2))) := by
      intro y1 y2
      constructor
      · rintro ⟨z, hz⟩
        simp only [iterI, abComp] at hz
        have h_sub : (iterI C 0 n p).fn ((C.D _ _).add ((C.D _ _).add y1 ((C.D _ _).neg y2))
            ((C.D _ _).neg ((C.i _ _).fn z))) = (C.D 0 n).zero := by
          rw [abHom_map_sub, abHom_map_sub, hz, (C.D 0 n).add_neg]
        refine ⟨(C.D _ _).add ((C.D _ _).add y1 ((C.D _ _).neg y2))
            ((C.D _ _).neg ((C.i _ _).fn z)), ?_, (h_ker_eq _).mpr h_sub⟩
        rw [abHom_map_sub, abHom_map_sub, abHom_eq_zero_of_exact (C.exact_D _ _) z,
            ab_neg_zero, (C.E _ _).add_zero]
      · rintro ⟨w, hw, hw0⟩
        have hj_sub : (C.j _ _).fn ((C.D _ _).add ((C.D _ _).add y1 ((C.D _ _).neg y2))
            ((C.D _ _).neg w)) = (C.E _ _).zero := by
          rw [abHom_map_sub, abHom_map_sub, hw, (C.E _ _).add_neg]
        rcases (C.exact_D _ _ _).mp hj_sub with ⟨z, hz⟩
        have h_iw : (iterI C 0 n p).fn w = (C.D 0 n).zero := (h_ker_eq w).mp hw0
        refine ⟨z, ?_⟩
        simp only [iterI, abComp]
        rw [hz, abHom_map_sub, abHom_map_sub, h_iw, ab_neg_zero, (C.D 0 n).add_zero]
    let Θ : AssocGraded C n p → PageObj C N (iterPQ 0 n p).1 (iterPQ 0 n p).2 :=
      Quot.lift
        (fun a =>
          let y := Classical.choose a.2
          pageMk C N _ _ ((C.j _ _).fn y) (zCycle_of_j C N _ _ y))
        (fun a b hab => by
          rw [pageMk_eq_iff]
          have h1 := Classical.choose_spec a.2
          have h2 := Classical.choose_spec b.2
          have hab' : FiltSub C n (p + 1)
              ((C.D 0 n).add ((iterI C 0 n p).fn (Classical.choose a.2))
                ((C.D 0 n).neg ((iterI C 0 n p).fn (Classical.choose b.2)))) := by
            rw [h1, h2]; exact hab
          exact (h_wd _ _).mp hab')
    have hΘ_mk : ∀ (y : (C.D (iterPQ 0 n p).1 (iterPQ 0 n p).2).A)
        (hz : ZCycle C N (iterPQ 0 n p).1 (iterPQ 0 n p).2 ((C.j _ _).fn y)),
        Θ (Quot.mk _ ⟨(iterI C 0 n p).fn y, ⟨y, rfl⟩⟩) =
          pageMk C N _ _ ((C.j _ _).fn y) hz := by
      intro y hz
      dsimp only [Θ]
      rw [pageMk_eq_iff]
      apply (h_wd _ _).mp
      rw [Classical.choose_spec (⟨y, rfl⟩ : FiltSub C n p ((iterI C 0 n p).fn y)),
          (C.D 0 n).add_neg]
      exact filtSub_zero C n (p + 1)
    refine ⟨Θ, ⟨?_, ?_⟩, hΘ_mk⟩
    · intro u1 u2 hu
      rcases Quot.exists_rep u1 with ⟨⟨x1, ⟨y1, rfl⟩⟩, rfl⟩
      rcases Quot.exists_rep u2 with ⟨⟨x2, ⟨y2, rfl⟩⟩, rfl⟩
      rw [hΘ_mk y1 (zCycle_of_j C N _ _ y1), hΘ_mk y2 (zCycle_of_j C N _ _ y2),
          pageMk_eq_iff] at hu
      exact Quot.sound ((h_wd y1 y2).mpr hu)
    · intro v
      refine Quot.inductionOn v ?_
      intro ⟨x, hx⟩
      rcases hx with ⟨y0, hy0⟩
      have hp_gt : (N : Int) < (iterPQ ((iterPQ 0 n p).1 + 1) (iterPQ 0 n p).2 N).1 := by
        rw [iterPQ_fst, iterPQ_fst]; omega
      have hy0_z : y0 = (C.D _ _).zero := hB.1 _ _ hp_gt y0
      have hkx : (C.k _ _).fn x = (C.D _ _).zero := by
        rw [← hy0, hy0_z, (iterI _ _ _ N).map_zero]
      rcases (C.exact_E _ _ x).mp hkx with ⟨y, hy⟩
      refine ⟨Quot.mk _ ⟨(iterI C 0 n p).fn y, ⟨y, rfl⟩⟩, ?_⟩
      rw [hΘ_mk y (zCycle_of_j C N _ _ y)]
      subst hy
      rfl

-- ============================================================================
-- Section 7: Part 4 — First-Quadrant Edge Isomorphism & 5-Term Exact Sequence
-- ============================================================================

private theorem fq_j_inj_q0 (C : ExactCouple) (hFQ : IsFirstQuadrant C) (p : Int) :
    Function.Injective (C.j p 0).fn :=
  abHom_inj_of_exact_zero (C.exact_D p 0) (hFQ.2 (p + 1) (0 - 1) (by omega))

private theorem fq_zCycle1_q0 (C : ExactCouple) (hFQ : IsFirstQuadrant C) (p : Int)
    (x : (C.E p 0).A) (hx : ZCycle C 1 p 0 x) :
    ∃ w : (C.D p 0).A, (C.j p 0).fn w = x := by
  rcases hx with ⟨y, hy⟩
  have hy0 : y = (C.D _ _).zero := hFQ.2 _ _ (by rw [iterPQ_snd]; omega) y
  rw [hy0, (iterI _ _ _ 1).map_zero] at hy
  exact (C.exact_E p 0 x).mp hy.symm

private theorem fq_bBoundary1_p0 (C : ExactCouple) (hFQ : IsFirstQuadrant C) (q : Int)
    (x : (C.E 0 q).A) :
    BBoundary C 1 0 q x ↔ x = (C.E 0 q).zero := by
  constructor
  · rintro ⟨w, hw, hw0⟩
    simp only [iterIDown, abComp, abId] at hw0
    have h_inj := iDown_inj_of_E_zero C 0 q (hFQ.1 (0 - 1) q (Or.inl (by omega)))
    have hwz : w = (C.D 0 q).zero := h_inj (hw0.trans (C.iDown 0 q).map_zero.symm)
    rw [← hw, hwz, (C.j 0 q).map_zero]
  · intro h
    rw [h]
    exact bBoundary_zero C 1 0 q

private theorem fq_iDown1_zero_iff (C : ExactCouple) (p : Int) (w : (C.D (p + 1) 0).A) :
    (iterIDown C (p + 1) 0 1).fn w = (C.D _ _).zero ↔ (C.i p 1).fn w = (C.D p 1).zero := by
  have h : C.D ((p + 1) - 1) (0 + 1) = C.D p 1 := by
    apply congr (congrArg C.D _) _ <;> omega
  have h_eq : (abEqCast h).fn ((C.iDown (p + 1) 0).fn w) = (C.i p 1).fn w :=
    iDown_eq_i_cast C p 1 w h
  change (C.iDown (p + 1) 0).fn w = (C.D ((p + 1) - 1) (0 + 1)).zero ↔ (C.i p 1).fn w = (C.D p 1).zero
  rw [← h_eq, abEqCast_eq_zero_iff]

theorem part4_five_term (C : ExactCouple)
    (d2 : ∀ p q, PageObj C 1 p q → PageObj C 1 (iterPQ (p + 1) q 1).1 (iterPQ (p + 1) q 1).2)
    (hFQ : IsFirstQuadrant C) (hd2 : IsVerdierDiff C 1 d2) :
    (∃ e0 : (C.D 0 0).A → PageObj C 1 0 0,
      Function.Bijective e0 ∧
      ∀ (x : (C.D 0 0).A) (hx : ZCycle C 1 0 0 ((C.j 0 0).fn x)),
        e0 x = pageMk C 1 0 0 ((C.j 0 0).fn x) hx) ∧
    (∃ (α : PageObj C 1 1 0 → (C.D 0 1).A)
       (β : (C.D 0 1).A → PageObj C 1 0 1)
       (γ : PageObj C 1 2 0 → (C.D 0 2).A),
      (∀ (w : (C.D 1 0).A) (hw : ZCycle C 1 1 0 ((C.j 1 0).fn w)),
        α (pageMk C 1 1 0 ((C.j 1 0).fn w) hw) = (C.i 0 1).fn w) ∧
      (∀ (x : (C.D 0 1).A) (hx : ZCycle C 1 0 1 ((C.j 0 1).fn x)),
        β x = pageMk C 1 0 1 ((C.j 0 1).fn x) hx) ∧
      (∀ (y : (C.D 2 0).A) (hy : ZCycle C 1 2 0 ((C.j 2 0).fn y)),
        γ (pageMk C 1 2 0 ((C.j 2 0).fn y) hy) = (C.i 0 2).fn ((C.i 1 1).fn y)) ∧
      Function.Injective α ∧
      (∀ x : (C.D 0 1).A, β x = pageZero C 1 0 1 ↔ ∃ u, α u = x) ∧
      (∀ u : PageObj C 1 0 1, d2 0 1 u = pageZero C 1 2 0 ↔ ∃ x, β x = u) ∧
      (∀ v : PageObj C 1 2 0, γ v = (C.D 0 2).zero ↔ ∃ u, d2 0 1 u = v)) := by
  constructor
  · let e0 : (C.D 0 0).A → PageObj C 1 0 0 :=
      fun x => pageMk C 1 0 0 ((C.j 0 0).fn x) (zCycle_of_j C 1 0 0 x)
    refine ⟨e0, ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · intro x1 x2 h
      rw [pageMk_eq_iff, fq_bBoundary1_p0 C hFQ 0, ab_sub_eq_zero_iff] at h
      exact fq_j_inj_q0 C hFQ 0 h
    · intro u
      refine Quot.inductionOn u ?_
      intro ⟨x, hx⟩
      rcases fq_zCycle1_q0 C hFQ 0 x hx with ⟨w, rfl⟩
      exact ⟨w, rfl⟩
  · let α : PageObj C 1 1 0 → (C.D 0 1).A :=
      Quot.lift
        (fun a => (C.i 0 1).fn (Classical.choose (fq_zCycle1_q0 C hFQ 1 a.1 a.2)))
        (fun a b hab => by
          rcases hab with ⟨w, hw, hw0⟩
          have hw1 : (C.i 0 1).fn w = (C.D 0 1).zero := (fq_iDown1_zero_iff C 0 w).mp hw0
          let wa := Classical.choose (fq_zCycle1_q0 C hFQ 1 a.1 a.2)
          let wb := Classical.choose (fq_zCycle1_q0 C hFQ 1 b.1 b.2)
          have hwa : (C.j 1 0).fn wa = a.1 := Classical.choose_spec (fq_zCycle1_q0 C hFQ 1 a.1 a.2)
          have hwb : (C.j 1 0).fn wb = b.1 := Classical.choose_spec (fq_zCycle1_q0 C hFQ 1 b.1 b.2)
          have hj_eq : (C.j 1 0).fn w = (C.j 1 0).fn ((C.D 1 0).add wa ((C.D 1 0).neg wb)) := by
            rw [hw, abHom_map_sub, hwa, hwb]
          have h_eq := fq_j_inj_q0 C hFQ 1 hj_eq
          rw [h_eq] at hw1
          have hw1' : (C.D 0 1).add ((C.i 0 1).fn wa) ((C.D 0 1).neg ((C.i 0 1).fn wb)) = (C.D 0 1).zero :=
            (abHom_map_sub (C.i 0 1) wa wb).symm.trans hw1
          exact (ab_sub_eq_zero_iff (C.D 0 1) _ _).mp hw1')
    let β : (C.D 0 1).A → PageObj C 1 0 1 :=
      fun x => pageMk C 1 0 1 ((C.j 0 1).fn x) (zCycle_of_j C 1 0 1 x)
    let γ : PageObj C 1 2 0 → (C.D 0 2).A :=
      Quot.lift
        (fun a => (C.i 0 2).fn ((C.i 1 1).fn (Classical.choose (fq_zCycle1_q0 C hFQ 2 a.1 a.2))))
        (fun a b hab => by
          rcases hab with ⟨w, hw, hw0⟩
          have hw1 : (C.i 1 1).fn w = (C.D 1 1).zero := (fq_iDown1_zero_iff C 1 w).mp hw0
          let wa := Classical.choose (fq_zCycle1_q0 C hFQ 2 a.1 a.2)
          let wb := Classical.choose (fq_zCycle1_q0 C hFQ 2 b.1 b.2)
          have hwa : (C.j 2 0).fn wa = a.1 := Classical.choose_spec (fq_zCycle1_q0 C hFQ 2 a.1 a.2)
          have hwb : (C.j 2 0).fn wb = b.1 := Classical.choose_spec (fq_zCycle1_q0 C hFQ 2 b.1 b.2)
          have hj_eq : (C.j 2 0).fn w = (C.j 2 0).fn ((C.D 2 0).add wa ((C.D 2 0).neg wb)) := by
            rw [hw, abHom_map_sub, hwa, hwb]
          have h_eq := fq_j_inj_q0 C hFQ 2 hj_eq
          rw [h_eq] at hw1
          have hw1' : (C.D 1 1).add ((C.i 1 1).fn wa) ((C.D 1 1).neg ((C.i 1 1).fn wb)) = (C.D 1 1).zero :=
            (abHom_map_sub (C.i 1 1) wa wb).symm.trans hw1
          have hi1 : (C.i 1 1).fn wa = (C.i 1 1).fn wb :=
            (ab_sub_eq_zero_iff (C.D 1 1) _ _).mp hw1' 
          exact congrArg (C.i 0 2).fn hi1)
    have hα_mk : ∀ (w : (C.D 1 0).A) (hw : ZCycle C 1 1 0 ((C.j 1 0).fn w)),
        α (pageMk C 1 1 0 ((C.j 1 0).fn w) hw) = (C.i 0 1).fn w := by
      intro w hw
      dsimp only [α]
      have h_eq := fq_j_inj_q0 C hFQ 1 (Classical.choose_spec (fq_zCycle1_q0 C hFQ 1 _ hw))
      exact congrArg (C.i 0 1).fn h_eq
    have hγ_mk : ∀ (y : (C.D 2 0).A) (hy : ZCycle C 1 2 0 ((C.j 2 0).fn y)),
        γ (pageMk C 1 2 0 ((C.j 2 0).fn y) hy) = (C.i 0 2).fn ((C.i 1 1).fn y) := by
      intro y hy
      dsimp only [γ]
      have h_eq := fq_j_inj_q0 C hFQ 2 (Classical.choose_spec (fq_zCycle1_q0 C hFQ 2 _ hy))
      exact congrArg (fun z => (C.i 0 2).fn ((C.i 1 1).fn z)) h_eq
    refine ⟨α, β, γ, hα_mk, fun _ _ => rfl, hγ_mk, ?_, ?_, ?_, ?_⟩
    · intro u1 u2 hu
      rcases Quot.exists_rep u1 with ⟨⟨x1, hx1⟩, rfl⟩
      rcases Quot.exists_rep u2 with ⟨⟨x2, hx2⟩, rfl⟩
      rcases fq_zCycle1_q0 C hFQ 1 x1 hx1 with ⟨w1, rfl⟩
      rcases fq_zCycle1_q0 C hFQ 1 x2 hx2 with ⟨w2, rfl⟩
      change α (pageMk C 1 1 0 ((C.j 1 0).fn w1) hx1) = α (pageMk C 1 1 0 ((C.j 1 0).fn w2) hx2) at hu
      rw [hα_mk w1 hx1, hα_mk w2 hx2] at hu
      change pageMk C 1 1 0 ((C.j 1 0).fn w1) hx1 = pageMk C 1 1 0 ((C.j 1 0).fn w2) hx2
      rw [pageMk_eq_iff]
      refine ⟨(C.D 1 0).add w1 ((C.D 1 0).neg w2), abHom_map_sub (C.j 1 0) w1 w2, ?_⟩
      exact (fq_iDown1_zero_iff C 0 _).mpr ((abHom_map_sub (C.i 0 1) w1 w2).trans (by rw [hu, (C.D 0 1).add_neg]))
    · intro x
      rw [pageMk_eq_zero_iff, fq_bBoundary1_p0 C hFQ 1, C.exact_D 0 1 x]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨pageMk C 1 1 0 ((C.j 1 0).fn w) (zCycle_of_j C 1 1 0 w), by rw [hα_mk, hw]⟩
      · rintro ⟨u, hu⟩
        rcases Quot.exists_rep u with ⟨⟨z, hz⟩, rfl⟩
        rcases fq_zCycle1_q0 C hFQ 1 z hz with ⟨w, rfl⟩
        change α (pageMk C 1 1 0 ((C.j 1 0).fn w) hz) = x at hu
        rw [hα_mk] at hu
        exact ⟨w, hu⟩
    · intro u
      rcases Quot.exists_rep u with ⟨⟨x, hx⟩, rfl⟩
      have ⟨y0, hy0⟩ := hx
      let y : (C.D 2 0).A := y0
      have hy : (C.i 1 1).fn y = (C.k 0 1).fn x := hy0
      rcases hd2 0 1 x hx y0 hy0 with ⟨hjy, hdu⟩
      have hdu' : d2 0 1 (pageMk C 1 0 1 x hx) =
          pageMk C 1 2 0 ((C.j 2 0).fn y) (zCycle_of_j C 1 2 0 y) := hdu
      change @Eq (PageObj C 1 2 0) (d2 0 1 (pageMk C 1 0 1 x hx)) (pageZero C 1 2 0) ↔
        ∃ z, β z = pageMk C 1 0 1 x hx
      have hdu'' : @Eq (PageObj C 1 2 0) (d2 0 1 (pageMk C 1 0 1 x hx))
          (pageMk C 1 2 0 ((C.j 2 0).fn y) (zCycle_of_j C 1 2 0 y)) := hdu'
      rw [hdu'', pageMk_eq_zero_iff]
      constructor
      · rintro ⟨w, hw, hw0⟩
        have hyw : y = w := fq_j_inj_q0 C hFQ 2 hw.symm
        have hiw : (C.i 1 1).fn w = (C.D 1 1).zero := (fq_iDown1_zero_iff C 1 w).mp hw0
        have hkx : (C.k 0 1).fn x = (C.D 1 1).zero := by
          rw [← hy, hyw]
          exact hiw
        rcases (C.exact_E 0 1 x).mp hkx with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        dsimp only [β]
        rw [pageMk_eq_iff, hz, (C.E 0 1).add_neg]
        exact bBoundary_zero C 1 0 1
      · rintro ⟨z, hz⟩
        dsimp only [β] at hz
        rw [pageMk_eq_iff, fq_bBoundary1_p0 C hFQ 1, ab_sub_eq_zero_iff] at hz
        have hkx : (C.k 0 1).fn x = (C.D 1 1).zero := by
          rw [← hz]
          exact abHom_eq_zero_of_exact (C.exact_E 0 1) z
        refine ⟨y, rfl, ?_⟩
        exact (fq_iDown1_zero_iff C 1 y).mpr (hy.trans hkx)
    · intro v
      rcases Quot.exists_rep v with ⟨⟨z, hz⟩, rfl⟩
      rcases fq_zCycle1_q0 C hFQ 2 z hz with ⟨y, rfl⟩
      change γ (pageMk C 1 2 0 ((C.j 2 0).fn y) hz) = (C.D 0 2).zero ↔
        ∃ u, d2 0 1 u = pageMk C 1 2 0 ((C.j 2 0).fn y) hz
      rw [hγ_mk y hz]
      constructor
      · intro h0
        have h_ex := C.exact_D' 0 1 ((C.i 1 1).fn y)
        have h_cast : (abComp (C.i 0 (1 + 1))
            (abEqCast (congrArg (C.D (0 + 1)) (Int.add_sub_cancel 1 1).symm))).fn ((C.i 1 1).fn y) =
            (C.D 0 2).zero := h0
        rcases h_ex.mp h_cast with ⟨u0, hu0⟩
        have hu0z : ZCycle C 1 0 1 u0 := ⟨y, hu0.symm⟩
        refine ⟨pageMk C 1 0 1 u0 hu0z, ?_⟩
        rcases hd2 0 1 u0 hu0z y hu0.symm with ⟨hjy, hdu⟩
        exact hdu
      · rintro ⟨u, hu⟩
        rcases Quot.exists_rep u with ⟨⟨x, hx⟩, rfl⟩
        have ⟨y0, hy0⟩ := hx
        let y' : (C.D 2 0).A := y0
        have hy' : (C.i 1 1).fn y' = (C.k 0 1).fn x := hy0
        rcases hd2 0 1 x hx y0 hy0 with ⟨hjy', hdu⟩
        change d2 0 1 (pageMk C 1 0 1 x hx) = pageMk C 1 2 0 ((C.j 2 0).fn y) hz at hu
        rw [hdu] at hu
        have hu' : pageMk C 1 2 0 ((C.j 2 0).fn y') (zCycle_of_j C 1 2 0 y') =
            pageMk C 1 2 0 ((C.j 2 0).fn y) hz := hu
        rw [pageMk_eq_iff] at hu'
        rcases hu' with ⟨w, hw, hw0⟩
        have hw1 : (C.i 1 1).fn w = (C.D 1 1).zero := (fq_iDown1_zero_iff C 1 w).mp hw0
        have hj_eq : (C.j 2 0).fn w = (C.j 2 0).fn ((C.D 2 0).add y' ((C.D 2 0).neg y)) := by
          rw [hw, abHom_map_sub]
        have h_eq := fq_j_inj_q0 C hFQ 2 hj_eq
        rw [h_eq] at hw1
        have hw1' : (C.D 1 1).add ((C.i 1 1).fn y') ((C.D 1 1).neg ((C.i 1 1).fn y)) = (C.D 1 1).zero :=
          (abHom_map_sub (C.i 1 1) y' y).symm.trans hw1
        have hi_eq : (C.i 1 1).fn y' = (C.i 1 1).fn y :=
          (ab_sub_eq_zero_iff (C.D 1 1) _ _).mp hw1' 
        have h_ex := C.exact_D' 0 1 ((C.k 0 1).fn x)
        have h_zero : (abComp (C.i 0 (1 + 1))
            (abEqCast (congrArg (C.D (0 + 1)) (Int.add_sub_cancel 1 1).symm))).fn ((C.k 0 1).fn x) =
            (C.D 0 2).zero := h_ex.mpr ⟨x, rfl⟩
        have h_i11_y : (C.i 1 1).fn y = (C.k 0 1).fn x := hi_eq.symm.trans hy'
        rw [h_i11_y]
        exact h_zero

-- ============================================================================
-- Section 8: Part 5 — Concrete Non-Degenerate Witness
-- ============================================================================

private def abZero : AbGrp where
  A := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl

private def abInt : AbGrp where
  A := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg

private def intOne : abInt.A := (1 : Int)

private theorem intOne_ne_zero : intOne ≠ abInt.zero := by intro h; change (1 : Int) = 0 at h; omega

private def abZeroHom (G H : AbGrp) : AbHom G H where
  fn := fun _ => H.zero
  map_zero := rfl
  map_add := fun _ _ => (H.add_zero H.zero).symm

private def witHX (p n : Int) : AbGrp :=
  if (p ≤ 1 ∧ n = 1) ∨ ((p = 1 ∨ p = 2) ∧ n = 2) then abInt else abZero

private def witHC (p n : Int) : AbGrp :=
  if (p = 0 ∧ n = 1) ∨ (p = 1 ∧ n = 1) ∨ (p = 2 ∧ n = 2) then abInt else abZero

private def witMap (P Q : Prop) [Decidable P] [Decidable Q] (h : P → Q → Bool) :
    AbHom (if P then abInt else abZero) (if Q then abInt else abZero) :=
  if hP : P then
    if hQ : Q then
      if h hP hQ then
        abComp (abEqCast (if_pos hQ).symm) (abEqCast (if_pos hP))
      else
        abZeroHom _ _
    else
      abZeroHom _ _
  else
    abZeroHom _ _

private theorem witMap_pos_true {P Q : Prop} [Decidable P] [Decidable Q]
    {h : P → Q → Bool} (hP : P) (hQ : Q) (hb : h hP hQ = true) :
    witMap P Q h = abComp (abEqCast (if_pos hQ).symm) (abEqCast (if_pos hP)) := by
  unfold witMap
  rw [dif_pos hP, dif_pos hQ, if_pos hb]

private theorem witMap_zero_of_false {P Q : Prop} [Decidable P] [Decidable Q]
    {h : P → Q → Bool} (hf : ∀ hP hQ, h hP hQ = false) :
    witMap P Q h = abZeroHom _ _ := by
  unfold witMap
  split
  · rename_i hP
    split
    · rename_i hQ
      rw [hf hP hQ]; rfl
    · rfl
  · rfl

private theorem isExact_id_zero {G H K : AbGrp} (hGH : G = H)
    (f : AbHom G H) (hf : f = abEqCast hGH) (g : AbHom H K) (hg : g = abZeroHom H K) :
    IsExact f g := by
  subst hf; subst hg; subst hGH
  intro y
  exact ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

private theorem isExact_zero_id {G H K : AbGrp} (hHK : H = K)
    (f : AbHom G H) (hf : f = abZeroHom G H) (g : AbHom H K) (hg : g = abEqCast hHK) :
    IsExact f g := by
  subst hf; subst hg; subst hHK
  intro y
  exact ⟨fun h => ⟨G.zero, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

private theorem isExact_at_abZero {G K : AbGrp} (f : AbHom G abZero) (g : AbHom abZero K) :
    IsExact f g := by
  intro y
  cases y
  exact ⟨fun _ => ⟨G.zero, rfl⟩, fun _ => g.map_zero⟩

private theorem isExact_if_false {P : Prop} [Decidable P] (hP : ¬ P)
    {G K : AbGrp} (f : AbHom G (if P then abInt else abZero))
    (g : AbHom (if P then abInt else abZero) K) :
    IsExact f g := by
  have heq : (if P then abInt else abZero) = abZero := if_neg hP
  generalize h : (if P then abInt else abZero) = M at f g heq
  subst heq
  exact isExact_at_abZero f g

private def witU (p n : Int) : AbHom (witHX (p + 1) n) (witHX p n) :=
  witMap _ _ (fun _ _ => decide ((p ≤ 0 ∧ n = 1) ∨ (p = 1 ∧ n = 2)))

private def witV (p n : Int) : AbHom (witHX p n) (witHC p n) :=
  witMap _ _ (fun _ _ => decide ((p = 1 ∧ n = 1) ∨ (p = 2 ∧ n = 2)))

private def witW (p n : Int) : AbHom (witHC p n) (witHX (p + 1) (n + 1)) :=
  witMap _ _ (fun _ _ => decide (p = 0 ∧ n = 1))

private theorem abComp_eqCast_eq {G H : AbGrp} (hG : G = abInt) (hH : H = abInt) :
    abComp (abEqCast hH.symm) (abEqCast hG) = abEqCast (hG.trans hH.symm) := by
  subst hG; subst hH; rfl

private theorem witMap_pos_true_eq {P Q : Prop} [Decidable P] [Decidable Q]
    {h : P → Q → Bool} (hP : P) (hQ : Q) (hb : h hP hQ = true)
    (heq : (if P then abInt else abZero) = (if Q then abInt else abZero)) :
    witMap P Q h = abEqCast heq := by
  rw [witMap_pos_true hP hQ hb]
  exact abComp_eqCast_eq (if_pos hP) (if_pos hQ)

private def witnessTower : FilteredTriTower where
  HX := witHX
  HC := witHC
  u := witU
  v := witV
  w := witW
  exact_X := fun p n => by
    by_cases hM : (p ≤ 1 ∧ n = 1) ∨ ((p = 1 ∨ p = 2) ∧ n = 2)
    · rcases hM with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · by_cases hp0 : p ≤ 0
        · have h1 : ((p + 1 ≤ 1 ∧ (1 : Int) = 1) ∨ ((p + 1 = 1 ∨ p + 1 = 2) ∧ (1 : Int) = 2)) :=
            Or.inl ⟨by omega, rfl⟩
          have h2 : ((p ≤ 1 ∧ (1 : Int) = 1) ∨ ((p = 1 ∨ p = 2) ∧ (1 : Int) = 2)) :=
            Or.inl ⟨hp, rfl⟩
          have hu : witU p 1 = abEqCast ((if_pos h1).trans (if_pos h2).symm) := by
            unfold witU
            exact witMap_pos_true_eq h1 h2 (by simp [hp0]) _
          have hv : witV p 1 = abZeroHom _ _ := by
            unfold witV
            exact witMap_zero_of_false (fun _ _ => by simp; omega)
          exact isExact_id_zero _ _ hu _ hv
        · have hp1 : p = 1 := by omega
          subst hp1
          have h2 : (((1 : Int) ≤ 1 ∧ (1 : Int) = 1) ∨ (((1 : Int) = 1 ∨ (1 : Int) = 2) ∧ (1 : Int) = 2)) :=
            Or.inl ⟨by omega, rfl⟩
          have h3 : (((1 : Int) = 0 ∧ (1 : Int) = 1) ∨ ((1 : Int) = 1 ∧ (1 : Int) = 1) ∨ ((1 : Int) = 2 ∧ (1 : Int) = 2)) :=
            Or.inr (Or.inl ⟨rfl, rfl⟩)
          have hu : witU 1 1 = abZeroHom _ _ := by
            unfold witU
            exact witMap_zero_of_false (fun _ _ => by decide)
          have hv : witV 1 1 = abEqCast ((if_pos h2).trans (if_pos h3).symm) := by
            unfold witV
            exact witMap_pos_true_eq h2 h3 (by decide) _
          exact isExact_zero_id _ _ hu _ hv
      · rcases hp with rfl | rfl
        · have h1 : (((1 : Int) + 1 ≤ 1 ∧ (2 : Int) = 1) ∨ (((1 : Int) + 1 = 1 ∨ (1 : Int) + 1 = 2) ∧ (2 : Int) = 2)) :=
            Or.inr ⟨Or.inr rfl, rfl⟩
          have h2 : (((1 : Int) ≤ 1 ∧ (2 : Int) = 1) ∨ (((1 : Int) = 1 ∨ (1 : Int) = 2) ∧ (2 : Int) = 2)) :=
            Or.inr ⟨Or.inl rfl, rfl⟩
          have hu : witU 1 2 = abEqCast ((if_pos h1).trans (if_pos h2).symm) := by
            unfold witU
            exact witMap_pos_true_eq h1 h2 (by decide) _
          have hv : witV 1 2 = abZeroHom _ _ := by
            unfold witV
            exact witMap_zero_of_false (fun _ _ => by decide)
          exact isExact_id_zero _ _ hu _ hv
        · have h2 : (((2 : Int) ≤ 1 ∧ (2 : Int) = 1) ∨ (((2 : Int) = 1 ∨ (2 : Int) = 2) ∧ (2 : Int) = 2)) :=
            Or.inr ⟨Or.inr rfl, rfl⟩
          have h3 : (((2 : Int) = 0 ∧ (2 : Int) = 1) ∨ ((2 : Int) = 1 ∧ (2 : Int) = 1) ∨ ((2 : Int) = 2 ∧ (2 : Int) = 2)) :=
            Or.inr (Or.inr ⟨rfl, rfl⟩)
          have hu : witU 2 2 = abZeroHom _ _ := by
            unfold witU
            exact witMap_zero_of_false (fun _ _ => by decide)
          have hv : witV 2 2 = abEqCast ((if_pos h2).trans (if_pos h3).symm) := by
            unfold witV
            exact witMap_pos_true_eq h2 h3 (by decide) _
          exact isExact_zero_id _ _ hu _ hv
    · exact isExact_if_false hM _ _
  exact_C := fun p n => by
    by_cases hM : (p = 0 ∧ n = 1) ∨ (p = 1 ∧ n = 1) ∨ (p = 2 ∧ n = 2)
    · rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h2 : (((0 : Int) = 0 ∧ (1 : Int) = 1) ∨ ((0 : Int) = 1 ∧ (1 : Int) = 1) ∨ ((0 : Int) = 2 ∧ (1 : Int) = 2)) :=
          Or.inl ⟨rfl, rfl⟩
        have h3 : (((0 : Int) + 1 ≤ 1 ∧ (1 : Int) + 1 = 1) ∨ (((0 : Int) + 1 = 1 ∨ (0 : Int) + 1 = 2) ∧ (1 : Int) + 1 = 2)) :=
          Or.inr ⟨Or.inl rfl, rfl⟩
        have hv : witV 0 1 = abZeroHom _ _ := by
          unfold witV
          exact witMap_zero_of_false (fun _ _ => by decide)
        have hw : witW 0 1 = abEqCast ((if_pos h2).trans (if_pos h3).symm) := by
          unfold witW
          exact witMap_pos_true_eq h2 h3 (by decide) _
        exact isExact_zero_id _ _ hv _ hw
      · have h1 : (((1 : Int) ≤ 1 ∧ (1 : Int) = 1) ∨ (((1 : Int) = 1 ∨ (1 : Int) = 2) ∧ (1 : Int) = 2)) :=
          Or.inl ⟨by omega, rfl⟩
        have h2 : (((1 : Int) = 0 ∧ (1 : Int) = 1) ∨ ((1 : Int) = 1 ∧ (1 : Int) = 1) ∨ ((1 : Int) = 2 ∧ (1 : Int) = 2)) :=
          Or.inr (Or.inl ⟨rfl, rfl⟩)
        have hv : witV 1 1 = abEqCast ((if_pos h1).trans (if_pos h2).symm) := by
          unfold witV
          exact witMap_pos_true_eq h1 h2 (by decide) _
        have hw : witW 1 1 = abZeroHom _ _ := by
          unfold witW
          exact witMap_zero_of_false (fun _ _ => by decide)
        exact isExact_id_zero _ _ hv _ hw
      · have h1 : (((2 : Int) ≤ 1 ∧ (2 : Int) = 1) ∨ (((2 : Int) = 1 ∨ (2 : Int) = 2) ∧ (2 : Int) = 2)) :=
          Or.inr ⟨Or.inr rfl, rfl⟩
        have h2 : (((2 : Int) = 0 ∧ (2 : Int) = 1) ∨ ((2 : Int) = 1 ∧ (2 : Int) = 1) ∨ ((2 : Int) = 2 ∧ (2 : Int) = 2)) :=
          Or.inr (Or.inr ⟨rfl, rfl⟩)
        have hv : witV 2 2 = abEqCast ((if_pos h1).trans (if_pos h2).symm) := by
          unfold witV
          exact witMap_pos_true_eq h1 h2 (by decide) _
        have hw : witW 2 2 = abZeroHom _ _ := by
          unfold witW
          exact witMap_zero_of_false (fun _ _ => by decide)
        exact isExact_id_zero _ _ hv _ hw
    · exact isExact_if_false hM _ _
  exact_X' := fun p n => by
    by_cases hM : (p + 1 ≤ 1 ∧ n + 1 = 1) ∨ ((p + 1 = 1 ∨ p + 1 = 2) ∧ n + 1 = 2)
    · rcases hM with ⟨hp, hn⟩ | ⟨hp, hn⟩
      · have hn0 : n = 0 := by omega
        subst hn0
        have hp0 : p ≤ 0 := by omega
        have h2 : ((p + 1 ≤ 1 ∧ (0 : Int) + 1 = 1) ∨ ((p + 1 = 1 ∨ p + 1 = 2) ∧ (0 : Int) + 1 = 2)) :=
          Or.inl ⟨hp, rfl⟩
        have h3 : ((p ≤ 1 ∧ (0 : Int) + 1 = 1) ∨ ((p = 1 ∨ p = 2) ∧ (0 : Int) + 1 = 2)) :=
          Or.inl ⟨by omega, rfl⟩
        have hw : witW p 0 = abZeroHom _ _ := by
          unfold witW
          exact witMap_zero_of_false (fun _ _ => by simp)
        have hu : witU p (0 + 1) = abEqCast ((if_pos h2).trans (if_pos h3).symm) := by
          unfold witU
          exact witMap_pos_true_eq h2 h3 (by simp [hp0]) _
        exact isExact_zero_id _ _ hw _ hu
      · have hn1 : n = 1 := by omega
        subst hn1
        rcases hp with hp | hp
        · have hp0 : p = 0 := by omega
          subst hp0
          have h1 : (((0 : Int) = 0 ∧ (1 : Int) = 1) ∨ ((0 : Int) = 1 ∧ (1 : Int) = 1) ∨ ((0 : Int) = 2 ∧ (1 : Int) = 2)) :=
            Or.inl ⟨rfl, rfl⟩
          have h2 : (((0 : Int) + 1 ≤ 1 ∧ (1 : Int) + 1 = 1) ∨ (((0 : Int) + 1 = 1 ∨ (0 : Int) + 1 = 2) ∧ (1 : Int) + 1 = 2)) :=
            Or.inr ⟨Or.inl rfl, rfl⟩
          have hw : witW 0 1 = abEqCast ((if_pos h1).trans (if_pos h2).symm) := by
            unfold witW
            exact witMap_pos_true_eq h1 h2 (by decide) _
          have hu : witU 0 (1 + 1) = abZeroHom _ _ := by
            unfold witU
            exact witMap_zero_of_false (fun _ _ => by decide)
          exact isExact_id_zero _ _ hw _ hu
        · have hp1 : p = 1 := by omega
          subst hp1
          have h2 : (((1 : Int) + 1 ≤ 1 ∧ (1 : Int) + 1 = 1) ∨ (((1 : Int) + 1 = 1 ∨ (1 : Int) + 1 = 2) ∧ (1 : Int) + 1 = 2)) :=
            Or.inr ⟨Or.inr rfl, rfl⟩
          have h3 : (((1 : Int) ≤ 1 ∧ (1 : Int) + 1 = 1) ∨ (((1 : Int) = 1 ∨ (1 : Int) = 2) ∧ (1 : Int) + 1 = 2)) :=
            Or.inr ⟨Or.inl rfl, rfl⟩
          have hw : witW 1 1 = abZeroHom _ _ := by
            unfold witW
            exact witMap_zero_of_false (fun _ _ => by decide)
          have hu : witU 1 (1 + 1) = abEqCast ((if_pos h2).trans (if_pos h3).symm) := by
            unfold witU
            exact witMap_pos_true_eq h2 h3 (by decide) _
          exact isExact_zero_id _ _ hw _ hu
    · exact isExact_if_false hM _ _

private theorem eq_zero_of_eq_abZero {G : AbGrp} (h : G = abZero) (x : G.A) : x = G.zero := by
  subst h
  cases x
  rfl

theorem part5_witness :
    ∃ (T : FilteredTriTower) (C : ExactCouple)
      (d2 : ∀ p q, PageObj C 1 p q → PageObj C 1 (iterPQ (p + 1) q 1).1 (iterPQ (p + 1) q 1).2),
      (∀ p q, C.D p q = T.HX p (p + q)) ∧
      (∀ p q, C.E p q = T.HC p (p + q)) ∧
      IsBoundedCouple C 2 ∧
      IsFirstQuadrant C ∧
      IsVerdierDiff C 1 d2 ∧
      (∃ u : PageObj C 1 0 1, d2 0 1 u ≠ pageZero C 1 2 0) ∧
      (∃ u : PageObj C 1 1 0, u ≠ pageZero C 1 1 0) := by
  let C := exactCoupleOfTower witnessTower
  let d2 := verdierDiff C 1
  have hB : IsBoundedCouple C 2 := by
    constructor
    · intro p q hp y
      apply eq_zero_of_eq_abZero
      change witHX p (p + q) = abZero
      unfold witHX
      exact if_neg (by omega)
    · intro p q hp x
      apply eq_zero_of_eq_abZero
      change witHC p (p + q) = abZero
      unfold witHC
      exact if_neg (by omega)
  have hFQ : IsFirstQuadrant C := by
    constructor
    · intro p q hpq x
      apply eq_zero_of_eq_abZero
      change witHC p (p + q) = abZero
      unfold witHC
      exact if_neg (by omega)
    · intro p q hq y
      apply eq_zero_of_eq_abZero
      change witHX p (p + q) = abZero
      unfold witHX
      exact if_neg (by omega)
  refine ⟨witnessTower, C, d2, fun _ _ => rfl, fun _ _ => rfl, hB, hFQ,
          verdierDiff_isVerdierDiff C 1, ?_, ?_⟩
  · have hE01 : C.E 0 1 = abInt := by
      change witHC 0 (0 + 1) = abInt; unfold witHC; exact if_pos (Or.inl ⟨rfl, rfl⟩)
    have hD20 : C.D 2 0 = abInt := by
      change witHX 2 (2 + 0) = abInt; unfold witHX; exact if_pos (Or.inr ⟨Or.inr rfl, rfl⟩)
    have hD11 : C.D 1 1 = abInt := by
      change witHX 1 (1 + 1) = abInt; unfold witHX; exact if_pos (Or.inr ⟨Or.inl rfl, rfl⟩)
    have hD20' : witHX (1 + 1) (1 + 1) = abInt := by
      unfold witHX; exact if_pos (Or.inr ⟨Or.inr rfl, rfl⟩)
    have hD11' : witHX (0 + 1) ((0 + 1) + 1) = abInt := by
      unfold witHX; exact if_pos (Or.inr ⟨Or.inl rfl, rfl⟩)
    have hu : witU 1 (1 + 1) = abEqCast (hD20'.trans hD11.symm) := by
      unfold witU
      exact witMap_pos_true_eq (Or.inr ⟨Or.inr rfl, rfl⟩) (Or.inr ⟨Or.inl rfl, rfl⟩) (by decide) _
    have hw : witW 0 (0 + 1) = abEqCast (hE01.trans hD11'.symm) := by
      unfold witW
      exact witMap_pos_true_eq (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨Or.inl rfl, rfl⟩) (by decide) _
    have h_i11 : ∀ z : (C.D 2 0).A, (C.i 1 1).fn z = (abEqCast (hD20.trans hD11.symm)).fn z := by
      intro z
      dsimp only [C, exactCoupleOfTower, abComp, witnessTower]
      rw [hu]
      exact abEqCast_trans _ _ z
    have h_k01 : ∀ z : (C.E 0 1).A, (C.k 0 1).fn z = (abEqCast (hE01.trans hD11.symm)).fn z := by
      intro z
      dsimp only [C, exactCoupleOfTower, abComp, witnessTower]
      rw [hw]
      exact abEqCast_trans _ _ z
    let x1 : (C.E 0 1).A := (abEqCast hE01.symm).fn intOne
    let y1 : (C.D 2 0).A := (abEqCast hD20.symm).fn intOne
    have h_lift : (iterI C 1 1 1).fn y1 = (C.k 0 1).fn x1 := by
      change (C.i 1 1).fn y1 = (C.k 0 1).fn x1
      rw [h_i11 y1, h_k01 x1]
      dsimp only [x1, y1]
      rw [abEqCast_trans, abEqCast_trans]
    have hx1z : ZCycle C 1 0 1 x1 := ⟨y1, h_lift⟩
    refine ⟨pageMk C 1 0 1 x1 hx1z, ?_⟩
    rcases verdierDiff_isVerdierDiff C 1 0 1 x1 hx1z y1 h_lift with ⟨hjy1, hdu⟩
    change verdierDiff C 1 0 1 (pageMk C 1 0 1 x1 hx1z) ≠ pageZero C 1 2 0
    rw [hdu]
    intro h0
    have h0' : pageMk C 1 2 0 ((C.j 2 0).fn y1) (zCycle_of_j C 1 2 0 y1) = pageZero C 1 2 0 := h0
    rw [pageMk_eq_zero_iff] at h0'
    rcases h0' with ⟨w, hw_eq, hw0⟩
    have hyw : y1 = w := fq_j_inj_q0 C hFQ 2 hw_eq.symm
    have hi_y1 : (C.i 1 1).fn y1 = (C.D 1 1).zero := by
      rw [hyw]
      exact (fq_iDown1_zero_iff C 1 w).mp hw0
    rw [h_i11 y1] at hi_y1
    dsimp only [y1] at hi_y1
    rw [abEqCast_trans] at hi_y1
    exact intOne_ne_zero ((abEqCast_eq_zero_iff hD11.symm intOne).mp hi_y1)
  · have hD10 : C.D 1 0 = abInt := by
      change witHX 1 (1 + 0) = abInt; unfold witHX; exact if_pos (Or.inl ⟨by omega, rfl⟩)
    have hD10' : witHX (0 + 1) (0 + 1) = abInt := by
      unfold witHX; exact if_pos (Or.inl ⟨by omega, rfl⟩)
    have hD01 : C.D 0 1 = abInt := by
      change witHX 0 (0 + 1) = abInt; unfold witHX; exact if_pos (Or.inl ⟨by omega, rfl⟩)
    have hu : witU 0 (0 + 1) = abEqCast (hD10'.trans hD01.symm) := by
      unfold witU
      exact witMap_pos_true_eq (Or.inl ⟨by omega, rfl⟩) (Or.inl ⟨by omega, rfl⟩) (by decide) _
    have h_i01 : ∀ z : (C.D 1 0).A, (C.i 0 1).fn z = (abEqCast (hD10.trans hD01.symm)).fn z := by
      intro z
      dsimp only [C, exactCoupleOfTower, abComp, witnessTower]
      rw [hu]
      exact abEqCast_trans _ _ z
    let w1 : (C.D 1 0).A := (abEqCast hD10.symm).fn intOne
    have hw1z : ZCycle C 1 1 0 ((C.j 1 0).fn w1) := zCycle_of_j C 1 1 0 w1
    refine ⟨pageMk C 1 1 0 ((C.j 1 0).fn w1) hw1z, ?_⟩
    intro h0
    rw [pageMk_eq_zero_iff] at h0
    rcases h0 with ⟨w, hw_eq, hw0⟩
    have hw1_eq : w1 = w := fq_j_inj_q0 C hFQ 1 hw_eq.symm
    have hi_w1 : (C.i 0 1).fn w1 = (C.D 0 1).zero := by
      rw [hw1_eq]
      exact (fq_iDown1_zero_iff C 0 w).mp hw0
    rw [h_i01 w1] at hi_w1
    dsimp only [w1] at hi_w1
    rw [abEqCast_trans] at hi_w1
    exact intOne_ne_zero ((abEqCast_eq_zero_iff hD01.symm intOne).mp hi_w1)

end OMA.Proof_mo_453164

theorem OMA.solution : type_of% @OMA.S_mo_453164.main :=
  ⟨OMA.Proof_mo_453164.part1_tower_to_couple,
   OMA.Proof_mo_453164.part2_main,
   OMA.Proof_mo_453164.part3_bounded,
   OMA.Proof_mo_453164.part4_five_term,
   OMA.Proof_mo_453164.part5_witness⟩
