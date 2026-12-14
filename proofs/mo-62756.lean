import OMAStatements.S_mo_62756

namespace OMA.P_mo_62756

open OMA.S_mo_62756
open Classical

/-! ## Section 1: Basic Division Ring, `AddEnd`, and Linear Combination Helpers -/

private theorem add_right_neg (L : DivRing) (a : L.Carrier) :
    L.add a (L.neg a) = L.zero := by
  rw [L.add_comm, L.add_left_neg]

private theorem add_left_cancel (L : DivRing) {a b c : L.Carrier}
    (h : L.add a b = L.add a c) : b = c := by
  have h1 := congrArg (L.add (L.neg a)) h
  rw [← L.add_assoc, ← L.add_assoc, L.add_left_neg, L.zero_add, L.zero_add] at h1
  exact h1

private theorem add_right_cancel (L : DivRing) {a b c : L.Carrier}
    (h : L.add a c = L.add b c) : a = b := by
  rw [L.add_comm a c, L.add_comm b c] at h
  exact add_left_cancel L h

private theorem neg_eq_of_add_eq_zero (L : DivRing) {a b : L.Carrier}
    (h : L.add a b = L.zero) : a = L.neg b := by
  apply add_right_cancel L (c := b)
  rw [h, L.add_left_neg]

private theorem neg_zero (L : DivRing) : L.neg L.zero = L.zero :=
  (neg_eq_of_add_eq_zero L (L.add_zero L.zero)).symm

private theorem neg_neg (L : DivRing) (a : L.Carrier) : L.neg (L.neg a) = a :=
  (neg_eq_of_add_eq_zero L (add_right_neg L a)).symm

private theorem neg_add (L : DivRing) (a b : L.Carrier) :
    L.neg (L.add a b) = L.add (L.neg a) (L.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero L
  rw [L.add_assoc, ← L.add_assoc (L.neg b), L.add_comm (L.neg b) a,
      L.add_assoc, L.add_left_neg, L.add_zero, L.add_left_neg]

private theorem mul_zero (L : DivRing) (a : L.Carrier) : L.mul a L.zero = L.zero := by
  apply add_left_cancel L (a := L.mul a L.zero)
  rw [← L.left_distrib, L.zero_add, L.add_zero]

private theorem zero_mul (L : DivRing) (a : L.Carrier) : L.mul L.zero a = L.zero := by
  apply add_left_cancel L (a := L.mul L.zero a)
  rw [← L.right_distrib, L.zero_add, L.add_zero]

private theorem mul_neg (L : DivRing) (a b : L.Carrier) :
    L.mul a (L.neg b) = L.neg (L.mul a b) := by
  apply neg_eq_of_add_eq_zero L
  rw [← L.left_distrib, L.add_left_neg, mul_zero]

private theorem neg_mul (L : DivRing) (a b : L.Carrier) :
    L.mul (L.neg a) b = L.neg (L.mul a b) := by
  apply neg_eq_of_add_eq_zero L
  rw [← L.right_distrib, L.add_left_neg, zero_mul]

private theorem sub_eq_zero (L : DivRing) {a b : L.Carrier}
    (h : L.add a (L.neg b) = L.zero) : a = b := by
  have h1 := neg_eq_of_add_eq_zero L h
  rw [neg_neg] at h1
  exact h1

private theorem mul_eq_zero (L : DivRing) {a b : L.Carrier}
    (h : L.mul a b = L.zero) : a = L.zero ∨ b = L.zero := by
  by_cases ha : a = L.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (L.mul (L.inv a)) h
    rw [← L.mul_assoc, L.inv_mul_cancel a ha, L.one_mul, mul_zero] at h1
    exact h1

private theorem addEnd_ext {L : DivRing} {f g : AddEnd L}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr
  exact funext h

private theorem addEnd_map_zero {L : DivRing} (f : AddEnd L) :
    f.toFun L.zero = L.zero := by
  apply add_left_cancel L (a := f.toFun L.zero)
  rw [← f.map_add, L.zero_add, L.add_zero]

private theorem addEnd_map_neg {L : DivRing} (f : AddEnd L) (x : L.Carrier) :
    f.toFun (L.neg x) = L.neg (f.toFun x) := by
  apply neg_eq_of_add_eq_zero L
  rw [← f.map_add, L.add_left_neg, addEnd_map_zero]

private theorem leftScale_mem {L : DivRing} (A : JBSubring L) (a : L.Carrier) {f : AddEnd L}
    (hf : A.mem f) : A.mem (leftScale L a f) :=
  A.comp_mem (A.leftOp_mem a) hf

private theorem leftLinComb_mem {L : DivRing} (A : JBSubring L) :
    ∀ {n : Nat} (c : Fin n → L.Carrier) (g : Fin n → AddEnd L),
      (∀ i, A.mem (g i)) → A.mem (leftLinComb L c g)
  | 0, _, _, _ => A.zero_mem
  | _ + 1, c, g, hg =>
      A.add_mem (leftScale_mem A _ (hg ⟨0, Nat.zero_lt_succ _⟩))
        (leftLinComb_mem A _ _ (fun i => hg ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

private theorem leftLinComb_zero_apply {L : DivRing} :
    ∀ {n : Nat} (g : Fin n → AddEnd L) (x : L.Carrier),
      (leftLinComb L (fun _ => L.zero) g).toFun x = L.zero
  | 0, _, _ => rfl
  | _ + 1, g, x => by
      change L.add (L.mul L.zero ((g ⟨0, Nat.zero_lt_succ _⟩).toFun x))
        ((leftLinComb L (fun _ => L.zero) (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).toFun x) = L.zero
      rw [zero_mul, leftLinComb_zero_apply, L.zero_add]

private theorem leftLinComb_add_apply {L : DivRing} :
    ∀ {n : Nat} (c d : Fin n → L.Carrier) (g : Fin n → AddEnd L) (x : L.Carrier),
      (leftLinComb L (fun i => L.add (c i) (d i)) g).toFun x =
        L.add ((leftLinComb L c g).toFun x) ((leftLinComb L d g).toFun x)
  | 0, _, _, _, _ => (L.zero_add L.zero).symm
  | _ + 1, c, d, g, x => by
      change L.add (L.mul (L.add (c _) (d _)) _) _ =
        L.add (L.add (L.mul (c _) _) _) (L.add (L.mul (d _) _) _)
      rw [L.right_distrib, leftLinComb_add_apply]
      rw [L.add_assoc, ← L.add_assoc (L.mul (d _) _), L.add_comm (L.mul (d _) _),
          L.add_assoc, ← L.add_assoc]

private theorem leftLinComb_neg_apply {L : DivRing} :
    ∀ {n : Nat} (c : Fin n → L.Carrier) (g : Fin n → AddEnd L) (x : L.Carrier),
      (leftLinComb L (fun i => L.neg (c i)) g).toFun x =
        L.neg ((leftLinComb L c g).toFun x)
  | 0, _, _, _ => (neg_zero L).symm
  | _ + 1, c, g, x => by
      change L.add (L.mul (L.neg (c _)) _) _ = L.neg (L.add (L.mul (c _) _) _)
      rw [neg_mul, leftLinComb_neg_apply, neg_add]

private theorem leftLinComb_scale_apply {L : DivRing} :
    ∀ {n : Nat} (a : L.Carrier) (c : Fin n → L.Carrier) (g : Fin n → AddEnd L) (x : L.Carrier),
      (leftLinComb L (fun i => L.mul a (c i)) g).toFun x =
        L.mul a ((leftLinComb L c g).toFun x)
  | 0, a, _, _, _ => (mul_zero L a).symm
  | _ + 1, a, c, g, x => by
      change L.add (L.mul (L.mul a (c _)) _) _ = L.mul a (L.add (L.mul (c _) _) _)
      rw [L.mul_assoc, leftLinComb_scale_apply, L.left_distrib]

private theorem leftLinComb_single_apply {L : DivRing} :
    ∀ {n : Nat} (j : Fin n) (a : L.Carrier) (g : Fin n → AddEnd L) (x : L.Carrier),
      (leftLinComb L (fun i => if i = j then a else L.zero) g).toFun x =
        L.mul a ((g j).toFun x)
  | 0, j, _, _, _ => Fin.elim0 j
  | k + 1, ⟨0, _⟩, a, g, x => by
      change L.add (L.mul (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then a else L.zero) ((g ⟨0, Nat.zero_lt_succ k⟩).toFun x))
        ((leftLinComb L (fun i : Fin k => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then a else L.zero)
          (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).toFun x) = L.mul a ((g ⟨0, Nat.zero_lt_succ k⟩).toFun x)
      have htail : (fun i : Fin k => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then a else L.zero) =
          (fun _ => L.zero) := by
        funext i
        have hne : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) ≠ ⟨0, Nat.zero_lt_succ k⟩ :=
          fun h => Nat.noConfusion (congrArg Fin.val h)
        rw [if_neg hne]
      rw [if_pos rfl, htail, leftLinComb_zero_apply, L.add_zero]
  | k + 1, ⟨j + 1, hj⟩, a, g, x => by
      change L.add (L.mul (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨j + 1, hj⟩ then a else L.zero) ((g ⟨0, Nat.zero_lt_succ k⟩).toFun x))
        ((leftLinComb L (fun i : Fin k => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨j + 1, hj⟩ then a else L.zero)
          (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).toFun x) = L.mul a ((g ⟨j + 1, hj⟩).toFun x)
      have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ ⟨j + 1, hj⟩ :=
        fun h => Nat.noConfusion (congrArg Fin.val h)
      have htail : (fun i : Fin k => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨j + 1, hj⟩ then a else L.zero) =
          (fun i : Fin k => if i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩ then a else L.zero) := by
        funext i
        by_cases h : i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        · subst h; rw [if_pos rfl, if_pos rfl]
        · have h' : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) ≠ ⟨j + 1, hj⟩ := by
            intro heq
            apply h
            exact Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
          rw [if_neg h', if_neg h]
      rw [if_neg h0, zero_mul, L.zero_add, htail]
      exact leftLinComb_single_apply ⟨j, Nat.lt_of_succ_lt_succ hj⟩ a (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) x

private theorem rightLinComb_zero {L : DivRing} :
    ∀ {n : Nat} (e : Fin n → L.Carrier), rightLinComb L e (fun _ => L.zero) = L.zero
  | 0, _ => rfl
  | _ + 1, e => by
      change L.add (L.mul (e _) L.zero) (rightLinComb L _ (fun _ => L.zero)) = L.zero
      rw [mul_zero, rightLinComb_zero, L.zero_add]

private theorem rightLinComb_add {L : DivRing} :
    ∀ {n : Nat} (e c d : Fin n → L.Carrier),
      rightLinComb L e (fun i => L.add (c i) (d i)) =
        L.add (rightLinComb L e c) (rightLinComb L e d)
  | 0, _, _, _ => (L.zero_add L.zero).symm
  | _ + 1, e, c, d => by
      change L.add (L.mul (e _) (L.add (c _) (d _))) _ =
        L.add (L.add (L.mul (e _) (c _)) _) (L.add (L.mul (e _) (d _)) _)
      rw [L.left_distrib, rightLinComb_add]
      rw [L.add_assoc, ← L.add_assoc (L.mul (e _) (d _)), L.add_comm (L.mul (e _) (d _)),
          L.add_assoc, ← L.add_assoc]

private theorem rightLinComb_mul_right {L : DivRing} :
    ∀ {n : Nat} (e c : Fin n → L.Carrier) (k : L.Carrier),
      rightLinComb L e (fun i => L.mul (c i) k) = L.mul (rightLinComb L e c) k
  | 0, _, _, k => (zero_mul L k).symm
  | _ + 1, e, c, k => by
      change L.add (L.mul (e _) (L.mul (c _) k)) _ = L.mul (L.add (L.mul (e _) (c _)) _) k
      rw [← L.mul_assoc, rightLinComb_mul_right, L.right_distrib]

private theorem rightLinComb_single {L : DivRing} :
    ∀ {n : Nat} (e : Fin n → L.Carrier) (j : Fin n) (a : L.Carrier),
      rightLinComb L e (fun i => if i = j then a else L.zero) = L.mul (e j) a
  | 0, _, j, _ => Fin.elim0 j
  | k + 1, e, ⟨0, _⟩, a => by
      change L.add (L.mul (e ⟨0, Nat.zero_lt_succ k⟩) (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then a else L.zero))
        (rightLinComb L (fun i => e ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i : Fin k => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then a else L.zero)) =
        L.mul (e ⟨0, Nat.zero_lt_succ k⟩) a
      have htail : (fun i : Fin k => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then a else L.zero) =
          (fun _ => L.zero) := by
        funext i
        have hne : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) ≠ ⟨0, Nat.zero_lt_succ k⟩ :=
          fun h => Nat.noConfusion (congrArg Fin.val h)
        rw [if_neg hne]
      rw [if_pos rfl, htail, rightLinComb_zero, L.add_zero]
  | k + 1, e, ⟨j + 1, hj⟩, a => by
      change L.add (L.mul (e ⟨0, Nat.zero_lt_succ k⟩) (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨j + 1, hj⟩ then a else L.zero))
        (rightLinComb L (fun i => e ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i : Fin k => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨j + 1, hj⟩ then a else L.zero)) =
        L.mul (e ⟨j + 1, hj⟩) a
      have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ ⟨j + 1, hj⟩ :=
        fun h => Nat.noConfusion (congrArg Fin.val h)
      have htail : (fun i : Fin k => if (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨j + 1, hj⟩ then a else L.zero) =
          (fun i : Fin k => if i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩ then a else L.zero) := by
        funext i
        by_cases h : i = ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        · subst h; rw [if_pos rfl, if_pos rfl]
        · have h' : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) ≠ ⟨j + 1, hj⟩ := by
            intro heq
            apply h
            exact Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
          rw [if_neg h', if_neg h]
      rw [if_neg h0, mul_zero, L.zero_add, htail]
      exact rightLinComb_single (fun i => e ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ a

private theorem rightLinComb_map_phi {L : DivRing} {K : SubDivRing L} {f : AddEnd L}
    (hf : (jbPhi L K).mem f) :
    ∀ {n : Nat} (e c : Fin n → L.Carrier), (∀ i, K.mem (c i)) →
      f.toFun (rightLinComb L e c) = rightLinComb L (fun i => f.toFun (e i)) c
  | 0, _, _, _ => addEnd_map_zero f
  | _ + 1, e, c, hc => by
      change f.toFun (L.add (L.mul (e _) (c _)) _) = L.add (L.mul (f.toFun (e _)) (c _)) _
      rw [f.map_add, hf _ _ (hc ⟨0, Nat.zero_lt_succ _⟩),
          rightLinComb_map_phi hf _ _ (fun i => hc ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]

/-- Right `K`-span of a finite list `bs : List L.Carrier`. -/
private inductive ListRightSpan (L : DivRing) (K : SubDivRing L) : List L.Carrier → L.Carrier → Prop where
  | nil : ListRightSpan L K [] L.zero
  | cons {b : L.Carrier} {bs : List L.Carrier} {k y : L.Carrier} :
      K.mem k → ListRightSpan L K bs y → ListRightSpan L K (b :: bs) (L.add (L.mul b k) y)

private theorem listRightSpan_zero {L : DivRing} {K : SubDivRing L} :
    ∀ (bs : List L.Carrier), ListRightSpan L K bs L.zero
  | [] => ListRightSpan.nil
  | b :: bs => by
      have h := ListRightSpan.cons (b := b) K.zero_mem (listRightSpan_zero bs)
      rw [mul_zero, L.zero_add] at h
      exact h

private theorem listRightSpan_add {L : DivRing} {K : SubDivRing L} :
    ∀ {bs : List L.Carrier} {x y : L.Carrier},
      ListRightSpan L K bs x → ListRightSpan L K bs y → ListRightSpan L K bs (L.add x y)
  | [], _, _, ListRightSpan.nil, ListRightSpan.nil => by
      rw [L.zero_add]; exact ListRightSpan.nil
  | b :: bs, _, _, ListRightSpan.cons (k := k1) (y := y1) hk1 h1, ListRightSpan.cons (k := k2) (y := y2) hk2 h2 => by
      have h := ListRightSpan.cons (b := b) (K.add_mem hk1 hk2) (listRightSpan_add h1 h2)
      have heq : L.add (L.mul b (L.add k1 k2)) (L.add y1 y2) =
          L.add (L.add (L.mul b k1) y1) (L.add (L.mul b k2) y2) := by
        rw [L.left_distrib, L.add_assoc, ← L.add_assoc (L.mul b k2) y1 y2,
            L.add_comm (L.mul b k2) y1, L.add_assoc y1 (L.mul b k2) y2, ← L.add_assoc]
      rw [heq] at h
      exact h

private theorem listRightSpan_mul_right {L : DivRing} {K : SubDivRing L} :
    ∀ {bs : List L.Carrier} {x k : L.Carrier},
      ListRightSpan L K bs x → K.mem k → ListRightSpan L K bs (L.mul x k)
  | [], _, k, ListRightSpan.nil, _ => by
      rw [zero_mul]; exact ListRightSpan.nil
  | b :: bs, _, k, ListRightSpan.cons hk1 h1, hk => by
      have h := ListRightSpan.cons (b := b) (K.mul_mem hk1 hk) (listRightSpan_mul_right h1 hk)
      rw [← L.mul_assoc, ← L.right_distrib] at h
      exact h

private theorem listRightSpan_eq_on_phi {L : DivRing} {K : SubDivRing L} {f g : AddEnd L}
    (hf : (jbPhi L K).mem f) (hg : (jbPhi L K).mem g) :
    ∀ {bs : List L.Carrier} {x : L.Carrier},
      (∀ b ∈ bs, f.toFun b = g.toFun b) → ListRightSpan L K bs x → f.toFun x = g.toFun x
  | [], _, _, ListRightSpan.nil => (addEnd_map_zero f).trans (addEnd_map_zero g).symm
  | b :: bs, _, hfg, ListRightSpan.cons hk hrest => by
      rw [f.map_add, g.map_add, hf b _ hk, hg b _ hk,
          hfg b (List.mem_cons_self ..),
          listRightSpan_eq_on_phi hf hg (fun u hu => hfg u (List.mem_cons_of_mem b hu)) hrest]

/-! ## Section 2: Part 1 — Infinite-Dimensional Topological Jacobson–Bourbaki Theorem -/

/-- Part 1 helper: `Φ(K)` is always closed in the finite topology. -/
private theorem jbPhi_isFiniteClosed (L : DivRing) (K : SubDivRing L) :
    IsFiniteClosed L (jbPhi L K).mem := by
  intro f hcl x k hk
  rcases hcl [x, L.mul x k] with ⟨g, hg, hgx⟩
  have h1 : g.toFun x = f.toFun x := hgx x (by simp)
  have h2 : g.toFun (L.mul x k) = f.toFun (L.mul x k) := hgx (L.mul x k) (by simp)
  rw [← h2, ← h1]
  exact hg x k hk

/-- Self-contained Zorn's Lemma (Lewin 1991 proof) for any partial order where chains have upper bounds. -/
private theorem zorn_max {α : Type} (le : α → α → Prop)
    (hle_refl : ∀ x, le x x)
    (hle_trans : ∀ {x y z}, le x y → le y z → le x z)
    (hle_antisymm : ∀ {x y}, le x y → le y x → x = y)
    (hub : ∀ C : α → Prop, (∀ x y, C x → C y → le x y ∨ le y x) → ∃ u, ∀ x, C x → le x u) :
    ∃ m : α, ∀ x : α, le m x → x = m := by
  by_contra hno
  have hstrict : ∀ x : α, ∃ y : α, le x y ∧ y ≠ x := by
    intro x
    by_contra hx
    apply hno
    refine ⟨x, fun y hxy => ?_⟩
    by_contra hne
    exact hx ⟨y, hxy, hne⟩
  let lt : α → α → Prop := fun x y => le x y ∧ x ≠ y
  have hlt_trans : ∀ {x y z}, lt x y → lt y z → lt x z := fun ⟨h1, hn1⟩ ⟨h2, _⟩ =>
    ⟨hle_trans h1 h2, fun heq => hn1 (hle_antisymm h1 (heq ▸ h2))⟩
  have hlt_asymm : ∀ {x y}, lt x y → ¬ le y x := fun ⟨h1, hn1⟩ h2 => hn1 (hle_antisymm h1 h2)
  let IsChain : (α → Prop) → Prop := fun C => ∀ x y, C x → C y → le x y ∨ le y x
  let g : (α → Prop) → α := fun C =>
    if h : IsChain C then
      let u := Classical.choose (hub C h)
      Classical.choose (hstrict u)
    else
      Classical.choose (hub (fun _ => False) (fun _ _ h => False.elim h))
  have hg_gt : ∀ (C : α → Prop) (hC : IsChain C) (x : α), C x → lt x (g C) := by
    intro C hC x hx
    dsimp only [g]
    rw [dif_pos hC]
    let u := Classical.choose (hub C hC)
    have hxu : le x u := Classical.choose_spec (hub C hC) x hx
    have hu : le u (Classical.choose (hstrict u)) ∧ Classical.choose (hstrict u) ≠ u :=
      Classical.choose_spec (hstrict u)
    exact ⟨hle_trans hxu hu.1, fun heq => hu.2 (hle_antisymm (heq ▸ hxu) hu.1)⟩
  let Conforming : (α → Prop) → Prop := fun C =>
    IsChain C ∧
    (∀ S : α → Prop, (∀ x, S x → C x) → (∃ x, S x) → ∃ m, S m ∧ ∀ y, S y → le m y) ∧
    (∀ x, C x → x = g (fun y => C y ∧ lt y x))
  let IsInitSeg : (α → Prop) → (α → Prop) → Prop := fun C1 C2 =>
    ∀ x, C1 x → C2 x ∧ ∀ y, C2 y → lt y x → C1 y
  have hcomp : ∀ C1 C2, Conforming C1 → Conforming C2 → IsInitSeg C1 C2 ∨ IsInitSeg C2 C1 := by
    intro C1 C2 hC1 hC2
    let D1 : α → Prop := fun x => C1 x ∧ ¬ (C2 x ∧ ∀ y, C2 y → lt y x → C1 y)
    let D2 : α → Prop := fun x => C2 x ∧ ¬ (C1 x ∧ ∀ y, C1 y → lt y x → C2 y)
    by_cases h1 : ∃ x, D1 x
    · by_cases h2 : ∃ x, D2 x
      · rcases hC1.2.1 D1 (fun _ h => h.1) h1 with ⟨a, haD1, ha_min⟩
        rcases hC2.2.1 D2 (fun _ h => h.1) h2 with ⟨b, hbD2, hb_min⟩
        have hlt_a : ∀ y, C1 y → lt y a → C2 y ∧ ∀ z, C2 z → lt z y → C1 z := by
          intro y hy1 hya
          by_contra hny
          exact hlt_asymm hya (ha_min y ⟨hy1, hny⟩)
        have hlt_b : ∀ y, C2 y → lt y b → C1 y ∧ ∀ z, C1 z → lt z y → C2 z := by
          intro y hy2 hyb
          by_contra hny
          exact hlt_asymm hyb (hb_min y ⟨hy2, hny⟩)
        have hseg_eq : (fun y => C1 y ∧ lt y a) = (fun y => C2 y ∧ lt y b) := by
          funext y
          apply propext
          constructor
          · rintro ⟨hy1, hya⟩
            have hy2 := (hlt_a y hy1 hya).1
            refine ⟨hy2, ?_⟩
            rcases hC2.1 y b hy2 hbD2.1 with hyb | hby
            · refine ⟨hyb, fun heq => ?_⟩
              subst heq
              exact hbD2.2 ⟨hy1, fun z hz1 hzy => (hlt_a z hz1 (hlt_trans hzy hya)).1⟩
            · exfalso
              have hltby : lt b y := ⟨hby, fun heq => by
                subst heq
                exact hbD2.2 ⟨hy1, fun z hz1 hzy => (hlt_a z hz1 (hlt_trans hzy hya)).1⟩⟩
              have hb1 : C1 b := (hlt_a y hy1 hya).2 b hbD2.1 hltby
              exact hbD2.2 ⟨hb1, fun z hz1 hzb => (hlt_a z hz1 (hlt_trans hzb (hlt_trans hltby hya))).1⟩
          · rintro ⟨hy2, hyb⟩
            have hy1 := (hlt_b y hy2 hyb).1
            refine ⟨hy1, ?_⟩
            rcases hC1.1 y a hy1 haD1.1 with hya | hay
            · refine ⟨hya, fun heq => ?_⟩
              subst heq
              exact haD1.2 ⟨hy2, fun z hz2 hzy => (hlt_b z hz2 (hlt_trans hzy hyb)).1⟩
            · exfalso
              have hltay : lt a y := ⟨hay, fun heq => by
                subst heq
                exact haD1.2 ⟨hy2, fun z hz2 hzy => (hlt_b z hz2 (hlt_trans hzy hyb)).1⟩⟩
              have ha2 : C2 a := (hlt_b y hy2 hyb).2 a haD1.1 hltay
              exact haD1.2 ⟨ha2, fun z hz2 hza => (hlt_b z hz2 (hlt_trans hza (hlt_trans hltay hyb))).1⟩
        have hab : a = b := by
          rw [hC1.2.2 a haD1.1, hC2.2.2 b hbD2.1, hseg_eq]
        exfalso
        apply haD1.2
        refine ⟨hab ▸ hbD2.1, fun y hy2 hya => ?_⟩
        exact (hlt_b y hy2 (hab ▸ hya)).1
      · right
        intro x hx2
        by_contra hnx
        exact h2 ⟨x, hx2, hnx⟩
    · left
      intro x hx1
      by_contra hnx
      exact h1 ⟨x, hx1, hnx⟩
  let U : α → Prop := fun x => ∃ C, Conforming C ∧ C x
  have hU_chain : IsChain U := by
    rintro x y ⟨C1, hC1, hx⟩ ⟨C2, hC2, hy⟩
    rcases hcomp C1 C2 hC1 hC2 with h12 | h21
    · exact hC2.1 x y (h12 x hx).1 hy
    · exact hC1.1 x y hx (h21 y hy).1
  have hU_wo : ∀ S : α → Prop, (∀ x, S x → U x) → (∃ x, S x) → ∃ m, S m ∧ ∀ y, S y → le m y := by
    intro S hSU ⟨x0, hx0S⟩
    rcases hSU x0 hx0S with ⟨C0, hC0, hx0C0⟩
    rcases hC0.2.1 (fun x => S x ∧ C0 x) (fun _ h => h.2) ⟨x0, hx0S, hx0C0⟩ with ⟨m, ⟨hmS, hmC0⟩, hm_min⟩
    refine ⟨m, hmS, fun y hyS => ?_⟩
    rcases hSU y hyS with ⟨C1, hC1, hyC1⟩
    rcases hcomp C0 C1 hC0 hC1 with h01 | h10
    · rcases hC1.1 m y (h01 m hmC0).1 hyC1 with hmy | hym
      · exact hmy
      · by_cases heq : y = m
        · rw [heq]; exact hle_refl m
        · have hyC0 : C0 y := (h01 m hmC0).2 y hyC1 ⟨hym, heq⟩
          exact hm_min y ⟨hyS, hyC0⟩
    · exact hm_min y ⟨hyS, (h10 y hyC1).1⟩
  have hU_conf : Conforming U := by
    refine ⟨hU_chain, hU_wo, fun x ⟨C, hC, hxC⟩ => ?_⟩
    have hseg : (fun y => U y ∧ lt y x) = (fun y => C y ∧ lt y x) := by
      funext y
      apply propext
      constructor
      · rintro ⟨⟨C1, hC1, hyC1⟩, hyx⟩
        refine ⟨?_, hyx⟩
        rcases hcomp C C1 hC hC1 with h01 | h10
        · exact (h01 x hxC).2 y hyC1 hyx
        · exact (h10 y hyC1).1
      · rintro ⟨hyC, hyx⟩
        exact ⟨⟨C, hC, hyC⟩, hyx⟩
    rw [hseg]
    exact hC.2.2 x hxC
  -- Extend U by g U to get a strictly larger conforming chain U'
  let uTop : α := g U
  let U' : α → Prop := fun z => U z ∨ z = uTop
  have hU'_conf : Conforming U' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x y (hx | rfl) (hy | rfl)
      · exact hU_chain x y hx hy
      · exact Or.inl (hg_gt U hU_chain x hx).1
      · exact Or.inr (hg_gt U hU_chain y hy).1
      · exact Or.inl (hle_refl uTop)
    · intro S hSU' ⟨x0, hx0S⟩
      by_cases hSU : ∃ x, S x ∧ U x
      · rcases hU_wo (fun x => S x ∧ U x) (fun _ h => h.2) hSU with ⟨m, ⟨hmS, hmU⟩, hm_min⟩
        refine ⟨m, hmS, fun y hyS => ?_⟩
        rcases hSU' y hyS with hyU | rfl
        · exact hm_min y ⟨hyS, hyU⟩
        · exact (hg_gt U hU_chain m hmU).1
      · refine ⟨uTop, ?_, fun y hyS => ?_⟩
        · rcases hSU' x0 hx0S with hx0U | rfl
          · exact False.elim (hSU ⟨x0, hx0S, hx0U⟩)
          · exact hx0S
        · rcases hSU' y hyS with hyU | rfl
          · exact False.elim (hSU ⟨y, hyS, hyU⟩)
          · exact hle_refl uTop
    · rintro x (hxU | rfl)
      · have hseg : (fun y => U' y ∧ lt y x) = (fun y => U y ∧ lt y x) := by
          funext y
          apply propext
          constructor
          · rintro ⟨hyU | rfl, hyx⟩
            · exact ⟨hyU, hyx⟩
            · exact False.elim (hlt_asymm (hg_gt U hU_chain x hxU) hyx.1)
          · rintro ⟨hyU, hyx⟩
            exact ⟨Or.inl hyU, hyx⟩
        rw [hseg]
        exact hU_conf.2.2 x hxU
      · have hseg : (fun y => U' y ∧ lt y uTop) = U := by
          funext y
          apply propext
          constructor
          · rintro ⟨hyU | rfl, hyu⟩
            · exact hyU
            · exact False.elim (hyu.2 rfl)
          · intro hyU
            exact ⟨Or.inl hyU, hg_gt U hU_chain y hyU⟩
        rw [hseg]
  have huTop_U : U uTop := ⟨U', hU'_conf, Or.inr rfl⟩
  exact (hg_gt U hU_chain uTop huTop_U).2 rfl

/-- Partial right `K`-linear map on a right `K`-subspace `W ⊆ L`, represented as a total function zeroed outside `W`. -/
private structure PartialKMap (L : DivRing) (K : SubDivRing L) where
  W : L.Carrier → Prop
  zero_mem : W L.zero
  add_mem : ∀ {x y}, W x → W y → W (L.add x y)
  neg_mem : ∀ {x}, W x → W (L.neg x)
  smul_mem : ∀ {x k}, W x → K.mem k → W (L.mul x k)
  f : L.Carrier → L.Carrier
  zero_outside : ∀ x, ¬ W x → f x = L.zero
  map_add : ∀ {x y}, W x → W y → f (L.add x y) = L.add (f x) (f y)
  map_smul : ∀ {x k}, W x → K.mem k → f (L.mul x k) = L.mul (f x) k

private theorem partialKMap_ext {L : DivRing} {K : SubDivRing L}
    {p q : PartialKMap L K} (hW : p.W = q.W) (hf : p.f = q.f) : p = q := by
  cases p; cases q
  simp only at hW hf
  subst hW; subst hf
  rfl

/-- Part 1 helper: `Ψ(Φ(K)) = K` for any sub-division ring `K ⊆ L` (possibly infinite index). -/
private theorem jbPsi_jbPhi_eq (L : DivRing) (K : SubDivRing L) :
    ∀ x : L.Carrier, (jbPsi L (jbPhi L K)).mem x ↔ K.mem x := by
  intro c
  constructor
  · intro hc
    by_contra hnc
    -- Construct a right K-linear map f : L → L with f(1) = 0 and f(c) = 1 via Zorn's Lemma
    let baseW : L.Carrier → Prop := fun x => ∃ k1 k2, K.mem k1 ∧ K.mem k2 ∧ x = L.add k1 (L.mul c k2)
    have hbase_uniq : ∀ {k1 k2 k1' k2'}, K.mem k1 → K.mem k2 → K.mem k1' → K.mem k2' →
        L.add k1 (L.mul c k2) = L.add k1' (L.mul c k2') → k1 = k1' ∧ k2 = k2' := by
      intro k1 k2 k1' k2' hk1 hk2 hk1' hk2' heq
      have hdiff : L.mul c (L.add k2 (L.neg k2')) = L.add k1' (L.neg k1) := by
        rw [L.left_distrib, mul_neg]
        apply add_right_cancel L (c := L.add k1 (L.mul c k2'))
        rw [L.add_assoc, ← L.add_assoc (L.neg (L.mul c k2')), L.add_comm (L.neg (L.mul c k2')) k1,
            L.add_assoc, L.add_left_neg, L.add_zero, L.add_comm (L.mul c k2) k1, heq]
        rw [L.add_assoc, ← L.add_assoc (L.neg k1), L.add_left_neg, L.zero_add]
      have hk2_eq : k2 = k2' := by
        by_contra hne
        have hdne : L.add k2 (L.neg k2') ≠ L.zero := fun hz => hne (sub_eq_zero L hz)
        have hc_eq : c = L.mul (L.add k1' (L.neg k1)) (L.inv (L.add k2 (L.neg k2'))) := by
          have h1 := congrArg (fun z => L.mul z (L.inv (L.add k2 (L.neg k2')))) hdiff
          rw [L.mul_assoc, L.mul_inv_cancel _ hdne, L.mul_one] at h1
          exact h1
        apply hnc
        rw [hc_eq]
        exact K.mul_mem (K.add_mem hk1' (K.neg_mem hk1))
          (K.inv_mem (K.add_mem hk2 (K.neg_mem hk2')) hdne)
      subst hk2_eq
      exact ⟨add_right_cancel L heq, rfl⟩
    let baseF : L.Carrier → L.Carrier := fun x =>
      if h : baseW x then Classical.choose (Classical.choose_spec h) else L.zero
    have hbaseF_eq : ∀ {k1 k2}, K.mem k1 → K.mem k2 → baseF (L.add k1 (L.mul c k2)) = k2 := by
      intro k1 k2 hk1 hk2
      have hmem : baseW (L.add k1 (L.mul c k2)) := ⟨k1, k2, hk1, hk2, rfl⟩
      dsimp only [baseF]
      rw [dif_pos hmem]
      have hspec := Classical.choose_spec (Classical.choose_spec hmem)
      exact (hbase_uniq hspec.1 hspec.2.1 hk1 hk2 hspec.2.2.symm).2
    let p0 : PartialKMap L K :=
      { W := baseW
        zero_mem := ⟨L.zero, L.zero, K.zero_mem, K.zero_mem, by rw [mul_zero, L.zero_add]⟩
        add_mem := fun ⟨a1, a2, ha1, ha2, hx⟩ ⟨b1, b2, hb1, hb2, hy⟩ =>
          ⟨L.add a1 b1, L.add a2 b2, K.add_mem ha1 hb1, K.add_mem ha2 hb2, by
            rw [hx, hy, L.left_distrib, L.add_assoc, ← L.add_assoc (L.mul c a2),
                L.add_comm (L.mul c a2) b1, L.add_assoc, ← L.add_assoc]⟩
        neg_mem := fun ⟨a1, a2, ha1, ha2, hx⟩ =>
          ⟨L.neg a1, L.neg a2, K.neg_mem ha1, K.neg_mem ha2, by
            rw [hx, neg_add, mul_neg]⟩
        smul_mem := fun ⟨a1, a2, ha1, ha2, hx⟩ hk =>
          ⟨L.mul a1 _, L.mul a2 _, K.mul_mem ha1 hk, K.mul_mem ha2 hk, by
            rw [hx, L.right_distrib, L.mul_assoc]⟩
        f := baseF
        zero_outside := fun x hnx => by dsimp only [baseF]; rw [dif_neg hnx]
        map_add := fun ⟨a1, a2, ha1, ha2, hx⟩ ⟨b1, b2, hb1, hb2, hy⟩ => by
          rw [hx, hy, hbaseF_eq ha1 ha2, hbaseF_eq hb1 hb2]
          have hsum : L.add (L.add a1 (L.mul c a2)) (L.add b1 (L.mul c b2)) =
              L.add (L.add a1 b1) (L.mul c (L.add a2 b2)) := by
            rw [L.left_distrib, L.add_assoc, ← L.add_assoc (L.mul c a2),
                L.add_comm (L.mul c a2) b1, L.add_assoc, ← L.add_assoc]
          rw [hsum, hbaseF_eq (K.add_mem ha1 hb1) (K.add_mem ha2 hb2)]
        map_smul := fun ⟨a1, a2, ha1, ha2, hx⟩ hk => by
          rw [hx, hbaseF_eq ha1 ha2, L.right_distrib, L.mul_assoc,
              hbaseF_eq (K.mul_mem ha1 hk) (K.mul_mem ha2 hk)] }
    -- Poset of extensions of p0
    let Ext := { p : PartialKMap L K // (∀ x, p0.W x → p.W x) ∧ (∀ x, p0.W x → p.f x = p0.f x) }
    let le : Ext → Ext → Prop := fun p q =>
      (∀ x, p.1.W x → q.1.W x) ∧ (∀ x, p.1.W x → p.1.f x = q.1.f x)
    have hle_refl : ∀ p : Ext, le p p := fun _ => ⟨fun _ h => h, fun _ _ => rfl⟩
    have hle_trans : ∀ {p q r : Ext}, le p q → le q r → le p r :=
      fun ⟨h1, f1⟩ ⟨h2, f2⟩ => ⟨fun x hx => h2 x (h1 x hx), fun x hx => (f1 x hx).trans (f2 x (h1 x hx))⟩
    have hle_antisymm : ∀ {p q : Ext}, le p q → le q p → p = q := by
      intro p q ⟨h1, f1⟩ ⟨h2, _⟩
      apply Subtype.ext
      apply partialKMap_ext
      · funext x; exact propext ⟨h1 x, h2 x⟩
      · funext x
        by_cases hx : p.1.W x
        · exact f1 x hx
        · have hqx : ¬ q.1.W x := fun h => hx (h2 x h)
          rw [p.1.zero_outside x hx, q.1.zero_outside x hqx]
    have hub : ∀ C : Ext → Prop, (∀ p q, C p → C q → le p q ∨ le q p) → ∃ u : Ext, ∀ p, C p → le p u := by
      intro C hC
      by_cases hne : ∃ p, C p
      · let WU : L.Carrier → Prop := fun x => ∃ p, C p ∧ p.1.W x
        let fU : L.Carrier → L.Carrier := fun x =>
          if h : WU x then (Classical.choose h).1.f x else L.zero
        have hfU_eq : ∀ {p : Ext} (hp : C p) {x : L.Carrier} (hx : p.1.W x), fU x = p.1.f x := by
          intro p hp x hx
          have hWU : WU x := ⟨p, hp, hx⟩
          dsimp only [fU]
          rw [dif_pos hWU]
          rcases Classical.choose_spec hWU with ⟨hqC, hqW⟩
          rcases hC (Classical.choose hWU) p hqC hp with ⟨_, hf⟩ | ⟨_, hf⟩
          · exact hf x hqW
          · exact (hf x hx).symm
        rcases hne with ⟨p1, hp1C⟩
        let uMap : PartialKMap L K :=
          { W := WU
            zero_mem := ⟨p1, hp1C, p1.1.zero_mem⟩
            add_mem := fun hx hy => by
              rcases hx with ⟨pa, hpa, hxa⟩
              rcases hy with ⟨pb, hpb, hyb⟩
              rcases hC pa pb hpa hpb with ⟨hab, _⟩ | ⟨hba, _⟩
              · exact ⟨pb, hpb, pb.1.add_mem (hab _ hxa) hyb⟩
              · exact ⟨pa, hpa, pa.1.add_mem hxa (hba _ hyb)⟩
            neg_mem := fun hx => by
              rcases hx with ⟨pa, hpa, hxa⟩
              exact ⟨pa, hpa, pa.1.neg_mem hxa⟩
            smul_mem := fun hx hk => by
              rcases hx with ⟨pa, hpa, hxa⟩
              exact ⟨pa, hpa, pa.1.smul_mem hxa hk⟩
            f := fU
            zero_outside := fun x hnx => by dsimp only [fU]; rw [dif_neg hnx]
            map_add := fun hx hy => by
              rcases hx with ⟨pa, hpa, hxa⟩
              rcases hy with ⟨pb, hpb, hyb⟩
              rcases hC pa pb hpa hpb with ⟨hab, _⟩ | ⟨hba, _⟩
              · rw [hfU_eq hpb (pb.1.add_mem (hab _ hxa) hyb),
                    hfU_eq hpb (hab _ hxa), hfU_eq hpb hyb,
                    pb.1.map_add (hab _ hxa) hyb]
              · rw [hfU_eq hpa (pa.1.add_mem hxa (hba _ hyb)),
                    hfU_eq hpa hxa, hfU_eq hpa (hba _ hyb),
                    pa.1.map_add hxa (hba _ hyb)]
            map_smul := fun hx hk => by
              rcases hx with ⟨pa, hpa, hxa⟩
              rw [hfU_eq hpa (pa.1.smul_mem hxa hk), hfU_eq hpa hxa, pa.1.map_smul hxa hk] }
        refine ⟨⟨uMap, fun x hx => ⟨p1, hp1C, p1.2.1 x hx⟩, fun x hx =>
          (hfU_eq hp1C (p1.2.1 x hx)).trans (p1.2.2 x hx)⟩, fun p hp =>
          ⟨fun x hx => ⟨p, hp, hx⟩, fun x hx => (hfU_eq hp hx).symm⟩⟩
      · refine ⟨⟨p0, fun _ h => h, fun _ _ => rfl⟩, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
    rcases zorn_max le hle_refl hle_trans hle_antisymm hub with ⟨m, hm_max⟩
    -- Show m.1.W covers all of L
    have hm_all : ∀ x : L.Carrier, m.1.W x := by
      intro x0
      by_contra hnx0
      let W' : L.Carrier → Prop := fun z => ∃ w k, m.1.W w ∧ K.mem k ∧ z = L.add w (L.mul x0 k)
      have hW'_uniq : ∀ {w1 k1 w2 k2}, m.1.W w1 → K.mem k1 → m.1.W w2 → K.mem k2 →
          L.add w1 (L.mul x0 k1) = L.add w2 (L.mul x0 k2) → w1 = w2 ∧ k1 = k2 := by
        intro w1 k1 w2 k2 hw1 hk1 hw2 hk2 heq
        have hdiff : L.mul x0 (L.add k1 (L.neg k2)) = L.add w2 (L.neg w1) := by
          rw [L.left_distrib, mul_neg]
          apply add_right_cancel L (c := L.add w1 (L.mul x0 k2))
          rw [L.add_assoc, ← L.add_assoc (L.neg (L.mul x0 k2)), L.add_comm (L.neg (L.mul x0 k2)) w1,
              L.add_assoc, L.add_left_neg, L.add_zero, L.add_comm (L.mul x0 k1) w1, heq]
          rw [L.add_assoc, ← L.add_assoc (L.neg w1), L.add_left_neg, L.zero_add]
        have hk_eq : k1 = k2 := by
          by_contra hne
          have hdne : L.add k1 (L.neg k2) ≠ L.zero := fun hz => hne (sub_eq_zero L hz)
          have hx0_eq : x0 = L.mul (L.add w2 (L.neg w1)) (L.inv (L.add k1 (L.neg k2))) := by
            have h1 := congrArg (fun z => L.mul z (L.inv (L.add k1 (L.neg k2)))) hdiff
            rw [L.mul_assoc, L.mul_inv_cancel _ hdne, L.mul_one] at h1
            exact h1
          apply hnx0
          rw [hx0_eq]
          exact m.1.smul_mem (m.1.add_mem hw2 (m.1.neg_mem hw1))
            (K.inv_mem (K.add_mem hk1 (K.neg_mem hk2)) hdne)
        subst hk_eq
        exact ⟨add_right_cancel L heq, rfl⟩
      let f' : L.Carrier → L.Carrier := fun z =>
        if h : W' z then m.1.f (Classical.choose h) else L.zero
      have hf'_eq : ∀ {w k}, m.1.W w → K.mem k → f' (L.add w (L.mul x0 k)) = m.1.f w := by
        intro w k hw hk
        have hmem : W' (L.add w (L.mul x0 k)) := ⟨w, k, hw, hk, rfl⟩
        dsimp only [f']
        rw [dif_pos hmem]
        rcases Classical.choose_spec hmem with ⟨k', hw', hk', heq⟩
        rw [(hW'_uniq hw' hk' hw hk heq.symm).1]
      let m'Map : PartialKMap L K :=
        { W := W'
          zero_mem := ⟨L.zero, L.zero, m.1.zero_mem, K.zero_mem, by rw [mul_zero, L.zero_add]⟩
          add_mem := fun ⟨w1, k1, hw1, hk1, hx⟩ ⟨w2, k2, hw2, hk2, hy⟩ =>
            ⟨L.add w1 w2, L.add k1 k2, m.1.add_mem hw1 hw2, K.add_mem hk1 hk2, by
              rw [hx, hy, L.left_distrib, L.add_assoc, ← L.add_assoc (L.mul x0 k1),
                  L.add_comm (L.mul x0 k1) w2, L.add_assoc, ← L.add_assoc]⟩
          neg_mem := fun ⟨w1, k1, hw1, hk1, hx⟩ =>
            ⟨L.neg w1, L.neg k1, m.1.neg_mem hw1, K.neg_mem hk1, by rw [hx, neg_add, mul_neg]⟩
          smul_mem := fun ⟨w1, k1, hw1, hk1, hx⟩ hk =>
            ⟨L.mul w1 _, L.mul k1 _, m.1.smul_mem hw1 hk, K.mul_mem hk1 hk, by
              rw [hx, L.right_distrib, L.mul_assoc]⟩
          f := f'
          zero_outside := fun z hnz => by dsimp only [f']; rw [dif_neg hnz]
          map_add := fun ⟨w1, k1, hw1, hk1, hx⟩ ⟨w2, k2, hw2, hk2, hy⟩ => by
            rw [hx, hy, hf'_eq hw1 hk1, hf'_eq hw2 hk2]
            have hsum : L.add (L.add w1 (L.mul x0 k1)) (L.add w2 (L.mul x0 k2)) =
                L.add (L.add w1 w2) (L.mul x0 (L.add k1 k2)) := by
              rw [L.left_distrib, L.add_assoc, ← L.add_assoc (L.mul x0 k1),
                  L.add_comm (L.mul x0 k1) w2, L.add_assoc, ← L.add_assoc]
            rw [hsum, hf'_eq (m.1.add_mem hw1 hw2) (K.add_mem hk1 hk2), m.1.map_add hw1 hw2]
          map_smul := fun ⟨w1, k1, hw1, hk1, hx⟩ hk => by
            rw [hx, hf'_eq hw1 hk1, L.right_distrib, L.mul_assoc,
                hf'_eq (m.1.smul_mem hw1 hk) (K.mul_mem hk1 hk), m.1.map_smul hw1 hk] }
      have hm_le : ∀ w, m.1.W w → W' w ∧ f' w = m.1.f w := fun w hw => by
        have hw' : w = L.add w (L.mul x0 L.zero) := by rw [mul_zero, L.add_zero]
        refine ⟨⟨w, L.zero, hw, K.zero_mem, hw'⟩, ?_⟩
        have h1 := hf'_eq hw K.zero_mem
        rw [← hw'] at h1
        exact h1
      let m' : Ext := ⟨m'Map, fun x hx => (hm_le x (m.2.1 x hx)).1,
        fun x hx => (hm_le x (m.2.1 x hx)).2.trans (m.2.2 x hx)⟩
      have heq : m' = m := hm_max m' ⟨fun x hx => (hm_le x hx).1, fun x hx => (hm_le x hx).2.symm⟩
      have hx0_W' : m'.1.W x0 := ⟨L.zero, L.one, m.1.zero_mem, K.one_mem, by rw [L.mul_one, L.zero_add]⟩
      rw [heq] at hx0_W'
      exact hnx0 hx0_W'
    -- Build the global AddEnd f ∈ jbPhi L K
    let fEnd : AddEnd L := ⟨m.1.f, fun x y => m.1.map_add (hm_all x) (hm_all y)⟩
    have hfEnd_phi : (jbPhi L K).mem fEnd := fun x k hk => m.1.map_smul (hm_all x) hk
    have h1_mem : p0.W L.one := ⟨L.one, L.zero, K.one_mem, K.zero_mem, by rw [mul_zero, L.add_zero]⟩
    have hc_mem : p0.W c := ⟨L.zero, L.one, K.zero_mem, K.one_mem, by rw [L.mul_one, L.zero_add]⟩
    have hf1 : fEnd.toFun L.one = L.zero := by
      change m.1.f L.one = L.zero
      rw [m.2.2 L.one h1_mem]
      have h1e : L.one = L.add L.one (L.mul c L.zero) := by rw [mul_zero, L.add_zero]
      change baseF L.one = L.zero
      rw [h1e, hbaseF_eq K.one_mem K.zero_mem]
    have hfc : fEnd.toFun c = L.one := by
      change m.1.f c = L.one
      rw [m.2.2 c hc_mem]
      have hce : c = L.add L.zero (L.mul c L.one) := by rw [L.mul_one, L.zero_add]
      change baseF c = L.one
      rw [hce, hbaseF_eq K.zero_mem K.one_mem]
    have hcomm := hc fEnd hfEnd_phi L.one
    rw [L.one_mul, hfc, hf1, zero_mul] at hcomm
    exact L.zero_ne_one hcomm.symm
  · intro hc f hf x
    exact hf x c hc

/--
**Jacobson Density Key Lemma (Annihilator Separation)**:
For any `A : JBSubring L`, if `c ∉ ListRightSpan L (jbPsi L A) bs`, then there exists `g ∈ A`
annihilating every element of `bs` while `g(c) ≠ 0`.
-/
private theorem annihilator_sep {L : DivRing} (A : JBSubring L) :
    ∀ (bs : List L.Carrier) (c : L.Carrier),
      ¬ ListRightSpan L (jbPsi L A) bs c →
      ∃ g : AddEnd L, A.mem g ∧ (∀ b ∈ bs, g.toFun b = L.zero) ∧ g.toFun c ≠ L.zero
  | [], c, hnc => by
      refine ⟨idAddEnd L, A.one_mem, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
      intro hc0
      apply hnc
      change c = L.zero at hc0
      rw [hc0]
      exact ListRightSpan.nil
  | b0 :: bs, c, hnc => by
      by_contra hno
      -- Every g ∈ I := {g ∈ A | g(bs) = 0} with g(b0) = 0 also has g(c) = 0
      have himp : ∀ g : AddEnd L, A.mem g → (∀ b ∈ bs, g.toFun b = L.zero) →
          g.toFun b0 = L.zero → g.toFun c = L.zero := by
        intro g hg hbs hb0
        by_contra hgc
        apply hno
        refine ⟨g, hg, ?_, hgc⟩
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact hb0
        · exact hbs b hb'
      -- Case split: does there exist g0 ∈ I with g0(b0) ≠ 0?
      by_cases hex : ∃ g0 : AddEnd L, A.mem g0 ∧ (∀ b ∈ bs, g0.toFun b = L.zero) ∧ g0.toFun b0 ≠ L.zero
      · rcases hex with ⟨g0, hg0A, hg0bs, hg0b0⟩
        -- Then I · b0 = L: for every x ∈ L, g_x := (x · g0(b0)⁻¹) · g0 ∈ I has g_x(b0) = x
        let k : L.Carrier := L.mul (L.inv (g0.toFun b0)) (g0.toFun c)
        -- Show ∀ g ∈ I, g(c) = g(b0) · k
        have hrel : ∀ g : AddEnd L, A.mem g → (∀ b ∈ bs, g.toFun b = L.zero) →
            g.toFun c = L.mul (g.toFun b0) k := by
          intro g hg hbs
          let d : AddEnd L := addAddEnd L g
            (negAddEnd L (leftScale L (L.mul (g.toFun b0) (L.inv (g0.toFun b0))) g0))
          have hdA : A.mem d := A.add_mem hg (A.neg_mem (leftScale_mem A _ hg0A))
          have hdbs : ∀ b ∈ bs, d.toFun b = L.zero := by
            intro b hb
            change L.add (g.toFun b) (L.neg (L.mul _ (g0.toFun b))) = L.zero
            rw [hbs b hb, hg0bs b hb, mul_zero, neg_zero, L.zero_add]
          have hdb0 : d.toFun b0 = L.zero := by
            change L.add (g.toFun b0) (L.neg (L.mul (L.mul (g.toFun b0) (L.inv (g0.toFun b0))) (g0.toFun b0))) = L.zero
            rw [L.mul_assoc, L.inv_mul_cancel _ hg0b0, L.mul_one, add_right_neg]
          have hdc : d.toFun c = L.zero := himp d hdA hdbs hdb0
          change L.add (g.toFun c) (L.neg (L.mul (L.mul (g.toFun b0) (L.inv (g0.toFun b0))) (g0.toFun c))) = L.zero at hdc
          rw [L.mul_assoc] at hdc
          exact sub_eq_zero L hdc
        -- Show k ∈ jbPsi L A
        have hkPsi : (jbPsi L A).mem k := by
          intro a ha x
          let gx : AddEnd L := leftScale L (L.mul x (L.inv (g0.toFun b0))) g0
          have hgxA : A.mem gx := leftScale_mem A _ hg0A
          have hgxbs : ∀ b ∈ bs, gx.toFun b = L.zero := by
            intro b hb
            change L.mul _ (g0.toFun b) = L.zero
            rw [hg0bs b hb, mul_zero]
          have hgxb0 : gx.toFun b0 = x := by
            change L.mul (L.mul x (L.inv (g0.toFun b0))) (g0.toFun b0) = x
            rw [L.mul_assoc, L.inv_mul_cancel _ hg0b0, L.mul_one]
          have h1 := hrel gx hgxA hgxbs
          rw [hgxb0] at h1
          let agx : AddEnd L := compAddEnd L a gx
          have hagxA : A.mem agx := A.comp_mem ha hgxA
          have hagxbs : ∀ b ∈ bs, agx.toFun b = L.zero := by
            intro b hb
            change a.toFun (gx.toFun b) = L.zero
            rw [hgxbs b hb, addEnd_map_zero]
          have h2 := hrel agx hagxA hagxbs
          change a.toFun (gx.toFun c) = L.mul (a.toFun (gx.toFun b0)) k at h2
          rw [h1, hgxb0] at h2
          exact h2
        -- Now c' := c - b0 · k is annihilated by all g ∈ I, so c' ∈ ListRightSpan bs
        let c' : L.Carrier := L.add c (L.neg (L.mul b0 k))
        have hc'span : ListRightSpan L (jbPsi L A) bs c' := by
          by_contra hnc'
          rcases annihilator_sep A bs c' hnc' with ⟨g, hgA, hgbs, hgc'⟩
          apply hgc'
          change g.toFun (L.add c (L.neg (L.mul b0 k))) = L.zero
          rw [g.map_add, addEnd_map_neg, hkPsi g hgA b0, hrel g hgA hgbs, add_right_neg]
        apply hnc
        have hceq : c = L.add (L.mul b0 k) c' := by
          dsimp only [c']
          rw [L.add_comm c, ← L.add_assoc, add_right_neg, L.zero_add]
        rw [hceq]
        exact ListRightSpan.cons hkPsi hc'span
      · -- Every g ∈ I has g(b0) = 0, so by himp every g ∈ I also has g(c) = 0!
        have hcspan : ListRightSpan L (jbPsi L A) bs c := by
          by_contra hnc'
          rcases annihilator_sep A bs c hnc' with ⟨g, hgA, hgbs, hgc⟩
          have hb0 : g.toFun b0 = L.zero := by
            by_contra hne
            exact hex ⟨g, hgA, hgbs, hne⟩
          exact hgc (himp g hgA hgbs hb0)
        apply hnc
        have hceq : c = L.add (L.mul b0 L.zero) c := by rw [mul_zero, L.zero_add]
        rw [hceq]
        exact ListRightSpan.cons (jbPsi L A).zero_mem hcspan

/-- **Jacobson Density Theorem**: Every `f ∈ Φ(Ψ(A))` can be matched on any finite list `S` by some `g ∈ A`. -/
private theorem jacobson_density {L : DivRing} (A : JBSubring L) {f : AddEnd L}
    (hf : (jbPhi L (jbPsi L A)).mem f) :
    ∀ S : List L.Carrier, ∃ g : AddEnd L, A.mem g ∧ ∀ x ∈ S, g.toFun x = f.toFun x
  | [] => ⟨zeroAddEnd L, A.zero_mem, fun _ h => False.elim (List.not_mem_nil h)⟩
  | c :: bs => by
      rcases jacobson_density A hf bs with ⟨g0, hg0A, hg0bs⟩
      by_cases hc : ListRightSpan L (jbPsi L A) bs c
      · refine ⟨g0, hg0A, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · have hg0phi : (jbPhi L (jbPsi L A)).mem g0 := fun u k hk => hk g0 hg0A u
          exact listRightSpan_eq_on_phi hg0phi hf hg0bs hc
        · exact hg0bs x hx'
      · rcases annihilator_sep A bs c hc with ⟨h, hhA, hhbs, hhc⟩
        let coeff : L.Carrier := L.mul (L.add (f.toFun c) (L.neg (g0.toFun c))) (L.inv (h.toFun c))
        let g : AddEnd L := addAddEnd L g0 (leftScale L coeff h)
        refine ⟨g, A.add_mem hg0A (leftScale_mem A coeff hhA), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with hxc | hx'
        · rw [hxc]
          change L.add (g0.toFun c) (L.mul (L.mul (L.add (f.toFun c) (L.neg (g0.toFun c))) (L.inv (h.toFun c))) (h.toFun c)) = f.toFun c
          rw [L.mul_assoc, L.inv_mul_cancel _ hhc, L.mul_one, L.add_comm (g0.toFun c),
              L.add_assoc, L.add_left_neg, L.add_zero]
        · change L.add (g0.toFun x) (L.mul coeff (h.toFun x)) = f.toFun x
          rw [hhbs x hx', mul_zero, L.add_zero, hg0bs x hx']

/-- Part 1 helper: `Φ(Ψ(A)) = A` for any finite-topology-closed `A : JBSubring L`. -/
private theorem jbPhi_jbPsi_eq (L : DivRing) (A : JBSubring L) (hclosed : IsFiniteClosed L A.mem) :
    ∀ f : AddEnd L, (jbPhi L (jbPsi L A)).mem f ↔ A.mem f := by
  intro f
  constructor
  · intro hf
    exact hclosed f (jacobson_density A hf)
  · intro hf x k hk
    exact hk f hf x

/-! ## Section 3: Part 2 — Finite-Dimensional Jacobson–Bourbaki Theorem -/

/-- Any left `L`-linearly independent tuple of `AddEnd L` is separated by a finite list `S ⊆ L`. -/
private theorem exists_separating_list {L : DivRing} :
    ∀ {n : Nat} (g : Fin n → AddEnd L), IsLeftLinIndep L g →
      ∃ S : List L.Carrier, ∀ c : Fin n → L.Carrier,
        (∀ x ∈ S, (leftLinComb L c g).toFun x = L.zero) → ∀ i : Fin n, c i = L.zero
  | 0, _, _ => ⟨[], fun _ _ i => Fin.elim0 i⟩
  | k + 1, g, hli => by
      let g' : Fin k → AddEnd L := fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      have hli' : IsLeftLinIndep L g' := by
        intro c' hc' j
        let c : Fin (k + 1) → L.Carrier := fun i =>
          match i with
          | ⟨0, _⟩ => L.zero
          | ⟨m + 1, hm⟩ => c' ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        have hc0 : ∀ x, (leftLinComb L c g).toFun x = L.zero := by
          intro x
          change L.add (L.mul L.zero _) ((leftLinComb L c' g').toFun x) = L.zero
          rw [zero_mul, L.zero_add, hc' x]
        exact hli c hc0 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      rcases exists_separating_list g' hli' with ⟨S', hS'⟩
      by_cases hdep : ∃ c0 : Fin k → L.Carrier, ∀ x ∈ S',
          (g ⟨0, Nat.zero_lt_succ k⟩).toFun x = (leftLinComb L c0 g').toFun x
      · rcases hdep with ⟨c0, hc0⟩
        -- Since g is left L-independent, g_0 ≠ leftLinComb c0 g' globally
        have hne_glob : ∃ x0 : L.Carrier,
            (g ⟨0, Nat.zero_lt_succ k⟩).toFun x0 ≠ (leftLinComb L c0 g').toFun x0 := by
          by_contra hall
          let c : Fin (k + 1) → L.Carrier := fun i =>
            match i with
            | ⟨0, _⟩ => L.one
            | ⟨m + 1, hm⟩ => L.neg (c0 ⟨m, Nat.lt_of_succ_lt_succ hm⟩)
          have hcz : ∀ x, (leftLinComb L c g).toFun x = L.zero := by
            intro x
            have hxeq : (g ⟨0, Nat.zero_lt_succ k⟩).toFun x = (leftLinComb L c0 g').toFun x := by
              by_contra hne; exact hall ⟨x, hne⟩
            change L.add (L.mul L.one ((g ⟨0, Nat.zero_lt_succ k⟩).toFun x))
              ((leftLinComb L (fun j => L.neg (c0 j)) g').toFun x) = L.zero
            rw [L.one_mul, leftLinComb_neg_apply, hxeq, add_right_neg]
          exact L.zero_ne_one (hli c hcz ⟨0, Nat.zero_lt_succ k⟩).symm
        rcases hne_glob with ⟨x0, hx0⟩
        refine ⟨x0 :: S', fun c hc => ?_⟩
        have hc0_zero : c ⟨0, Nat.zero_lt_succ k⟩ = L.zero := by
          by_contra hne0
          let d : Fin k → L.Carrier := fun j =>
            L.neg (L.mul (L.inv (c ⟨0, Nat.zero_lt_succ k⟩)) (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
          have hdg : ∀ x ∈ x0 :: S', (g ⟨0, Nat.zero_lt_succ k⟩).toFun x = (leftLinComb L d g').toFun x := by
            intro x hx
            have h1 := hc x hx
            change L.add (L.mul (c ⟨0, Nat.zero_lt_succ k⟩) ((g ⟨0, Nat.zero_lt_succ k⟩).toFun x))
              ((leftLinComb L (fun j => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) g').toFun x) = L.zero at h1
            have h2 := congrArg (L.mul (L.inv (c ⟨0, Nat.zero_lt_succ k⟩))) h1
            rw [L.left_distrib, ← L.mul_assoc, L.inv_mul_cancel _ hne0, L.one_mul, mul_zero] at h2
            have h3 := neg_eq_of_add_eq_zero L h2
            rw [← leftLinComb_scale_apply, ← leftLinComb_neg_apply] at h3
            exact h3
          have hdiff : ∀ x ∈ S', (leftLinComb L (fun j => L.add (d j) (L.neg (c0 j))) g').toFun x = L.zero := by
            intro x hx
            rw [leftLinComb_add_apply d (fun j => L.neg (c0 j)) g' x,
                ← hdg x (List.mem_cons_of_mem x0 hx),
                leftLinComb_neg_apply c0 g' x, ← hc0 x hx, add_right_neg]
          have hd_eq : ∀ j : Fin k, d j = c0 j := fun j =>
            sub_eq_zero L (hS' _ hdiff j)
          have hfun : d = c0 := funext hd_eq
          apply hx0
          rw [hdg x0 (List.mem_cons_self ..), hfun]
        have htail : ∀ j : Fin k, c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = L.zero := by
          apply hS'
          intro x hx
          have h1 := hc x (List.mem_cons_of_mem x0 hx)
          change L.add (L.mul (c ⟨0, Nat.zero_lt_succ k⟩) _) _ = L.zero at h1
          rw [hc0_zero, zero_mul, L.zero_add] at h1
          exact h1
        intro i
        match i with
        | ⟨0, _⟩ => exact hc0_zero
        | ⟨m + 1, hm⟩ => exact htail ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      · -- No c0 matches g_0 on S', so S' itself separates g!
        refine ⟨S', fun c hc => ?_⟩
        have hc0_zero : c ⟨0, Nat.zero_lt_succ k⟩ = L.zero := by
          by_contra hne0
          let d : Fin k → L.Carrier := fun j =>
            L.neg (L.mul (L.inv (c ⟨0, Nat.zero_lt_succ k⟩)) (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))
          apply hdep
          refine ⟨d, fun x hx => ?_⟩
          have h1 := hc x hx
          change L.add (L.mul (c ⟨0, Nat.zero_lt_succ k⟩) ((g ⟨0, Nat.zero_lt_succ k⟩).toFun x))
            ((leftLinComb L (fun j => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) g').toFun x) = L.zero at h1
          have h2 := congrArg (L.mul (L.inv (c ⟨0, Nat.zero_lt_succ k⟩))) h1
          rw [L.left_distrib, ← L.mul_assoc, L.inv_mul_cancel _ hne0, L.one_mul, mul_zero] at h2
          have h3 := neg_eq_of_add_eq_zero L h2
          rw [← leftLinComb_scale_apply, ← leftLinComb_neg_apply] at h3
          exact h3
        have htail : ∀ j : Fin k, c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = L.zero := by
          apply hS'
          intro x hx
          have h1 := hc x hx
          change L.add (L.mul (c ⟨0, Nat.zero_lt_succ k⟩) _) _ = L.zero at h1
          rw [hc0_zero, zero_mul, L.zero_add] at h1
          exact h1
        intro i
        match i with
        | ⟨0, _⟩ => exact hc0_zero
        | ⟨m + 1, hm⟩ => exact htail ⟨m, Nat.lt_of_succ_lt_succ hm⟩

/-- Part 2a: Every finite-dimensional `A : JBSubring L` is automatically closed in the finite topology. -/
private theorem hasLeftBasis_isFiniteClosed (L : DivRing) (A : JBSubring L) (n : Nat)
    (hbas : HasLeftBasis L A n) : IsFiniteClosed L A.mem := by
  rcases hbas with ⟨g, hgA, hli, hspan⟩
  rcases exists_separating_list g hli with ⟨S, hS⟩
  intro f hcl
  rcases hcl S with ⟨h0, hh0A, hh0S⟩
  rcases hspan h0 hh0A with ⟨c0, hc0⟩
  have hf_eq : f = h0 := by
    apply addEnd_ext
    intro y
    rcases hcl (y :: S) with ⟨hy, hhyA, hhyS⟩
    rcases hspan hy hhyA with ⟨cy, hcy⟩
    have hdiff : ∀ x ∈ S, (leftLinComb L (fun i => L.add (cy i) (L.neg (c0 i))) g).toFun x = L.zero := by
      intro x hx
      rw [leftLinComb_add_apply, leftLinComb_neg_apply, hcy x, hc0 x,
          hhyS x (List.mem_cons_of_mem y hx), hh0S x hx, add_right_neg]
    have hce : cy = c0 := funext fun i => sub_eq_zero L (hS _ hdiff i)
    rw [← hhyS y (List.mem_cons_self ..), ← hcy y, hce, hc0 y]
  rw [hf_eq]
  exact hh0A

/-- Steinitz exchange bound: `m` left `L`-linearly independent elements in a span of `n` elements satisfy `m ≤ n`. -/
private theorem left_indep_le_span {L : DivRing} :
    ∀ (n m : Nat) (g : Fin n → AddEnd L) (h : Fin m → AddEnd L),
      IsLeftLinIndep L h →
      (∀ j : Fin m, ∃ c : Fin n → L.Carrier, ∀ x, (leftLinComb L c g).toFun x = (h j).toFun x) →
      m ≤ n
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, m + 1, _, h, hli, hsp => by
      exfalso
      rcases hsp ⟨0, Nat.zero_lt_succ m⟩ with ⟨c, hc⟩
      let d : Fin (m + 1) → L.Carrier := fun i => if i = ⟨0, Nat.zero_lt_succ m⟩ then L.one else L.zero
      have hdz : ∀ x, (leftLinComb L d h).toFun x = L.zero := by
        intro x
        rw [leftLinComb_single_apply ⟨0, Nat.zero_lt_succ m⟩ L.one h x, L.one_mul, ← hc x]
        rfl
      have h1 := hli d hdz ⟨0, Nat.zero_lt_succ m⟩
      dsimp only [d] at h1
      rw [if_pos rfl] at h1
      exact L.zero_ne_one h1.symm
  | n + 1, 0, _, _, _, _ => Nat.zero_le _
  | n + 1, m + 1, g, h, hli, hsp => by
      -- Express each h j = ∑_i M j i · g i
      let M : Fin (m + 1) → Fin (n + 1) → L.Carrier := fun j => Classical.choose (hsp j)
      have hM : ∀ j x, (leftLinComb L (M j) g).toFun x = (h j).toFun x :=
        fun j => Classical.choose_spec (hsp j)
      -- Check if M j 0 = 0 for all j
      by_cases hall0 : ∀ j : Fin (m + 1), M j ⟨0, Nat.zero_lt_succ n⟩ = L.zero
      · -- All h j lie in span of tail of g (size n), so m + 1 ≤ n ≤ n + 1
        have hle : m + 1 ≤ n := left_indep_le_span n (m + 1)
          (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) h hli
          (fun j => ⟨fun i => M j ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, fun x => by
            have h1 := hM j x
            change L.add (L.mul (M j ⟨0, Nat.zero_lt_succ n⟩) _) _ = _ at h1
            rw [hall0 j, zero_mul, L.zero_add] at h1
            exact h1⟩)
        exact Nat.le_succ_of_le hle
      · -- Pick some j0 with M j0 0 ≠ 0, eliminate g 0 from all other h j
        have hex : ∃ j0 : Fin (m + 1), M j0 ⟨0, Nat.zero_lt_succ n⟩ ≠ L.zero := by
          by_contra hno; exact hall0 (fun j => by by_contra hne; exact hno ⟨j, hne⟩)
        rcases hex with ⟨j0, hj0⟩
        -- Build m elements h' : Fin m → AddEnd L skipping j0 and eliminating g_0
        let skip : Fin m → Fin (m + 1) := fun j =>
          if hlt : j.1 < j0.1 then ⟨j.1, Nat.lt_trans hlt j0.2⟩
          else ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        have hskip_ne : ∀ j : Fin m, skip j ≠ j0 := by
          intro j heq
          dsimp only [skip] at heq
          split at heq
          · rename_i hlt; exact Nat.ne_of_lt hlt (congrArg Fin.val heq)
          · rename_i hge
            have h1 : j.1 + 1 = j0.1 := congrArg Fin.val heq
            omega
        have hskip_inj : ∀ j1 j2 : Fin m, skip j1 = skip j2 → j1 = j2 := by
          intro j1 j2 heq
          dsimp only [skip] at heq
          split at heq <;> split at heq
          · have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext hv
          · rename_i h1 h2; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          · rename_i h1 h2; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          · have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (Nat.succ.inj hv)
        let pivInv := L.inv (M j0 ⟨0, Nat.zero_lt_succ n⟩)
        let α : Fin m → L.Carrier := fun j => L.mul (M (skip j) ⟨0, Nat.zero_lt_succ n⟩) pivInv
        let h' : Fin m → AddEnd L := fun j =>
          addAddEnd L (h (skip j)) (negAddEnd L (leftScale L (α j) (h j0)))
        -- Show h' is left L-linearly independent
        have hli' : IsLeftLinIndep L h' := by
          intro c' hc'
          -- Expand ∑ c'_j · (h (skip j) - α_j · h j0) as a combination of h
          let cFull : Fin (m + 1) → L.Carrier := fun i =>
            if hi : i = j0 then
              L.neg (rightLinComb L c' α)
            else
              if hlt : i.1 < j0.1 then c' ⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j0.2)⟩
              else c' ⟨i.1 - 1, by omega⟩
          -- Prove by induction on m that leftLinComb c' h' = leftLinComb cFull h
          -- Actually, simpler: compute the coefficient of h_j directly via an inner helper!
          have hsum_eq : ∀ (k : Nat) (sk : Fin k → Fin (m + 1)) (hsk_ne : ∀ j, sk j ≠ j0)
              (hsk_inj : ∀ j1 j2, sk j1 = sk j2 → j1 = j2)
              (cc : Fin k → L.Carrier) (aa : Fin k → L.Carrier) (x : L.Carrier),
              (leftLinComb L cc (fun j => addAddEnd L (h (sk j)) (negAddEnd L (leftScale L (aa j) (h j0))))).toFun x =
                (leftLinComb L (fun i : Fin (m + 1) =>
                  if i = j0 then L.neg (rightLinComb L cc aa)
                  else if hex : ∃ j : Fin k, sk j = i then cc (Classical.choose hex) else L.zero) h).toFun x := by
            intro k
            induction k with
            | zero =>
                intro sk _ _ cc aa x
                have hzero : (fun i : Fin (m + 1) =>
                    if i = j0 then L.neg (rightLinComb L cc aa)
                    else if hex : ∃ j : Fin 0, sk j = i then cc (Classical.choose hex) else L.zero) =
                    (fun _ => L.zero) := by
                  funext i
                  by_cases hi : i = j0
                  · rw [if_pos hi]; exact neg_zero L
                  · rw [if_neg hi, dif_neg (fun ⟨j, _⟩ => Fin.elim0 j)]
                rw [hzero, leftLinComb_zero_apply]
                rfl
            | succ k ih =>
                intro sk hsk_ne hsk_inj cc aa x
                let sk' : Fin k → Fin (m + 1) := fun j => sk ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                let cc' : Fin k → L.Carrier := fun j => cc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                let aa' : Fin k → L.Carrier := fun j => aa ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                have hsk'_ne : ∀ j, sk' j ≠ j0 := fun j => hsk_ne ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                have hsk'_inj : ∀ j1 j2, sk' j1 = sk' j2 → j1 = j2 := fun j1 j2 heq =>
                  Fin.ext (Nat.succ.inj (congrArg Fin.val (hsk_inj _ _ heq)))
                have hih := ih sk' hsk'_ne hsk'_inj cc' aa' x
                change L.add (L.mul (cc ⟨0, Nat.zero_lt_succ k⟩)
                  (L.add ((h (sk ⟨0, Nat.zero_lt_succ k⟩)).toFun x)
                    (L.neg (L.mul (aa ⟨0, Nat.zero_lt_succ k⟩) ((h j0).toFun x))))) _ = _
                rw [hih, L.left_distrib, mul_neg, ← L.mul_assoc]
                -- Rewrite single terms using leftLinComb_single_apply and combine via leftLinComb_add_apply
                rw [← leftLinComb_single_apply (sk ⟨0, Nat.zero_lt_succ k⟩) (cc ⟨0, Nat.zero_lt_succ k⟩) h x,
                    ← neg_mul,
                    ← leftLinComb_single_apply j0 (L.neg (L.mul (cc ⟨0, Nat.zero_lt_succ k⟩) (aa ⟨0, Nat.zero_lt_succ k⟩))) h x,
                    ← leftLinComb_add_apply, ← leftLinComb_add_apply]
                congr 2
                funext i
                by_cases hij : i = j0
                · subst hij
                  rw [if_neg (hsk_ne ⟨0, Nat.zero_lt_succ k⟩).symm, if_pos rfl, if_pos rfl, if_pos rfl,
                      L.zero_add]
                  change L.add (L.neg (L.mul (cc ⟨0, Nat.zero_lt_succ k⟩) (aa ⟨0, Nat.zero_lt_succ k⟩)))
                    (L.neg (rightLinComb L cc' aa')) =
                    L.neg (L.add (L.mul (cc ⟨0, Nat.zero_lt_succ k⟩) (aa ⟨0, Nat.zero_lt_succ k⟩))
                      (rightLinComb L cc' aa'))
                  rw [neg_add]
                · rw [if_neg hij, if_neg hij, if_neg hij, L.add_zero]
                  by_cases hi0 : i = sk ⟨0, Nat.zero_lt_succ k⟩
                  · subst hi0
                    have hnot' : ¬ ∃ j : Fin k, sk' j = sk ⟨0, Nat.zero_lt_succ k⟩ := by
                      rintro ⟨j, hj⟩
                      exact Nat.noConfusion (congrArg Fin.val (hsk_inj ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ⟨0, Nat.zero_lt_succ k⟩ hj))
                    have hex0 : ∃ j : Fin (k + 1), sk j = sk ⟨0, Nat.zero_lt_succ k⟩ := ⟨⟨0, Nat.zero_lt_succ k⟩, rfl⟩
                    rw [if_pos rfl, dif_neg hnot', L.add_zero, dif_pos hex0]
                    have hch : Classical.choose hex0 = ⟨0, Nat.zero_lt_succ k⟩ :=
                      hsk_inj _ _ (Classical.choose_spec hex0)
                    rw [hch]
                  · rw [if_neg hi0, L.zero_add]
                    by_cases hex' : ∃ j : Fin k, sk' j = i
                    · rcases hex' with ⟨j, hj⟩
                      have hex1 : ∃ j : Fin (k + 1), sk j = i := ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, hj⟩
                      rw [dif_pos ⟨j, hj⟩, dif_pos hex1]
                      have hch2 := hsk'_inj _ _ ((Classical.choose_spec (⟨j, hj⟩ : ∃ j : Fin k, sk' j = i)).trans hj.symm)
                      have hch : Classical.choose hex1 = ⟨(Classical.choose (⟨j, hj⟩ : ∃ j : Fin k, sk' j = i)).1 + 1,
                          Nat.succ_lt_succ (Classical.choose (⟨j, hj⟩ : ∃ j : Fin k, sk' j = i)).2⟩ := by
                        rw [hch2]
                        exact hsk_inj _ _ ((Classical.choose_spec hex1).trans hj.symm)
                      rw [hch]
                    · have hnot1 : ¬ ∃ j : Fin (k + 1), sk j = i := by
                        rintro ⟨⟨jval, ht⟩, hj⟩
                        cases jval with
                        | zero => exact hi0 hj.symm
                        | succ t => exact hex' ⟨⟨t, Nat.lt_of_succ_lt_succ ht⟩, hj⟩
                      rw [dif_neg hex', dif_neg hnot1]
          have hcz : ∀ x, (leftLinComb L (fun i : Fin (m + 1) =>
              if i = j0 then L.neg (rightLinComb L c' α)
              else if hex : ∃ j : Fin m, skip j = i then c' (Classical.choose hex) else L.zero) h).toFun x = L.zero := by
            intro x
            rw [← hsum_eq m skip hskip_ne hskip_inj c' α x]
            exact hc' x
          intro j
          have hj_eq := hli _ hcz (skip j)
          rw [if_neg (hskip_ne j), dif_pos ⟨j, rfl⟩] at hj_eq
          have hch : Classical.choose (⟨j, rfl⟩ : ∃ t : Fin m, skip t = skip j) = j :=
            hskip_inj _ _ (Classical.choose_spec (⟨j, rfl⟩ : ∃ t : Fin m, skip t = skip j))
          rw [hch] at hj_eq
          exact hj_eq
        -- Show each h' j lies in span of tail of g (size n)
        have hsp' : ∀ j : Fin m, ∃ c : Fin n → L.Carrier,
            ∀ x, (leftLinComb L c (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).toFun x = (h' j).toFun x := by
          intro j
          refine ⟨fun i => L.add (M (skip j) ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
              (L.neg (L.mul (α j) (M j0 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))), fun x => ?_⟩
          have h1 := hM (skip j) x
          have h2 := hM j0 x
          change L.add (L.mul (M (skip j) ⟨0, Nat.zero_lt_succ n⟩) ((g ⟨0, Nat.zero_lt_succ n⟩).toFun x))
            ((leftLinComb L (fun i => M (skip j) ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).toFun x) =
            (h (skip j)).toFun x at h1
          change L.add (L.mul (M j0 ⟨0, Nat.zero_lt_succ n⟩) ((g ⟨0, Nat.zero_lt_succ n⟩).toFun x))
            ((leftLinComb L (fun i => M j0 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).toFun x) =
            (h j0).toFun x at h2
          change _ = L.add ((h (skip j)).toFun x) (L.neg (L.mul (α j) ((h j0).toFun x)))
          rw [← h1, ← h2, L.left_distrib, neg_add, ← L.mul_assoc (α j) (M j0 ⟨0, Nat.zero_lt_succ n⟩),
              show L.mul (α j) (M j0 ⟨0, Nat.zero_lt_succ n⟩) = M (skip j) ⟨0, Nat.zero_lt_succ n⟩ by
                dsimp only [α, pivInv]; rw [L.mul_assoc, L.inv_mul_cancel _ hj0, L.mul_one]]
          rw [leftLinComb_add_apply, leftLinComb_neg_apply, leftLinComb_scale_apply]
          -- Cancel the leading g_0 term
          rw [L.add_assoc, ← L.add_assoc ((leftLinComb L _ _).toFun x),
              L.add_comm ((leftLinComb L _ _).toFun x) (L.neg (L.mul (M (skip j) ⟨0, Nat.zero_lt_succ n⟩) _)),
              ← L.add_assoc (L.mul (M (skip j) ⟨0, Nat.zero_lt_succ n⟩) _),
              ← L.add_assoc (L.mul (M (skip j) ⟨0, Nat.zero_lt_succ n⟩) _),
              add_right_neg, L.zero_add]
        exact Nat.succ_le_succ (left_indep_le_span n m (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) h' hli' hsp')

/-- Part 2b `(→)`: If `[L : K]_R = n`, then `dim_L(Φ(K)) = n`. -/
private theorem hasLeftBasis_jbPhi_of_hasRightBasis {L : DivRing} {K : SubDivRing L} {n : Nat}
    (hR : HasRightBasis L K n) : HasLeftBasis L (jbPhi L K) n := by
  rcases hR with ⟨e, hindep, hspan⟩
  -- Unique coordinate extraction
  let coord : L.Carrier → Fin n → L.Carrier := fun x => Classical.choose (hspan x)
  have hcoord_mem : ∀ x i, K.mem (coord x i) := fun x => (Classical.choose_spec (hspan x)).1
  have hcoord_eq : ∀ x, rightLinComb L e (coord x) = x := fun x => (Classical.choose_spec (hspan x)).2
  have hcoord_uniq : ∀ {x} (c : Fin n → L.Carrier), (∀ i, K.mem (c i)) →
      rightLinComb L e c = x → ∀ i, c i = coord x i := by
    intro x c hc hce i
    have hdiff : rightLinComb L e (fun j => L.add (c j) (L.neg (coord x j))) = L.zero := by
      have hneg : rightLinComb L e (fun j => L.neg (coord x j)) = L.neg (rightLinComb L e (coord x)) := by
        apply neg_eq_of_add_eq_zero L
        rw [← rightLinComb_add]
        have hz : (fun j => L.add (L.neg (coord x j)) (coord x j)) = fun _ => L.zero :=
          funext fun j => L.add_left_neg _
        rw [hz, rightLinComb_zero]
      rw [rightLinComb_add, hneg, hce, hcoord_eq, add_right_neg]
    exact sub_eq_zero L (hindep _ (fun j => K.add_mem (hc j) (K.neg_mem (hcoord_mem x j))) hdiff i)
  -- Coordinate projections π_i ∈ Φ(K)
  let pi : Fin n → AddEnd L := fun i =>
    { toFun := fun x => coord x i
      map_add := fun x y => by
        symm
        exact hcoord_uniq (fun j => L.add (coord x j) (coord y j))
          (fun j => K.add_mem (hcoord_mem x j) (hcoord_mem y j))
          (by rw [rightLinComb_add, hcoord_eq, hcoord_eq]) i }
  have hpi_phi : ∀ i, (jbPhi L K).mem (pi i) := by
    intro i x k hk
    symm
    exact hcoord_uniq (fun j => L.mul (coord x j) k)
      (fun j => K.mul_mem (hcoord_mem x j) hk)
      (by rw [rightLinComb_mul_right, hcoord_eq]) i
  have hpi_e : ∀ i j, (pi i).toFun (e j) = if i = j then L.one else L.zero := by
    intro i j
    symm
    exact hcoord_uniq (fun t => if t = j then L.one else L.zero)
      (fun t => by by_cases h : t = j <;> simp [h, K.one_mem, K.zero_mem])
      (by rw [rightLinComb_single, L.mul_one]) i
  have hmatch : ∀ {m : Nat} (a : Fin m → L.Carrier) (p : Fin m → AddEnd L) (x : L.Carrier),
      (leftLinComb L a p).toFun x = rightLinComb L a (fun i => (p i).toFun x) := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
        intro a p x
        change L.add (L.mul (a _) ((p _).toFun x)) _ = L.add (L.mul (a _) ((p _).toFun x)) _
        rw [ih]
  refine ⟨pi, hpi_phi, ?_, ?_⟩
  · -- Left L-linear independence of π_0, ..., π_{n-1}
    intro c hc j
    have hj := hc (e j)
    rw [hmatch c pi (e j)] at hj
    have hfun : (fun i => (pi i).toFun (e j)) = (fun i => if i = j then L.one else L.zero) :=
      funext fun i => hpi_e i j
    rw [hfun, rightLinComb_single, L.mul_one] at hj
    exact hj
  · -- Span: every f ∈ Φ(K) equals ∑ f(e_i) · π_i
    intro f hf
    refine ⟨fun i => f.toFun (e i), fun x => ?_⟩
    have hx : f.toFun x = f.toFun (rightLinComb L e (coord x)) := congrArg f.toFun (hcoord_eq x).symm
    rw [hx, rightLinComb_map_phi hf e (coord x) (hcoord_mem x)]
    -- leftLinComb (fun i => f (e i)) pi applied to x equals rightLinComb (fun i => f (e i)) (coord x)
    have hmatch : ∀ {m : Nat} (a : Fin m → L.Carrier) (p : Fin m → AddEnd L),
        (leftLinComb L a p).toFun x = rightLinComb L a (fun i => (p i).toFun x) := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
          intro a p
          change L.add (L.mul (a _) ((p _).toFun x)) _ = L.add (L.mul (a _) ((p _).toFun x)) _
          rw [ih]
    exact hmatch (fun i => f.toFun (e i)) pi


/-- Helper: right `K`-linear independence of a tuple `e : Fin m → L.Carrier`. -/
private def IsRightLinIndep (L : DivRing) (K : SubDivRing L) {m : Nat} (e : Fin m → L.Carrier) : Prop :=
  ∀ c : Fin m → L.Carrier, (∀ i, K.mem (c i)) → rightLinComb L e c = L.zero → ∀ i, c i = L.zero

/-- Helper: right-negating coefficients in `rightLinComb`. -/
private theorem rightLinComb_neg_coeff {L : DivRing} :
    ∀ {m : Nat} (e c : Fin m → L.Carrier),
      rightLinComb L e (fun i => L.neg (c i)) = L.neg (rightLinComb L e c)
  | 0, _, _ => (neg_zero L).symm
  | m + 1, e, c => by
      change L.add (L.mul (e ⟨0, Nat.zero_lt_succ m⟩) (L.neg (c ⟨0, Nat.zero_lt_succ m⟩)))
        (rightLinComb L (fun j => e ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
          (fun j => L.neg (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))) =
        L.neg (L.add (L.mul (e ⟨0, Nat.zero_lt_succ m⟩) (c ⟨0, Nat.zero_lt_succ m⟩))
          (rightLinComb L (fun j => e ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
            (fun j => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)))
      rw [rightLinComb_neg_coeff, mul_neg, neg_add]

/-- Helper: if `e : Fin m → L.Carrier` is right `Ψ(A)`-linearly independent and `A` has left basis of size `n`,
then `m ≤ n`. -/
private theorem right_indep_le_left_dim {L : DivRing} {A : JBSubring L} {n m : Nat}
    (hA : HasLeftBasis L A n) {e : Fin m → L.Carrier}
    (hri : IsRightLinIndep L (jbPsi L A) e) : m ≤ n := by
  rcases hA with ⟨g, hgA, _, hgsp⟩
  have hex : ∀ i : Fin m, ∃ h : AddEnd L, A.mem h ∧
      ∀ j : Fin m, h.toFun (e j) = if j = i then L.one else L.zero := by
    intro i
    let others : List L.Carrier :=
      ((List.ofFn (fun j : Fin m => j)).filter (fun j => decide (j ≠ i))).map e
    have hnot : ¬ ListRightSpan L (jbPsi L A) others (e i) := by
      intro hsp
      have hgen : ∀ (l : List (Fin m)) (x : L.Carrier),
          ListRightSpan L (jbPsi L A) (l.map e) x →
          ∃ c : Fin m → L.Carrier, (∀ j, (jbPsi L A).mem (c j)) ∧
            (∀ j, j ∉ l → c j = L.zero) ∧ rightLinComb L e c = x := by
        intro l
        induction l with
        | nil =>
            intro x hx
            cases hx
            exact ⟨fun _ => L.zero, fun _ => (jbPsi L A).zero_mem, fun _ _ => rfl, rightLinComb_zero e⟩
        | cons a tl ih =>
            intro x hx
            cases hx with
            | cons hk hy =>
                rename_i k y
                rcases ih y hy with ⟨c', hc', hsupp', hsum'⟩
                refine ⟨fun j => if j = a then L.add k (c' a) else c' j, ?_, ?_, ?_⟩
                · intro j
                  dsimp only
                  by_cases hja : j = a
                  · rw [if_pos hja]; exact (jbPsi L A).add_mem hk (hc' a)
                  · rw [if_neg hja]; exact hc' j
                · intro j hj
                  dsimp only
                  have hne : j ≠ a := fun h => hj (h ▸ List.mem_cons_self ..)
                  have hntl : j ∉ tl := fun h => hj (List.mem_cons_of_mem a h)
                  rw [if_neg hne]
                  exact hsupp' j hntl
                · have hfun : (fun j => if j = a then L.add k (c' a) else c' j) =
                      (fun j => L.add (if j = a then k else L.zero) (c' j)) := by
                    funext j
                    by_cases hja : j = a
                    · rw [if_pos hja, if_pos hja, hja]
                    · rw [if_neg hja, if_neg hja, L.zero_add]
                  rw [hfun, rightLinComb_add, rightLinComb_single, hsum']
      rcases hgen _ (e i) hsp with ⟨c, hc, hsupp, hsum⟩
      have hci : c i = L.zero := by
        apply hsupp i
        intro hmem
        have hflt := List.mem_filter.1 hmem
        exact (of_decide_eq_true hflt.2) rfl
      let c' : Fin m → L.Carrier := fun j => if j = i then L.neg L.one else c j
      have hc' : ∀ j, (jbPsi L A).mem (c' j) := fun j => by
        dsimp only [c']
        by_cases hji : j = i
        · rw [if_pos hji]; exact (jbPsi L A).neg_mem (jbPsi L A).one_mem
        · rw [if_neg hji]; exact hc j
      have hsum0 : rightLinComb L e c' = L.zero := by
        have hfun : c' = fun j => L.add (if j = i then L.neg L.one else L.zero) (c j) := by
          funext j
          dsimp only [c']
          by_cases hji : j = i
          · rw [if_pos hji, if_pos hji, hji, hci, L.add_zero]
          · rw [if_neg hji, if_neg hji, L.zero_add]
        rw [hfun, rightLinComb_add, rightLinComb_single, hsum, mul_neg, L.mul_one, L.add_left_neg]
      have hzero := hri c' hc' hsum0 i
      dsimp only [c'] at hzero
      rw [if_pos rfl] at hzero
      have h10 : L.one = L.zero := by
        have h := congrArg (L.add L.one) hzero
        rw [add_right_neg, L.add_zero] at h
        exact h.symm
      exact L.zero_ne_one h10.symm
    rcases annihilator_sep A others (e i) hnot with ⟨h0, hh0A, hh0oth, hh0ei⟩
    refine ⟨leftScale L (L.inv (h0.toFun (e i))) h0, leftScale_mem A _ hh0A, fun j => ?_⟩
    by_cases hji : j = i
    · rw [if_pos hji, hji]
      exact L.inv_mul_cancel _ hh0ei
    · rw [if_neg hji]
      have hmem : e j ∈ others := by
        dsimp only [others]
        apply List.mem_map_of_mem
        rw [List.mem_filter]
        exact ⟨List.mem_ofFn.2 ⟨j, rfl⟩, decide_eq_true hji⟩
      change L.mul (L.inv (h0.toFun (e i))) (h0.toFun (e j)) = L.zero
      rw [hh0oth (e j) hmem, mul_zero]
  let h : Fin m → AddEnd L := fun i => Classical.choose (hex i)
  have hhA : ∀ i, A.mem (h i) := fun i => (Classical.choose_spec (hex i)).1
  have hhe : ∀ i j, (h i).toFun (e j) = if j = i then L.one else L.zero :=
    fun i j => (Classical.choose_spec (hex i)).2 j
  have hli : IsLeftLinIndep L h := by
    intro c hc j
    have hj := hc (e j)
    have hmatch : ∀ {k : Nat} (a : Fin k → L.Carrier) (p : Fin k → AddEnd L),
        (leftLinComb L a p).toFun (e j) = rightLinComb L a (fun i => (p i).toFun (e j)) := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro a p
          change L.add (L.mul (a _) ((p _).toFun (e j))) _ = L.add (L.mul (a _) ((p _).toFun (e j))) _
          rw [ih]
    rw [hmatch c h] at hj
    have hfun : (fun i => (h i).toFun (e j)) = (fun i => if i = j then L.one else L.zero) := by
      funext i
      rw [hhe i j]
      by_cases hij : i = j
      · rw [if_pos hij.symm, if_pos hij]
      · rw [if_neg (Ne.symm hij), if_neg hij]
    rw [hfun, rightLinComb_single, L.mul_one] at hj
    exact hj
  exact left_indep_le_span n m g h hli (fun i => hgsp (h i) (hhA i))

/-- Part 2c: If `dim_L(A) = n`, then `[L : Ψ(A)]_R = n`. -/
private theorem hasRightBasis_jbPsi_of_hasLeftBasis {L : DivRing} {A : JBSubring L} {n : Nat}
    (hA : HasLeftBasis L A n) : HasRightBasis L (jbPsi L A) n := by
  let K := jbPsi L A
  have hmax_aux : ∀ k : Nat, (∃ e : Fin k → L.Carrier, IsRightLinIndep L K e) →
      (∀ m, (∃ e : Fin m → L.Carrier, IsRightLinIndep L K e) → m ≤ n) →
      ∃ m, m ≤ n ∧ (∃ e : Fin m → L.Carrier, IsRightLinIndep L K e) ∧
        ¬ (∃ e : Fin (m + 1) → L.Carrier, IsRightLinIndep L K e) := by
    intro k hk hbd
    suffices hdown : ∀ d k, n - k = d → (∃ e : Fin k → L.Carrier, IsRightLinIndep L K e) →
        ∃ m, m ≤ n ∧ (∃ e : Fin m → L.Carrier, IsRightLinIndep L K e) ∧
          ¬ (∃ e : Fin (m + 1) → L.Carrier, IsRightLinIndep L K e) from
      hdown (n - k) k rfl hk
    intro d
    induction d with
    | zero =>
        intro k hdk hk
        have hkn : k ≤ n := hbd k hk
        have hkeq : k = n := by omega
        subst hkeq
        refine ⟨k, Nat.le_refl k, hk, fun hsucc => ?_⟩
        have := hbd (k + 1) hsucc
        omega
    | succ d ih =>
        intro k hdk hk
        by_cases hsucc : ∃ e : Fin (k + 1) → L.Carrier, IsRightLinIndep L K e
        · exact ih (k + 1) (by omega) hsucc
        · exact ⟨k, hbd k hk, hk, hsucc⟩
  have h0 : ∃ e : Fin 0 → L.Carrier, IsRightLinIndep L K e :=
    ⟨fun i => i.elim0, fun _ _ _ i => i.elim0⟩
  rcases hmax_aux 0 h0 (fun _ ⟨_, hri⟩ => right_indep_le_left_dim hA hri) with
    ⟨m, _, ⟨e, hri⟩, hmax⟩
  have hsp : ∀ x : L.Carrier, ∃ c : Fin m → L.Carrier, (∀ i, K.mem (c i)) ∧ rightLinComb L e c = x := by
    intro x
    by_contra hnot
    apply hmax
    let e' : Fin (m + 1) → L.Carrier := fun i =>
      if h0 : i.1 = 0 then x else e ⟨i.1 - 1, by omega⟩
    have htail : (fun j : Fin m => e' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) = e := by
      funext j
      dsimp only [e']
      rw [dif_neg (Nat.succ_ne_zero j.1)]
      exact congrArg e (Fin.ext (by simp))
    refine ⟨e', fun c hc hsum => ?_⟩
    have hc0 : c ⟨0, Nat.zero_lt_succ m⟩ = L.zero := by
      by_contra hne0
      apply hnot
      have h1 : L.add (L.mul x (c ⟨0, Nat.zero_lt_succ m⟩))
          (rightLinComb L e (fun j => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) = L.zero := by
        change L.add (L.mul (e' ⟨0, Nat.zero_lt_succ m⟩) (c ⟨0, Nat.zero_lt_succ m⟩))
          (rightLinComb L (fun j : Fin m => e' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
            (fun j : Fin m => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) = L.zero at hsum
        rw [htail] at hsum
        dsimp only [e'] at hsum
        rw [dif_pos rfl] at hsum
        exact hsum
      have h2 := neg_eq_of_add_eq_zero L h1
      have h3 := congrArg (fun u => L.mul u (L.inv (c ⟨0, Nat.zero_lt_succ m⟩))) h2
      rw [L.mul_assoc, L.mul_inv_cancel _ hne0, L.mul_one] at h3
      refine ⟨fun j => L.mul (L.neg (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) (L.inv (c ⟨0, Nat.zero_lt_succ m⟩)),
        fun j => K.mul_mem (K.neg_mem (hc _)) (K.inv_mem (hc _) hne0), ?_⟩
      rw [rightLinComb_mul_right, rightLinComb_neg_coeff]
      exact h3.symm
    have htail_zero : ∀ j : Fin m, c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = L.zero := by
      apply hri (fun j => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (fun j => hc _)
      change L.add (L.mul (e' ⟨0, Nat.zero_lt_succ m⟩) (c ⟨0, Nat.zero_lt_succ m⟩))
        (rightLinComb L (fun j : Fin m => e' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
          (fun j : Fin m => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) = L.zero at hsum
      rw [htail, hc0, mul_zero, L.zero_add] at hsum
      exact hsum
    intro i
    cases i with
    | mk v hv =>
        cases v with
        | zero => exact hc0
        | succ t => exact htail_zero ⟨t, Nat.lt_of_succ_lt_succ hv⟩
  have hbasis_m : HasRightBasis L K m := ⟨e, hri, hsp⟩
  have hphi_m : HasLeftBasis L (jbPhi L K) m := hasLeftBasis_jbPhi_of_hasRightBasis hbasis_m
  have hclosed : IsFiniteClosed L A.mem := hasLeftBasis_isFiniteClosed L A n hA
  have hphi_eq : ∀ f, (jbPhi L K).mem f ↔ A.mem f := jbPhi_jbPsi_eq L A hclosed
  rcases hA with ⟨gA, hgA_mem, hgA_li, hgA_sp⟩
  rcases hphi_m with ⟨gM, hgM_mem, hgM_li, hgM_sp⟩
  have hmn : m ≤ n := left_indep_le_span n m gA gM hgM_li (fun i => hgA_sp (gM i) ((hphi_eq _).1 (hgM_mem i)))
  have hnm : n ≤ m := left_indep_le_span m n gM gA hgA_li (fun i => hgM_sp (gA i) ((hphi_eq _).2 (hgA_mem i)))
  have heq : m = n := Nat.le_antisymm hmn hnm
  subst heq
  exact hbasis_m

/-! ## Section 4: Applications (Parts 3a & 3b) -/

/-- Dedekind's lemma: pairwise distinct ring automorphisms of a field are left `L`-linearly independent. -/
private theorem dedekind_indep (L : DivRing) (hcomm : IsComm L) :
    ∀ (n : Nat) (σ : Fin n → RingAut L),
      (∀ i j : Fin n, i ≠ j → ∃ x : L.Carrier, (σ i).toEnd.toFun x ≠ (σ j).toEnd.toFun x) →
      IsLeftLinIndep L (fun i => (σ i).toEnd)
  | 0, _, _ => fun _ _ i => i.elim0
  | n + 1, σ, hdist => by
      intro c hc
      have hdist' : ∀ i j : Fin n, i ≠ j →
          ∃ x, (σ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).toEnd.toFun x ≠
               (σ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).toEnd.toFun x := by
        intro i j hij
        apply hdist ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        intro heq
        exact hij (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
      have hih := dedekind_indep L hcomm n (fun j => σ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) hdist'
      have hc0 : c ⟨0, Nat.zero_lt_succ n⟩ = L.zero := by
        by_contra hne0
        by_cases htail0 : ∀ j : Fin n, c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = L.zero
        · have h1 := hc L.one
          change L.add (L.mul (c ⟨0, Nat.zero_lt_succ n⟩) ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun L.one))
            ((leftLinComb L (fun j => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
              (fun j => (σ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).toEnd)).toFun L.one) = L.zero at h1
          have hfun0 : (fun j : Fin n => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) = fun _ => L.zero :=
            funext htail0
          rw [hfun0, leftLinComb_zero_apply, L.add_zero, (σ ⟨0, Nat.zero_lt_succ n⟩).map_one, L.mul_one] at h1
          exact hne0 h1
        · have hex : ∃ j0 : Fin n, c ⟨j0.1 + 1, Nat.succ_lt_succ j0.2⟩ ≠ L.zero := by
            by_contra hall
            apply htail0
            intro j
            by_contra hj
            exact hall ⟨j, hj⟩
          rcases hex with ⟨j0, hj0⟩
          have hne_idx : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨j0.1 + 1, Nat.succ_lt_succ j0.2⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp only at hv
            omega
          rcases hdist ⟨0, Nat.zero_lt_succ n⟩ ⟨j0.1 + 1, Nat.succ_lt_succ j0.2⟩ hne_idx with ⟨y, hy⟩
          let d : Fin n → L.Carrier := fun j =>
            L.mul (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
              (L.add ((σ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).toEnd.toFun y)
                     (L.neg ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y)))
          have hd_zero : ∀ x, (leftLinComb L d (fun j => (σ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).toEnd)).toFun x = L.zero := by
            intro x
            have hmul_y : ∀ {k : Nat} (a : Fin k → L.Carrier) (τ : Fin k → RingAut L),
                (leftLinComb L a (fun i => (τ i).toEnd)).toFun (L.mul x y) =
                (leftLinComb L (fun i => L.mul (a i) ((τ i).toEnd.toFun y)) (fun i => (τ i).toEnd)).toFun x := by
              intro k
              induction k with
              | zero => intro _ _; rfl
              | succ k ih =>
                  intro a τ
                  change L.add (L.mul (a _) ((τ _).toEnd.toFun (L.mul x y))) _ =
                         L.add (L.mul (L.mul (a _) ((τ _).toEnd.toFun y)) ((τ _).toEnd.toFun x)) _
                  rw [ih, (τ _).map_mul, hcomm ((τ _).toEnd.toFun x) ((τ _).toEnd.toFun y), L.mul_assoc]
            have h1 := hc (L.mul x y)
            rw [hmul_y] at h1
            have h2 := congrArg (L.mul ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y)) (hc x)
            rw [mul_zero, ← leftLinComb_scale_apply] at h2
            have h3 : (leftLinComb L
                (fun i => L.add (L.mul (c i) ((σ i).toEnd.toFun y))
                                (L.neg (L.mul ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y) (c i))))
                (fun i => (σ i).toEnd)).toFun x = L.zero := by
              rw [leftLinComb_add_apply, leftLinComb_neg_apply, h1, h2, neg_zero, L.add_zero]
            change L.add (L.mul (L.add (L.mul (c ⟨0, Nat.zero_lt_succ n⟩) ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y))
                                       (L.neg (L.mul ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y) (c ⟨0, Nat.zero_lt_succ n⟩))))
                                ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun x))
              ((leftLinComb L (fun j => L.add (L.mul (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ((σ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).toEnd.toFun y))
                                              (L.neg (L.mul ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y) (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))))
                (fun j => (σ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).toEnd)).toFun x) = L.zero at h3
            rw [hcomm ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y) (c ⟨0, Nat.zero_lt_succ n⟩),
                add_right_neg, zero_mul, L.zero_add] at h3
            have hfun_d : (fun j : Fin n => L.add (L.mul (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ((σ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).toEnd.toFun y))
                (L.neg (L.mul ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y) (c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)))) = d := by
              funext j
              dsimp only [d]
              rw [L.left_distrib, mul_neg, hcomm ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y)]
            rw [hfun_d] at h3
            exact h3
          have hdj0 := hih d hd_zero j0
          dsimp only [d] at hdj0
          have hdiff_ne : L.add ((σ ⟨j0.1 + 1, Nat.succ_lt_succ j0.2⟩).toEnd.toFun y)
              (L.neg ((σ ⟨0, Nat.zero_lt_succ n⟩).toEnd.toFun y)) ≠ L.zero := by
            intro h0
            exact hy (sub_eq_zero L h0).symm
          rcases mul_eq_zero L hdj0 with h1 | h2
          · exact hj0 h1
          · exact hdiff_ne h2
      have htail : ∀ j : Fin n, c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = L.zero := by
        apply hih
        intro x
        have hx := hc x
        change L.add (L.mul (c ⟨0, Nat.zero_lt_succ n⟩) _) _ = L.zero at hx
        rw [hc0, zero_mul, L.zero_add] at hx
        exact hx
      intro i
      cases i with
      | mk v hv =>
          cases v with
          | zero => exact hc0
          | succ t => exact htail ⟨t, Nat.lt_of_succ_lt_succ hv⟩

/-- Part 3a: Classical finite Galois correspondence (Artin–Dedekind via Jacobson–Bourbaki). -/
private theorem part3a_galois (L : DivRing) (hcomm : IsComm L) (G : FiniteAutGroup L) :
    ∃ A : JBSubring L,
      (∀ f : AddEnd L, A.mem f ↔
        ∃ c : Fin G.elems.length → L.Carrier,
          ∀ x, (leftLinComb L c (fun i => (G.elems.get i).toEnd)).toFun x = f.toFun x) ∧
      HasLeftBasis L A G.elems.length ∧
      (∀ x, (jbPsi L A).mem x ↔ (fixedSubfield L G).mem x) ∧
      HasRightBasis L (fixedSubfield L G) G.elems.length ∧
      (∀ f, (jbPhi L (fixedSubfield L G)).mem f ↔ A.mem f) := by
  let g : Fin G.elems.length → AddEnd L := fun i => (G.elems.get i).toEnd
  let memG : AddEnd L → Prop := fun f => ∃ c : Fin G.elems.length → L.Carrier,
    ∀ x, (leftLinComb L c g).toFun x = f.toFun x
  have hmem_single : ∀ (a : L.Carrier) (i : Fin G.elems.length),
      memG (leftScale L a (g i)) := by
    intro a i
    exact ⟨fun j => if j = i then a else L.zero, fun x => leftLinComb_single_apply i a g x⟩
  have hmem_add : ∀ {f1 f2 : AddEnd L}, memG f1 → memG f2 → memG (addAddEnd L f1 f2) := by
    rintro f1 f2 ⟨c1, hc1⟩ ⟨c2, hc2⟩
    refine ⟨fun i => L.add (c1 i) (c2 i), fun x => ?_⟩
    rw [leftLinComb_add_apply, hc1 x, hc2 x]; rfl
  have hcomp_aut : ∀ (a : L.Carrier) (i : Fin G.elems.length)
      {k : Nat} (d : Fin k → L.Carrier) (idx : Fin k → Fin G.elems.length),
      memG (compAddEnd L (leftScale L a (g i)) (leftLinComb L d (fun j => g (idx j)))) := by
    intro a i k
    induction k with
    | zero =>
        intro d idx
        refine ⟨fun _ => L.zero, fun x => ?_⟩
        rw [leftLinComb_zero_apply]
        change L.zero = L.mul a ((G.elems.get i).toEnd.toFun L.zero)
        rw [addEnd_map_zero (G.elems.get i).toEnd, mul_zero]
    | succ k ih =>
        intro d idx
        rcases G.mul_mem i (idx ⟨0, Nat.zero_lt_succ k⟩) with ⟨m, hm⟩
        have hhead : memG (leftScale L (L.mul a ((G.elems.get i).toEnd.toFun (d ⟨0, Nat.zero_lt_succ k⟩))) (g m)) :=
          hmem_single _ m
        have htail := ih (fun j => d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
          (fun j => idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
        rcases hmem_add hhead htail with ⟨c, hc⟩
        refine ⟨c, fun x => ?_⟩
        rw [hc x]
        change L.add (L.mul (L.mul a ((G.elems.get i).toEnd.toFun (d ⟨0, Nat.zero_lt_succ k⟩)))
                            ((G.elems.get m).toEnd.toFun x))
                     (L.mul a ((G.elems.get i).toEnd.toFun ((leftLinComb L (fun j => d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
                                (fun j => g (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))).toFun x))) =
               L.mul a ((G.elems.get i).toEnd.toFun (L.add (L.mul (d ⟨0, Nat.zero_lt_succ k⟩)
                                                                  ((G.elems.get (idx ⟨0, Nat.zero_lt_succ k⟩)).toEnd.toFun x))
                                                           ((leftLinComb L (fun j => d ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
                                                              (fun j => g (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))).toFun x)))
        rw [hm x, (G.elems.get i).toEnd.map_add, L.left_distrib, (G.elems.get i).map_mul, L.mul_assoc]
  have hcomp_comb : ∀ {k : Nat} (c : Fin k → L.Carrier) (idx : Fin k → Fin G.elems.length)
      (d : Fin G.elems.length → L.Carrier),
      memG (compAddEnd L (leftLinComb L c (fun j => g (idx j))) (leftLinComb L d g)) := by
    intro k
    induction k with
    | zero =>
        intro c idx d
        exact ⟨fun _ => L.zero, fun x => by rw [leftLinComb_zero_apply]; rfl⟩
    | succ k ih =>
        intro c idx d
        have hhead := hcomp_aut (c ⟨0, Nat.zero_lt_succ k⟩) (idx ⟨0, Nat.zero_lt_succ k⟩) d id
        have htail := ih (fun j => c ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
          (fun j => idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) d
        rcases hmem_add hhead htail with ⟨e, he⟩
        exact ⟨e, fun x => he x⟩
  let A : JBSubring L :=
    { mem := memG
      zero_mem := ⟨fun _ => L.zero, fun x => leftLinComb_zero_apply g x⟩
      one_mem := by
        rcases G.id_mem with ⟨i0, hi0⟩
        rcases hmem_single L.one i0 with ⟨c, hc⟩
        refine ⟨c, fun x => ?_⟩
        rw [hc x]
        change L.mul L.one ((G.elems.get i0).toEnd.toFun x) = x
        rw [hi0 x, L.one_mul]
      add_mem := fun h1 h2 => hmem_add h1 h2
      neg_mem := fun ⟨c, hc⟩ => ⟨fun i => L.neg (c i), fun x => by
        rw [leftLinComb_neg_apply, hc x]; rfl⟩
      comp_mem := fun {f1 f2} ⟨c1, hc1⟩ ⟨c2, hc2⟩ => by
        rcases hcomp_comb c1 id c2 with ⟨c, hc⟩
        refine ⟨c, fun x => ?_⟩
        rw [hc x]
        change (leftLinComb L c1 g).toFun ((leftLinComb L c2 g).toFun x) = f1.toFun (f2.toFun x)
        rw [hc2 x, hc1 (f2.toFun x)]
      leftOp_mem := fun a => by
        rcases G.id_mem with ⟨i0, hi0⟩
        rcases hmem_single a i0 with ⟨c, hc⟩
        refine ⟨c, fun x => ?_⟩
        rw [hc x]
        change L.mul a ((G.elems.get i0).toEnd.toFun x) = L.mul a x
        rw [hi0 x] }
  have hli : IsLeftLinIndep L g := by
    apply dedekind_indep L hcomm G.elems.length (fun i => G.elems.get i)
    intro i j hij
    by_contra hall
    apply hij
    apply G.nodup i j
    intro x
    by_contra hne
    exact hall ⟨x, hne⟩
  have hbasisA : HasLeftBasis L A G.elems.length :=
    ⟨g, fun i => by
      rcases hmem_single L.one i with ⟨c, hc⟩
      exact ⟨c, fun x => by rw [hc x]; exact L.one_mul _⟩,
     hli, fun f hf => hf⟩
  have hpsi : ∀ x, (jbPsi L A).mem x ↔ (fixedSubfield L G).mem x := by
    intro x
    constructor
    · intro hx i
      have hiA : A.mem (g i) := by
        rcases hmem_single L.one i with ⟨c, hc⟩
        exact ⟨c, fun y => by rw [hc y]; exact L.one_mul _⟩
      have hcomm_x := hx (g i) hiA L.one
      change (G.elems.get i).toEnd.toFun (L.mul L.one x) =
             L.mul ((G.elems.get i).toEnd.toFun L.one) x at hcomm_x
      rw [L.one_mul, (G.elems.get i).map_one, L.one_mul] at hcomm_x
      exact hcomm_x
    · intro hx f ⟨c, hc⟩ y
      rw [← hc (L.mul y x), ← hc y]
      have hlin : ∀ {k : Nat} (a : Fin k → L.Carrier) (idx : Fin k → Fin G.elems.length),
          (leftLinComb L a (fun j => g (idx j))).toFun (L.mul y x) =
          L.mul ((leftLinComb L a (fun j => g (idx j))).toFun y) x := by
        intro k
        induction k with
        | zero => intro _ _; change L.zero = L.mul L.zero x; rw [zero_mul]
        | succ k ih =>
            intro a idx
            change L.add (L.mul (a _) ((G.elems.get (idx _)).toEnd.toFun (L.mul y x))) _ =
                   L.mul (L.add (L.mul (a _) ((G.elems.get (idx _)).toEnd.toFun y)) _) x
            rw [ih, (G.elems.get (idx _)).map_mul, hx (idx _), L.right_distrib, L.mul_assoc]
      exact hlin c id
  have hrbPsi : HasRightBasis L (jbPsi L A) G.elems.length := hasRightBasis_jbPsi_of_hasLeftBasis hbasisA
  have hrbFix : HasRightBasis L (fixedSubfield L G) G.elems.length := by
    rcases hrbPsi with ⟨e, hind, hsp⟩
    exact ⟨e,
      fun c hc hsum => hind c (fun i => (hpsi _).2 (hc i)) hsum,
      fun x => let ⟨c, hc, hsum⟩ := hsp x; ⟨c, fun i => (hpsi _).1 (hc i), hsum⟩⟩
  have hclosedA : IsFiniteClosed L A.mem := hasLeftBasis_isFiniteClosed L A G.elems.length hbasisA
  have hphiFix : ∀ f, (jbPhi L (fixedSubfield L G)).mem f ↔ A.mem f := by
    intro f
    have h1 : (jbPhi L (fixedSubfield L G)).mem f ↔ (jbPhi L (jbPsi L A)).mem f :=
      ⟨fun hf x k hk => hf x k ((hpsi k).1 hk), fun hf x k hk => hf x k ((hpsi k).2 hk)⟩
    exact h1.trans (jbPhi_jbPsi_eq L A hclosedA f)
  exact ⟨A, fun _ => Iff.rfl, hbasisA, hpsi, hrbFix, hphiFix⟩

/-- Helper: derivation power rule `D(x^(n+1)) = (n+1) · x^n · D(x)` in a commutative field. -/
private theorem deriv_ringPow (L : DivRing) (hcomm : IsComm L) (D : AddEnd L) (hD : IsDerivation L D)
    (x : L.Carrier) :
    ∀ n : Nat, D.toFun (ringPow L x (n + 1)) =
      L.mul (natMul L (n + 1) L.one) (L.mul (ringPow L x n) (D.toFun x))
  | 0 => by
      change D.toFun (L.mul L.one x) = L.mul (L.add L.zero L.one) (L.mul L.one (D.toFun x))
      rw [L.one_mul, L.zero_add, L.one_mul, L.one_mul]
  | n + 1 => by
      change D.toFun (L.mul (ringPow L x (n + 1)) x) =
        L.mul (L.add (natMul L (n + 1) L.one) L.one) (L.mul (L.mul (ringPow L x n) x) (D.toFun x))
      rw [hD (ringPow L x (n + 1)) x, deriv_ringPow L hcomm D hD x n]
      rw [L.right_distrib, L.one_mul]
      have hterm1 : L.mul (L.mul (natMul L (n + 1) L.one) (L.mul (ringPow L x n) (D.toFun x))) x =
          L.mul (natMul L (n + 1) L.one) (L.mul (L.mul (ringPow L x n) x) (D.toFun x)) := by
        rw [L.mul_assoc, L.mul_assoc, hcomm (D.toFun x) x, ← L.mul_assoc (ringPow L x n)]
      have hterm2 : L.mul (ringPow L x (n + 1)) (D.toFun x) =
          L.mul (L.mul (ringPow L x n) x) (D.toFun x) := rfl
      rw [hterm1, hterm2]

/-- Part 3b: Purely inseparable exponent-1 derivation correspondence (Jacobson 1944). -/
private theorem part3b_derivation (L : DivRing) (hcomm : IsComm L) (p : Nat) (hp : 2 ≤ p)
    (hchar : natMul L p L.one = L.zero)
    (D : AddEnd L) (hD : IsDerivation L D) (c : L.Carrier)
    (hDp : ∀ x, (iterComp L D p).toFun x = L.mul c (D.toFun x)) :
    (∀ x : L.Carrier, (constSubfield L D hD).mem (ringPow L x p)) ∧
    ∃ A : JBSubring L,
      (∀ f : AddEnd L, A.mem f ↔
        ∃ coeff : Fin p → L.Carrier,
          ∀ x, (leftLinComb L coeff (fun i => iterComp L D i.1)).toFun x = f.toFun x) ∧
      (∀ x, (jbPsi L A).mem x ↔ (constSubfield L D hD).mem x) ∧
      (IsLeftLinIndep L (fun i : Fin p => iterComp L D i.1) →
        HasLeftBasis L A p ∧
        HasRightBasis L (constSubfield L D hD) p ∧
        ∀ f, (jbPhi L (constSubfield L D hD)).mem f ↔ A.mem f) := by
  have hxp : ∀ x : L.Carrier, (constSubfield L D hD).mem (ringPow L x p) := by
    intro x
    cases p with
    | zero => omega
    | succ q =>
        change D.toFun (ringPow L x (q + 1)) = L.zero
        rw [deriv_ringPow L hcomm D hD x q, hchar, zero_mul]
  let g : Fin p → AddEnd L := fun i => iterComp L D i.1
  let memD : AddEnd L → Prop := fun f => ∃ coeff : Fin p → L.Carrier,
    ∀ x, (leftLinComb L coeff g).toFun x = f.toFun x
  have hmem_single : ∀ (a : L.Carrier) (i : Fin p), memD (leftScale L a (g i)) := by
    intro a i
    exact ⟨fun j => if j = i then a else L.zero, fun x => leftLinComb_single_apply i a g x⟩
  have hmem_add : ∀ {f1 f2 : AddEnd L}, memD f1 → memD f2 → memD (addAddEnd L f1 f2) := by
    rintro f1 f2 ⟨c1, hc1⟩ ⟨c2, hc2⟩
    refine ⟨fun i => L.add (c1 i) (c2 i), fun x => ?_⟩
    rw [leftLinComb_add_apply, hc1 x, hc2 x]; rfl
  have hmem_scale : ∀ (a : L.Carrier) {f : AddEnd L}, memD f → memD (leftScale L a f) := by
    rintro a f ⟨coeff, hcoeff⟩
    refine ⟨fun i => L.mul a (coeff i), fun x => ?_⟩
    rw [leftLinComb_scale_apply, hcoeff x]; rfl
  have hD_comp_single : ∀ (a : L.Carrier) (i : Fin p),
      memD (compAddEnd L D (leftScale L a (g i))) := by
    intro a i
    have h1 : memD (leftScale L (D.toFun a) (g i)) := hmem_single (D.toFun a) i
    have h2 : memD (leftScale L a (iterComp L D (i.1 + 1))) := by
      by_cases hlt : i.1 + 1 < p
      · exact hmem_single a ⟨i.1 + 1, hlt⟩
      · have heq : i.1 + 1 = p := by omega
        rcases hmem_single (L.mul a c) ⟨1, by omega⟩ with ⟨coeff, hcoeff⟩
        refine ⟨coeff, fun x => ?_⟩
        rw [hcoeff x, heq]
        change L.mul (L.mul a c) (D.toFun x) = L.mul a ((iterComp L D p).toFun x)
        rw [hDp x, L.mul_assoc]
    rcases hmem_add h1 h2 with ⟨coeff, hcoeff⟩
    refine ⟨coeff, fun x => ?_⟩
    rw [hcoeff x]
    change L.add (L.mul (D.toFun a) ((iterComp L D i.1).toFun x))
                 (L.mul a (D.toFun ((iterComp L D i.1).toFun x))) =
           D.toFun (L.mul a ((iterComp L D i.1).toFun x))
    rw [hD a ((iterComp L D i.1).toFun x)]
  have hD_comp_mem : ∀ {f : AddEnd L}, memD f → memD (compAddEnd L D f) := by
    rintro f ⟨coeff, hcoeff⟩
    have haux : ∀ (k : Nat) (cc : Fin k → L.Carrier) (idx : Fin k → Fin p),
        memD (compAddEnd L D (leftLinComb L cc (fun j => g (idx j)))) := by
      intro k
      induction k with
      | zero =>
          intro _ _
          exact ⟨fun _ => L.zero, fun x => by
            rw [leftLinComb_zero_apply]; exact (addEnd_map_zero D).symm⟩
      | succ k ih =>
          intro cc idx
          have hhead := hD_comp_single (cc ⟨0, Nat.zero_lt_succ k⟩) (idx ⟨0, Nat.zero_lt_succ k⟩)
          have htail := ih (fun j => cc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
            (fun j => idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
          rcases hmem_add hhead htail with ⟨e, he⟩
          refine ⟨e, fun x => ?_⟩
          rw [he x]
          change L.add (D.toFun (L.mul (cc ⟨0, Nat.zero_lt_succ k⟩) ((g (idx ⟨0, Nat.zero_lt_succ k⟩)).toFun x)))
                       (D.toFun ((leftLinComb L (fun j => cc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
                                  (fun j => g (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))).toFun x)) =
                 D.toFun (L.add (L.mul (cc ⟨0, Nat.zero_lt_succ k⟩) ((g (idx ⟨0, Nat.zero_lt_succ k⟩)).toFun x))
                                ((leftLinComb L (fun j => cc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
                                  (fun j => g (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))).toFun x))
          rw [D.map_add]
    rcases haux p coeff id with ⟨e, he⟩
    refine ⟨e, fun x => ?_⟩
    rw [he x]
    change D.toFun ((leftLinComb L coeff g).toFun x) = D.toFun (f.toFun x)
    rw [hcoeff x]
  have hDk_comp_mem : ∀ (k : Nat) {f : AddEnd L}, memD f → memD (compAddEnd L (iterComp L D k) f) := by
    intro k
    induction k with
    | zero =>
        intro f ⟨coeff, hcoeff⟩
        exact ⟨coeff, fun x => hcoeff x⟩
    | succ k ih =>
        intro f hf
        exact hD_comp_mem (ih hf)
  have hcomp_comb : ∀ {k : Nat} (cc : Fin k → L.Carrier) (idx : Fin k → Fin p) {f : AddEnd L},
      memD f → memD (compAddEnd L (leftLinComb L cc (fun j => g (idx j))) f) := by
    intro k
    induction k with
    | zero =>
        intro _ _ _ _
        exact ⟨fun _ => L.zero, fun x => by rw [leftLinComb_zero_apply]; rfl⟩
    | succ k ih =>
        intro cc idx f hf
        have hhead := hmem_scale (cc ⟨0, Nat.zero_lt_succ k⟩)
          (hDk_comp_mem (idx ⟨0, Nat.zero_lt_succ k⟩).1 hf)
        have htail := ih (fun j => cc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
          (fun j => idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) hf
        rcases hmem_add hhead htail with ⟨e, he⟩
        exact ⟨e, fun x => he x⟩
  let A : JBSubring L :=
    { mem := memD
      zero_mem := ⟨fun _ => L.zero, fun x => leftLinComb_zero_apply g x⟩
      one_mem := by
        rcases hmem_single L.one ⟨0, by omega⟩ with ⟨coeff, hcoeff⟩
        exact ⟨coeff, fun x => by rw [hcoeff x]; exact L.one_mul x⟩
      add_mem := fun h1 h2 => hmem_add h1 h2
      neg_mem := fun ⟨coeff, hcoeff⟩ => ⟨fun i => L.neg (coeff i), fun x => by
        rw [leftLinComb_neg_apply, hcoeff x]; rfl⟩
      comp_mem := fun {f1 f2} ⟨c1, hc1⟩ hf2 => by
        rcases hcomp_comb c1 id hf2 with ⟨e, he⟩
        refine ⟨e, fun x => ?_⟩
        rw [he x]
        change (leftLinComb L c1 g).toFun (f2.toFun x) = f1.toFun (f2.toFun x)
        exact hc1 (f2.toFun x)
      leftOp_mem := fun a => hmem_single a ⟨0, by omega⟩ }
  have hD_mem : A.mem D := by
    rcases hmem_single L.one ⟨1, by omega⟩ with ⟨coeff, hcoeff⟩
    exact ⟨coeff, fun x => by rw [hcoeff x]; exact L.one_mul _⟩
  have hD1 : D.toFun L.one = L.zero := by
    have h := hD L.one L.one
    rw [L.mul_one, L.mul_one, L.one_mul] at h
    exact add_left_cancel L (h.symm.trans (L.add_zero _).symm)
  have hpsi : ∀ x, (jbPsi L A).mem x ↔ (constSubfield L D hD).mem x := by
    intro x
    constructor
    · intro hx
      have hcomm_x := hx D hD_mem L.one
      rw [L.one_mul, hD1, zero_mul] at hcomm_x
      exact hcomm_x
    · intro hx f hf y
      rcases hf with ⟨coeff, hcoeff⟩
      rw [← hcoeff (L.mul y x), ← hcoeff y]
      have hDk_mul : ∀ (k : Nat) (u : L.Carrier),
          (iterComp L D k).toFun (L.mul u x) = L.mul ((iterComp L D k).toFun u) x := by
        intro k
        induction k with
        | zero => intro u; rfl
        | succ k ih =>
            intro u
            change D.toFun ((iterComp L D k).toFun (L.mul u x)) =
                   L.mul (D.toFun ((iterComp L D k).toFun u)) x
            rw [ih u, hD _ x, hx, mul_zero, L.add_zero]
      have hlin : ∀ {k : Nat} (cc : Fin k → L.Carrier) (idx : Fin k → Fin p),
          (leftLinComb L cc (fun j => g (idx j))).toFun (L.mul y x) =
          L.mul ((leftLinComb L cc (fun j => g (idx j))).toFun y) x := by
        intro k
        induction k with
        | zero => intro _ _; change L.zero = L.mul L.zero x; rw [zero_mul]
        | succ k ih =>
            intro cc idx
            change L.add (L.mul (cc _) ((iterComp L D (idx _).1).toFun (L.mul y x))) _ =
                   L.mul (L.add (L.mul (cc _) ((iterComp L D (idx _).1).toFun y)) _) x
            rw [ih, hDk_mul, L.right_distrib, L.mul_assoc]
      exact hlin coeff id
  refine ⟨hxp, A, fun _ => Iff.rfl, hpsi, fun hli => ?_⟩
  have hbasisA : HasLeftBasis L A p :=
    ⟨g, fun i => by
      rcases hmem_single L.one i with ⟨coeff, hcoeff⟩
      exact ⟨coeff, fun x => by rw [hcoeff x]; exact L.one_mul _⟩,
     hli, fun f hf => hf⟩
  have hrbPsi : HasRightBasis L (jbPsi L A) p := hasRightBasis_jbPsi_of_hasLeftBasis hbasisA
  have hrbConst : HasRightBasis L (constSubfield L D hD) p := by
    rcases hrbPsi with ⟨e, hind, hsp⟩
    exact ⟨e,
      fun cc hcc hsum => hind cc (fun i => (hpsi _).2 (hcc i)) hsum,
      fun x => let ⟨cc, hcc, hsum⟩ := hsp x; ⟨cc, fun i => (hpsi _).1 (hcc i), hsum⟩⟩
  have hclosedA : IsFiniteClosed L A.mem := hasLeftBasis_isFiniteClosed L A p hbasisA
  have hphiConst : ∀ f, (jbPhi L (constSubfield L D hD)).mem f ↔ A.mem f := by
    intro f
    have h1 : (jbPhi L (constSubfield L D hD)).mem f ↔ (jbPhi L (jbPsi L A)).mem f :=
      ⟨fun hf x k hk => hf x k ((hpsi k).1 hk), fun hf x k hk => hf x k ((hpsi k).2 hk)⟩
    exact h1.trans (jbPhi_jbPsi_eq L A hclosedA f)
  exact ⟨hbasisA, hrbConst, hphiConst⟩

/-! ## Section 5: Non-Degenerate Witnesses (Parts 4a, 4b, 4c) -/

/-! ### 5.1 Finite Galois Witness `𝔽₄` (Part 4b) -/

private def f4Add (x y : Bool × Bool) : Bool × Bool :=
  (xor x.1 y.1, xor x.2 y.2)

private def f4Mul (x y : Bool × Bool) : Bool × Bool :=
  (xor (x.1 && y.1) (x.2 && y.2),
   xor (xor (x.1 && y.2) (x.2 && y.1)) (x.2 && y.2))

private def f4Inv (x : Bool × Bool) : Bool × Bool :=
  (xor x.1 x.2, x.2)

private def f4DivRing : DivRing where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add := f4Add
  neg := id
  mul := f4Mul
  inv := f4Inv
  add_assoc := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_zero := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_left_neg := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_assoc := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_one := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  left_distrib := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  right_distrib := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  zero_ne_one := by intro h; cases h
  inv_mul_cancel := by
    rintro ⟨a1, a2⟩ hne
    cases a1 <;> cases a2
    · exact False.elim (hne rfl)
    · rfl
    · rfl
    · rfl
  mul_inv_cancel := by
    rintro ⟨a1, a2⟩ hne
    cases a1 <;> cases a2
    · exact False.elim (hne rfl)
    · rfl
    · rfl
    · rfl

private theorem f4_comm : IsComm f4DivRing := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private def f4IdAut : RingAut f4DivRing where
  toEnd := idAddEnd f4DivRing
  invEnd := idAddEnd f4DivRing
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl

private def f4FrobEnd : AddEnd f4DivRing where
  toFun := fun x => (xor x.1 x.2, x.2)
  map_add := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private def f4FrobAut : RingAut f4DivRing where
  toEnd := f4FrobEnd
  invEnd := f4FrobEnd
  left_inv := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  right_inv := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  map_one := rfl
  map_mul := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private def f4GalGroup : FiniteAutGroup f4DivRing where
  elems := [f4IdAut, f4FrobAut]
  nodup := by
    intro i j h
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 0, 1 =>
        have h1 := h (false, true)
        cases h1
    | 1, 0 =>
        have h1 := h (false, true)
        cases h1
  id_mem := ⟨⟨0, by decide⟩, fun _ => rfl⟩
  mul_mem := by
    intro i j
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 => exact ⟨⟨0, by decide⟩, fun _ => rfl⟩
    | 0, 1 => exact ⟨⟨1, by decide⟩, fun _ => rfl⟩
    | 1, 0 => exact ⟨⟨1, by decide⟩, fun _ => rfl⟩
    | 1, 1 => exact ⟨⟨0, by decide⟩, fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl⟩
  inv_mem := by
    intro i
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => exact ⟨⟨0, by decide⟩, fun _ => rfl⟩
    | 1 => exact ⟨⟨1, by decide⟩, fun _ => rfl⟩

private theorem part4b_witness :
    ∃ (L : DivRing) (_ : IsComm L) (G : FiniteAutGroup L),
      G.elems.length = 2 ∧ HasRightBasis L (fixedSubfield L G) 2 := by
  refine ⟨f4DivRing, f4_comm, f4GalGroup, rfl, ?_⟩
  let e : Fin 2 → f4DivRing.Carrier := fun i => if i.1 = 0 then (true, false) else (false, true)
  refine ⟨e, ?_, ?_⟩
  · intro c hc hsum
    have hc0 : (c ⟨0, by decide⟩).2 = false := by
      have h := hc ⟨0, by decide⟩ ⟨1, by decide⟩
      cases h0 : c ⟨0, by decide⟩ with
      | mk a b =>
          rw [h0] at h
          cases a <;> cases b <;> cases h <;> rfl
    have hc1 : (c ⟨1, by decide⟩).2 = false := by
      have h := hc ⟨1, by decide⟩ ⟨1, by decide⟩
      cases h1 : c ⟨1, by decide⟩ with
      | mk a b =>
          rw [h1] at h
          cases a <;> cases b <;> cases h <;> rfl
    cases h0 : c ⟨0, by decide⟩ with
    | mk a0 b0 =>
      cases h1 : c ⟨1, by decide⟩ with
      | mk a1 b1 =>
        rw [h0] at hc0; rw [h1] at hc1
        subst hc0; subst hc1
        change f4Add (f4Mul (true, false) (c ⟨0, by decide⟩))
          (f4Add (f4Mul (false, true) (c ⟨1, by decide⟩)) (false, false)) = (false, false) at hsum
        rw [h0, h1] at hsum
        cases a0 <;> cases a1 <;> cases hsum
        intro i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => exact h0
        | 1 => exact h1
  · rintro ⟨a, b⟩
    refine ⟨fun i => if i.1 = 0 then (a, false) else (b, false), ?_, ?_⟩
    · intro i j
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      match iv, jv with
      | 0, 0 => rfl
      | 0, 1 => cases a <;> rfl
      | 1, 0 => rfl
      | 1, 1 => cases b <;> rfl
    · change f4Add (f4Mul (true, false) (a, false))
        (f4Add (f4Mul (false, true) (b, false)) (false, false)) = (a, b)
      cases a <;> cases b <;> rfl

/-! ### 5.2 Formal Laurent Series `𝔽₂((t))` -/

private def xorSum : Int → Nat → (Int → Bool) → Bool
  | _, 0, _ => false
  | a, n + 1, F => xor (F a) (xorSum (a + 1) n F)

private theorem xorSum_false : ∀ (a : Int) (n : Nat) (F : Int → Bool),
    (∀ j : Nat, j < n → F (a + j) = false) → xorSum a n F = false
  | _, 0, _, _ => rfl
  | a, n + 1, F, h => by
      simp only [xorSum]
      have h0 : F a = false := by
        have := h 0 (Nat.zero_lt_succ n)
        simpa using this
      rw [h0, Bool.false_xor]
      apply xorSum_false (a + 1) n F
      intro j hj
      have := h (j + 1) (Nat.succ_lt_succ hj)
      have heq : a + ((j + 1 : Nat) : Int) = a + 1 + (j : Int) := by omega
      rw [← heq]
      exact this

private theorem xorSum_congr : ∀ (a : Int) (n : Nat) (F G : Int → Bool),
    (∀ j : Nat, j < n → F (a + j) = G (a + j)) → xorSum a n F = xorSum a n G
  | _, 0, _, _, _ => rfl
  | a, n + 1, F, G, h => by
      simp only [xorSum]
      have h0 : F a = G a := by
        have := h 0 (Nat.zero_lt_succ n)
        simpa using this
      rw [h0]
      congr 1
      apply xorSum_congr (a + 1) n F G
      intro j hj
      have := h (j + 1) (Nat.succ_lt_succ hj)
      have heq : a + ((j + 1 : Nat) : Int) = a + 1 + (j : Int) := by omega
      rw [← heq]
      exact this

private theorem xorSum_xor : ∀ (a : Int) (n : Nat) (F G : Int → Bool),
    xorSum a n (fun i => xor (F i) (G i)) = xor (xorSum a n F) (xorSum a n G)
  | _, 0, _, _ => rfl
  | a, n + 1, F, G => by
      simp only [xorSum]
      rw [xorSum_xor (a + 1) n F G]
      cases F a <;> cases G a <;> cases xorSum (a + 1) n F <;> cases xorSum (a + 1) n G <;> rfl

private theorem xorSum_and_left : ∀ (b : Bool) (a : Int) (n : Nat) (F : Int → Bool),
    xorSum a n (fun i => b && F i) = (b && xorSum a n F)
  | b, _, 0, _ => by cases b <;> rfl
  | b, a, n + 1, F => by
      simp only [xorSum]
      rw [xorSum_and_left b (a + 1) n F]
      cases b <;> cases F a <;> cases xorSum (a + 1) n F <;> rfl

private theorem xorSum_and_right : ∀ (b : Bool) (a : Int) (n : Nat) (F : Int → Bool),
    xorSum a n (fun i => F i && b) = (xorSum a n F && b)
  | b, a, n, F => by
      have h : xorSum a n (fun i => F i && b) = xorSum a n (fun i => b && F i) :=
        xorSum_congr a n _ _ (fun j _ => Bool.and_comm _ _)
      rw [h, xorSum_and_left, Bool.and_comm]

private theorem xorSum_split : ∀ (a : Int) (n m : Nat) (F : Int → Bool),
    xorSum a (n + m) F = xor (xorSum a n F) (xorSum (a + n) m F)
  | a, 0, m, F => by
      simp only [Nat.zero_add, xorSum, Int.ofNat_zero, Int.add_zero, Bool.false_xor]
  | a, n + 1, m, F => by
      rw [Nat.succ_add]
      simp only [xorSum]
      rw [xorSum_split (a + 1) n m F]
      have heq : a + 1 + (n : Int) = a + ((n + 1 : Nat) : Int) := by omega
      rw [heq, Bool.xor_assoc]

private theorem xorSum_shift (a : Int) (n : Nat) (c : Int) (F : Int → Bool) :
    xorSum a n (fun i => F (i + c)) = xorSum (a + c) n F := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      simp only [xorSum]
      have heq : a + 1 + c = a + c + 1 := by omega
      rw [ih (a + 1), heq]

private theorem xorSum_indep (F : Int → Bool) (a1 : Int) (n1 : Nat) (a2 : Int) (n2 : Nat)
    (h1 : ∀ i : Int, F i = true → a1 ≤ i ∧ i < a1 + n1)
    (h2 : ∀ i : Int, F i = true → a2 ≤ i ∧ i < a2 + n2) :
    xorSum a1 n1 F = xorSum a2 n2 F := by
  let lo : Int := min a1 a2
  let hi : Int := max (a1 + n1) (a2 + n2)
  have hsub : ∀ (a : Int) (n : Nat),
      lo ≤ a → a + n ≤ hi →
      (∀ i : Int, F i = true → a ≤ i ∧ i < a + n) →
      xorSum lo (hi - lo).toNat F = xorSum a n F := by
    intro a n hlo hhi hsupp
    let d1 : Nat := (a - lo).toNat
    let d2 : Nat := (hi - (a + n)).toNat
    have hlen : (hi - lo).toNat = d1 + (n + d2) := by omega
    rw [hlen, xorSum_split, xorSum_split]
    have hleft : xorSum lo d1 F = false := by
      apply xorSum_false
      intro j hj
      cases hval : F (lo + j)
      · rfl
      · have := hsupp (lo + j) hval
        omega
    have hlo_d1 : lo + d1 = a := by omega
    have hright : xorSum (a + n) d2 F = false := by
      apply xorSum_false
      intro j hj
      cases hval : F (a + n + j)
      · rfl
      · have := hsupp (a + n + j) hval
        omega
    rw [hleft, Bool.false_xor, hlo_d1, hright, Bool.xor_false]
  have hlo1 : lo ≤ a1 := Int.min_le_left a1 a2
  have hlo2 : lo ≤ a2 := Int.min_le_right a1 a2
  have hhi1 : a1 + n1 ≤ hi := Int.le_max_left _ _
  have hhi2 : a2 + n2 ≤ hi := Int.le_max_right _ _
  exact (hsub a1 n1 hlo1 hhi1 h1).symm.trans (hsub a2 n2 hlo2 hhi2 h2)

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem xorSum_rev : ∀ (a : Int) (n : Nat) (k : Int) (F : Int → Bool),
    xorSum a n (fun i => F (k - i)) = xorSum (k - a - n + 1) n F
  | _, 0, _, _ => rfl
  | a, n + 1, k, F => by
      change xor (F (k - a)) (xorSum (a + 1) n (fun i => F (k - i))) = xorSum (k - a - (n + 1 : Nat) + 1) (n + 1) F
      rw [xorSum_rev (a + 1) n k F]
      have hsplit := xorSum_split (k - a - (n + 1 : Nat) + 1) n 1 F
      have h1 : k - (a + 1) - n + 1 = k - a - (n + 1 : Nat) + 1 := by omega
      have h2 : k - a - (n + 1 : Nat) + 1 + n = k - a := by omega
      rw [h1, hsplit, h2]
      simp only [xorSum, Bool.xor_false]
      exact Bool.xor_comm _ _

private theorem xorSum_swap : ∀ (a1 : Int) (n1 : Nat) (a2 : Int) (n2 : Nat) (F : Int → Int → Bool),
    xorSum a1 n1 (fun i => xorSum a2 n2 (fun j => F i j)) =
    xorSum a2 n2 (fun j => xorSum a1 n1 (fun i => F i j))
  | _, 0, a2, n2, _ => by
      simp only [xorSum]
      exact (xorSum_false a2 n2 (fun _ => false) (fun _ _ => rfl)).symm
  | a1, n1 + 1, a2, n2, F => by
      simp only [xorSum]
      rw [xorSum_swap (a1 + 1) n1 a2 n2 F, xorSum_xor]

/-- Formal Laurent series over `𝔽₂`: sequences `ℤ → Bool` supported on `[N, ∞)`. -/
private abbrev LF2 : Type := { c : Int → Bool // ∃ N : Int, ∀ k < N, c k = false }

private theorem lf2_ext {f g : LF2} (h : ∀ k : Int, f.1 k = g.1 k) : f = g :=
  Subtype.ext (funext h)

private def lf2Zero : LF2 := ⟨fun _ => false, ⟨0, fun _ _ => rfl⟩⟩

private def lf2One : LF2 :=
  ⟨fun k => decide (k = 0), ⟨0, fun k hk => decide_eq_false (by omega)⟩⟩

private def lf2Monom (m : Int) : LF2 :=
  ⟨fun k => decide (k = m), ⟨m, fun k hk => decide_eq_false (by omega)⟩⟩

private def lf2Add (f g : LF2) : LF2 :=
  ⟨fun k => xor (f.1 k) (g.1 k), by
    rcases f.2 with ⟨N1, h1⟩
    rcases g.2 with ⟨N2, h2⟩
    refine ⟨min N1 N2, fun k hk => ?_⟩
    dsimp only
    rw [h1 k (Int.lt_of_lt_of_le hk (Int.min_le_left N1 N2)),
        h2 k (Int.lt_of_lt_of_le hk (Int.min_le_right N1 N2))]
    rfl⟩

private theorem lf2Add_assoc (a b c : LF2) : lf2Add (lf2Add a b) c = lf2Add a (lf2Add b c) :=
  lf2_ext fun _ => Bool.xor_assoc _ _ _

private theorem lf2Add_comm (a b : LF2) : lf2Add a b = lf2Add b a :=
  lf2_ext fun _ => Bool.xor_comm _ _

private theorem lf2Add_zero_left (a : LF2) : lf2Add lf2Zero a = a :=
  lf2_ext fun _ => Bool.false_xor _

private theorem lf2Add_zero_right (a : LF2) : lf2Add a lf2Zero = a :=
  lf2_ext fun _ => Bool.xor_false _

private theorem lf2Add_self (a : LF2) : lf2Add a a = lf2Zero :=
  lf2_ext fun _ => Bool.xor_self _

private noncomputable def lf2Mul (f g : LF2) : LF2 :=
  let N1 := Classical.choose f.2
  let N2 := Classical.choose g.2
  ⟨fun k => xorSum N1 (k - N2 - N1 + 1).toNat (fun i => f.1 i && g.1 (k - i)),
   ⟨N1 + N2, fun k hk => by
      dsimp only
      have h0 : (k - N2 - N1 + 1).toNat = 0 := by omega
      rw [h0]; rfl⟩⟩

private theorem lf2Mul_coeff_eq (f g : LF2) (k a : Int) (n : Nat)
    (h : ∀ i : Int, (f.1 i && g.1 (k - i)) = true → a ≤ i ∧ i < a + n) :
    (lf2Mul f g).1 k = xorSum a n (fun i => f.1 i && g.1 (k - i)) := by
  let N1 := Classical.choose f.2
  let N2 := Classical.choose g.2
  have hN1 : ∀ j < N1, f.1 j = false := Classical.choose_spec f.2
  have hN2 : ∀ j < N2, g.1 j = false := Classical.choose_spec g.2
  exact xorSum_indep (fun i => f.1 i && g.1 (k - i)) N1 (k - N2 - N1 + 1).toNat a n
    (fun i hi => by
      have hf := bool_and_left hi
      have hg := bool_and_right hi
      have h1 : N1 ≤ i := by by_contra hlt; rw [hN1 i (by omega)] at hf; cases hf
      have h2 : N2 ≤ k - i := by by_contra hlt; rw [hN2 (k - i) (by omega)] at hg; cases hg
      omega)
    h

private theorem lf2Mul_comm (f g : LF2) : lf2Mul f g = lf2Mul g f := by
  apply lf2_ext; intro k
  rcases f.2 with ⟨N1, hN1⟩
  rcases g.2 with ⟨N2, hN2⟩
  let a : Int := N1
  let n : Nat := (k - N2 - N1 + 1).toNat
  have hf_supp : ∀ i : Int, (f.1 i && g.1 (k - i)) = true → a ≤ i ∧ i < a + n := by
    intro i hi
    have hf := bool_and_left hi
    have hg := bool_and_right hi
    have h1 : N1 ≤ i := by by_contra hlt; rw [hN1 i (by omega)] at hf; cases hf
    have h2 : N2 ≤ k - i := by by_contra hlt; rw [hN2 (k - i) (by omega)] at hg; cases hg
    omega
  rw [lf2Mul_coeff_eq f g k a n hf_supp]
  have hcongr : xorSum a n (fun i => f.1 i && g.1 (k - i)) =
      xorSum a n (fun i => g.1 (k - i) && f.1 (k - (k - i))) := by
    apply xorSum_congr
    intro j _
    have heq : k - (k - (a + j)) = a + j := by omega
    rw [heq, Bool.and_comm]
  rw [hcongr, xorSum_rev a n k (fun j => g.1 j && f.1 (k - j))]
  symm
  apply lf2Mul_coeff_eq g f k (k - a - n + 1) n
  intro j hj
  have hji : (f.1 (k - j) && g.1 (k - (k - j))) = true := by
    have heq : k - (k - j) = j := by omega
    rw [heq, Bool.and_comm]; exact hj
  have := hf_supp (k - j) hji
  omega

private theorem lf2Mul_assoc (f g h : LF2) : lf2Mul (lf2Mul f g) h = lf2Mul f (lf2Mul g h) := by
  apply lf2_ext; intro k
  rcases f.2 with ⟨N1, hN1⟩
  rcases g.2 with ⟨N2, hN2⟩
  rcases h.2 with ⟨N3, hN3⟩
  have hfg_bd : ∀ j < N1 + N2, (lf2Mul f g).1 j = false := by
    intro j hj
    rw [lf2Mul_coeff_eq f g j 0 0 (fun i hi => by
      have hf := bool_and_left hi
      have hg := bool_and_right hi
      have h1 : N1 ≤ i := by by_contra hlt; rw [hN1 i (by omega)] at hf; cases hf
      have h2 : N2 ≤ j - i := by by_contra hlt; rw [hN2 (j - i) (by omega)] at hg; cases hg
      omega)]
    rfl
  have hgh_bd : ∀ j < N2 + N3, (lf2Mul g h).1 j = false := by
    intro j hj
    rw [lf2Mul_coeff_eq g h j 0 0 (fun i hi => by
      have hg := bool_and_left hi
      have hh := bool_and_right hi
      have h1 : N2 ≤ i := by by_contra hlt; rw [hN2 i (by omega)] at hg; cases hg
      have h2 : N3 ≤ j - i := by by_contra hlt; rw [hN3 (j - i) (by omega)] at hh; cases hh
      omega)]
    rfl
  let L1 : Nat := (k - N3 - (N1 + N2) + 1).toNat
  let L2 : Nat := (k - N2 - N3 - N1 + 1).toNat
  let L3 : Nat := (k - N1 - N3 - N2 + 1).toNat
  rw [lf2Mul_coeff_eq (lf2Mul f g) h k (N1 + N2) L1 (fun u hu => by
    have hfg := bool_and_left hu
    have hh := bool_and_right hu
    have h1 : N1 + N2 ≤ u := by by_contra hlt; rw [hfg_bd u (by omega)] at hfg; cases hfg
    have h2 : N3 ≤ k - u := by by_contra hlt; rw [hN3 (k - u) (by omega)] at hh; cases hh
    omega)]
  rw [lf2Mul_coeff_eq f (lf2Mul g h) k N1 L2 (fun i hi => by
    have hf := bool_and_left hi
    have hgh := bool_and_right hi
    have h1 : N1 ≤ i := by by_contra hlt; rw [hN1 i (by omega)] at hf; cases hf
    have h2 : N2 + N3 ≤ k - i := by by_contra hlt; rw [hgh_bd (k - i) (by omega)] at hgh; cases hgh
    omega)]
  have hLHS : xorSum (N1 + N2) L1 (fun u => (lf2Mul f g).1 u && h.1 (k - u)) =
      xorSum (N1 + N2) L1 (fun u => xorSum N1 L2 (fun i => f.1 i && g.1 (u - i) && h.1 (k - u))) := by
    apply xorSum_congr; intro j hj
    rw [lf2Mul_coeff_eq f g (N1 + N2 + j) N1 L2 (fun i hi => by
      have hf := bool_and_left hi
      have hg := bool_and_right hi
      have h1 : N1 ≤ i := by by_contra hlt; rw [hN1 i (by omega)] at hf; cases hf
      have h2 : N2 ≤ N1 + N2 + j - i := by by_contra hlt; rw [hN2 (N1 + N2 + j - i) (by omega)] at hg; cases hg
      omega), ← xorSum_and_right]
  rw [hLHS, xorSum_swap]
  apply xorSum_congr; intro j hj
  rw [lf2Mul_coeff_eq g h (k - (N1 + j)) N2 L3 (fun r hr => by
    have hg := bool_and_left hr
    have hh := bool_and_right hr
    have h1 : N2 ≤ r := by by_contra hlt; rw [hN2 r (by omega)] at hg; cases hg
    have h2 : N3 ≤ k - (N1 + j) - r := by by_contra hlt; rw [hN3 (k - (N1 + j) - r) (by omega)] at hh; cases hh
    omega), ← xorSum_and_left]
  have hshift : xorSum (N1 + N2) L1 (fun u => f.1 (N1 + j) && g.1 (u - (N1 + j)) && h.1 (k - u)) =
      xorSum (N2 - j) L1 (fun r => f.1 (N1 + j) && (g.1 r && h.1 (k - (N1 + j) - r))) := by
    have hsh := xorSum_shift (N2 - j) L1 (N1 + j) (fun u => f.1 (N1 + j) && g.1 (u - (N1 + j)) && h.1 (k - u))
    have hlo : N2 - j + (N1 + j) = N1 + N2 := by omega
    rw [hlo] at hsh
    rw [← hsh]
    apply xorSum_congr; intro r _
    have h1 : N2 - j + r + (N1 + j) - (N1 + j) = N2 - j + r := by omega
    have h2 : k - (N2 - j + r + (N1 + j)) = k - (N1 + j) - (N2 - j + r) := by omega
    rw [h1, h2, Bool.and_assoc]
  rw [hshift]
  apply xorSum_indep
  · intro r hr
    have hr1 := bool_and_right hr
    have hg := bool_and_left hr1
    have hh := bool_and_right hr1
    have h1 : N2 ≤ r := by by_contra hlt; rw [hN2 r (by omega)] at hg; cases hg
    have h2 : N3 ≤ k - (N1 + j) - r := by by_contra hlt; rw [hN3 (k - (N1 + j) - r) (by omega)] at hh; cases hh
    omega
  · intro r hr
    have hr1 := bool_and_right hr
    have hg := bool_and_left hr1
    have hh := bool_and_right hr1
    have h1 : N2 ≤ r := by by_contra hlt; rw [hN2 r (by omega)] at hg; cases hg
    have h2 : N3 ≤ k - (N1 + j) - r := by by_contra hlt; rw [hN3 (k - (N1 + j) - r) (by omega)] at hh; cases hh
    omega

private theorem lf2Mul_left_distrib (f g h : LF2) :
    lf2Mul f (lf2Add g h) = lf2Add (lf2Mul f g) (lf2Mul f h) := by
  apply lf2_ext; intro k
  rcases f.2 with ⟨N1, hN1⟩
  rcases g.2 with ⟨N2, hN2⟩
  rcases h.2 with ⟨N3, hN3⟩
  let N23 := min N2 N3
  let L := (k - N23 - N1 + 1).toNat
  have hsupp : ∀ (u : LF2), (∀ j < N23, u.1 j = false) →
      ∀ i : Int, (f.1 i && u.1 (k - i)) = true → N1 ≤ i ∧ i < N1 + L := by
    intro u hu i hi
    have hf := bool_and_left hi
    have huc := bool_and_right hi
    have h1 : N1 ≤ i := by by_contra hlt; rw [hN1 i (by omega)] at hf; cases hf
    have h2 : N23 ≤ k - i := by by_contra hlt; rw [hu (k - i) (by omega)] at huc; cases huc
    omega
  change (lf2Mul f (lf2Add g h)).1 k = xor ((lf2Mul f g).1 k) ((lf2Mul f h).1 k)
  rw [lf2Mul_coeff_eq f (lf2Add g h) k N1 L (hsupp (lf2Add g h) (fun j hj => by
        change xor (g.1 j) (h.1 j) = false
        rw [hN2 j (Int.lt_of_lt_of_le hj (Int.min_le_left _ _)),
            hN3 j (Int.lt_of_lt_of_le hj (Int.min_le_right _ _))]; rfl)),
      lf2Mul_coeff_eq f g k N1 L (hsupp g (fun j hj => hN2 j (Int.lt_of_lt_of_le hj (Int.min_le_left _ _)))),
      lf2Mul_coeff_eq f h k N1 L (hsupp h (fun j hj => hN3 j (Int.lt_of_lt_of_le hj (Int.min_le_right _ _))))]
  rw [← xorSum_xor]
  apply xorSum_congr; intro j _
  change (f.1 (N1 + j) && xor (g.1 (k - (N1 + j))) (h.1 (k - (N1 + j)))) =
         xor (f.1 (N1 + j) && g.1 (k - (N1 + j))) (f.1 (N1 + j) && h.1 (k - (N1 + j)))
  cases f.1 (N1 + j) <;> cases g.1 (k - (N1 + j)) <;> cases h.1 (k - (N1 + j)) <;> rfl

private theorem lf2Mul_right_distrib (f g h : LF2) :
    lf2Mul (lf2Add f g) h = lf2Add (lf2Mul f h) (lf2Mul g h) := by
  rw [lf2Mul_comm, lf2Mul_left_distrib, lf2Mul_comm h f, lf2Mul_comm h g]

private theorem lf2Mul_monom_coeff (m : Int) (f : LF2) (k : Int) :
    (lf2Mul (lf2Monom m) f).1 k = f.1 (k - m) := by
  rw [lf2Mul_coeff_eq (lf2Monom m) f k m 1 (fun i hi => by
    have hm := bool_and_left hi
    have heq : i = m := of_decide_eq_true hm
    omega)]
  simp [xorSum, lf2Monom]

private theorem lf2Mul_one_mul (f : LF2) : lf2Mul lf2One f = f := by
  apply lf2_ext; intro k
  have h := lf2Mul_monom_coeff 0 f k
  simpa [lf2One, lf2Monom] using h

private theorem lf2Mul_mul_one (f : LF2) : lf2Mul f lf2One = f :=
  (lf2Mul_comm f lf2One).trans (lf2Mul_one_mul f)

private theorem lf2Mul_zero_left (f : LF2) : lf2Mul lf2Zero f = lf2Zero := by
  apply lf2_ext; intro k
  rw [lf2Mul_coeff_eq lf2Zero f k 0 0 (fun i hi => by
    have h := bool_and_left hi; cases h)]
  rfl

private theorem lf2Mul_zero_right (f : LF2) : lf2Mul f lf2Zero = lf2Zero :=
  (lf2Mul_comm f lf2Zero).trans (lf2Mul_zero_left f)

/-- Minimum index `v` where a nonzero Laurent series `f` has `f.1 v = true`. -/
private theorem lf2_exists_val (f : LF2) (hne : f ≠ lf2Zero) :
    ∃ v : Int, f.1 v = true ∧ ∀ k < v, f.1 k = false := by
  have hex : ∃ m : Int, f.1 m = true := by
    by_contra hall
    apply hne
    apply lf2_ext; intro k
    cases hk : f.1 k
    · rfl
    · exact False.elim (hall ⟨k, hk⟩)
  rcases f.2 with ⟨N, hN⟩
  rcases hex with ⟨m, hm⟩
  have hNm : N ≤ m := by
    by_contra hlt
    rw [hN m (by omega)] at hm; cases hm
  suffices haux : ∀ d : Nat, ∀ m : Int, N ≤ m → (m - N).toNat = d → f.1 m = true →
      ∃ v : Int, f.1 v = true ∧ ∀ k < v, f.1 k = false from
    haux (m - N).toNat m hNm rfl hm
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro m hNm hd hm
      by_cases hmin : ∀ k < m, f.1 k = false
      · exact ⟨m, hm, hmin⟩
      · have hex' : ∃ k < m, f.1 k = true := by
          by_contra hall
          apply hmin
          intro k hkm
          cases hk : f.1 k
          · rfl
          · exact False.elim (hall ⟨k, hkm, hk⟩)
        rcases hex' with ⟨k, hkm, hk⟩
        have hNk : N ≤ k := by
          by_contra hlt
          rw [hN k (by omega)] at hk; cases hk
        exact ih (k - N).toNat (by omega) k hNk rfl hk

/-- Structural recurrence computing the inverse power series coefficients up to degree `n`. -/
private def invSeqUpTo (a : Nat → Bool) : Nat → (Nat → Bool)
  | 0 => fun _ => true
  | n + 1 =>
      let prev := invSeqUpTo a n
      let next := xorSum 0 (n + 1) (fun i => prev i.toNat && a (n + 1 - i.toNat))
      fun k => if k ≤ n then prev k else next

private def invSeq (a : Nat → Bool) (n : Nat) : Bool := invSeqUpTo a n n

private theorem invSeqUpTo_le (a : Nat → Bool) :
    ∀ (n k : Nat), k ≤ n → invSeqUpTo a n k = invSeq a k
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | n + 1, k, hk => by
      by_cases hkn : k ≤ n
      · change (if k ≤ n then invSeqUpTo a n k else _) = invSeq a k
        rw [if_pos hkn]
        exact invSeqUpTo_le a n k hkn
      · have heq : k = n + 1 := by omega
        subst heq; rfl

private theorem invSeq_succ (a : Nat → Bool) (n : Nat) :
    invSeq a (n + 1) = xorSum 0 (n + 1) (fun i => invSeq a i.toNat && a (n + 1 - i.toNat)) := by
  change (if n + 1 ≤ n then invSeqUpTo a n (n + 1)
          else xorSum 0 (n + 1) (fun i => invSeqUpTo a n i.toNat && a (n + 1 - i.toNat))) = _
  rw [if_neg (by omega)]
  apply xorSum_congr; intro j hj
  have h0j : ((0 : Int) + (j : Int)).toNat = j := by omega
  rw [h0j, invSeqUpTo_le a n j (by omega)]

private theorem invSeq_mul (a : Nat → Bool) (ha0 : a 0 = true) (n : Nat) :
    xorSum 0 (n + 1) (fun i => invSeq a i.toNat && a (n - i.toNat)) = decide (n = 0) := by
  cases n with
  | zero =>
      change xor (invSeq a 0 && a 0) false = true
      rw [ha0]; rfl
  | succ n =>
      have hsp := xorSum_split 0 (n + 1) 1 (fun i => invSeq a i.toNat && a (n + 1 - i.toNat))
      rw [hsp]
      have htail : xorSum (0 + ((n + 1 : Nat) : Int)) 1 (fun i => invSeq a i.toNat && a (n + 1 - i.toNat)) =
          invSeq a (n + 1) := by
        change xor (invSeq a (0 + ((n + 1 : Nat) : Int)).toNat && a (n + 1 - (0 + ((n + 1 : Nat) : Int)).toNat)) false = _
        have h1 : (0 + ((n + 1 : Nat) : Int)).toNat = n + 1 := by omega
        rw [h1, Nat.sub_self, ha0, Bool.and_true, Bool.xor_false]
      rw [htail, ← invSeq_succ a n, Bool.xor_self]
      rfl

private noncomputable def lf2Inv (f : LF2) : LF2 :=
  if h : f = lf2Zero then lf2Zero
  else
    let v := Classical.choose (lf2_exists_val f h)
    let a : Nat → Bool := fun j => f.1 (v + j)
    ⟨fun k => if k < -v then false else invSeq a (k + v).toNat,
     ⟨-v, fun k hk => if_pos hk⟩⟩

private theorem lf2Inv_mul_cancel (f : LF2) (hne : f ≠ lf2Zero) :
    lf2Mul (lf2Inv f) f = lf2One := by
  apply lf2_ext; intro k
  have hinv : lf2Inv f =
      ⟨fun j => if j < -(Classical.choose (lf2_exists_val f hne)) then false
                else invSeq (fun r => f.1 (Classical.choose (lf2_exists_val f hne) + r))
                  (j + Classical.choose (lf2_exists_val f hne)).toNat,
       ⟨-(Classical.choose (lf2_exists_val f hne)), fun j hj => if_pos hj⟩⟩ := by
    dsimp only [lf2Inv]; rw [dif_neg hne]
  rw [hinv]
  let v := Classical.choose (lf2_exists_val f hne)
  have hv : f.1 v = true ∧ ∀ j < v, f.1 j = false := Classical.choose_spec (lf2_exists_val f hne)
  let a : Nat → Bool := fun j => f.1 (v + j)
  by_cases hk : k < 0
  · rw [lf2Mul_coeff_eq _ f k 0 0 (fun i hi => by
      have h1 := bool_and_left hi
      have h2 := bool_and_right hi
      have hi1 : -v ≤ i := by
        by_contra hlt
        change (if i < -v then false else _) = true at h1
        rw [if_pos (by omega)] at h1; cases h1
      have hi2 : v ≤ k - i := by
        by_contra hlt
        rw [hv.2 (k - i) (by omega)] at h2; cases h2
      omega)]
    simp only [xorSum, lf2One, decide_eq_false (by omega : k ≠ 0)]
  · let n : Nat := k.toNat
    rw [lf2Mul_coeff_eq _ f k (-v) (n + 1) (fun i hi => by
      have h1 := bool_and_left hi
      have h2 := bool_and_right hi
      have hi1 : -v ≤ i := by
        by_contra hlt
        change (if i < -v then false else _) = true at h1
        rw [if_pos (by omega)] at h1; cases h1
      have hi2 : v ≤ k - i := by
        by_contra hlt
        rw [hv.2 (k - i) (by omega)] at h2; cases h2
      omega)]
    have hsh := xorSum_shift 0 (n + 1) (-v)
      (fun i => (if i < -v then false else invSeq a (i + v).toNat) && f.1 (k - i))
    have h0v : (0 : Int) + -v = -v := by omega
    rw [h0v] at hsh
    change xorSum (-v) (n + 1) (fun i => (if i < -v then false else invSeq a (i + v).toNat) && f.1 (k - i)) = lf2One.1 k
    rw [← hsh]
    have hcongr : xorSum 0 (n + 1) (fun i =>
        (if i + -v < -v then false else invSeq a (i + -v + v).toNat) && f.1 (k - (i + -v))) =
        xorSum 0 (n + 1) (fun i => invSeq a i.toNat && a (n - i.toNat)) := by
      apply xorSum_congr; intro j hj
      have hge : ¬ ((0 : Int) + j + -v < -v) := by omega
      rw [if_neg hge]
      have h1 : ((0 : Int) + j + -v + v).toNat = ((0 : Int) + j).toNat := by omega
      have h2 : k - ((0 : Int) + j + -v) = v + ((n - ((0 : Int) + j).toNat : Nat) : Int) := by omega
      rw [h1, h2]
    rw [hcongr, invSeq_mul a (by simpa [a] using hv.1) n]
    simp only [lf2One]
    by_cases hn0 : n = 0
    · rw [decide_eq_true hn0, decide_eq_true (by omega : k = 0)]
    · rw [decide_eq_false hn0, decide_eq_false (by omega : k ≠ 0)]

private noncomputable abbrev lf2DivRing : DivRing where
  Carrier := LF2
  zero := lf2Zero
  one := lf2One
  add := lf2Add
  neg := id
  mul := lf2Mul
  inv := lf2Inv
  add_assoc := lf2Add_assoc
  add_comm := lf2Add_comm
  zero_add := lf2Add_zero_left
  add_zero := lf2Add_zero_right
  add_left_neg := lf2Add_self
  mul_assoc := lf2Mul_assoc
  one_mul := lf2Mul_one_mul
  mul_one := lf2Mul_mul_one
  left_distrib := lf2Mul_left_distrib
  right_distrib := lf2Mul_right_distrib
  zero_ne_one := by
    intro h
    have h0 := congrArg (fun x : LF2 => x.1 0) h
    cases h0
  inv_mul_cancel := lf2Inv_mul_cancel
  mul_inv_cancel := fun a hne => (lf2Mul_comm a (lf2Inv a)).trans (lf2Inv_mul_cancel a hne)

private theorem lf2_comm : IsComm lf2DivRing := lf2Mul_comm

/-! ### 5.3 Purely Inseparable Derivation Witness `d/dt` on `𝔽₂((t))` (Part 4c) -/

private def lf2DerivFun (f : LF2) : LF2 :=
  ⟨fun k => if k % 2 = 0 then f.1 (k + 1) else false, by
    rcases f.2 with ⟨N, hN⟩
    refine ⟨N - 1, fun k hk => ?_⟩
    dsimp only
    by_cases he : k % 2 = 0
    · rw [if_pos he]; exact hN (k + 1) (by omega)
    · exact if_neg he⟩

private def lf2Deriv : AddEnd lf2DivRing where
  toFun := lf2DerivFun
  map_add := fun f g => lf2_ext fun k => by
    change (if k % 2 = 0 then xor (f.1 (k + 1)) (g.1 (k + 1)) else false) =
           xor (if k % 2 = 0 then f.1 (k + 1) else false) (if k % 2 = 0 then g.1 (k + 1) else false)
    by_cases he : k % 2 = 0
    · rw [if_pos he, if_pos he, if_pos he]
    · rw [if_neg he, if_neg he, if_neg he]; rfl

private theorem lf2Deriv_isDeriv : IsDerivation lf2DivRing lf2Deriv := by
  intro f g
  apply lf2_ext; intro k
  rcases f.2 with ⟨N1, hN1⟩
  rcases g.2 with ⟨N2, hN2⟩
  let a : Int := N1 - 1
  let L : Nat := (k + 1 - (N2 - 1) - (N1 - 1) + 2).toNat
  have hDfg : (lf2Mul (lf2DerivFun f) g).1 k =
      xorSum a L (fun i => (if i % 2 = 0 then f.1 (i + 1) else false) && g.1 (k - i)) := by
    apply lf2Mul_coeff_eq (lf2DerivFun f) g k a L
    intro i hi
    have h1 := bool_and_left hi
    have h2 := bool_and_right hi
    have hi1 : N1 - 1 ≤ i := by
      by_contra hlt
      change (if i % 2 = 0 then f.1 (i + 1) else false) = true at h1
      by_cases he : i % 2 = 0
      · rw [if_pos he, hN1 (i + 1) (by omega)] at h1; cases h1
      · rw [if_neg he] at h1; cases h1
    have hi2 : N2 ≤ k - i := by by_contra hlt; rw [hN2 (k - i) (by omega)] at h2; cases h2
    omega
  have hfDg : (lf2Mul f (lf2DerivFun g)).1 k =
      xorSum a L (fun i => f.1 i && (if (k - i) % 2 = 0 then g.1 (k - i + 1) else false)) := by
    apply lf2Mul_coeff_eq f (lf2DerivFun g) k a L
    intro i hi
    have h1 := bool_and_left hi
    have h2 := bool_and_right hi
    have hi1 : N1 ≤ i := by by_contra hlt; rw [hN1 i (by omega)] at h1; cases h1
    have hi2 : N2 - 1 ≤ k - i := by
      by_contra hlt
      change (if (k - i) % 2 = 0 then g.1 (k - i + 1) else false) = true at h2
      by_cases he : (k - i) % 2 = 0
      · rw [if_pos he, hN2 (k - i + 1) (by omega)] at h2; cases h2
      · rw [if_neg he] at h2; cases h2
    omega
  change (if k % 2 = 0 then (lf2Mul f g).1 (k + 1) else false) =
         xor ((lf2Mul (lf2DerivFun f) g).1 k) ((lf2Mul f (lf2DerivFun g)).1 k)
  rw [hDfg, hfDg]
  have hshift1 : xorSum a L (fun i => (if i % 2 = 0 then f.1 (i + 1) else false) && g.1 (k - i)) =
      xorSum a (L + 1) (fun j => (if j % 2 ≠ 0 then f.1 j else false) && g.1 (k + 1 - j)) := by
    have h1 := xorSum_shift (a + 1) L (-1) (fun i => (if i % 2 = 0 then f.1 (i + 1) else false) && g.1 (k - i))
    have hlo : a + 1 + -1 = a := by omega
    rw [hlo] at h1
    rw [← h1]
    have hcongr : xorSum (a + 1) L (fun j => (if (j + -1) % 2 = 0 then f.1 (j + -1 + 1) else false) && g.1 (k - (j + -1))) =
        xorSum (a + 1) L (fun j => (if j % 2 ≠ 0 then f.1 j else false) && g.1 (k + 1 - j)) := by
      apply xorSum_congr; intro r _
      have h1' : a + 1 + r + -1 + 1 = a + 1 + r := by omega
      have h2' : k - (a + 1 + r + -1) = k + 1 - (a + 1 + r) := by omega
      rw [h1', h2']
      by_cases hodd : (a + 1 + r) % 2 ≠ 0
      · have hev : (a + 1 + r + -1) % 2 = 0 := by omega
        rw [if_pos hev, if_pos hodd]
      · have hnev : (a + 1 + r + -1) % 2 ≠ 0 := by omega
        rw [if_neg hnev, if_neg hodd]
    rw [hcongr]
    apply xorSum_indep
    · intro j hj
      have h1' := bool_and_left hj
      have h2' := bool_and_right hj
      have hj1 : N1 ≤ j := by
        by_contra hlt
        by_cases hodd : j % 2 ≠ 0
        · rw [if_pos hodd, hN1 j (by omega)] at h1'; cases h1'
        · rw [if_neg hodd] at h1'; cases h1'
      have hj2 : N2 ≤ k + 1 - j := by by_contra hlt; rw [hN2 (k + 1 - j) (by omega)] at h2'; cases h2'
      omega
    · intro j hj
      have h1' := bool_and_left hj
      have h2' := bool_and_right hj
      have hj1 : N1 ≤ j := by
        by_contra hlt
        by_cases hodd : j % 2 ≠ 0
        · rw [if_pos hodd, hN1 j (by omega)] at h1'; cases h1'
        · rw [if_neg hodd] at h1'; cases h1'
      have hj2 : N2 ≤ k + 1 - j := by by_contra hlt; rw [hN2 (k + 1 - j) (by omega)] at h2'; cases h2'
      omega
  have hpad2 : xorSum a L (fun i => f.1 i && (if (k - i) % 2 = 0 then g.1 (k - i + 1) else false)) =
      xorSum a (L + 1) (fun j => f.1 j && (if (k - j) % 2 = 0 then g.1 (k + 1 - j) else false)) := by
    have hcongr : xorSum a L (fun i => f.1 i && (if (k - i) % 2 = 0 then g.1 (k - i + 1) else false)) =
        xorSum a L (fun j => f.1 j && (if (k - j) % 2 = 0 then g.1 (k + 1 - j) else false)) := by
      apply xorSum_congr; intro r _
      have heq : k - (a + r) + 1 = k + 1 - (a + r) := by omega
      rw [heq]
    rw [hcongr]
    apply xorSum_indep
    · intro j hj
      have h1' := bool_and_left hj
      have h2' := bool_and_right hj
      have hj1 : N1 ≤ j := by by_contra hlt; rw [hN1 j (by omega)] at h1'; cases h1'
      have hj2 : N2 ≤ k + 1 - j := by
        by_contra hlt
        by_cases he : (k - j) % 2 = 0
        · rw [if_pos he, hN2 (k + 1 - j) (by omega)] at h2'; cases h2'
        · rw [if_neg he] at h2'; cases h2'
      omega
    · intro j hj
      have h1' := bool_and_left hj
      have h2' := bool_and_right hj
      have hj1 : N1 ≤ j := by by_contra hlt; rw [hN1 j (by omega)] at h1'; cases h1'
      have hj2 : N2 ≤ k + 1 - j := by
        by_contra hlt
        by_cases he : (k - j) % 2 = 0
        · rw [if_pos he, hN2 (k + 1 - j) (by omega)] at h2'; cases h2'
        · rw [if_neg he] at h2'; cases h2'
      omega
  rw [hshift1, hpad2, ← xorSum_xor]
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
    rw [lf2Mul_coeff_eq f g (k + 1) a (L + 1) (fun j hj => by
      have h1' := bool_and_left hj
      have h2' := bool_and_right hj
      have hj1 : N1 ≤ j := by by_contra hlt; rw [hN1 j (by omega)] at h1'; cases h1'
      have hj2 : N2 ≤ k + 1 - j := by by_contra hlt; rw [hN2 (k + 1 - j) (by omega)] at h2'; cases h2'
      omega)]
    apply xorSum_congr; intro r _
    by_cases hodd : (a + r) % 2 ≠ 0
    · have hnev : (k - (a + r)) % 2 ≠ 0 := by omega
      rw [if_pos hodd, if_neg hnev, Bool.and_false, Bool.xor_false]
    · have hev : (k - (a + r)) % 2 = 0 := by omega
      rw [if_neg hodd, if_pos hev, Bool.false_and, Bool.false_xor]
  · rw [if_neg hk]
    symm
    apply xorSum_false; intro r _
    by_cases hodd : (a + r) % 2 ≠ 0
    · have hev : (k - (a + r)) % 2 = 0 := by omega
      rw [if_pos hodd, if_pos hev, Bool.xor_self]
    · have hnev : (k - (a + r)) % 2 ≠ 0 := by omega
      rw [if_neg hodd, if_neg hnev, Bool.false_and, Bool.and_false]; rfl

private theorem part4c_witness :
    ∃ (L : DivRing) (_ : IsComm L) (D : AddEnd L) (hD : IsDerivation L D),
      natMul L 2 L.one = L.zero ∧
      (∀ x, (iterComp L D 2).toFun x = L.zero) ∧
      HasRightBasis L (constSubfield L D hD) 2 ∧
      ∀ σ : RingAut L,
        (∀ k, (constSubfield L D hD).mem k → σ.toEnd.toFun k = k) →
        ∀ x, σ.toEnd.toFun x = x := by
  refine ⟨lf2DivRing, lf2_comm, lf2Deriv, lf2Deriv_isDeriv, ?_, ?_, ?_, ?_⟩
  · apply lf2_ext; intro k
    change xor (xor false (decide (k = 0))) (decide (k = 0)) = false
    rw [Bool.false_xor, Bool.xor_self]
  · intro x
    apply lf2_ext; intro k
    change (if k % 2 = 0 then (if (k + 1) % 2 = 0 then x.1 (k + 1 + 1) else false) else false) = false
    by_cases he : k % 2 = 0
    · have hne : (k + 1) % 2 ≠ 0 := by omega
      rw [if_pos he, if_neg hne]
    · rw [if_neg he]
  · let e : Fin 2 → LF2 := fun i => if i.1 = 0 then lf2One else lf2Monom 1
    refine ⟨e, ?_, ?_⟩
    · intro c hc hsum
      have hodd_c : ∀ (i : Fin 2) (m : Int), m % 2 ≠ 0 → (c i).1 m = false := by
        intro i m hm
        have hDi : lf2DerivFun (c i) = lf2Zero := hc i
        have hm1 := congrArg (fun u : LF2 => u.1 (m - 1)) hDi
        have hev : (m - 1) % 2 = 0 := by omega
        change (if (m - 1) % 2 = 0 then (c i).1 (m - 1 + 1) else false) = false at hm1
        rw [if_pos hev] at hm1
        have hmeq : m - 1 + 1 = m := by omega
        rw [hmeq] at hm1
        exact hm1
      have hsum_coeff : ∀ k : Int, xor ((c ⟨0, by decide⟩).1 k) ((c ⟨1, by decide⟩).1 (k - 1)) = false := by
        intro k
        have hk := congrArg (fun u : LF2 => u.1 k) hsum
        change xor ((lf2Mul lf2One (c ⟨0, by decide⟩)).1 k)
                   (xor ((lf2Mul (lf2Monom 1) (c ⟨1, by decide⟩)).1 k) false) = false at hk
        rw [Bool.xor_false, lf2Mul_one_mul, lf2Mul_monom_coeff] at hk
        exact hk
      have hc0 : c ⟨0, by decide⟩ = lf2Zero := by
        apply lf2_ext; intro k
        by_cases he : k % 2 = 0
        · have h1 := hsum_coeff k
          have hodd1 : (k - 1) % 2 ≠ 0 := by omega
          rw [hodd_c ⟨1, by decide⟩ (k - 1) hodd1, Bool.xor_false] at h1
          exact h1
        · exact hodd_c ⟨0, by decide⟩ k he
      have hc1 : c ⟨1, by decide⟩ = lf2Zero := by
        apply lf2_ext; intro k
        by_cases he : k % 2 = 0
        · have h1 := hsum_coeff (k + 1)
          have hodd1 : (k + 1) % 2 ≠ 0 := by omega
          have hk1 : k + 1 - 1 = k := by omega
          rw [hodd_c ⟨0, by decide⟩ (k + 1) hodd1, Bool.false_xor, hk1] at h1
          exact h1
        · exact hodd_c ⟨1, by decide⟩ k he
      intro i
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => exact hc0
      | 1 => exact hc1
    · intro x
      let xEven : LF2 := ⟨fun k => if k % 2 = 0 then x.1 k else false, by
        rcases x.2 with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        dsimp only
        by_cases he : k % 2 = 0
        · rw [if_pos he]; exact hN k hk
        · exact if_neg he⟩
      let xOdd : LF2 := ⟨fun k => if k % 2 = 0 then x.1 (k + 1) else false, by
        rcases x.2 with ⟨N, hN⟩
        refine ⟨N - 1, fun k hk => ?_⟩
        dsimp only
        by_cases he : k % 2 = 0
        · rw [if_pos he]; exact hN (k + 1) (by omega)
        · exact if_neg he⟩
      refine ⟨fun i => if i.1 = 0 then xEven else xOdd, ?_, ?_⟩
      · intro i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
            apply lf2_ext; intro k
            change (if k % 2 = 0 then (if (k + 1) % 2 = 0 then x.1 (k + 1) else false) else false) = false
            by_cases he : k % 2 = 0
            · have hne : (k + 1) % 2 ≠ 0 := by omega
              rw [if_pos he, if_neg hne]
            · rw [if_neg he]
        | 1 =>
            apply lf2_ext; intro k
            change (if k % 2 = 0 then (if (k + 1) % 2 = 0 then x.1 (k + 1 + 1) else false) else false) = false
            by_cases he : k % 2 = 0
            · have hne : (k + 1) % 2 ≠ 0 := by omega
              rw [if_pos he, if_neg hne]
            · rw [if_neg he]
      · apply lf2_ext; intro k
        change xor ((lf2Mul lf2One xEven).1 k) (xor ((lf2Mul (lf2Monom 1) xOdd).1 k) false) = x.1 k
        rw [Bool.xor_false, lf2Mul_one_mul, lf2Mul_monom_coeff]
        change xor (if k % 2 = 0 then x.1 k else false)
                   (if (k - 1) % 2 = 0 then x.1 (k - 1 + 1) else false) = x.1 k
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1]
        by_cases he : k % 2 = 0
        · have hne : (k - 1) % 2 ≠ 0 := by omega
          rw [if_pos he, if_neg hne, Bool.xor_false]
        · have hev : (k - 1) % 2 = 0 := by omega
          rw [if_neg he, if_pos hev, Bool.false_xor]
  · intro σ hfix x
    have hx2_mem : (constSubfield lf2DivRing lf2Deriv lf2Deriv_isDeriv).mem (lf2Mul x x) := by
      change lf2Deriv.toFun (lf2Mul x x) = lf2Zero
      rw [lf2Deriv_isDeriv x x]
      change lf2Add (lf2Mul (lf2Deriv.toFun x) x) (lf2Mul x (lf2Deriv.toFun x)) = lf2Zero
      rw [lf2Mul_comm (lf2Deriv.toFun x) x, lf2Add_self]
    have hσx2 : lf2Mul (σ.toEnd.toFun x) (σ.toEnd.toFun x) = lf2Mul x x := by
      have hmul : σ.toEnd.toFun (lf2Mul x x) = lf2Mul (σ.toEnd.toFun x) (σ.toEnd.toFun x) :=
        σ.map_mul x x
      rw [← hmul]
      exact hfix (lf2Mul x x) hx2_mem
    have hsq0 : lf2Mul (lf2Add (σ.toEnd.toFun x) x) (lf2Add (σ.toEnd.toFun x) x) = lf2Zero := by
      rw [lf2Mul_left_distrib, lf2Mul_right_distrib, lf2Mul_right_distrib]
      have hmid : lf2Add (lf2Mul x (σ.toEnd.toFun x)) (lf2Mul (σ.toEnd.toFun x) x) = lf2Zero := by
        rw [lf2Mul_comm x (σ.toEnd.toFun x), lf2Add_self]
      rw [lf2Add_assoc, ← lf2Add_assoc (lf2Mul x (σ.toEnd.toFun x)), hmid, lf2Add_zero_left, hσx2, lf2Add_self]
    have hdiff0 : lf2Add (σ.toEnd.toFun x) x = lf2Zero := by
      rcases mul_eq_zero lf2DivRing hsq0 with h | h <;> exact h
    have h := congrArg (fun u => lf2Add u x) hdiff0
    rw [lf2Add_assoc, lf2Add_self, lf2Add_zero_right, lf2Add_zero_left] at h
    exact h

/-! ### 5.4 Infinite-Dimensional Non-Closed Counterexample on `𝔽₂((t))` (Part 4a) -/

/-- Finite-rank `𝔽₂`-linear operator `∑_{(φ, v) ∈ l} φ(x) · v` on `LF2`. -/
private def finRankSum : List ((LF2 → Bool) × LF2) → LF2 → LF2
  | [], _ => lf2Zero
  | (φ, v) :: tl, x => lf2Add (if φ x then v else lf2Zero) (finRankSum tl x)

private theorem finRankSum_append :
    ∀ (l1 l2 : List ((LF2 → Bool) × LF2)) (x : LF2),
      finRankSum (l1 ++ l2) x = lf2Add (finRankSum l1 x) (finRankSum l2 x)
  | [], l2, x => (lf2Add_zero_left (finRankSum l2 x)).symm
  | (φ, v) :: tl, l2, x => by
      change lf2Add (if φ x then v else lf2Zero) (finRankSum (tl ++ l2) x) =
             lf2Add (lf2Add (if φ x then v else lf2Zero) (finRankSum tl x)) (finRankSum l2 x)
      rw [finRankSum_append tl l2 x, lf2Add_assoc]

private theorem finRankSum_mul_left (a : LF2) :
    ∀ (l : List ((LF2 → Bool) × LF2)) (x : LF2),
      lf2Mul a (finRankSum l x) = finRankSum (l.map (fun p => (p.1, lf2Mul a p.2))) x
  | [], _ => lf2Mul_zero_right a
  | (φ, v) :: tl, x => by
      change lf2Mul a (lf2Add (if φ x then v else lf2Zero) (finRankSum tl x)) =
             lf2Add (if φ x then lf2Mul a v else lf2Zero) (finRankSum (tl.map _) x)
      rw [lf2Mul_left_distrib, finRankSum_mul_left a tl x]
      cases φ x
      · simp [lf2Mul_zero_right]
      · rfl

private theorem finRankSum_eq_of_fn :
    ∀ (l : List ((LF2 → Bool) × LF2)) (x y : LF2),
      (∀ i : Fin l.length, (l.get i).1 x = (l.get i).1 y) →
      finRankSum l x = finRankSum l y
  | [], _, _, _ => rfl
  | (φ, v) :: tl, x, y, h => by
      have h0 : φ x = φ y := h ⟨0, Nat.zero_lt_succ _⟩
      have htl : ∀ i : Fin tl.length, (tl.get i).1 x = (tl.get i).1 y :=
        fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      change lf2Add (if φ x then v else lf2Zero) (finRankSum tl x) =
             lf2Add (if φ y then v else lf2Zero) (finRankSum tl y)
      rw [h0, finRankSum_eq_of_fn tl x y htl]

/-- Pigeonhole principle for maps `Fin (2^m + 1) → (Fin m → Bool)`. -/
private theorem pigeonhole_bool_tuple :
    ∀ (m : Nat) (f : Fin (2 ^ m + 1) → Fin m → Bool),
      ∃ r1 r2 : Fin (2 ^ m + 1), r1.1 < r2.1 ∧ f r1 = f r2
  | 0, f => by
      refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
      funext i; exact i.elim0
  | m + 1, f => by
      let Sfalse := (List.ofFn (fun r : Fin (2 ^ (m + 1) + 1) => r)).filter (fun r => !(f r ⟨0, Nat.zero_lt_succ m⟩))
      let Strue  := (List.ofFn (fun r : Fin (2 ^ (m + 1) + 1) => r)).filter (fun r => f r ⟨0, Nat.zero_lt_succ m⟩)
      have hlen_sum : ∀ (l : List (Fin (2 ^ (m + 1) + 1))) (p : Fin (2 ^ (m + 1) + 1) → Bool),
          (l.filter (fun r => !(p r))).length + (l.filter p).length = l.length := by
        intro l p
        induction l with
        | nil => rfl
        | cons a tl ih =>
            simp only [List.filter_cons]
            cases p a <;> simp <;> omega
      have htot : Sfalse.length + Strue.length = 2 ^ (m + 1) + 1 := by
        have h := hlen_sum (List.ofFn (fun r : Fin (2 ^ (m + 1) + 1) => r)) (fun r => f r ⟨0, Nat.zero_lt_succ m⟩)
        rw [List.length_ofFn] at h
        exact h
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        rw [Nat.pow_succ]; omega
      have hbig : 2 ^ m + 1 ≤ Sfalse.length ∨ 2 ^ m + 1 ≤ Strue.length := by omega
      have hnodup_list : ∀ (l : List (Fin (2 ^ (m + 1) + 1))) (p : Fin (2 ^ (m + 1) + 1) → Bool),
          (∀ i j : Fin l.length, i.1 < j.1 → (l.get i).1 < (l.get j).1) →
          ∀ i j : Fin (l.filter p).length, i.1 < j.1 → ((l.filter p).get i).1 < ((l.filter p).get j).1 := by
        intro l p
        induction l with
        | nil => intro _ i; exact Fin.elim0 i
        | cons a tl ih =>
            intro hinc
            have hinc_tl : ∀ i j : Fin tl.length, i.1 < j.1 → (tl.get i).1 < (tl.get j).1 := by
              intro i j hij
              exact hinc ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hij)
            have ha_lt : ∀ x ∈ tl, a.1 < x.1 := by
              intro x hx
              rcases List.get_of_mem hx with ⟨j, rfl⟩
              exact hinc ⟨0, Nat.zero_lt_succ _⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.zero_lt_succ _)
            rw [List.filter_cons]
            cases hp : p a
            · rw [if_neg (by decide)]
              exact ih hinc_tl
            · rw [if_pos rfl]
              intro i j hij
              rcases i with ⟨iv, hiv⟩
              rcases j with ⟨jv, hjv⟩
              dsimp only at hij
              cases iv with
              | zero =>
                  cases jv with
                  | zero => omega
                  | succ jt =>
                      have hmem : (tl.filter p).get ⟨jt, Nat.lt_of_succ_lt_succ hjv⟩ ∈ tl :=
                        (List.mem_filter.1 (List.get_mem _ _)).1
                      exact ha_lt _ hmem
              | succ it =>
                  cases jv with
                  | zero => omega
                  | succ jt =>
                      exact ih hinc_tl ⟨it, Nat.lt_of_succ_lt_succ hiv⟩ ⟨jt, Nat.lt_of_succ_lt_succ hjv⟩
                        (Nat.lt_of_succ_lt_succ hij)
      have hofFn_inc : ∀ i j : Fin (List.ofFn (fun r : Fin (2 ^ (m + 1) + 1) => r)).length,
          i.1 < j.1 → ((List.ofFn (fun r : Fin (2 ^ (m + 1) + 1) => r)).get i).1 <
                      ((List.ofFn (fun r : Fin (2 ^ (m + 1) + 1) => r)).get j).1 := by
        intro i j hij
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact hij
      rcases hbig with hle | hle
      · let emb : Fin (2 ^ m + 1) → Fin (2 ^ (m + 1) + 1) :=
          fun t => Sfalse.get ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩
        rcases pigeonhole_bool_tuple m (fun t j => f (emb t) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) with
          ⟨t1, t2, hlt, heq⟩
        refine ⟨emb t1, emb t2, hnodup_list _ _ hofFn_inc ⟨t1.1, _⟩ ⟨t2.1, _⟩ hlt, ?_⟩
        funext i
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
            have h1 := (List.mem_filter.1 (List.get_mem Sfalse ⟨t1.1, Nat.lt_of_lt_of_le t1.2 hle⟩)).2
            have h2 := (List.mem_filter.1 (List.get_mem Sfalse ⟨t2.1, Nat.lt_of_lt_of_le t2.2 hle⟩)).2
            have hb1 : f (emb t1) ⟨0, Nat.zero_lt_succ m⟩ = false := by
              cases hval : f (emb t1) ⟨0, Nat.zero_lt_succ m⟩
              · rfl
              · rw [hval] at h1; cases h1
            have hb2 : f (emb t2) ⟨0, Nat.zero_lt_succ m⟩ = false := by
              cases hval : f (emb t2) ⟨0, Nat.zero_lt_succ m⟩
              · rfl
              · rw [hval] at h2; cases h2
            exact hb1.trans hb2.symm
        | succ k =>
            exact congrFun heq ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
      · let emb : Fin (2 ^ m + 1) → Fin (2 ^ (m + 1) + 1) :=
          fun t => Strue.get ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩
        rcases pigeonhole_bool_tuple m (fun t j => f (emb t) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) with
          ⟨t1, t2, hlt, heq⟩
        refine ⟨emb t1, emb t2, hnodup_list _ _ hofFn_inc ⟨t1.1, _⟩ ⟨t2.1, _⟩ hlt, ?_⟩
        funext i
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
            have h1 := (List.mem_filter.1 (List.get_mem Strue ⟨t1.1, Nat.lt_of_lt_of_le t1.2 hle⟩)).2
            have h2 := (List.mem_filter.1 (List.get_mem Strue ⟨t2.1, Nat.lt_of_lt_of_le t2.2 hle⟩)).2
            exact h1.trans h2.symm
        | succ k =>
            exact congrFun heq ⟨k, Nat.lt_of_succ_lt_succ hiv⟩

private theorem part4a_witness :
    ∃ (L : DivRing) (A : JBSubring L),
      ¬ IsFiniteClosed L A.mem ∧
      ∃ f : AddEnd L, (jbPhi L (jbPsi L A)).mem f ∧ ¬ A.mem f := by
  let memFin : AddEnd lf2DivRing → Prop := fun f =>
    ∃ (a : LF2) (l : List ((LF2 → Bool) × LF2)),
      ∀ x, f.toFun x = lf2Add (lf2Mul a x) (finRankSum l x)
  let A : JBSubring lf2DivRing :=
    { mem := memFin
      zero_mem := ⟨lf2Zero, [], fun x => by
        change lf2Zero = lf2Add (lf2Mul lf2Zero x) lf2Zero
        rw [lf2Mul_zero_left, lf2Add_zero_left]⟩
      one_mem := ⟨lf2One, [], fun x => by
        change x = lf2Add (lf2Mul lf2One x) lf2Zero
        rw [lf2Mul_one_mul, lf2Add_zero_right]⟩
      add_mem := fun {f1 f2} ⟨a1, l1, hf1⟩ ⟨a2, l2, hf2⟩ => by
        refine ⟨lf2Add a1 a2, l1 ++ l2, fun x => ?_⟩
        change lf2Add (f1.toFun x) (f2.toFun x) = _
        rw [hf1 x, hf2 x, finRankSum_append l1 l2 x, lf2Mul_right_distrib,
            lf2Add_assoc, ← lf2Add_assoc (finRankSum l1 x),
            lf2Add_comm (finRankSum l1 x) (lf2Mul a2 x),
            lf2Add_assoc (lf2Mul a2 x), ← lf2Add_assoc]
      neg_mem := fun {f} ⟨a, l, hf⟩ => ⟨a, l, hf⟩
      comp_mem := fun {f1 f2} ⟨a1, l1, hf1⟩ ⟨a2, l2, hf2⟩ => by
        let l1' := l1.map (fun p => (fun x => p.1 (f2.toFun x), p.2))
        have hl1' : ∀ (l : List ((LF2 → Bool) × LF2)) (x : LF2),
            finRankSum l (f2.toFun x) = finRankSum (l.map (fun p => (fun y => p.1 (f2.toFun y), p.2))) x := by
          intro l x
          induction l with
          | nil => rfl
          | cons p tl ih =>
              change lf2Add (if p.1 (f2.toFun x) then p.2 else lf2Zero) (finRankSum tl (f2.toFun x)) =
                     lf2Add (if p.1 (f2.toFun x) then p.2 else lf2Zero) (finRankSum (tl.map _) x)
              rw [ih]
        refine ⟨lf2Mul a1 a2, l2.map (fun p => (p.1, lf2Mul a1 p.2)) ++ l1', fun x => ?_⟩
        change f1.toFun (f2.toFun x) = _
        rw [hf1 (f2.toFun x), hl1' l1 x, hf2 x, lf2Mul_left_distrib, lf2Mul_assoc,
            finRankSum_mul_left a1 l2 x, finRankSum_append, lf2Add_assoc]
      leftOp_mem := fun a => ⟨a, [], fun x => by
        change lf2Mul a x = lf2Add (lf2Mul a x) lf2Zero
        rw [lf2Add_zero_right]⟩ }
  have hpsi_bool : ∀ k : LF2, (jbPsi lf2DivRing A).mem k → k = lf2Zero ∨ k = lf2One := by
    intro k hk
    let T : AddEnd lf2DivRing :=
      { toFun := fun x => if x.1 0 then lf2One else lf2Zero
        map_add := fun x y => by
          change (if xor (x.1 0) (y.1 0) then lf2One else lf2Zero) =
                 lf2Add (if x.1 0 then lf2One else lf2Zero) (if y.1 0 then lf2One else lf2Zero)
          cases x.1 0 <;> cases y.1 0
          · exact (lf2Add_zero_left lf2Zero).symm
          · exact (lf2Add_zero_left lf2One).symm
          · exact (lf2Add_zero_right lf2One).symm
          · exact (lf2Add_self lf2One).symm }
    have hTA : A.mem T := by
      refine ⟨lf2Zero, [(fun x => x.1 0, lf2One)], fun x => ?_⟩
      change (if x.1 0 then lf2One else lf2Zero) =
             lf2Add (lf2Mul lf2Zero x) (lf2Add (if x.1 0 then lf2One else lf2Zero) lf2Zero)
      rw [lf2Mul_zero_left, lf2Add_zero_left, lf2Add_zero_right]
    have hcomm := hk T hTA lf2One
    change T.toFun (lf2Mul lf2One k) = lf2Mul (T.toFun lf2One) k at hcomm
    rw [lf2Mul_one_mul] at hcomm
    have hT1 : T.toFun lf2One = lf2One := rfl
    rw [hT1, lf2Mul_one_mul] at hcomm
    change (if k.1 0 then lf2One else lf2Zero) = k at hcomm
    cases hk0 : k.1 0
    · rw [hk0] at hcomm; left; exact hcomm.symm
    · rw [hk0] at hcomm; right; exact hcomm.symm
  let frob : AddEnd lf2DivRing :=
    { toFun := fun x => lf2Mul x x
      map_add := fun x y => by
        change lf2Mul (lf2Add x y) (lf2Add x y) = lf2Add (lf2Mul x x) (lf2Mul y y)
        rw [lf2Mul_left_distrib, lf2Mul_right_distrib, lf2Mul_right_distrib]
        have hmid : lf2Add (lf2Mul y x) (lf2Mul x y) = lf2Zero := by
          rw [lf2Mul_comm y x, lf2Add_self]
        rw [lf2Add_assoc, ← lf2Add_assoc (lf2Mul y x), hmid, lf2Add_zero_left] }
  have hfrob_phi : (jbPhi lf2DivRing (jbPsi lf2DivRing A)).mem frob := by
    intro x k hk
    rcases hpsi_bool k hk with rfl | rfl
    · change lf2Mul (lf2Mul x lf2Zero) (lf2Mul x lf2Zero) = lf2Mul (lf2Mul x x) lf2Zero
      rw [lf2Mul_zero_right, lf2Mul_zero_right, lf2Mul_zero_right]
    · change lf2Mul (lf2Mul x lf2One) (lf2Mul x lf2One) = lf2Mul (lf2Mul x x) lf2One
      rw [lf2Mul_mul_one, lf2Mul_mul_one]
  have hfrob_not_A : ¬ A.mem frob := by
    rintro ⟨a, l, hfrob_eq⟩
    rcases a.2 with ⟨Na, hNa⟩
    let M : Nat := (max 1 (1 - Na)).toNat
    have hM_ge : ∀ r : Nat, -((M + r : Nat) : Int) < Na := by intro r; omega
    rcases pigeonhole_bool_tuple l.length
        (fun r i => (l.get i).1 (lf2Monom (-((M + r.1 : Nat) : Int)))) with
      ⟨r1, r2, hlt, hφeq⟩
    let k1 : Nat := M + r1.1
    let k2 : Nat := M + r2.1
    have hT_eq : finRankSum l (lf2Monom (-(k1 : Int))) = finRankSum l (lf2Monom (-(k2 : Int))) :=
      finRankSum_eq_of_fn l _ _ (fun i => congrFun hφeq i)
    have hmonom_sq : ∀ n : Int, (lf2Mul (lf2Monom n) (lf2Monom n)).1 (2 * n) = true := by
      intro n
      rw [lf2Mul_monom_coeff]
      change decide (2 * n - n = n) = true
      exact decide_eq_true (by omega)
    have hmonom_sq_ne : ∀ n j : Int, j ≠ 2 * n → (lf2Mul (lf2Monom n) (lf2Monom n)).1 j = false := by
      intro n j hne
      rw [lf2Mul_monom_coeff]
      change decide (j - n = n) = false
      exact decide_eq_false (by omega)
    have h1 := congrArg (fun u : LF2 => u.1 (2 * (-(k2 : Int)))) (hfrob_eq (lf2Monom (-(k1 : Int))))
    have h2 := congrArg (fun u : LF2 => u.1 (2 * (-(k2 : Int)))) (hfrob_eq (lf2Monom (-(k2 : Int))))
    have hlhs1 : (lf2Mul (lf2Monom (-(k1 : Int))) (lf2Monom (-(k1 : Int)))).1 (2 * (-(k2 : Int))) = false :=
      hmonom_sq_ne (-(k1 : Int)) (2 * (-(k2 : Int))) (by omega)
    have hlhs2 : (lf2Mul (lf2Monom (-(k2 : Int))) (lf2Monom (-(k2 : Int)))).1 (2 * (-(k2 : Int))) = true :=
      hmonom_sq (-(k2 : Int))
    have ha1 : (lf2Mul a (lf2Monom (-(k1 : Int)))).1 (2 * (-(k2 : Int))) = false := by
      rw [lf2Mul_comm, lf2Mul_monom_coeff]
      exact hNa (2 * (-(k2 : Int)) - (-(k1 : Int))) (by
        have := hM_ge r1.1
        omega)
    have ha2 : (lf2Mul a (lf2Monom (-(k2 : Int)))).1 (2 * (-(k2 : Int))) = false := by
      rw [lf2Mul_comm, lf2Mul_monom_coeff]
      exact hNa (2 * (-(k2 : Int)) - (-(k2 : Int))) (by
        have := hM_ge r2.1
        omega)
    change (lf2Mul (lf2Monom (-(k1 : Int))) (lf2Monom (-(k1 : Int)))).1 (2 * (-(k2 : Int))) =
      xor ((lf2Mul a (lf2Monom (-(k1 : Int)))).1 (2 * (-(k2 : Int))))
          ((finRankSum l (lf2Monom (-(k1 : Int)))).1 (2 * (-(k2 : Int)))) at h1
    change (lf2Mul (lf2Monom (-(k2 : Int))) (lf2Monom (-(k2 : Int)))).1 (2 * (-(k2 : Int))) =
      xor ((lf2Mul a (lf2Monom (-(k2 : Int)))).1 (2 * (-(k2 : Int))))
          ((finRankSum l (lf2Monom (-(k2 : Int)))).1 (2 * (-(k2 : Int)))) at h2
    rw [hlhs1, ha1, Bool.false_xor] at h1
    rw [hlhs2, ha2, Bool.false_xor, ← hT_eq] at h2
    rw [← h1] at h2
    cases h2
  have hnot_closed : ¬ IsFiniteClosed lf2DivRing A.mem := by
    intro hclosed
    exact hfrob_not_A ((jbPhi_jbPsi_eq lf2DivRing A hclosed frob).1 hfrob_phi)
  exact ⟨lf2DivRing, A, hnot_closed, frob, hfrob_phi, hfrob_not_A⟩

end OMA.P_mo_62756

theorem OMA.solution : type_of% @OMA.S_mo_62756.main := by
  open OMA.S_mo_62756 OMA.P_mo_62756 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L
    refine ⟨fun K => ⟨jbPhi_isFiniteClosed L K, jbPsi_jbPhi_eq L K⟩,
            fun A hclosed => jbPhi_jbPsi_eq L A hclosed,
            fun K1 K2 hsub f hf x k hk => hf x k (hsub k hk),
            fun A1 A2 hsub x hx f hf y => hx f (hsub f hf) y⟩
  · intro L
    refine ⟨fun A n hA => hasLeftBasis_isFiniteClosed L A n hA,
            fun K n => ⟨hasLeftBasis_jbPhi_of_hasRightBasis, fun hPhi => ?_⟩,
            fun A n hA => ⟨hasRightBasis_jbPsi_of_hasLeftBasis hA,
              jbPhi_jbPsi_eq L A (hasLeftBasis_isFiniteClosed L A n hA)⟩⟩
    have hrb := hasRightBasis_jbPsi_of_hasLeftBasis hPhi
    rcases hrb with ⟨e, hind, hsp⟩
    have hpsi := jbPsi_jbPhi_eq L K
    exact ⟨e,
      fun c hc hsum => hind c (fun i => (hpsi _).2 (hc i)) hsum,
      fun x => let ⟨c, hc, hsum⟩ := hsp x; ⟨c, fun i => (hpsi _).1 (hc i), hsum⟩⟩
  · exact part3a_galois
  · exact part3b_derivation
  · exact part4a_witness
  · exact part4b_witness
  · exact part4c_witness
