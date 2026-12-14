import OMAStatements.S_mo_409332

namespace OMA.S_mo_409332

universe u

section Proofs

/-! ### Helper Lemmas on Abelian Groups and Simplicial Maps -/

private lemma ab_add_zero (A : AbGrp.{u}) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_neg_zero (A : AbGrp.{u}) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

private lemma ab_sub_zero (A : AbGrp.{u}) (x : A.Carrier) : A.sub x A.zero = x := by
  dsimp only [AbGrp.sub]
  rw [ab_neg_zero, ab_add_zero]

private lemma ab_sub_self (A : AbGrp.{u}) (x : A.Carrier) : A.sub x x = A.zero :=
  A.add_neg x

private lemma ab_neg_add (A : AbGrp.{u}) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x),
      A.add_neg, ab_add_zero, A.add_neg]
  have h2 := congrArg (A.add (A.neg (A.add x y))) h1
  rw [← A.add_assoc, A.add_comm (A.neg (A.add x y)), A.add_neg, A.zero_add, ab_add_zero] at h2
  exact h2.symm

private lemma ab_neg_neg (A : AbGrp.{u}) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h1 : A.add (A.neg x) x = A.zero := by rw [A.add_comm, A.add_neg]
  have h2 := congrArg (A.add (A.neg (A.neg x))) h1
  rw [← A.add_assoc, A.add_comm (A.neg (A.neg x)), A.add_neg, A.zero_add, ab_add_zero] at h2
  exact h2.symm

private lemma ab_add_sub_cancel (A : AbGrp.{u}) (x y : A.Carrier) :
    A.add x (A.sub y x) = y := by
  dsimp only [AbGrp.sub]
  rw [A.add_comm y (A.neg x), ← A.add_assoc, A.add_neg, A.zero_add]

private lemma ab_sub_add_cancel (A : AbGrp.{u}) (x y : A.Carrier) :
    A.sub (A.add x y) x = y := by
  dsimp only [AbGrp.sub]
  rw [A.add_comm x y, A.add_assoc, A.add_neg, ab_add_zero]

private lemma ab_sub_add_cancel_right (A : AbGrp.{u}) (x y : A.Carrier) :
    A.sub (A.add x y) y = x := by
  dsimp only [AbGrp.sub]
  rw [A.add_assoc, A.add_neg, ab_add_zero]

private lemma ab_sub_eq_zero_iff (A : AbGrp.{u}) (x y : A.Carrier) :
    A.sub x y = A.zero ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (fun t => A.add t y) h
    dsimp only [AbGrp.sub] at h2
    rw [A.add_assoc, A.add_comm (A.neg y) y, A.add_neg, ab_add_zero, A.zero_add] at h2
    exact h2
  · intro h
    subst h
    exact A.add_neg x

private lemma ab_eq_of_add_eq_zero (A : AbGrp.{u}) (x y : A.Carrier)
    (h : A.add x y = A.zero) : x = A.neg y := by
  have h2 := congrArg (fun t => A.add t (A.neg y)) h
  rw [A.add_assoc, A.add_neg, ab_add_zero, A.zero_add] at h2
  exact h2

private lemma ab_sub_eq_of_eq_add (A : AbGrp.{u}) (x y z : A.Carrier)
    (h : x = A.add y z) : A.sub x y = z := by
  rw [h, ab_sub_add_cancel]

private lemma ab_cancel_4 (A : AbGrp.{u}) (a b c d z : A.Carrier)
    (h : A.sub (A.add (A.sub a b) c) d = z) :
    c = A.add (A.sub b a) (A.add d z) := by
  dsimp only [AbGrp.sub] at h ⊢
  have h1 := congrArg (fun t => A.add t d) h
  rw [A.add_assoc, A.add_comm (A.neg d) d, A.add_neg, ab_add_zero] at h1
  have h2 := congrArg (fun t => A.add (A.add b (A.neg a)) t) h1
  rw [← A.add_assoc (A.add b (A.neg a))] at h2
  have hc : A.add (A.add b (A.neg a)) (A.add a (A.neg b)) = A.zero := by
    rw [A.add_assoc b, ← A.add_assoc (A.neg a), A.add_comm (A.neg a) a, A.add_neg,
      A.zero_add, A.add_neg]
  rw [hc, A.zero_add] at h2
  rw [h2, A.add_comm z d]

private lemma ab_cancel_5_eq (A : AbGrp.{u}) {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : A.Carrier}
    (h1 : A.add (A.sub (A.add (A.sub a₁ b₁) c₁) d₁) e₁ = A.zero)
    (h2 : A.add (A.sub (A.add (A.sub a₂ b₂) c₂) d₂) e₂ = A.zero) :
    (b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ → a₁ = a₂) ∧
    (a₁ = a₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ → b₁ = b₂) ∧
    (a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ e₁ = e₂ → c₁ = c₂) ∧
    (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ e₁ = e₂ → d₁ = d₂) ∧
    (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ → e₁ = e₂) := by
  have cancel_left : ∀ p x y : A.Carrier, A.add p x = A.add p y → x = y := fun p x y heq => by
    have h := congrArg (A.add (A.neg p)) heq
    rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg p) p, A.add_neg, A.zero_add, A.zero_add] at h
    exact h
  have cancel_right : ∀ p x y : A.Carrier, A.add x p = A.add y p → x = y := fun p x y heq =>
    cancel_left p x y (by rw [A.add_comm p x, A.add_comm p y]; exact heq)
  have neg_inj : ∀ x y : A.Carrier, A.neg x = A.neg y → x = y := fun x y heq => by
    have h := congrArg A.neg heq
    rw [ab_neg_neg, ab_neg_neg] at h
    exact h
  dsimp only [AbGrp.sub] at h1 h2
  have heq := h1.trans h2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact cancel_right (A.neg b₁) a₁ a₂
      (cancel_right c₁ _ _ (cancel_right (A.neg d₁) _ _ (cancel_right e₁ _ _ heq)))
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact neg_inj b₁ b₂ (cancel_left a₁ _ _
      (cancel_right c₁ _ _ (cancel_right (A.neg d₁) _ _ (cancel_right e₁ _ _ heq))))
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact cancel_left (A.add a₁ (A.neg b₁)) c₁ c₂
      (cancel_right (A.neg d₁) _ _ (cancel_right e₁ _ _ heq))
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact neg_inj d₁ d₂ (cancel_left (A.add (A.add a₁ (A.neg b₁)) c₁) _ _
      (cancel_right e₁ _ _ heq))
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact cancel_left (A.add (A.add (A.add a₁ (A.neg b₁)) c₁) (A.neg d₁)) e₁ e₂ heq

private lemma NormCochain2Simplex.ext {A : AbGrp.{u}} {n : Nat}
    {β₁ β₂ : NormCochain2Simplex A n}
    (h : ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
      β₁.val i j k hij hjk = β₂.val i j k hij hjk) : β₁ = β₂ := by
  cases β₁
  cases β₂
  congr
  funext i j k hij hjk
  exact h i j k hij hjk

private lemma K2Simplex.ext {A : AbGrp.{u}} {n : Nat} {c₁ c₂ : K2Simplex A n}
    (h : c₁.toNormCochain2Simplex = c₂.toNormCochain2Simplex) : c₁ = c₂ := by
  cases c₁
  cases c₂
  dsimp only at h
  subst h
  rfl

private lemma K3Simplex.ext {A : AbGrp.{u}} {n : Nat} {z₁ z₂ : K3Simplex A n}
    (h : ∀ (i j k l : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l),
      z₁.val i j k l hij hjk hkl = z₂.val i j k l hij hjk hkl) : z₁ = z₂ := by
  cases z₁
  cases z₂
  congr
  funext i j k l hij hjk hkl
  exact h i j k l hij hjk hkl

private lemma BGSimplex.ext {G : Grp.{u}} {n : Nat} {g₁ g₂ : BGSimplex G n}
    (h : ∀ (i j : Fin (n + 1)) (hij : i ≤ j), g₁.edge i j hij = g₂.edge i j hij) : g₁ = g₂ := by
  cases g₁
  cases g₂
  congr
  funext i j hij
  exact h i j hij

private lemma HomotopyFiberSimplex.ext {G : Grp.{u}} {A : AbGrp.{u}}
    {α : NormCocycle3Grp G A} {n : Nat} {s₁ s₂ : HomotopyFiberSimplex α n}
    (hb : s₁.base = s₂.base) (hc : s₁.cochain = s₂.cochain) : s₁ = s₂ := by
  cases s₁
  cases s₂
  dsimp only at hb hc
  subst hb
  subst hc
  rfl

private def zeroWK2 (A : AbGrp.{u}) (n : Nat) : NormCochain2Simplex A n where
  val := fun _ _ _ _ _ => A.zero
  zero_left := fun _ _ _ => rfl
  zero_right := fun _ _ _ => rfl

private def zeroK2 (A : AbGrp.{u}) (n : Nat) : K2Simplex A n where
  toNormCochain2Simplex := zeroWK2 A n
  cocycle := fun _ _ _ _ _ _ _ => by
    dsimp only [cochain2Coboundary, zeroWK2]
    rw [ab_sub_zero, ab_add_zero, ab_sub_zero]

/-! ### Low-Degree Builders for `WK2`, `K2`, `K3`, and `BG` -/

private def mkWK2_2 (A : AbGrp.{u}) (a : A.Carrier) : NormCochain2Simplex A 2 where
  val := fun i j k _ _ => if i.val = 0 ∧ j.val = 1 ∧ k.val = 2 then a else A.zero
  zero_left := fun i k _ => by
    split
    · rename_i h
      exact False.elim (Nat.zero_ne_one (h.1.symm.trans h.2.1))
    · rfl
  zero_right := fun i j _ => by
    split
    · rename_i h
      omega
    · rfl

private def mkK2_2 (A : AbGrp.{u}) (a : A.Carrier) : K2Simplex A 2 where
  toNormCochain2Simplex := mkWK2_2 A a
  cocycle := fun i j k l hij hjk hkl => by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
    dsimp only [cochain2Coboundary, mkWK2_2]
    match i, j, k, l with
    | 0, 0, 0, 0 | 0, 0, 0, 1 | 0, 0, 0, 2 | 0, 0, 1, 1 | 0, 0, 1, 2
    | 0, 0, 2, 2 | 0, 1, 1, 1 | 0, 1, 1, 2 | 0, 1, 2, 2 | 0, 2, 2, 2
    | 1, 1, 1, 1 | 1, 1, 1, 2 | 1, 1, 2, 2 | 1, 2, 2, 2 | 2, 2, 2, 2 =>
      simp only [Nat.reduceEqDiff, and_false, false_and, and_self, ↓reduceIte,
        AbGrp.sub, A.zero_add, ab_add_zero, ab_neg_zero, A.add_neg]
      try rw [A.add_comm (A.neg a) a, A.add_neg]
    | 0, 1, 0, _ | 0, 2, 0, _ | 0, 2, 1, _ | 1, 0, _, _ | 2, 0, _, _ | 2, 1, _, _
    | 1, 2, 0, _ | 1, 2, 1, _ | _, _, 1, 0 | _, _, 2, 0 | _, _, 2, 1 =>
      exfalso; (try simp only [Fin.le_def] at *); omega
    | _ + 3, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
    | _, _ + 3, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
    | _, _, _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hk)
    | _, _, _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hl)

private def mkWK2_3 (A : AbGrp.{u}) (v0 v1 v2 v3 : A.Carrier) : NormCochain2Simplex A 3 where
  val := fun i j k _ _ =>
    if i.val = 1 ∧ j.val = 2 ∧ k.val = 3 then v0
    else if i.val = 0 ∧ j.val = 2 ∧ k.val = 3 then v1
    else if i.val = 0 ∧ j.val = 1 ∧ k.val = 3 then v2
    else if i.val = 0 ∧ j.val = 1 ∧ k.val = 2 then v3
    else A.zero
  zero_left := fun i k _ => by
    rcases i with ⟨i, hi⟩; rcases k with ⟨k, hk⟩
    match i, k with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [Nat.reduceEqDiff, and_false, false_and, ↓reduceIte]
    | _ + 4, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hi)
  zero_right := fun i j _ => by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | _, 0 | _, 1 | _, 2 | _, 3 =>
      simp only [Nat.reduceEqDiff, and_false, false_and, ↓reduceIte]
    | _, _ + 4 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hj)

private lemma wk2_3_coboundary_eq (A : AbGrp.{u}) (v0 v1 v2 v3 : A.Carrier) :
    cochain2Coboundary (mkWK2_3 A v0 v1 v2 v3)
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide) =
    A.sub (A.add (A.sub v0 v1) v2) v3 := rfl

private lemma wk2_3_eq_mk (A : AbGrp.{u}) (β : NormCochain2Simplex A 3) :
    β = mkWK2_3 A
      (β.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide))
      (β.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide))
      (β.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide))
      (β.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) := by
  apply NormCochain2Simplex.ext
  intro i j k hij hjk
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  dsimp only [mkWK2_3]
  match i, j, k with
  | 1, 2, 3 | 0, 2, 3 | 0, 1, 3 | 0, 1, 2 => rfl
  | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ =>
    simp only [Nat.reduceEqDiff, and_false, false_and, ↓reduceIte]
    exact β.zero_left _ _ _
  | 0, 1, 1 | 0, 2, 2 | 0, 3, 3 | 1, 2, 2 | 1, 3, 3 | 2, 3, 3 =>
    simp only [Nat.reduceEqDiff, and_false, false_and, ↓reduceIte]
    exact β.zero_right _ _ _
  | 0, 1, 0 | 0, 2, 0 | 0, 2, 1 | 0, 3, 0 | 0, 3, 1 | 0, 3, 2
  | 1, 0, _ | 1, 2, 0 | 1, 2, 1 | 1, 3, 0 | 1, 3, 1 | 1, 3, 2
  | 2, 0, _ | 2, 1, _ | 2, 3, 0 | 2, 3, 1 | 2, 3, 2
  | 3, 0, _ | 3, 1, _ | 3, 2, _ =>
    exfalso; (try simp only [Fin.le_def] at *); omega
  | _ + 4, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hi)
  | _, _ + 4, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hj)
  | _, _, _ + 4 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hk)

private lemma wk2_2_eq_mk (A : AbGrp.{u}) (β : NormCochain2Simplex A 2) :
    β = mkWK2_2 A (β.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) := by
  apply NormCochain2Simplex.ext
  intro i j k hij hjk
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  dsimp only [mkWK2_2]
  match i, j, k with
  | 0, 1, 2 => rfl
  | 0, 0, _ | 1, 1, _ | 2, 2, _ =>
    simp only [Nat.reduceEqDiff, and_false, false_and, ↓reduceIte]
    exact β.zero_left _ _ _
  | 0, 1, 1 | 0, 2, 2 | 1, 2, 2 =>
    simp only [Nat.reduceEqDiff, and_false, false_and, ↓reduceIte]
    exact β.zero_right _ _ _
  | 0, 1, 0 | 0, 2, 0 | 0, 2, 1 | 1, 0, _ | 1, 2, 0 | 1, 2, 1 | 2, 0, _ | 2, 1, _ =>
    exfalso; (try simp only [Fin.le_def] at *); omega
  | _ + 3, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
  | _, _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
  | _, _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hk)

private def mkK2_3 (A : AbGrp.{u}) (a b c : A.Carrier) : K2Simplex A 3 where
  toNormCochain2Simplex := mkWK2_3 A a (A.add a b) (A.add b c) c
  cocycle := fun i j k l hij hjk hkl => by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
    have h0123 : A.sub (A.add (A.sub a (A.add a b)) (A.add b c)) c = A.zero := by
      dsimp only [AbGrp.sub]
      rw [ab_neg_add, ← A.add_assoc a (A.neg a), A.add_neg, A.zero_add,
        ← A.add_assoc (A.neg b) b, A.add_comm (A.neg b) b, A.add_neg, A.zero_add, A.add_neg]
    rcases Decidable.em (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3) with hfull | hfull
    · rcases hfull with ⟨rfl, rfl, rfl, rfl⟩
      exact h0123
    · have hdeg : i = j ∨ j = k ∨ k = l := by
        revert hij hjk hkl hfull
        match i, j, k, l with
        | 0, 1, 2, 3 => intro _ _ _ h; exact False.elim (h ⟨rfl, rfl, rfl, rfl⟩)
        | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ => intros; exact Or.inl rfl
        | _, 0, 0, _ | _, 1, 1, _ | _, 2, 2, _ | _, 3, 3, _ => intros; exact Or.inr (Or.inl rfl)
        | _, _, 0, 0 | _, _, 1, 1 | _, _, 2, 2 | _, _, 3, 3 => intros; exact Or.inr (Or.inr rfl)
        | 0, 1, 0, _ | 0, 2, 0, _ | 0, 2, 1, _ | 0, 3, 0, _ | 0, 3, 1, _ | 0, 3, 2, _
        | 1, 0, _, _ | 1, 2, 0, _ | 1, 2, 1, _ | 1, 3, 0, _ | 1, 3, 1, _ | 1, 3, 2, _
        | 2, 0, _, _ | 2, 1, _, _ | 2, 3, 0, _ | 2, 3, 1, _ | 2, 3, 2, _
        | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _
        | _, _, 1, 0 | _, _, 2, 0 | _, _, 2, 1 | _, _, 3, 0 | _, _, 3, 1 | _, _, 3, 2 =>
          intro h1 h2 h3 _; exfalso; (try simp only [Fin.le_def] at *); omega
        | _ + 4, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hi)
        | _, _ + 4, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hj)
        | _, _, _ + 4, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hk)
        | _, _, _, _ + 4 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hl)
      rcases hdeg with rfl | rfl | rfl
      · exact ((decalageW A).app 3 (mkWK2_3 A a (A.add a b) (A.add b c) c)).zero_01 _ _ _ hjk hkl
      · exact ((decalageW A).app 3 (mkWK2_3 A a (A.add a b) (A.add b c) c)).zero_12 _ _ _ hij hkl
      · exact ((decalageW A).app 3 (mkWK2_3 A a (A.add a b) (A.add b c) c)).zero_23 _ _ _ hij hjk

private def mkK3_3 (A : AbGrp.{u}) (d : A.Carrier) : K3Simplex A 3 :=
  (decalageW A).app 3 (mkWK2_3 A d A.zero A.zero A.zero)

private lemma mkK3_3_val (A : AbGrp.{u}) (d : A.Carrier) :
    (mkK3_3 A d).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide) = d := by
  simp only [mkK3_3, decalageW, cochain2Coboundary, mkWK2_3, and_self, ↓reduceIte,
    Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff,
    ab_sub_zero, ab_add_zero]

private lemma k3_3_eq_mk (A : AbGrp.{u}) (z : K3Simplex A 3) :
    z = mkK3_3 A (z.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide)) := by
  apply K3Simplex.ext
  intro i j k l hij hjk hkl
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
  match i, j, k, l with
  | 0, 1, 2, 3 => exact (mkK3_3_val A _).symm
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ =>
    rw [z.zero_01, (mkK3_3 A _).zero_01]
  | 0, 1, 1, _ | 0, 2, 2, _ | 0, 3, 3, _ | 1, 2, 2, _ | 1, 3, 3, _ | 2, 3, 3, _ =>
    rw [z.zero_12, (mkK3_3 A _).zero_12]
  | 0, 1, 2, 2 | 0, 1, 3, 3 | 0, 2, 3, 3 | 1, 2, 3, 3 =>
    rw [z.zero_23, (mkK3_3 A _).zero_23]
  | 0, 1, 0, _ | 0, 2, 0, _ | 0, 2, 1, _ | 0, 3, 0, _ | 0, 3, 1, _ | 0, 3, 2, _
  | 1, 0, _, _ | 1, 2, 0, _ | 1, 2, 1, _ | 1, 3, 0, _ | 1, 3, 1, _ | 1, 3, 2, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 3, 0, _ | 2, 3, 1, _ | 2, 3, 2, _
  | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _
  | _, _, 1, 0 | _, _, 2, 0 | _, _, 2, 1 | _, _, 3, 0 | _, _, 3, 1 | _, _, 3, 2 =>
    simp only [Fin.le_def] at hij hjk hkl; omega
  | _ + 4, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hi)
  | _, _ + 4, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hj)
  | _, _, _ + 4, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hk)
  | _, _, _, _ + 4 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hl)

/-! ### Face-Skipping Index Arithmetic for Kan Fibration Filling (`n ≥ 4`) -/

/-- Given `s : Fin (m + 2)` and `x : Fin (m + 2)` with `x ≠ s`, return the unique preimage
    `unface s x h : Fin (m + 1)` such that `(SimpMap.face s).fn (unface s x h) = x`. -/
private def unface {m : Nat} (s x : Fin (m + 2)) (h : x ≠ s) : Fin (m + 1) :=
  if hlt : x.val < s.val then
    ⟨x.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ s.isLt)⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ s.val := fun heq => h (Fin.ext heq)
      omega⟩

private lemma face_unface {m : Nat} (s x : Fin (m + 2)) (h : x ≠ s) :
    (SimpMap.face s).fn (unface s x h) = x := by
  dsimp only [SimpMap.face, unface]
  split
  · rfl
  · rename_i hlt
    have hne : x.val ≠ s.val := fun heq => h (Fin.ext heq)
    have hnot : ¬ (x.val - 1 < s.val) := by omega
    simp only [hnot, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    omega

private lemma unface_face {m : Nat} (s : Fin (m + 2)) (i : Fin (m + 1)) (h : (SimpMap.face s).fn i ≠ s) :
    unface s ((SimpMap.face s).fn i) h = i := by
  have hinj : ∀ a b : Fin (m + 1), (SimpMap.face s).fn a = (SimpMap.face s).fn b → a = b := by
    intro a b hab
    dsimp only [SimpMap.face] at hab
    split at hab <;> split at hab
    · exact Fin.ext (Fin.mk.inj hab)
    · rename_i h1 h2
      have hval := Fin.mk.inj hab
      omega
    · rename_i h1 h2
      have hval := Fin.mk.inj hab
      omega
    · exact Fin.ext (Nat.succ.inj (Fin.mk.inj hab))
  exact hinj _ _ (face_unface s _ h)

private lemma face_inj {m : Nat} (s : Fin (m + 2)) {a b : Fin (m + 1)}
    (hab : (SimpMap.face s).fn a = (SimpMap.face s).fn b) : a = b := by
  dsimp only [SimpMap.face] at hab
  split at hab <;> split at hab
  · exact Fin.ext (Fin.mk.inj hab)
  · rename_i h1 h2; have hval := Fin.mk.inj hab; omega
  · rename_i h1 h2; have hval := Fin.mk.inj hab; omega
  · exact Fin.ext (Nat.succ.inj (Fin.mk.inj hab))

private lemma simpMap_ext {m n : Nat} {f g : SimpMap m n} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; cases h; rfl

private lemma normCochain2_val_congr {A : AbGrp.{u}} {n : Nat} (β : NormCochain2Simplex A n)
    {i1 i2 j1 j2 k1 k2 : Fin (n + 1)}
    {h12 : i1 ≤ j1} {h23 : j1 ≤ k1} {h12' : i2 ≤ j2} {h23' : j2 ≤ k2}
    (hi : i1 = i2) (hj : j1 = j2) (hk : k1 = k2) :
    β.val i1 j1 k1 h12 h23 = β.val i2 j2 k2 h12' h23' := by
  subst hi; subst hj; subst hk; rfl

private lemma k3_val_congr {A : AbGrp.{u}} {n : Nat} (z : K3Simplex A n)
    {i1 i2 j1 j2 k1 k2 l1 l2 : Fin (n + 1)}
    {h12 : i1 ≤ j1} {h23 : j1 ≤ k1} {h34 : k1 ≤ l1}
    {h12' : i2 ≤ j2} {h23' : j2 ≤ k2} {h34' : k2 ≤ l2}
    (hi : i1 = i2) (hj : j1 = j2) (hk : k1 = k2) (hl : l1 = l2) :
    z.val i1 j1 k1 l1 h12 h23 h34 = z.val i2 j2 k2 l2 h12' h23' h34' := by
  subst hi; subst hj; subst hk; subst hl; rfl

private lemma bg_edge_congr {G : Grp.{u}} {n : Nat} (g : BGSimplex G n)
    {a1 a2 b1 b2 : Fin (n + 1)} {h1 : a1 ≤ b1} {h2 : a2 ≤ b2}
    (ha : a1 = a2) (hb : b1 = b2) :
    g.edge a1 b1 h1 = g.edge a2 b2 h2 := by
  subst ha; subst hb; rfl

private lemma unface_mono {m : Nat} (s x y : Fin (m + 2)) (hx : x ≠ s) (hy : y ≠ s) (hxy : x ≤ y) :
    unface s x hx ≤ unface s y hy := by
  dsimp only [unface]
  split
  · split
    · exact hxy
    · rename_i h1 h2
      have hgt : s.val < y.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun heq => hy (Fin.ext heq.symm))
      exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.succ_le_of_lt h1) (Nat.le_of_lt hgt))
  · split
    · rename_i h1 h2
      exact False.elim (h1 (Nat.lt_of_le_of_lt hxy h2))
    · exact Nat.sub_le_sub_right hxy 1

private lemma face_ne_self {m : Nat} (s : Fin (m + 2)) (i : Fin (m + 1)) :
    (SimpMap.face s).fn i ≠ s := by
  intro heq
  dsimp only [SimpMap.face] at heq
  split at heq
  · rename_i hlt
    have hval : i.val = s.val := congrArg Fin.val heq
    omega
  · rename_i hlt
    have hval : i.val + 1 = s.val := congrArg Fin.val heq
    omega

/-- Simplicial identity `δ^t ∘ δ^s = δ^s ∘ δ^{t-1}` for `s < t`. -/
private lemma face_comp_face {k : Nat} (s t : Fin (k + 3)) (hst : s.val < t.val) :
    SimpMap.comp (SimpMap.face (m := k + 1) t)
      (SimpMap.face (m := k) ⟨s.val, Nat.lt_of_lt_of_le hst (Nat.le_of_lt_succ t.isLt)⟩) =
    SimpMap.comp (SimpMap.face (m := k + 1) s)
      (SimpMap.face (m := k) ⟨t.val - 1, Nat.sub_lt_right_of_lt_add
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le s.val) hst)) t.isLt⟩) := by
  cases s with | mk sv hs =>
  cases t with | mk tv ht =>
  dsimp only at hst
  apply simpMap_ext
  funext i
  dsimp only [SimpMap.comp, SimpMap.face]
  split
  · rename_i his
    have hit1 : i.val < tv - 1 :=
      Nat.lt_of_lt_of_le his (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hst))
    have hit : i.val < tv := Nat.lt_trans his hst
    simp only [hit1, hit, his, ↓reduceDIte]
  · rename_i his
    have hsi : sv ≤ i.val := Nat.le_of_not_lt his
    split
    · rename_i hit1
      dsimp only at hit1
      have hit1' : i.val < tv - 1 := by omega
      simp only [hit1', his, ↓reduceDIte]
    · rename_i hit1
      dsimp only at hit1
      have hti1 : ¬ (i.val < tv - 1) := by omega
      have hsi1 : ¬ (i.val + 1 < sv) := by omega
      simp only [hti1, hsi1, ↓reduceDIte]

/-- Constructively pick an index in `Fin (m + 5)` avoiding up to 4 forbidden indices. -/
private def pickAvoid4 {m : Nat} (a b c d : Fin (m + 5)) :
    { s : Fin (m + 5) // s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ s ≠ d } :=
  let f0 : Fin (m + 5) := ⟨0, Nat.zero_lt_succ _⟩
  let f1 : Fin (m + 5) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  let f2 : Fin (m + 5) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
  let f3 : Fin (m + 5) := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))⟩
  let f4 : Fin (m + 5) := ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))⟩
  if h0 : f0 ≠ a ∧ f0 ≠ b ∧ f0 ≠ c ∧ f0 ≠ d then ⟨f0, h0⟩
  else if h1 : f1 ≠ a ∧ f1 ≠ b ∧ f1 ≠ c ∧ f1 ≠ d then ⟨f1, h1⟩
  else if h2 : f2 ≠ a ∧ f2 ≠ b ∧ f2 ≠ c ∧ f2 ≠ d then ⟨f2, h2⟩
  else if h3 : f3 ≠ a ∧ f3 ≠ b ∧ f3 ≠ c ∧ f3 ≠ d then ⟨f3, h3⟩
  else ⟨f4, by
    -- By pigeonhole on 5 distinct values `{0,1,2,3,4}` and 4 forbidden values `{a,b,c,d}`
    have mem4 : ∀ x : Fin (m + 5), ¬ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) →
        x.val = a.val ∨ x.val = b.val ∨ x.val = c.val ∨ x.val = d.val := by
      intro x hx
      rcases Decidable.em (x = a) with rfl | ha
      · exact Or.inl rfl
      · rcases Decidable.em (x = b) with rfl | hb
        · exact Or.inr (Or.inl rfl)
        · rcases Decidable.em (x = c) with rfl | hc
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases Decidable.em (x = d) with rfl | hd
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact False.elim (hx ⟨ha, hb, hc, hd⟩)
    have m0 := mem4 f0 h0
    have m1 := mem4 f1 h1
    have m2 := mem4 f2 h2
    have m3 := mem4 f3 h3
    dsimp only [f0, f1, f2, f3, f4] at m0 m1 m2 m3 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
      (have hv := congrArg Fin.val heq; dsimp only at hv; omega)⟩

/-- Constructively pick an index in `Fin (m + 4)` avoiding up to 3 forbidden indices. -/
private def pickAvoid3 {m : Nat} (a b c : Fin (m + 4)) :
    { s : Fin (m + 4) // s ≠ a ∧ s ≠ b ∧ s ≠ c } :=
  let f0 : Fin (m + 4) := ⟨0, Nat.zero_lt_succ _⟩
  let f1 : Fin (m + 4) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  let f2 : Fin (m + 4) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
  let f3 : Fin (m + 4) := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))⟩
  if h0 : f0 ≠ a ∧ f0 ≠ b ∧ f0 ≠ c then ⟨f0, h0⟩
  else if h1 : f1 ≠ a ∧ f1 ≠ b ∧ f1 ≠ c then ⟨f1, h1⟩
  else if h2 : f2 ≠ a ∧ f2 ≠ b ∧ f2 ≠ c then ⟨f2, h2⟩
  else ⟨f3, by
    have mem3 : ∀ x : Fin (m + 4), ¬ (x ≠ a ∧ x ≠ b ∧ x ≠ c) →
        x.val = a.val ∨ x.val = b.val ∨ x.val = c.val := by
      intro x hx
      rcases Decidable.em (x = a) with rfl | ha
      · exact Or.inl rfl
      · rcases Decidable.em (x = b) with rfl | hb
        · exact Or.inr (Or.inl rfl)
        · rcases Decidable.em (x = c) with rfl | hc
          · exact Or.inr (Or.inr rfl)
          · exact False.elim (hx ⟨ha, hb, hc⟩)
    have m0 := mem3 f0 h0
    have m1 := mem3 f1 h1
    have m2 := mem3 f2 h2
    dsimp only [f0, f1, f2, f3] at m0 m1 m2 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
      (have hv := congrArg Fin.val heq; dsimp only at hv; omega)⟩

/-- Constructively pick an index in `Fin (m + 6)` avoiding up to 5 forbidden indices. -/
private def pickAvoid5 {m : Nat} (a b c d e : Fin (m + 6)) :
    { s : Fin (m + 6) // s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ s ≠ d ∧ s ≠ e } :=
  let f0 : Fin (m + 6) := ⟨0, Nat.zero_lt_succ _⟩
  let f1 : Fin (m + 6) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  let f2 : Fin (m + 6) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
  let f3 : Fin (m + 6) := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))⟩
  let f4 : Fin (m + 6) := ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))⟩
  let f5 : Fin (m + 6) := ⟨5, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))))⟩
  if h0 : f0 ≠ a ∧ f0 ≠ b ∧ f0 ≠ c ∧ f0 ≠ d ∧ f0 ≠ e then ⟨f0, h0⟩
  else if h1 : f1 ≠ a ∧ f1 ≠ b ∧ f1 ≠ c ∧ f1 ≠ d ∧ f1 ≠ e then ⟨f1, h1⟩
  else if h2 : f2 ≠ a ∧ f2 ≠ b ∧ f2 ≠ c ∧ f2 ≠ d ∧ f2 ≠ e then ⟨f2, h2⟩
  else if h3 : f3 ≠ a ∧ f3 ≠ b ∧ f3 ≠ c ∧ f3 ≠ d ∧ f3 ≠ e then ⟨f3, h3⟩
  else if h4 : f4 ≠ a ∧ f4 ≠ b ∧ f4 ≠ c ∧ f4 ≠ d ∧ f4 ≠ e then ⟨f4, h4⟩
  else ⟨f5, by
    have mem5 : ∀ x : Fin (m + 6), ¬ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e) →
        x.val = a.val ∨ x.val = b.val ∨ x.val = c.val ∨ x.val = d.val ∨ x.val = e.val := by
      intro x hx
      rcases Decidable.em (x = a) with rfl | ha
      · exact Or.inl rfl
      · rcases Decidable.em (x = b) with rfl | hb
        · exact Or.inr (Or.inl rfl)
        · rcases Decidable.em (x = c) with rfl | hc
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases Decidable.em (x = d) with rfl | hd
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · rcases Decidable.em (x = e) with rfl | he
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · exact False.elim (hx ⟨ha, hb, hc, hd, he⟩)
    have m0 := mem5 f0 h0
    have m1 := mem5 f1 h1
    have m2 := mem5 f2 h2
    have m3 := mem5 f3 h3
    have m4 := mem5 f4 h4
    dsimp only [f0, f1, f2, f3, f4, f5] at m0 m1 m2 m3 m4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
      (have hv := congrArg Fin.val heq; dsimp only at hv; omega)⟩

private lemma decalageW_isKanFibration (A : AbGrp.{u}) : IsKanFibration (decalageW A) := by
  constructor
  · -- Dimension 1
    intro r v b _
    refine ⟨zeroWK2 A 1, ?_, ?_⟩
    · apply K3Simplex.ext
      intro i j k l hij hjk hkl
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
      match i, j, k, l with
      | 0, 0, _, _ | 1, 1, _, _ =>
        rw [((decalageW A).app 1 (zeroWK2 A 1)).zero_01, b.zero_01]
      | 0, 1, 1, _ =>
        rw [((decalageW A).app 1 (zeroWK2 A 1)).zero_12, b.zero_12]
      | _ + 2, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
      | _, _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
      | _, _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)
      | _, _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hl)
      | 0, 1, 0, _ | 1, 0, _, _ => exfalso; (try simp only [Fin.le_def] at *); omega
    · apply NormCochain2Simplex.ext
      intro i j k hij hjk
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
      match i, j, k with
      | 0, 0, 0 => exact (v.zero_left _ _ _).symm
      | _ + 1, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 1 _) hi)
      | _, _ + 1, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 1 _) hj)
      | _, _, _ + 1 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 1 _) hk)
  · -- Dimensions `k + 2 ≥ 2`
    intro k r faces hcompat z hz
    match k with
    | 0 =>
      -- Dimension 2
      refine ⟨zeroWK2 A 2, ?_, ?_⟩
      · apply K3Simplex.ext
        intro i j k l hij hjk hkl
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
        match i, j, k, l with
        | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ =>
          rw [((decalageW A).app 2 (zeroWK2 A 2)).zero_01, z.zero_01]
        | 0, 1, 1, _ | 0, 2, 2, _ | 1, 2, 2, _ =>
          rw [((decalageW A).app 2 (zeroWK2 A 2)).zero_12, z.zero_12]
        | 0, 1, 2, 2 =>
          rw [((decalageW A).app 2 (zeroWK2 A 2)).zero_23, z.zero_23]
        | 0, 1, 0, _ | 0, 2, 0, _ | 0, 2, 1, _ | 1, 0, _, _ | 1, 2, 0, _ | 1, 2, 1, _
        | 2, 0, _, _ | 2, 1, _, _ | _, _, 1, 0 | _, _, 2, 0 | _, _, 2, 1 =>
          exfalso; (try simp only [Fin.le_def] at *); omega
        | _ + 3, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
        | _, _ + 3, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
        | _, _, _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hk)
        | _, _, _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hl)
      · intro s hs
        apply NormCochain2Simplex.ext
        intro i j k hij hjk
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
        match i, j, k with
        | 0, 0, _ | 1, 1, _ => exact ((faces s hs).zero_left _ _ _).symm
        | 0, 1, 1 => exact ((faces s hs).zero_right _ _ _).symm
        | 0, 1, 0 | 1, 0, _ => exfalso; (try simp only [Fin.le_def] at *); omega
        | _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
        | _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
        | _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)
    | 1 =>
      -- Dimension 3: solve `v0 - v1 + v2 - v3 = z0123` for the missing face `r : Fin 4`
      let z0 := z.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
        (by decide) (by decide) (by decide)
      rcases r with ⟨rv, hrv⟩
      match rv, hrv with
      | 0, _ =>
        let v1 := (faces ⟨1, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v2 := (faces ⟨2, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v3 := (faces ⟨3, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v0 := A.add (A.sub (A.add z0 v3) v2) v1
        refine ⟨mkWK2_3 A v0 v1 v2 v3, ?_, ?_⟩
        · rw [k3_3_eq_mk A ((decalageW A).app 3 (mkWK2_3 A v0 v1 v2 v3))]
          conv => rhs; rw [k3_3_eq_mk A z]
          congr 1
          simp only [decalageW, cochain2Coboundary, mkWK2_3, v0, AbGrp.sub, and_self, ↓reduceIte,
            Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff]
          rw [A.add_assoc (A.add (A.add z0 v3) (A.neg v2)) v1 (A.neg v1), A.add_neg, ab_add_zero,
            A.add_assoc (A.add z0 v3) (A.neg v2) v2, A.add_comm (A.neg v2) v2,
            A.add_neg, ab_add_zero, A.add_assoc, A.add_neg, ab_add_zero]
        · intro s hs
          rw [wk2_2_eq_mk A ((WK2 A).map (SimpMap.face s) (mkWK2_3 A v0 v1 v2 v3))]
          conv => rhs; rw [wk2_2_eq_mk A (faces s hs)]
          congr 1
          rcases s with ⟨sv, hsv⟩
          match sv, hsv with
          | 0, _ => exact False.elim (hs rfl)
          | 1, _ => rfl
          | 2, _ => rfl
          | 3, _ => rfl
      | 1, _ =>
        let v0 := (faces ⟨0, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v2 := (faces ⟨2, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v3 := (faces ⟨3, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v1 := A.sub (A.sub (A.add v0 v2) v3) z0
        refine ⟨mkWK2_3 A v0 v1 v2 v3, ?_, ?_⟩
        · rw [k3_3_eq_mk A ((decalageW A).app 3 (mkWK2_3 A v0 v1 v2 v3))]
          conv => rhs; rw [k3_3_eq_mk A z]
          congr 1
          simp only [decalageW, cochain2Coboundary, mkWK2_3, v1, AbGrp.sub, and_self, ↓reduceIte,
            Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff]
          rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg,
            ← A.add_assoc v0, ← A.add_assoc v0, A.add_comm (A.neg v0) (A.neg v2),
            ← A.add_assoc v0 (A.neg v2), A.add_comm v0 (A.neg v2), A.add_assoc (A.neg v2) v0,
            A.add_neg, ab_add_zero, A.add_assoc (A.neg v2) v3, A.add_assoc (A.neg v2),
            A.add_comm (A.add v3 z0) v2, ← A.add_assoc (A.neg v2) v2,
            A.add_comm (A.neg v2) v2, A.add_neg, A.zero_add,
            A.add_comm v3 z0, A.add_assoc, A.add_neg, ab_add_zero]
        · intro s hs
          rw [wk2_2_eq_mk A ((WK2 A).map (SimpMap.face s) (mkWK2_3 A v0 v1 v2 v3))]
          conv => rhs; rw [wk2_2_eq_mk A (faces s hs)]
          congr 1
          rcases s with ⟨sv, hsv⟩
          match sv, hsv with
          | 0, _ => rfl
          | 1, _ => exact False.elim (hs rfl)
          | 2, _ => rfl
          | 3, _ => rfl
      | 2, _ =>
        let v0 := (faces ⟨0, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v1 := (faces ⟨1, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v3 := (faces ⟨3, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v2 := A.add (A.sub v1 v0) (A.add v3 z0)
        refine ⟨mkWK2_3 A v0 v1 v2 v3, ?_, ?_⟩
        · rw [k3_3_eq_mk A ((decalageW A).app 3 (mkWK2_3 A v0 v1 v2 v3))]
          conv => rhs; rw [k3_3_eq_mk A z]
          congr 1
          simp only [decalageW, cochain2Coboundary, mkWK2_3, v2, AbGrp.sub, and_self, ↓reduceIte,
            Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff]
          rw [← A.add_assoc (A.add v0 (A.neg v1)) (A.add v1 (A.neg v0)),
            A.add_assoc v0 (A.neg v1), ← A.add_assoc (A.neg v1) v1,
            A.add_comm (A.neg v1) v1, A.add_neg, A.zero_add, A.add_neg, A.zero_add,
            A.add_comm v3 z0, A.add_assoc, A.add_neg, ab_add_zero]
        · intro s hs
          rw [wk2_2_eq_mk A ((WK2 A).map (SimpMap.face s) (mkWK2_3 A v0 v1 v2 v3))]
          conv => rhs; rw [wk2_2_eq_mk A (faces s hs)]
          congr 1
          rcases s with ⟨sv, hsv⟩
          match sv, hsv with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => exact False.elim (hs rfl)
          | 3, _ => rfl
      | 3, _ =>
        let v0 := (faces ⟨0, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v1 := (faces ⟨1, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v2 := (faces ⟨2, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).val
          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        let v3 := A.sub (A.add (A.sub v0 v1) v2) z0
        refine ⟨mkWK2_3 A v0 v1 v2 v3, ?_, ?_⟩
        · rw [k3_3_eq_mk A ((decalageW A).app 3 (mkWK2_3 A v0 v1 v2 v3))]
          conv => rhs; rw [k3_3_eq_mk A z]
          congr 1
          simp only [decalageW, cochain2Coboundary, mkWK2_3, v3, AbGrp.sub, and_self, ↓reduceIte,
            Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff]
          rw [ab_neg_add, ab_neg_neg, ← A.add_assoc, A.add_neg, A.zero_add]
        · intro s hs
          rw [wk2_2_eq_mk A ((WK2 A).map (SimpMap.face s) (mkWK2_3 A v0 v1 v2 v3))]
          conv => rhs; rw [wk2_2_eq_mk A (faces s hs)]
          congr 1
          rcases s with ⟨sv, hsv⟩
          match sv, hsv with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
          | 3, _ => exact False.elim (hs rfl)
    | m + 2 =>
      -- Dimensions `n = m + 4 ≥ 4`: unique filler via `pickAvoid4` and horn compatibility
      have hcompat_pair :
          ∀ (s t : Fin (m + 5)) (hs : s ≠ r) (ht : t ≠ r)
            (i j k : Fin (m + 5)) (hij : i ≤ j) (hjk : j ≤ k)
            (hsi : i ≠ s) (hsj : j ≠ s) (hsk : k ≠ s)
            (hti : i ≠ t) (htj : j ≠ t) (htk : k ≠ t),
            (faces s hs).val (unface s i hsi) (unface s j hsj) (unface s k hsk)
              (unface_mono s i j hsi hsj hij) (unface_mono s j k hsj hsk hjk) =
            (faces t ht).val (unface t i hti) (unface t j htj) (unface t k htk)
              (unface_mono t i j hti htj hij) (unface_mono t j k htj htk hjk) := by
        have hlt_case :
            ∀ (s t : Fin (m + 5)) (hs : s ≠ r) (ht : t ≠ r) (hst : s.val < t.val)
              (i j k : Fin (m + 5)) (hij : i ≤ j) (hjk : j ≤ k)
              (hsi : i ≠ s) (hsj : j ≠ s) (hsk : k ≠ s)
              (hti : i ≠ t) (htj : j ≠ t) (htk : k ≠ t),
              (faces t ht).val (unface t i hti) (unface t j htj) (unface t k htk)
                (unface_mono t i j hti htj hij) (unface_mono t j k htj htk hjk) =
              (faces s hs).val (unface s i hsi) (unface s j hsj) (unface s k hsk)
                (unface_mono s i j hsi hsj hij) (unface_mono s j k hsj hsk hjk) := by
          intro s t hs ht hst i j k hij hjk hsi hsj hsk hti htj htk
          let s' : Fin (m + 4) := ⟨s.val, Nat.lt_of_lt_of_le hst (Nat.le_of_lt_succ t.isLt)⟩
          let t' : Fin (m + 4) := ⟨t.val - 1, Nat.sub_lt_right_of_lt_add
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le s.val) hst)) t.isLt⟩
          have hsi' : unface t i hti ≠ s' := by
            intro heq
            have h1 := congrArg (SimpMap.face (m := m + 3) t).fn heq
            rw [face_unface] at h1
            have h2 : (SimpMap.face (m := m + 3) t).fn s' = s := by
              dsimp only [SimpMap.face, s']
              simp only [hst, ↓reduceDIte]
            exact hsi (h1.trans h2)
          have hsj' : unface t j htj ≠ s' := by
            intro heq
            have h1 := congrArg (SimpMap.face (m := m + 3) t).fn heq
            rw [face_unface] at h1
            have h2 : (SimpMap.face (m := m + 3) t).fn s' = s := by
              dsimp only [SimpMap.face, s']
              simp only [hst, ↓reduceDIte]
            exact hsj (h1.trans h2)
          have hsk' : unface t k htk ≠ s' := by
            intro heq
            have h1 := congrArg (SimpMap.face (m := m + 3) t).fn heq
            rw [face_unface] at h1
            have h2 : (SimpMap.face (m := m + 3) t).fn s' = s := by
              dsimp only [SimpMap.face, s']
              simp only [hst, ↓reduceDIte]
            exact hsk (h1.trans h2)
          let i0 := unface s' (unface t i hti) hsi'
          let j0 := unface s' (unface t j htj) hsj'
          let k0 := unface s' (unface t k htk) hsk'
          have hi0j0 : i0 ≤ j0 := unface_mono s' _ _ hsi' hsj' (unface_mono t i j hti htj hij)
          have hj0k0 : j0 ≤ k0 := unface_mono s' _ _ hsj' hsk' (unface_mono t j k htj htk hjk)
          have hcc := hcompat s t hs ht hst
          have hval := congrArg (fun β => β.val i0 j0 k0 hi0j0 hj0k0) hcc
          dsimp only [WK2] at hval
          have hf1 : (SimpMap.face s').fn i0 = unface t i hti := face_unface s' _ hsi'
          have hf2 : (SimpMap.face s').fn j0 = unface t j htj := face_unface s' _ hsj'
          have hf3 : (SimpMap.face s').fn k0 = unface t k htk := face_unface s' _ hsk'
          have hfc := face_comp_face s t hst
          have hcomp_i : (SimpMap.face (m := m + 3) s).fn ((SimpMap.face t').fn i0) = i := by
            have h1 := congrArg (fun φ => φ.fn i0) hfc.symm
            dsimp only [SimpMap.comp] at h1
            rw [h1, hf1, face_unface]
          have hcomp_j : (SimpMap.face (m := m + 3) s).fn ((SimpMap.face t').fn j0) = j := by
            have h1 := congrArg (fun φ => φ.fn j0) hfc.symm
            dsimp only [SimpMap.comp] at h1
            rw [h1, hf2, face_unface]
          have hcomp_k : (SimpMap.face (m := m + 3) s).fn ((SimpMap.face t').fn k0) = k := by
            have h1 := congrArg (fun φ => φ.fn k0) hfc.symm
            dsimp only [SimpMap.comp] at h1
            rw [h1, hf3, face_unface]
          have hu1 : (SimpMap.face t').fn i0 = unface s i hsi :=
            face_inj s (hcomp_i.trans (face_unface s i hsi).symm)
          have hu2 : (SimpMap.face t').fn j0 = unface s j hsj :=
            face_inj s (hcomp_j.trans (face_unface s j hsj).symm)
          have hu3 : (SimpMap.face t').fn k0 = unface s k hsk :=
            face_inj s (hcomp_k.trans (face_unface s k hsk).symm)
          have hL :
              (faces t ht).val (unface t i hti) (unface t j htj) (unface t k htk)
                (unface_mono t i j hti htj hij) (unface_mono t j k htj htk hjk) =
              (faces t ht).val ((SimpMap.face s').fn i0) ((SimpMap.face s').fn j0)
                ((SimpMap.face s').fn k0) ((SimpMap.face s').mono hi0j0) ((SimpMap.face s').mono hj0k0) :=
            normCochain2_val_congr (faces t ht) hf1.symm hf2.symm hf3.symm
          have hR :
              (faces s hs).val ((SimpMap.face t').fn i0) ((SimpMap.face t').fn j0)
                ((SimpMap.face t').fn k0) ((SimpMap.face t').mono hi0j0) ((SimpMap.face t').mono hj0k0) =
              (faces s hs).val (unface s i hsi) (unface s j hsj) (unface s k hsk)
                (unface_mono s i j hsi hsj hij) (unface_mono s j k hsj hsk hjk) :=
            normCochain2_val_congr (faces s hs) hu1 hu2 hu3
          exact hL.trans (hval.trans hR)
        intro s t hs ht i j k hij hjk hsi hsj hsk hti htj htk
        rcases Nat.lt_trichotomy s.val t.val with hlt | heq | hgt
        · exact (hlt_case s t hs ht hlt i j k hij hjk hsi hsj hsk hti htj htk).symm
        · have hst : s = t := Fin.ext heq
          subst hst
          rfl
        · exact hlt_case t s ht hs hgt i j k hij hjk hti htj htk hsi hsj hsk
      let β : NormCochain2Simplex A (m + 4) :=
        { val := fun i j k hij hjk =>
            let p := pickAvoid4 r i j k
            (faces p.1 p.2.1).val
              (unface p.1 i p.2.2.1.symm)
              (unface p.1 j p.2.2.2.1.symm)
              (unface p.1 k p.2.2.2.2.symm)
              (unface_mono p.1 i j p.2.2.1.symm p.2.2.2.1.symm hij)
              (unface_mono p.1 j k p.2.2.2.1.symm p.2.2.2.2.symm hjk)
          zero_left := fun i k hik => by
            dsimp only
            let p := pickAvoid4 r i i k
            exact (normCochain2_val_congr (faces p.1 p.2.1) rfl rfl rfl).trans
              ((faces p.1 p.2.1).zero_left (unface p.1 i p.2.2.1.symm) (unface p.1 k p.2.2.2.2.symm)
                (unface_mono p.1 i k p.2.2.1.symm p.2.2.2.2.symm hik))
          zero_right := fun i j hij => by
            dsimp only
            let p := pickAvoid4 r i j j
            exact (normCochain2_val_congr (faces p.1 p.2.1) rfl rfl rfl).trans
              ((faces p.1 p.2.1).zero_right (unface p.1 i p.2.2.1.symm) (unface p.1 j p.2.2.2.1.symm)
                (unface_mono p.1 i j p.2.2.1.symm p.2.2.2.1.symm hij)) }
      have hfaces : ∀ (s : Fin (m + 5)) (hs : s ≠ r),
          (WK2 A).map (SimpMap.face (m := m + 3) s) β = faces s hs := by
        intro s hs
        apply NormCochain2Simplex.ext
        intro i j k hij hjk
        dsimp only [WK2, β]
        have hsi : (SimpMap.face s).fn i ≠ s := face_ne_self s i
        have hsj : (SimpMap.face s).fn j ≠ s := face_ne_self s j
        have hsk : (SimpMap.face s).fn k ≠ s := face_ne_self s k
        let p := pickAvoid4 r ((SimpMap.face s).fn i) ((SimpMap.face s).fn j) ((SimpMap.face s).fn k)
        rw [hcompat_pair p.1 s p.2.1 hs _ _ _ ((SimpMap.face s).mono hij) ((SimpMap.face s).mono hjk) p.2.2.1.symm p.2.2.2.1.symm p.2.2.2.2.symm hsi hsj hsk]
        have hu1 : unface s ((SimpMap.face s).fn i) hsi = i := unface_face s i hsi
        have hu2 : unface s ((SimpMap.face s).fn j) hsj = j := unface_face s j hsj
        have hu3 : unface s ((SimpMap.face s).fn k) hsk = k := unface_face s k hsk
        exact normCochain2_val_congr (faces s hs) hu1 hu2 hu3
      refine ⟨β, ?_, hfaces⟩
      -- Show `decalageW A β = z`
      have hface_z : ∀ (t : Fin (m + 5)) (ht : t ≠ r)
          (i j k l : Fin (m + 5)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
          (hti : i ≠ t) (htj : j ≠ t) (htk : k ≠ t) (htl : l ≠ t),
          ((decalageW A).app (m + 4) β).val i j k l hij hjk hkl = z.val i j k l hij hjk hkl := by
        intro t ht i j k l hij hjk hkl hti htj htk htl
        have hdz : (decalageW A).app (m + 3) ((WK2 A).map (SimpMap.face t) β) =
            (K3 A).map (SimpMap.face t) z := by
          rw [hfaces t ht, hz t ht]
        rw [(decalageW A).nat (SimpMap.face t) β] at hdz
        have hval := congrArg (fun w => w.val (unface t i hti) (unface t j htj) (unface t k htk)
          (unface t l htl) (unface_mono t i j hti htj hij) (unface_mono t j k htj htk hjk)
          (unface_mono t k l htk htl hkl)) hdz
        dsimp only [K3] at hval
        have hf1 := face_unface t i hti
        have hf2 := face_unface t j htj
        have hf3 := face_unface t k htk
        have hf4 := face_unface t l htl
        have hL :
            ((decalageW A).app (m + 4) β).val i j k l hij hjk hkl =
            ((decalageW A).app (m + 4) β).val ((SimpMap.face t).fn (unface t i hti))
              ((SimpMap.face t).fn (unface t j htj)) ((SimpMap.face t).fn (unface t k htk))
              ((SimpMap.face t).fn (unface t l htl))
              ((SimpMap.face t).mono (unface_mono t i j hti htj hij))
              ((SimpMap.face t).mono (unface_mono t j k htj htk hjk))
              ((SimpMap.face t).mono (unface_mono t k l htk htl hkl)) :=
          k3_val_congr ((decalageW A).app (m + 4) β) hf1.symm hf2.symm hf3.symm hf4.symm
        have hR :
            z.val ((SimpMap.face t).fn (unface t i hti))
              ((SimpMap.face t).fn (unface t j htj)) ((SimpMap.face t).fn (unface t k htk))
              ((SimpMap.face t).fn (unface t l htl))
              ((SimpMap.face t).mono (unface_mono t i j hti htj hij))
              ((SimpMap.face t).mono (unface_mono t j k htj htk hjk))
              ((SimpMap.face t).mono (unface_mono t k l htk htl hkl)) =
            z.val i j k l hij hjk hkl :=
          k3_val_congr z hf1 hf2 hf3 hf4
        exact hL.trans (hval.trans hR)
      apply K3Simplex.ext
      intro i j k l hij hjk hkl
      cases m with
      | succ m' =>
        -- `n = m' + 5 ≥ 5`, so `pickAvoid5` always finds `t ≠ r, i, j, k, l`!
        let p := pickAvoid5 r i j k l
        exact hface_z p.1 p.2.1 i j k l hij hjk hkl
          p.2.2.1.symm p.2.2.2.1.symm p.2.2.2.2.1.symm p.2.2.2.2.2.symm
      | zero =>
        -- `n = 4`: if any of `i, j, k, l` repeats, both are `0`; if distinct, `{i, j, k, l}` omits
        -- a unique `u : Fin 5`. If `u ≠ r`, use `hface_z`; if `u = r`, use 3-cocycle on `(0,1,2,3,4)`!
        rcases Decidable.em (i = j) with rfl | hij_ne
        · rw [((decalageW A).app 4 β).zero_01, z.zero_01]
        · rcases Decidable.em (j = k) with rfl | hjk_ne
          · rw [((decalageW A).app 4 β).zero_12, z.zero_12]
          · rcases Decidable.em (k = l) with rfl | hkl_ne
            · rw [((decalageW A).app 4 β).zero_23, z.zero_23]
            · -- Strictly increasing `i < j < k < l` in `Fin 5`: must be one of the 5 faces of `(0,1,2,3,4)`!
              have hc_w := ((decalageW A).app 4 β).cocycle
                ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩
                (by decide) (by decide) (by decide) (by decide)
              have hc_z := z.cocycle
                ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩
                (by decide) (by decide) (by decide) (by decide)
              have h5 := ab_cancel_5_eq A hc_w hc_z
              rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
              rcases k with ⟨kv, hkv⟩; rcases l with ⟨lv, hlv⟩
              have hstrict : iv < jv ∧ jv < kv ∧ kv < lv :=
                ⟨Nat.lt_of_le_of_ne hij (fun h => hij_ne (Fin.ext h)),
                 Nat.lt_of_le_of_ne hjk (fun h => hjk_ne (Fin.ext h)),
                 Nat.lt_of_le_of_ne hkl (fun h => hkl_ne (Fin.ext h))⟩
              have h5cases :
                  (iv = 1 ∧ jv = 2 ∧ kv = 3 ∧ lv = 4) ∨
                  (iv = 0 ∧ jv = 2 ∧ kv = 3 ∧ lv = 4) ∨
                  (iv = 0 ∧ jv = 1 ∧ kv = 3 ∧ lv = 4) ∨
                  (iv = 0 ∧ jv = 1 ∧ kv = 2 ∧ lv = 4) ∨
                  (iv = 0 ∧ jv = 1 ∧ kv = 2 ∧ lv = 3) := by omega
              rcases h5cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
              · rcases Decidable.em (r = ⟨0, by decide⟩) with rfl | hr0
                · exact h5.1 ⟨hface_z ⟨1, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                              hface_z ⟨2, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                              hface_z ⟨3, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                              hface_z ⟨4, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩
                · exact hface_z ⟨0, by decide⟩ (Ne.symm hr0) _ _ _ _ _ _ _
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              · rcases Decidable.em (r = ⟨1, by decide⟩) with rfl | hr1
                · exact h5.2.1 ⟨hface_z ⟨0, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                hface_z ⟨2, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                hface_z ⟨3, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                hface_z ⟨4, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩
                · exact hface_z ⟨1, by decide⟩ (Ne.symm hr1) _ _ _ _ _ _ _
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              · rcases Decidable.em (r = ⟨2, by decide⟩) with rfl | hr2
                · exact h5.2.2.1 ⟨hface_z ⟨0, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                  hface_z ⟨1, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                  hface_z ⟨3, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                  hface_z ⟨4, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩
                · exact hface_z ⟨2, by decide⟩ (Ne.symm hr2) _ _ _ _ _ _ _
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              · rcases Decidable.em (r = ⟨3, by decide⟩) with rfl | hr3
                · exact h5.2.2.2.1 ⟨hface_z ⟨0, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                    hface_z ⟨1, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                    hface_z ⟨2, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                    hface_z ⟨4, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩
                · exact hface_z ⟨3, by decide⟩ (Ne.symm hr3) _ _ _ _ _ _ _
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              · rcases Decidable.em (r = ⟨4, by decide⟩) with rfl | hr4
                · exact h5.2.2.2.2 ⟨hface_z ⟨0, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                    hface_z ⟨1, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                    hface_z ⟨2, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
                                    hface_z ⟨3, by decide⟩ (by decide) _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩
                · exact hface_z ⟨4, by decide⟩ (Ne.symm hr4) _ _ _ _ _ _ _
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)

private def wk2Contractible (A : AbGrp.{u}) :
    SimpHomotopyEquiv (WK2 A) (constSimpSet PUnit.{u + 1}) where
  toFun := toPoint (WK2 A)
  invFun :=
    { app := fun n _ => zeroWK2 A n
      nat := fun _ _ => rfl }
  leftHomotopy :=
    { hom :=
        { app := fun n pair =>
            { val := fun i j k hij hjk =>
                if (pair.2.fn i).val = 0 then A.zero else pair.1.val i j k hij hjk
              zero_left := fun i k hik => by
                split
                · rfl
                · exact pair.1.zero_left i k hik
              zero_right := fun i j hij => by
                split
                · rfl
                · exact pair.1.zero_right i j hij }
          nat := fun _ _ => rfl }
      at0 := fun _ _ => rfl
      at1 := fun _ _ => rfl }
  rightHomotopy :=
    { hom :=
        { app := fun _ _ => PUnit.unit
          nat := fun _ _ => rfl }
      at0 := fun _ _ => rfl
      at1 := fun _ _ => rfl }

private theorem doldKanAndUniversalBundle_proof : DoldKanAndUniversalBundleTheorem.{u} := by
  intro A
  refine ⟨?_, ?_, ?_, ?_, ⟨wk2Contractible A⟩, ?_, decalageW_isKanFibration A⟩
  · -- K2 A 0 ≃ PUnit
    refine ⟨{
      toFun := fun _ => PUnit.unit
      invFun := fun _ => zeroK2 A 0
      left_inv := fun c => by
        apply K2Simplex.ext
        apply NormCochain2Simplex.ext
        intro i j k hij hjk
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hi0; subst hj0
        exact (c.zero_left _ _ _).symm
      right_inv := fun _ => rfl }⟩
  · -- K2 A 1 ≃ PUnit
    refine ⟨{
      toFun := fun _ => PUnit.unit
      invFun := fun _ => zeroK2 A 1
      left_inv := fun c => by
        apply K2Simplex.ext
        apply NormCochain2Simplex.ext
        intro i j k hij hjk
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
        match i, j, k with
        | 0, 0, _ | 1, 1, _ => exact (c.zero_left _ _ _).symm
        | 0, 1, 1 => exact (c.zero_right _ _ _).symm
        | 0, 1, 0 | 1, 0, _ => exfalso; (try simp only [Fin.le_def] at *); omega
        | _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
        | _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
        | _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)
      right_inv := fun _ => rfl }⟩
  · -- K2 A 2 ≃ A and K2 A 3 ≃ A³ with exact Dold-Kan faces
    let e2 : (K2 A).obj 2 ≃ A.Carrier :=
      { toFun := fun x => x.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        invFun := mkK2_2 A
        left_inv := fun x => K2Simplex.ext (wk2_2_eq_mk A x.toNormCochain2Simplex).symm
        right_inv := fun _ => rfl }
    let e3 : (K2 A).obj 3 ≃ A.Carrier × A.Carrier × A.Carrier :=
      { toFun := fun x =>
          (x.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide),
           A.sub (x.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide))
                 (x.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)),
           x.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide))
        invFun := fun t => mkK2_3 A t.1 t.2.1 t.2.2
        left_inv := fun x => by
          apply K2Simplex.ext
          dsimp only [mkK2_3]
          have h1 := ab_add_sub_cancel A
            (x.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide))
            (x.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide))
          have h2 :
              A.add (A.sub (x.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide))
                           (x.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)))
                    (x.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) =
              x.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) := by
            have hc := x.cocycle ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
              (by decide) (by decide) (by decide)
            have hsolve := ab_cancel_4 A _ _ _ _ _ hc
            rw [ab_add_zero] at hsolve
            exact hsolve.symm
          rw [h1, h2]
          exact (wk2_3_eq_mk A x.toNormCochain2Simplex).symm
        right_inv := fun t => by
          rcases t with ⟨a, b, c⟩
          simp only [mkK2_3, mkWK2_3, and_self, ↓reduceIte, Nat.zero_ne_one,
            false_and, and_false, Nat.reduceEqDiff]
          rw [ab_sub_add_cancel] }
    refine ⟨e2, e3, fun _ => rfl, fun a b c => ⟨rfl, rfl, rfl, rfl⟩⟩
  · -- WK2 A 2 ≃ A, WK2 A 3 ≃ A⁴, K3 A 3 ≃ A with exact decalage & face formulas
    let w2 : (WK2 A).obj 2 ≃ A.Carrier :=
      { toFun := fun β => β.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        invFun := mkWK2_2 A
        left_inv := fun β => (wk2_2_eq_mk A β).symm
        right_inv := fun _ => rfl }
    let w3 : (WK2 A).obj 3 ≃ A.Carrier × A.Carrier × A.Carrier × A.Carrier :=
      { toFun := fun β =>
          let d := cochain2Coboundary β ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
            (by decide) (by decide) (by decide)
          let a := A.sub (β.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)) d
          let b := A.sub (β.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)) a
          let c := β.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
          (a, b, c, d)
        invFun := fun t => mkWK2_3 A (A.add t.1 t.2.2.2) (A.add t.1 t.2.1) (A.add t.2.1 t.2.2.1) t.2.2.1
        left_inv := fun β => by
          dsimp only [cochain2Coboundary]
          let v0 := β.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
          let v1 := β.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
          let v2 := β.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
          let v3 := β.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
          let d := A.sub (A.add (A.sub v0 v1) v2) v3
          have h0 : A.add (A.sub v0 d) d = v0 := by
            rw [A.add_comm, ab_add_sub_cancel]
          have h1 : A.add (A.sub v0 d) (A.sub v1 (A.sub v0 d)) = v1 :=
            ab_add_sub_cancel A _ _
          have h2 : A.add (A.sub v1 (A.sub v0 d)) v3 = v2 := by
            have hs := ab_cancel_4 A v0 v1 v2 v3 d rfl
            rw [hs]
            dsimp only [AbGrp.sub]
            rw [ab_neg_add, ab_neg_neg, ← A.add_assoc v1 (A.neg v0) d,
              A.add_assoc (A.add v1 (A.neg v0)) d v3, A.add_comm d v3]
          rw [h0, h1, h2]
          exact (wk2_3_eq_mk A β).symm
        right_inv := fun t => by
          rcases t with ⟨a, b, c, d⟩
          simp only [mkWK2_3, cochain2Coboundary, and_self, ↓reduceIte, Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff]
          have hd : A.sub (A.add (A.sub (A.add a d) (A.add a b)) (A.add b c)) c = d := by
            dsimp only [AbGrp.sub]
            rw [ab_neg_add, A.add_assoc a d, ← A.add_assoc d (A.neg a), A.add_comm d (A.neg a),
              A.add_assoc (A.neg a), ← A.add_assoc a (A.neg a), A.add_neg, A.zero_add,
              A.add_assoc d, ← A.add_assoc (A.neg b) b, A.add_comm (A.neg b) b, A.add_neg,
              A.zero_add, A.add_assoc, A.add_neg, ab_add_zero]
          rw [hd, ab_sub_add_cancel_right, ab_sub_add_cancel] }
    let k3 : (K3 A).obj 3 ≃ A.Carrier :=
      { toFun := fun z => z.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
          (by decide) (by decide) (by decide)
        invFun := mkK3_3 A
        left_inv := fun z => (k3_3_eq_mk A z).symm
        right_inv := fun d => mkK3_3_val A d }
    refine ⟨w2, w3, k3, fun a b c d => ⟨?_, rfl, rfl, rfl, rfl⟩⟩
    change A.sub (A.add (A.sub (A.add a d) (A.add a b)) (A.add b c)) c = d
    dsimp only [AbGrp.sub]
    rw [ab_neg_add, A.add_assoc a d, ← A.add_assoc d (A.neg a), A.add_comm d (A.neg a),
      A.add_assoc (A.neg a), ← A.add_assoc a (A.neg a), A.add_neg, A.zero_add,
      A.add_assoc d, ← A.add_assoc (A.neg b) b, A.add_comm (A.neg b) b, A.add_neg,
      A.zero_add, A.add_assoc, A.add_neg, ab_add_zero]
  · -- Fiber over `0` is `K2 A`
    intro n
    refine ⟨{
      toFun := fun s =>
        { toNormCochain2Simplex := s.val
          cocycle := fun i j k l hij hjk hkl =>
            congrArg (fun z => z.val i j k l hij hjk hkl) s.property }
      invFun := fun c =>
        ⟨c.toNormCochain2Simplex, K3Simplex.ext (fun i j k l hij hjk hkl => c.cocycle i j k l hij hjk hkl)⟩
      left_inv := fun s => by cases s; rfl
      right_inv := fun c => by cases c; rfl }, fun _ => rfl⟩

/-! ### Proof of Pillar 2: `HomotopyFiberDuskinNerveTheorem` -/

private lemma homotopyFiberProj_isKanFibration {G : Grp.{u}} {A : AbGrp.{u}}
    (α : NormCocycle3Grp G A) : IsKanFibration (homotopyFiberProj α) := by
  have hW := decalageW_isKanFibration A
  constructor
  · intro r v b hvb
    rcases hW.1 r v.cochain ((cocycleMap α).app 1 b) (by
      rw [← (cocycleMap α).nat, ← hvb]
      apply K3Simplex.ext
      intro i j k l hij hjk hkl
      exact v.compat i j k l hij hjk hkl) with ⟨β, hβz, hβv⟩
    refine ⟨⟨b, β, fun i j k l hij hjk hkl =>
      congrArg (fun z => z.val i j k l hij hjk hkl) hβz⟩, rfl, ?_⟩
    exact HomotopyFiberSimplex.ext hvb.symm hβv
  · intro k r faces hcompat b hb
    rcases hW.2 k r (fun s hs => (faces s hs).cochain)
      (fun s t hs ht hst => congrArg HomotopyFiberSimplex.cochain (hcompat s t hs ht hst))
      ((cocycleMap α).app (k + 2) b)
      (fun s hs => by
        rw [← (cocycleMap α).nat, ← hb s hs]
        apply K3Simplex.ext
        intro i j k₀ l hij hjk hkl
        exact (faces s hs).compat i j k₀ l hij hjk hkl) with ⟨β, hβz, hβf⟩
    refine ⟨⟨b, β, fun i j k₀ l hij hjk hkl =>
      congrArg (fun z => z.val i j k₀ l hij hjk hkl) hβz⟩, rfl, ?_⟩
    intro s hs
    exact HomotopyFiberSimplex.ext (hb s hs).symm (hβf s hs)

private def constOneBG (G : Grp.{u}) (n : Nat) : BGSimplex G n where
  edge := fun _ _ _ => G.one
  edge_id := fun _ => rfl
  edge_comp := fun _ _ _ _ _ => G.one_mul G.one

private def mkBG_1 (G : Grp.{u}) (g : G.Carrier) : BGSimplex G 1 where
  edge := fun i j _ => if i.val = 0 ∧ j.val = 1 then g else G.one
  edge_id := fun i => by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 | 1 => rfl
    | _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
  edge_comp := fun i j k hij hjk => by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    match i, j, k with
    | 0, 0, 0 | 1, 1, 1 => exact G.one_mul G.one
    | 0, 0, 1 => exact G.one_mul g
    | 0, 1, 1 => exact G.mul_one g
    | 0, 1, 0 | 1, 0, _ => exfalso; (try simp only [Fin.le_def] at *); omega
    | _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
    | _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
    | _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)

private def mkBG_2 (G : Grp.{u}) (g₁ g₂ : G.Carrier) : BGSimplex G 2 where
  edge := fun i j _ =>
    if i.val = 0 ∧ j.val = 1 then g₁
    else if i.val = 1 ∧ j.val = 2 then g₂
    else if i.val = 0 ∧ j.val = 2 then G.mul g₁ g₂
    else G.one
  edge_id := fun i => by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 => rfl
    | _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
  edge_comp := fun i j k hij hjk => by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    match i, j, k with
    | 0, 0, 0 | 1, 1, 1 | 2, 2, 2 => exact G.one_mul G.one
    | 0, 0, 1 => exact G.one_mul g₁
    | 0, 0, 2 => exact G.one_mul (G.mul g₁ g₂)
    | 1, 1, 2 => exact G.one_mul g₂
    | 0, 1, 1 => exact G.mul_one g₁
    | 0, 2, 2 => exact G.mul_one (G.mul g₁ g₂)
    | 1, 2, 2 => exact G.mul_one g₂
    | 0, 1, 2 => rfl
    | 0, 1, 0 | 0, 2, 0 | 0, 2, 1 | 1, 0, _ | 1, 2, 0 | 1, 2, 1 | 2, 0, _ | 2, 1, _ =>
      exfalso; (try simp only [Fin.le_def] at *); omega
    | _ + 3, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
    | _, _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
    | _, _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hk)

private def mkBG_3 (G : Grp.{u}) (g₁ g₂ g₃ : G.Carrier) : BGSimplex G 3 where
  edge := fun i j _ =>
    if i.val = 0 ∧ j.val = 1 then g₁
    else if i.val = 1 ∧ j.val = 2 then g₂
    else if i.val = 2 ∧ j.val = 3 then g₃
    else if i.val = 0 ∧ j.val = 2 then G.mul g₁ g₂
    else if i.val = 1 ∧ j.val = 3 then G.mul g₂ g₃
    else if i.val = 0 ∧ j.val = 3 then G.mul (G.mul g₁ g₂) g₃
    else G.one
  edge_id := fun i => by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hi)
  edge_comp := fun i j k hij hjk => by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    match i, j, k with
    | 0, 0, 0 | 1, 1, 1 | 2, 2, 2 | 3, 3, 3 => exact G.one_mul G.one
    | 0, 0, 1 => exact G.one_mul g₁
    | 0, 0, 2 => exact G.one_mul (G.mul g₁ g₂)
    | 0, 0, 3 => exact G.one_mul (G.mul (G.mul g₁ g₂) g₃)
    | 1, 1, 2 => exact G.one_mul g₂
    | 1, 1, 3 => exact G.one_mul (G.mul g₂ g₃)
    | 2, 2, 3 => exact G.one_mul g₃
    | 0, 1, 1 => exact G.mul_one g₁
    | 0, 2, 2 => exact G.mul_one (G.mul g₁ g₂)
    | 0, 3, 3 => exact G.mul_one (G.mul (G.mul g₁ g₂) g₃)
    | 1, 2, 2 => exact G.mul_one g₂
    | 1, 3, 3 => exact G.mul_one (G.mul g₂ g₃)
    | 2, 3, 3 => exact G.mul_one g₃
    | 0, 1, 2 => rfl
    | 1, 2, 3 => rfl
    | 0, 2, 3 => rfl
    | 0, 1, 3 => exact (G.mul_assoc g₁ g₂ g₃).symm
    | 0, 1, 0 | 0, 2, 0 | 0, 2, 1 | 0, 3, 0 | 0, 3, 1 | 0, 3, 2
    | 1, 0, _ | 1, 2, 0 | 1, 2, 1 | 1, 3, 0 | 1, 3, 1 | 1, 3, 2
    | 2, 0, _ | 2, 1, _ | 2, 3, 0 | 2, 3, 1 | 2, 3, 2
    | 3, 0, _ | 3, 1, _ | 3, 2, _ =>
      exfalso; (try simp only [Fin.le_def] at *); omega
    | _ + 4, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hi)
    | _, _ + 4, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hj)
    | _, _, _ + 4 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hk)

private lemma bg_1_eq_mk (G : Grp.{u}) (g : BGSimplex G 1) :
    g = mkBG_1 G (g.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) := by
  apply BGSimplex.ext
  intro i j hij
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 1 => rfl
  | 0, 0 | 1, 1 => exact g.edge_id _
  | 1, 0 => exfalso; (try simp only [Fin.le_def] at *); omega
  | _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
  | _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)

private lemma bg_2_eq_mk (G : Grp.{u}) (g : BGSimplex G 2) :
    g = mkBG_2 G
      (g.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
      (g.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) := by
  apply BGSimplex.ext
  intro i j hij
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 1 | 1, 2 => rfl
  | 0, 2 => exact (g.edge_comp ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)).symm
  | 0, 0 | 1, 1 | 2, 2 => exact g.edge_id _
  | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
  | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
  | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)

private lemma bg_3_eq_mk (G : Grp.{u}) (g : BGSimplex G 3) :
    g = mkBG_3 G
      (g.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
      (g.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
      (g.edge ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)) := by
  apply BGSimplex.ext
  intro i j hij
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 1 | 1, 2 | 2, 3 => rfl
  | 0, 2 => exact (g.edge_comp ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)).symm
  | 1, 3 => exact (g.edge_comp ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)).symm
  | 0, 3 =>
    have h02 := g.edge_comp ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    have h03 := g.edge_comp ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
    exact (h03.symm.trans (congrArg (fun x => G.mul x _) h02.symm))
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact g.edge_id _
  | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => exfalso; (try simp only [Fin.le_def] at *); omega
  | _ + 4, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hi)
  | _, _ + 4 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 _) hj)

private lemma grp_mul_left_cancel (G : Grp.{u}) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc (G.inv a) a b, ← G.mul_assoc (G.inv a) a c,
      G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private lemma grp_mul_right_cancel (G : Grp.{u}) {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun t => G.mul t (G.inv c)) h
  rw [G.mul_assoc a c (G.inv c), G.mul_assoc b c (G.inv c),
      G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private lemma bg_isKanComplex (G : Grp.{u}) : IsKanComplex (BG G) := by
  constructor
  · intro r v _ _
    refine ⟨constOneBG G 1, rfl, ?_⟩
    apply BGSimplex.ext
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hi0; subst hj0
    exact (v.edge_id _).symm
  · intro k r faces hcompat _ _
    match k with
    | 0 =>
      rcases r with ⟨rv, hrv⟩
      match rv, hrv with
      | 0, _ =>
        let g01 := (faces ⟨2, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).edge
          ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        let g02 := (faces ⟨1, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).edge
          ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        refine ⟨mkBG_2 G g01 (G.mul (G.inv g01) g02), rfl, ?_⟩
        intro s hs
        rw [bg_1_eq_mk G ((BG G).map (SimpMap.face s) (mkBG_2 G g01 (G.mul (G.inv g01) g02)))]
        conv => rhs; rw [bg_1_eq_mk G (faces s hs)]
        congr 1
        rcases s with ⟨sv, hsv⟩
        match sv, hsv with
        | 0, _ => exact False.elim (hs rfl)
        | 1, _ =>
          simp only [BG, mkBG_2, SimpMap.face, and_self, ↓reduceIte, ↓reduceDIte,
            Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff,
            Nat.zero_lt_one, Nat.lt_irrefl]
          rw [← G.mul_assoc, G.mul_inv, G.one_mul]
        | 2, _ => rfl
      | 1, _ =>
        let g01 := (faces ⟨2, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).edge
          ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        let g12 := (faces ⟨0, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).edge
          ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        refine ⟨mkBG_2 G g01 g12, rfl, ?_⟩
        intro s hs
        rw [bg_1_eq_mk G ((BG G).map (SimpMap.face s) (mkBG_2 G g01 g12))]
        conv => rhs; rw [bg_1_eq_mk G (faces s hs)]
        congr 1
        rcases s with ⟨sv, hsv⟩
        match sv, hsv with
        | 0, _ => rfl
        | 1, _ => exact False.elim (hs rfl)
        | 2, _ => rfl
      | 2, _ =>
        let g12 := (faces ⟨0, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).edge
          ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        let g02 := (faces ⟨1, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)).edge
          ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        refine ⟨mkBG_2 G (G.mul g02 (G.inv g12)) g12, rfl, ?_⟩
        intro s hs
        rw [bg_1_eq_mk G ((BG G).map (SimpMap.face s) (mkBG_2 G (G.mul g02 (G.inv g12)) g12))]
        conv => rhs; rw [bg_1_eq_mk G (faces s hs)]
        congr 1
        rcases s with ⟨sv, hsv⟩
        match sv, hsv with
        | 0, _ => rfl
        | 1, _ =>
          simp only [BG, mkBG_2, SimpMap.face, and_self, ↓reduceIte, ↓reduceDIte,
            Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff,
            Nat.zero_lt_one, Nat.lt_irrefl]
          rw [G.mul_assoc, G.inv_mul, G.mul_one]
        | 2, _ => exact False.elim (hs rfl)
    | m + 1 =>
      -- Dimensions `n = m + 3 ≥ 3`: use `pickAvoid3`!
      have hcompat_edge :
          ∀ (s t : Fin (m + 4)) (hs : s ≠ r) (ht : t ≠ r)
            (i j : Fin (m + 4)) (hij : i ≤ j)
            (hsi : i ≠ s) (hsj : j ≠ s) (hti : i ≠ t) (htj : j ≠ t),
            (faces s hs).edge (unface s i hsi) (unface s j hsj) (unface_mono s i j hsi hsj hij) =
            (faces t ht).edge (unface t i hti) (unface t j htj) (unface_mono t i j hti htj hij) := by
        have hlt_case :
            ∀ (s t : Fin (m + 4)) (hs : s ≠ r) (ht : t ≠ r) (hst : s.val < t.val)
              (i j : Fin (m + 4)) (hij : i ≤ j)
              (hsi : i ≠ s) (hsj : j ≠ s) (hti : i ≠ t) (htj : j ≠ t),
              (faces t ht).edge (unface t i hti) (unface t j htj) (unface_mono t i j hti htj hij) =
              (faces s hs).edge (unface s i hsi) (unface s j hsj) (unface_mono s i j hsi hsj hij) := by
          intro s t hs ht hst i j hij hsi hsj hti htj
          let s' : Fin (m + 3) := ⟨s.val, Nat.lt_of_lt_of_le hst (Nat.le_of_lt_succ t.isLt)⟩
          let t' : Fin (m + 3) := ⟨t.val - 1, Nat.sub_lt_right_of_lt_add
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le s.val) hst)) t.isLt⟩
          have hsi' : unface t i hti ≠ s' := by
            intro heq
            have h1 := congrArg (SimpMap.face (m := m + 2) t).fn heq
            rw [face_unface] at h1
            have h2 : (SimpMap.face (m := m + 2) t).fn s' = s := by
              dsimp only [SimpMap.face, s']; simp only [hst, ↓reduceDIte]
            exact hsi (h1.trans h2)
          have hsj' : unface t j htj ≠ s' := by
            intro heq
            have h1 := congrArg (SimpMap.face (m := m + 2) t).fn heq
            rw [face_unface] at h1
            have h2 : (SimpMap.face (m := m + 2) t).fn s' = s := by
              dsimp only [SimpMap.face, s']; simp only [hst, ↓reduceDIte]
            exact hsj (h1.trans h2)
          let i0 := unface s' (unface t i hti) hsi'
          let j0 := unface s' (unface t j htj) hsj'
          have hi0j0 : i0 ≤ j0 := unface_mono s' _ _ hsi' hsj' (unface_mono t i j hti htj hij)
          have hval := congrArg (fun g => g.edge i0 j0 hi0j0) (hcompat s t hs ht hst)
          dsimp only [BG] at hval
          have hf1 := face_unface s' (unface t i hti) hsi'
          have hf2 := face_unface s' (unface t j htj) hsj'
          have hfc := face_comp_face s t hst
          have hcomp_i : (SimpMap.face (m := m + 2) s).fn ((SimpMap.face t').fn i0) = i := by
            have h1 := congrArg (fun φ => φ.fn i0) hfc.symm
            dsimp only [SimpMap.comp] at h1
            rw [h1, hf1, face_unface]
          have hcomp_j : (SimpMap.face (m := m + 2) s).fn ((SimpMap.face t').fn j0) = j := by
            have h1 := congrArg (fun φ => φ.fn j0) hfc.symm
            dsimp only [SimpMap.comp] at h1
            rw [h1, hf2, face_unface]
          have hu1 : (SimpMap.face t').fn i0 = unface s i hsi :=
            face_inj s (hcomp_i.trans (face_unface s i hsi).symm)
          have hu2 : (SimpMap.face t').fn j0 = unface s j hsj :=
            face_inj s (hcomp_j.trans (face_unface s j hsj).symm)
          have edge_congr : ∀ {n : Nat} (g : BGSimplex G n) {a1 a2 b1 b2 : Fin (n + 1)}
              {h1 : a1 ≤ b1} {h2 : a2 ≤ b2}, a1 = a2 → b1 = b2 → g.edge a1 b1 h1 = g.edge a2 b2 h2 := by
            rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
          have hL :
              (faces t ht).edge (unface t i hti) (unface t j htj) (unface_mono t i j hti htj hij) =
              (faces t ht).edge ((SimpMap.face s').fn i0) ((SimpMap.face s').fn j0)
                ((SimpMap.face s').mono hi0j0) :=
            edge_congr (faces t ht) hf1.symm hf2.symm
          have hR :
              (faces s hs).edge ((SimpMap.face t').fn i0) ((SimpMap.face t').fn j0)
                ((SimpMap.face t').mono hi0j0) =
              (faces s hs).edge (unface s i hsi) (unface s j hsj) (unface_mono s i j hsi hsj hij) :=
            edge_congr (faces s hs) hu1 hu2
          exact hL.trans (hval.trans hR)
        intro s t hs ht i j hij hsi hsj hti htj
        rcases Nat.lt_trichotomy s.val t.val with hlt | heq | hgt
        · exact (hlt_case s t hs ht hlt i j hij hsi hsj hti htj).symm
        · have hst : s = t := Fin.ext heq; subst hst; rfl
        · exact hlt_case t s ht hs hgt i j hij hti htj hsi hsj
      let g : BGSimplex G (m + 3) :=
        { edge := fun i j hij =>
            let p := pickAvoid3 r i j
            (faces p.1 p.2.1).edge (unface p.1 i p.2.2.1.symm) (unface p.1 j p.2.2.2.symm)
              (unface_mono p.1 i j p.2.2.1.symm p.2.2.2.symm hij)
          edge_id := fun i => by
            dsimp only
            exact (faces (pickAvoid3 r i i).1 (pickAvoid3 r i i).2.1).edge_id _
          edge_comp := fun i j k hij hjk => by
            -- If `i = j` or `j = k`, trivial; otherwise for `n = m + 3 ≥ 3`,
            -- if `m = 0` (`n = 3`) and `i, j, k` are 3 distinct elements, then either `r ∉ {i, j, k}`
            -- or `r ∈ {i, j, k}`; even simpler: for `n ≥ 4`, `pickAvoid4` finds `s ≠ r, i, j, k`!
            -- Wait: for `n = 3`, `i < j < k` in `Fin 4` means `{i, j, k}` omits a unique `u : Fin 4`!
            -- If `u ≠ r`, use face `u`. If `u = r`, we prove `g(0,1)*g(1,2) = g(0,2)` via the
            -- 4th vertex `r` and the other 3 faces!
            rcases Decidable.em (i = j) with rfl | hij_ne
            · dsimp only
              rw [(faces (pickAvoid3 r i i).1 (pickAvoid3 r i i).2.1).edge_id, G.one_mul]
            · rcases Decidable.em (j = k) with rfl | hjk_ne
              · dsimp only
                rw [(faces (pickAvoid3 r j j).1 (pickAvoid3 r j j).2.1).edge_id, G.mul_one]
              · cases m with
                | succ m' =>
                  let p := pickAvoid4 r i j k
                  dsimp only
                  rw [hcompat_edge _ p.1 _ p.2.1 i j hij _ _ p.2.2.1.symm p.2.2.2.1.symm,
                      hcompat_edge _ p.1 _ p.2.1 j k hjk _ _ p.2.2.2.1.symm p.2.2.2.2.symm,
                      hcompat_edge _ p.1 _ p.2.1 i k (Nat.le_trans hij hjk) _ _ p.2.2.1.symm p.2.2.2.2.symm]
                  exact (faces p.1 p.2.1).edge_comp _ _ _ _ _
                | zero =>
                  -- `n = 3`: strictly increasing `i < j < k` in `Fin 4`
                  have hface_tri : ∀ (u : Fin 4) (hu : u ≠ r)
                      (a b c : Fin 4) (hab : a ≤ b) (hbc : b ≤ c)
                      (hua : a ≠ u) (hub : b ≠ u) (huc : c ≠ u),
                      G.mul ((faces (pickAvoid3 r a b).1 (pickAvoid3 r a b).2.1).edge
                              (unface (pickAvoid3 r a b).1 a (pickAvoid3 r a b).2.2.1.symm)
                              (unface (pickAvoid3 r a b).1 b (pickAvoid3 r a b).2.2.2.symm)
                              (unface_mono _ a b _ _ hab))
                            ((faces (pickAvoid3 r b c).1 (pickAvoid3 r b c).2.1).edge
                              (unface (pickAvoid3 r b c).1 b (pickAvoid3 r b c).2.2.1.symm)
                              (unface (pickAvoid3 r b c).1 c (pickAvoid3 r b c).2.2.2.symm)
                              (unface_mono _ b c _ _ hbc)) =
                      (faces (pickAvoid3 r a c).1 (pickAvoid3 r a c).2.1).edge
                        (unface (pickAvoid3 r a c).1 a (pickAvoid3 r a c).2.2.1.symm)
                        (unface (pickAvoid3 r a c).1 c (pickAvoid3 r a c).2.2.2.symm)
                        (unface_mono _ a c _ _ (Nat.le_trans hab hbc)) := by
                    intro u hu a b c hab hbc hua hub huc
                    rw [hcompat_edge _ u _ hu a b hab _ _ hua hub,
                        hcompat_edge _ u _ hu b c hbc _ _ hub huc,
                        hcompat_edge _ u _ hu a c (Nat.le_trans hab hbc) _ _ hua huc]
                    exact (faces u hu).edge_comp _ _ _ _ _
                  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
                  have hst : iv < jv ∧ jv < kv :=
                    ⟨Nat.lt_of_le_of_ne hij (fun h => hij_ne (Fin.ext h)),
                     Nat.lt_of_le_of_ne hjk (fun h => hjk_ne (Fin.ext h))⟩
                  have h4cases :
                      (iv = 1 ∧ jv = 2 ∧ kv = 3) ∨
                      (iv = 0 ∧ jv = 2 ∧ kv = 3) ∨
                      (iv = 0 ∧ jv = 1 ∧ kv = 3) ∨
                      (iv = 0 ∧ jv = 1 ∧ kv = 2) := by omega
                  rcases h4cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                  · rcases Decidable.em (r = ⟨0, by decide⟩) with rfl | hr0
                    · have h012 := hface_tri ⟨3, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      have h023 := hface_tri ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      have h013 := hface_tri ⟨2, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      rw [← h012, G.mul_assoc] at h023
                      have hEq := h023.trans h013.symm
                      dsimp only
                      exact grp_mul_left_cancel G hEq
                    · exact hface_tri ⟨0, by decide⟩ (Ne.symm hr0) _ _ _ hij hjk
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                  · rcases Decidable.em (r = ⟨1, by decide⟩) with rfl | hr1
                    · have h012 := hface_tri ⟨3, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      have h123 := hface_tri ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      have h013 := hface_tri ⟨2, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      dsimp only
                      rw [← h012, G.mul_assoc, h123, h013]
                    · exact hface_tri ⟨1, by decide⟩ (Ne.symm hr1) _ _ _ hij hjk
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                  · rcases Decidable.em (r = ⟨2, by decide⟩) with rfl | hr2
                    · have h012 := hface_tri ⟨3, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      have h123 := hface_tri ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      have h023 := hface_tri ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      dsimp only
                      rw [← h123, ← G.mul_assoc, h012, h023]
                    · exact hface_tri ⟨2, by decide⟩ (Ne.symm hr2) _ _ _ hij hjk
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                  · rcases Decidable.em (r = ⟨3, by decide⟩) with rfl | hr3
                    · have h123 := hface_tri ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      have h023 := hface_tri ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      have h013 := hface_tri ⟨2, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
                      rw [← h123, ← G.mul_assoc] at h013
                      have hEq := h013.trans h023.symm
                      dsimp only
                      exact grp_mul_right_cancel G hEq
                    · exact hface_tri ⟨3, by decide⟩ (Ne.symm hr3) _ _ _ hij hjk
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) }
      refine ⟨g, rfl, ?_⟩
      intro s hs
      apply BGSimplex.ext
      intro i j hij
      dsimp only [BG, g]
      have hsi := face_ne_self s i
      have hsj := face_ne_self s j
      let p := pickAvoid3 r ((SimpMap.face s).fn i) ((SimpMap.face s).fn j)
      rw [hcompat_edge p.1 s p.2.1 hs _ _ ((SimpMap.face s).mono hij) p.2.2.1.symm p.2.2.2.symm hsi hsj]
      have hu1 := unface_face s i hsi
      have hu2 := unface_face s j hsj
      exact bg_edge_congr (faces s hs) hu1 hu2

private lemma kanFibration_comp_isKanComplex {E B : SimpSet.{u}} {p : SimpHom E B}
    (hp : IsKanFibration p) (hB : IsKanComplex B) : IsKanComplex E := by
  constructor
  · intro r v _ _
    rcases hB.1 r (p.app 0 v) PUnit.unit rfl with ⟨b, _, hbv⟩
    rcases hp.1 r v b hbv.symm with ⟨e, _, hev⟩
    exact ⟨e, rfl, hev⟩
  · intro k r faces hcompat _ _
    rcases hB.2 k r (fun s hs => p.app (k + 1) (faces s hs))
      (fun s t hs ht hst => by
        rw [← p.nat, ← p.nat, hcompat s t hs ht hst])
      PUnit.unit (fun _ _ => rfl) with ⟨b, _, hbf⟩
    rcases hp.2 k r faces hcompat b (fun s hs => (hbf s hs).symm) with ⟨e, _, hef⟩
    exact ⟨e, rfl, hef⟩

private def mkFiber2 {G : Grp.{u}} {A : AbGrp.{u}} (α : NormCocycle3Grp G A)
    (g₁ g₂ : G.Carrier) (a : A.Carrier) : HomotopyFiberSimplex α 2 where
  base := mkBG_2 G g₁ g₂
  cochain := mkWK2_2 A a
  compat := fun i j k l hij hjk hkl => by
    have h1 := (mkK2_2 A a).cocycle i j k l hij hjk hkl
    have h2 : ((cocycleMap α).app 2 (mkBG_2 G g₁ g₂)).val i j k l hij hjk hkl = A.zero := by
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
      match i, j, k, l with
      | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ => exact ((cocycleMap α).app 2 _).zero_01 _ _ _ hjk hkl
      | 0, 1, 1, _ | 0, 2, 2, _ | 1, 2, 2, _ => exact ((cocycleMap α).app 2 _).zero_12 _ _ _ hij hkl
      | 0, 1, 2, 2 => exact ((cocycleMap α).app 2 _).zero_23 _ _ _ hij hjk
      | 0, 1, 0, _ | 0, 2, 0, _ | 0, 2, 1, _ | 1, 0, _, _ | 1, 2, 0, _ | 1, 2, 1, _
      | 2, 0, _, _ | 2, 1, _, _ | _, _, 1, 0 | _, _, 2, 0 | _, _, 2, 1 =>
        exfalso; simp only [Fin.le_def] at hij hjk hkl; omega
      | _ + 3, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
      | _, _ + 3, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
      | _, _, _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hk)
      | _, _, _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hl)
    exact h1.trans h2.symm

private def mkFiber3 {G : Grp.{u}} {A : AbGrp.{u}} (α : NormCocycle3Grp G A)
    (g₁ g₂ g₃ : G.Carrier) (a b c : A.Carrier) : HomotopyFiberSimplex α 3 where
  base := mkBG_3 G g₁ g₂ g₃
  cochain := mkWK2_3 A (A.add a (α.fn g₁ g₂ g₃)) (A.add a b) (A.add b c) c
  compat := fun i j k l hij hjk hkl => by
    have hEq : (decalageW A).app 3 (mkWK2_3 A (A.add a (α.fn g₁ g₂ g₃)) (A.add a b) (A.add b c) c) =
        (cocycleMap α).app 3 (mkBG_3 G g₁ g₂ g₃) := by
      rw [k3_3_eq_mk A ((decalageW A).app 3 (mkWK2_3 A (A.add a (α.fn g₁ g₂ g₃)) (A.add a b) (A.add b c) c))]
      conv => rhs; rw [k3_3_eq_mk A ((cocycleMap α).app 3 (mkBG_3 G g₁ g₂ g₃))]
      congr 1
      simp only [decalageW, cocycleMap, cochain2Coboundary, mkWK2_3, mkBG_3, AbGrp.sub,
        and_self, ↓reduceIte, Nat.zero_ne_one, false_and, and_false,
        Nat.reduceEqDiff]
      rw [ab_neg_add, A.add_assoc a (α.fn g₁ g₂ g₃), ← A.add_assoc (α.fn g₁ g₂ g₃) (A.neg a),
        A.add_comm (α.fn g₁ g₂ g₃) (A.neg a), A.add_assoc (A.neg a), ← A.add_assoc a (A.neg a),
        A.add_neg, A.zero_add, A.add_assoc (α.fn g₁ g₂ g₃), ← A.add_assoc (A.neg b) b,
        A.add_comm (A.neg b) b, A.add_neg, A.zero_add, A.add_assoc, A.add_neg, ab_add_zero]
    exact congrArg (fun z => z.val i j k l hij hjk hkl) hEq

private theorem homotopyFiberDuskinNerve_proof : HomotopyFiberDuskinNerveTheorem.{u} := by
  intro G A α
  refine ⟨homotopyFiberProj_isKanFibration α,
    kanFibration_comp_isKanComplex (homotopyFiberProj_isKanFibration α) (bg_isKanComplex G),
    ?_, ?_, ?_, ?_⟩
  · -- Degree 0
    refine ⟨{
      toFun := fun _ => PUnit.unit
      invFun := fun _ =>
        ⟨constOneBG G 0, zeroWK2 A 0, fun i j k l hij hjk hkl => by
          dsimp only [cochain2Coboundary, zeroWK2, constOneBG]
          rw [ab_sub_zero, ab_add_zero, ab_sub_zero, α.norm1]⟩
      left_inv := fun s => by
        apply HomotopyFiberSimplex.ext
        · apply BGSimplex.ext
          intro i j hij
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          have hi0 : i = 0 := Nat.lt_one_iff.mp hi
          have hj0 : j = 0 := Nat.lt_one_iff.mp hj
          subst hi0; subst hj0
          exact (s.base.edge_id _).symm
        · apply NormCochain2Simplex.ext
          intro i j k hij hjk
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
          have hi0 : i = 0 := Nat.lt_one_iff.mp hi
          have hj0 : j = 0 := Nat.lt_one_iff.mp hj
          subst hi0; subst hj0
          exact (s.cochain.zero_left _ _ _).symm
      right_inv := fun _ => rfl }⟩
  · -- Degrees 1, 2, 3 and exact Duskin nerve face formulas
    let p1 : (homotopyFiber α).obj 1 ≃ G.Carrier :=
      { toFun := fun s => s.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        invFun := fun g =>
          ⟨mkBG_1 G g, zeroWK2 A 1, fun i j k l hij hjk hkl => by
            have h0 : ((cocycleMap α).app 1 (mkBG_1 G g)).val i j k l hij hjk hkl = A.zero := by
              rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
              match i, j, k, l with
              | 0, 0, _, _ | 1, 1, _, _ => exact ((cocycleMap α).app 1 _).zero_01 _ _ _ hjk hkl
              | 0, 1, 1, _ => exact ((cocycleMap α).app 1 _).zero_12 _ _ _ hij hkl
              | _ + 2, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
              | _, _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
              | _, _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)
              | _, _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hl)
              | 0, 1, 0, _ | 1, 0, _, _ => exfalso; (try simp only [Fin.le_def] at *); omega
            dsimp only [cochain2Coboundary, zeroWK2]
            rw [ab_sub_zero, ab_add_zero, ab_sub_zero]
            exact h0.symm⟩
        left_inv := fun s => by
          apply HomotopyFiberSimplex.ext
          · exact (bg_1_eq_mk G s.base).symm
          · apply NormCochain2Simplex.ext
            intro i j k hij hjk
            rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
            match i, j, k with
            | 0, 0, _ | 1, 1, _ => exact (s.cochain.zero_left _ _ _).symm
            | 0, 1, 1 => exact (s.cochain.zero_right _ _ _).symm
            | 0, 1, 0 | 1, 0, _ => exfalso; (try simp only [Fin.le_def] at *); omega
            | _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
            | _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
            | _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)
        right_inv := fun _ => rfl }
    let p2 : (homotopyFiber α).obj 2 ≃ G.Carrier × G.Carrier × A.Carrier :=
      { toFun := fun s =>
          (s.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
           s.base.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
           s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide))
        invFun := fun t => mkFiber2 α t.1 t.2.1 t.2.2
        left_inv := fun s =>
          HomotopyFiberSimplex.ext (bg_2_eq_mk G s.base).symm (wk2_2_eq_mk A s.cochain).symm
        right_inv := fun _ => rfl }
    let p3 : (homotopyFiber α).obj 3 ≃
        (G.Carrier × G.Carrier × G.Carrier) × (A.Carrier × A.Carrier × A.Carrier) :=
      { toFun := fun s =>
          let g1 := s.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
          let g2 := s.base.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
          let g3 := s.base.edge ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
          let a := A.sub (s.cochain.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide))
                         (α.fn g1 g2 g3)
          let b := A.sub (s.cochain.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)) a
          let c := s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
          ((g1, g2, g3), (a, b, c))
        invFun := fun t => mkFiber3 α t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2
        left_inv := fun s => by
          apply HomotopyFiberSimplex.ext
          · exact (bg_3_eq_mk G s.base).symm
          · rw [wk2_3_eq_mk A s.cochain]
            dsimp only [mkFiber3]
            let g1 := s.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
            let g2 := s.base.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
            let g3 := s.base.edge ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
            let v0 := s.cochain.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
            let v1 := s.cochain.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
            let v2 := s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
            let v3 := s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
            have hc := s.compat ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
              (by decide) (by decide) (by decide)
            have h0 : A.add (A.sub v0 (α.fn g1 g2 g3)) (α.fn g1 g2 g3) = v0 := by
              rw [A.add_comm, ab_add_sub_cancel]
            have h1 : A.add (A.sub v0 (α.fn g1 g2 g3)) (A.sub v1 (A.sub v0 (α.fn g1 g2 g3))) = v1 :=
              ab_add_sub_cancel A _ _
            have h2 : A.add (A.sub v1 (A.sub v0 (α.fn g1 g2 g3))) v3 = v2 := by
              have hs := ab_cancel_4 A v0 v1 v2 v3 (α.fn g1 g2 g3) hc
              rw [hs]
              dsimp only [AbGrp.sub]
              rw [ab_neg_add, ab_neg_neg, ← A.add_assoc v1 (A.neg v0) (α.fn g1 g2 g3),
                A.add_assoc (A.add v1 (A.neg v0)) (α.fn g1 g2 g3) v3, A.add_comm (α.fn g1 g2 g3) v3]
            rw [h0, h1, h2]
        right_inv := fun t => by
          rcases t with ⟨⟨g1, g2, g3⟩, ⟨a, b, c⟩⟩
          simp only [mkFiber3, mkBG_3, mkWK2_3, and_self, ↓reduceIte, Nat.zero_ne_one, false_and, and_false, Nat.reduceEqDiff]
          rw [ab_sub_add_cancel_right, ab_sub_add_cancel] }
    refine ⟨p1, p2, p3, fun _ => rfl, fun g1 g2 a => ⟨rfl, rfl, rfl⟩,
      fun g1 g2 g3 a b c => ⟨rfl, rfl, rfl, rfl⟩⟩
  · -- 3-coskeletality
    intro n s1 s2 h2
    apply HomotopyFiberSimplex.ext
    · apply BGSimplex.ext
      intro i j hij
      let φ : SimpMap 2 (n + 3) :=
        { fn := fun k => if k.val = 0 then i else j
          mono := fun {a b} hab => by
            rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
            match a, b with
            | 0, 0 | 1, 1 | 2, 2 | 1, 2 => exact Nat.le_refl _
            | 0, 1 | 0, 2 => exact hij
            | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
            | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) ha)
            | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hb) }
      exact congrArg (fun s => s.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) (h2 φ)
    · apply NormCochain2Simplex.ext
      intro i j k hij hjk
      let φ : SimpMap 2 (n + 3) :=
        { fn := fun t => if t.val = 0 then i else if t.val = 1 then j else k
          mono := fun {a b} hab => by
            rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
            match a, b with
            | 0, 0 | 1, 1 | 2, 2 => exact Nat.le_refl _
            | 0, 1 => exact hij
            | 1, 2 => exact hjk
            | 0, 2 => exact Nat.le_trans hij hjk
            | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
            | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) ha)
            | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hb) }
      exact congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) (h2 φ)
  · -- π₂(P_α) ≃ A
    let pi2 : { s : (homotopyFiber α).obj 2 // IsFiberSphere2 s } ≃ A.Carrier :=
      { toFun := fun s => s.val.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        invFun := fun a => ⟨mkFiber2 α G.one G.one a, ⟨rfl, rfl⟩⟩
        left_inv := fun s => by
          apply Subtype.ext
          apply HomotopyFiberSimplex.ext
          · conv => rhs; rw [bg_2_eq_mk G s.val.base, s.property.1, s.property.2]
            rfl
          · exact (wk2_2_eq_mk A s.val.cochain).symm
        right_inv := fun _ => rfl }
    refine ⟨pi2, fun _ => rfl, fun s1 s2 => ?_⟩
    constructor
    · rintro ⟨t, h0, h1, h2, h3⟩
      have hg1 : t.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) = G.one := by
        have h := congrArg (fun s => s.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) h3
        exact h
      have hg2 : t.base.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) = G.one := by
        have h := congrArg (fun s => s.base.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) h3
        exact h
      have hg3 : t.base.edge ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) = G.one := by
        have h := congrArg (fun s => s.base.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)) h0
        exact h.trans s1.property.2
      have hv0 : t.cochain.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) = pi2 s1 :=
        congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) h0
      have hv1 : t.cochain.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) = pi2 s2 :=
        congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) h1
      have hv2 : t.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) = A.zero :=
        congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) h2
      have hv3 : t.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) = A.zero :=
        congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) h3
      have hc := t.compat ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
        (by decide) (by decide) (by decide)
      dsimp only [cochain2Coboundary] at hc
      rw [hv0, hv1, hv2, hv3, hg1, hg2, hg3, ab_add_zero, ab_sub_zero, α.norm1] at hc
      exact (ab_sub_eq_zero_iff A _ _).mp hc
    · intro heq
      refine ⟨mkFiber3 α G.one G.one G.one (pi2 s1) A.zero A.zero, ?_, ?_, ?_, ?_⟩
      · apply HomotopyFiberSimplex.ext
        · rw [bg_2_eq_mk G s1.val.base, s1.property.1, s1.property.2]
          apply BGSimplex.ext
          intro i j hij
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 1, 2 | 0, 2 => rfl
          | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
          | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
          | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
        · refine (wk2_2_eq_mk A _).trans ((congrArg (mkWK2_2 A) ?_).trans (wk2_2_eq_mk A s1.val.cochain).symm)
          change A.add (pi2 s1) (α.fn G.one G.one G.one) = pi2 s1
          rw [α.norm1, ab_add_zero]
      · apply HomotopyFiberSimplex.ext
        · rw [bg_2_eq_mk G s2.val.base, s2.property.1, s2.property.2]
          apply BGSimplex.ext
          intro i j hij
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 | 1, 2 => rfl
          | 0, 1 => exact G.one_mul G.one
          | 0, 2 => exact congrArg (fun x => G.mul x G.one) (G.one_mul G.one)
          | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
          | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
          | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
        · refine (wk2_2_eq_mk A _).trans ((congrArg (mkWK2_2 A) ?_).trans (wk2_2_eq_mk A s2.val.cochain).symm)
          change A.add (pi2 s1) A.zero = pi2 s2
          rw [ab_add_zero, heq]
      · apply HomotopyFiberSimplex.ext
        · apply BGSimplex.ext
          intro i j hij
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 | 0, 1 => rfl
          | 1, 2 => exact G.one_mul G.one
          | 0, 2 => exact (G.mul_assoc G.one G.one G.one).trans (congrArg (G.mul G.one) (G.one_mul G.one))
          | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
          | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
          | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
        · refine (wk2_2_eq_mk A _).trans ((congrArg (mkWK2_2 A) ?_).trans (wk2_2_eq_mk A _).symm)
          dsimp only [homotopyFiber, WK2, mkFiber3, mkWK2_3, mkFiber2, mkWK2_2, SimpMap.face, pi2]
          exact A.zero_add A.zero
      · apply HomotopyFiberSimplex.ext
        · apply BGSimplex.ext
          intro i j hij
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 1, 2 | 0, 2 => rfl
          | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
          | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
          | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
        · refine (wk2_2_eq_mk A _).trans ((congrArg (mkWK2_2 A) ?_).trans (wk2_2_eq_mk A _).symm); rfl

/-! ### Proof of Pillar 3: `CohomologicalClassificationTheorem` -/

private lemma ab_add_4_rearr (A : AbGrp.{u}) (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : A.Carrier) :
    A.sub (A.add (A.sub (A.add a₁ a₂) (A.add b₁ b₂)) (A.add c₁ c₂)) (A.add d₁ d₂) =
    A.add (A.sub (A.add (A.sub a₁ b₁) c₁) d₁) (A.sub (A.add (A.sub a₂ b₂) c₂) d₂) := by
  dsimp only [AbGrp.sub]
  rw [ab_neg_add, ab_neg_add]
  have sw : ∀ p q r : A.Carrier, A.add p (A.add q r) = A.add q (A.add p r) := fun p q r => by
    rw [← A.add_assoc, A.add_comm p q, A.add_assoc]
  simp only [A.add_assoc]
  rw [sw a₂ (A.neg b₁), sw (A.neg b₂) c₁, sw a₂ c₁, sw c₂ (A.neg d₁), sw (A.neg b₂) (A.neg d₁), sw a₂ (A.neg d₁)]

private def gaugeShiftHom {G : Grp.{u}} {A : AbGrp.{u}}
    {α α' : NormCocycle3Grp G A} (η : NormCochain2Grp G A)
    (hη : ∀ g₁ g₂ g₃, A.sub (α'.fn g₁ g₂ g₃) (α.fn g₁ g₂ g₃) = coboundary2Grp η g₁ g₂ g₃) :
    SimpHom (homotopyFiber α) (homotopyFiber α') where
  app := fun _ s =>
    { base := s.base
      cochain :=
        { val := fun i j k hij hjk =>
            A.add (s.cochain.val i j k hij hjk) (η.fn (s.base.edge i j hij) (s.base.edge j k hjk))
          zero_left := fun i k hik => by
            rw [s.cochain.zero_left, s.base.edge_id, η.norm1, A.zero_add]
          zero_right := fun i j hij => by
            rw [s.cochain.zero_right, s.base.edge_id, η.norm2, A.zero_add] }
      compat := fun i j k l hij hjk hkl => by
        have hsc := s.compat i j k l hij hjk hkl
        dsimp only [cochain2Coboundary] at hsc ⊢
        rw [ab_add_4_rearr, hsc,
          ← s.base.edge_comp i j k hij hjk, ← s.base.edge_comp j k l hjk hkl]
        have h := hη (s.base.edge i j hij) (s.base.edge j k hjk) (s.base.edge k l hkl)
        dsimp only [coboundary2Grp] at h
        rw [← h, ab_add_sub_cancel] }
  nat := fun _ _ => rfl

private theorem cohomologicalClassification_proof : CohomologicalClassificationTheorem.{u} := by
  intro G A α α'
  constructor
  · rintro ⟨η, hη⟩
    let ηNeg : NormCochain2Grp G A :=
      { fn := fun x y => A.neg (η.fn x y)
        norm1 := fun y => by rw [η.norm1, ab_neg_zero]
        norm2 := fun x => by rw [η.norm2, ab_neg_zero] }
    have hηNeg : ∀ g₁ g₂ g₃, A.sub (α.fn g₁ g₂ g₃) (α'.fn g₁ g₂ g₃) = coboundary2Grp ηNeg g₁ g₂ g₃ := by
      intro g₁ g₂ g₃
      have h := congrArg A.neg (hη g₁ g₂ g₃)
      dsimp only [coboundary2Grp, ηNeg, AbGrp.sub] at h ⊢
      rw [ab_neg_add, ab_neg_neg, A.add_comm] at h
      rw [h, ab_neg_add, ab_neg_add, ab_neg_add]
    refine ⟨{
      iso :=
        { toHom := gaugeShiftHom η hη
          invHom := gaugeShiftHom ηNeg hηNeg
          left_inv := fun n s => by
            refine HomotopyFiberSimplex.ext rfl ?_
            apply NormCochain2Simplex.ext
            intro i j k hij hjk
            dsimp only [gaugeShiftHom, ηNeg]
            rw [A.add_assoc, A.add_neg, ab_add_zero]
          right_inv := fun n s => by
            refine HomotopyFiberSimplex.ext rfl ?_
            apply NormCochain2Simplex.ext
            intro i j k hij hjk
            dsimp only [gaugeShiftHom, ηNeg]
            rw [A.add_assoc, A.add_comm (A.neg _), A.add_neg, ab_add_zero] }
      over_BG := fun _ _ => rfl
      equivariant := fun n s c => by
        refine HomotopyFiberSimplex.ext rfl ?_
        apply NormCochain2Simplex.ext
        intro i j k hij hjk
        dsimp only [gaugeShiftHom, addK2ToFiber]
        rw [A.add_assoc, A.add_comm (c.val i j k hij hjk), ← A.add_assoc] }⟩
  · rintro ⟨Φ⟩
    let η : NormCochain2Grp G A :=
      { fn := fun g₁ g₂ =>
          (Φ.iso.toHom.app 2 (mkFiber2 α g₁ g₂ A.zero)).cochain.val
            ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
        norm1 := fun y => by
          let s1 : HomotopyFiberSimplex α 1 :=
            ⟨mkBG_1 G y, zeroWK2 A 1, fun i j k l hij hjk hkl => by
              have h0 : ((cocycleMap α).app 1 (mkBG_1 G y)).val i j k l hij hjk hkl = A.zero := by
                rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
                match i, j, k, l with
                | 0, 0, _, _ | 1, 1, _, _ => exact ((cocycleMap α).app 1 _).zero_01 _ _ _ hjk hkl
                | 0, 1, 1, _ => exact ((cocycleMap α).app 1 _).zero_12 _ _ _ hij hkl
                | _ + 2, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
                | _, _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
                | _, _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)
                | _, _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hl)
                | 0, 1, 0, _ | 1, 0, _, _ => exfalso; (try simp only [Fin.le_def] at *); omega
              dsimp only [cochain2Coboundary, zeroWK2]
              rw [ab_sub_zero, ab_add_zero, ab_sub_zero]
              exact h0.symm⟩
          have hdeg : (homotopyFiber α).map (SimpMap.degen (m := 1) ⟨0, by decide⟩) s1 =
              mkFiber2 α G.one y A.zero := by
            apply HomotopyFiberSimplex.ext
            · apply BGSimplex.ext
              intro i j hij
              rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
              match i, j with
              | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 1, 2 => rfl
              | 0, 2 => exact (G.one_mul y).symm
              | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
              | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
              | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
            · exact (wk2_2_eq_mk A _).trans rfl
          have hn := Φ.iso.toHom.nat (SimpMap.degen (m := 1) ⟨0, by decide⟩) s1
          rw [← hdeg, hn]
          exact (Φ.iso.toHom.app 1 s1).cochain.zero_left ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        norm2 := fun x => by
          let s1 : HomotopyFiberSimplex α 1 :=
            ⟨mkBG_1 G x, zeroWK2 A 1, fun i j k l hij hjk hkl => by
              have h0 : ((cocycleMap α).app 1 (mkBG_1 G x)).val i j k l hij hjk hkl = A.zero := by
                rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; rcases l with ⟨l, hl⟩
                match i, j, k, l with
                | 0, 0, _, _ | 1, 1, _, _ => exact ((cocycleMap α).app 1 _).zero_01 _ _ _ hjk hkl
                | 0, 1, 1, _ => exact ((cocycleMap α).app 1 _).zero_12 _ _ _ hij hkl
                | _ + 2, _, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hi)
                | _, _ + 2, _, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hj)
                | _, _, _ + 2, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hk)
                | _, _, _, _ + 2 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 2 _) hl)
                | 0, 1, 0, _ | 1, 0, _, _ => exfalso; (try simp only [Fin.le_def] at *); omega
              dsimp only [cochain2Coboundary, zeroWK2]
              rw [ab_sub_zero, ab_add_zero, ab_sub_zero]
              exact h0.symm⟩
          have hdeg : (homotopyFiber α).map (SimpMap.degen (m := 1) ⟨1, by decide⟩) s1 =
              mkFiber2 α x G.one A.zero := by
            apply HomotopyFiberSimplex.ext
            · apply BGSimplex.ext
              intro i j hij
              rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
              match i, j with
              | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 1, 2 => rfl
              | 0, 2 => exact (G.mul_one x).symm
              | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
              | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
              | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
            · exact (wk2_2_eq_mk A _).trans rfl
          have hn := Φ.iso.toHom.nat (SimpMap.degen (m := 1) ⟨1, by decide⟩) s1
          rw [← hdeg, hn]
          exact (Φ.iso.toHom.app 1 s1).cochain.zero_right ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) }
    refine ⟨η, fun g₁ g₂ g₃ => ?_⟩
    let t := mkFiber3 α g₁ g₂ g₃ A.zero A.zero A.zero
    have hcomp := (Φ.iso.toHom.app 3 t).compat ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide)
    have hbase := Φ.over_BG 3 t
    have hbg : α'.fn ((Φ.iso.toHom.app 3 t).base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
        ((Φ.iso.toHom.app 3 t).base.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
        ((Φ.iso.toHom.app 3 t).base.edge ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)) =
        α'.fn g₁ g₂ g₃ := by
      rw [hbase]; rfl
    rw [hbg] at hcomp
    have hface0 : (homotopyFiber α).map (SimpMap.face (m := 2) ⟨0, by decide⟩) t =
        addK2ToFiber (mkFiber2 α g₂ g₃ A.zero) (mkK2_2 A (α.fn g₁ g₂ g₃)) := by
      apply HomotopyFiberSimplex.ext
      · apply BGSimplex.ext
        intro i j hij
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 1, 2 | 0, 2 => rfl
        | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
        | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
        | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
      · refine (wk2_2_eq_mk A _).trans ((congrArg (mkWK2_2 A) ?_).trans (wk2_2_eq_mk A _).symm)
        dsimp only [homotopyFiber, WK2, t, mkFiber3, mkWK2_3, addK2ToFiber, mkFiber2, mkWK2_2, mkK2_2, SimpMap.face]
        rfl
    have hface1 : (homotopyFiber α).map (SimpMap.face (m := 2) ⟨1, by decide⟩) t =
        mkFiber2 α (G.mul g₁ g₂) g₃ A.zero := by
      apply HomotopyFiberSimplex.ext
      · apply BGSimplex.ext
        intro i j hij
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 1, 2 | 0, 2 => rfl
        | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
        | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
        | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
      · refine (wk2_2_eq_mk A _).trans (congrArg (mkWK2_2 A) ?_)
        dsimp only [homotopyFiber, WK2, t, mkFiber3, mkWK2_3, SimpMap.face]
        exact A.zero_add A.zero
    have hface2 : (homotopyFiber α).map (SimpMap.face (m := 2) ⟨2, by decide⟩) t =
        mkFiber2 α g₁ (G.mul g₂ g₃) A.zero := by
      apply HomotopyFiberSimplex.ext
      · apply BGSimplex.ext
        intro i j hij
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 1, 2 => rfl
        | 0, 2 => exact G.mul_assoc g₁ g₂ g₃
        | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
        | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
        | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
      · refine (wk2_2_eq_mk A _).trans (congrArg (mkWK2_2 A) ?_)
        dsimp only [homotopyFiber, WK2, t, mkFiber3, mkWK2_3, SimpMap.face]
        exact A.zero_add A.zero
    have hface3 : (homotopyFiber α).map (SimpMap.face (m := 2) ⟨3, by decide⟩) t =
        mkFiber2 α g₁ g₂ A.zero := by
      apply HomotopyFiberSimplex.ext
      · apply BGSimplex.ext
        intro i j hij
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 1, 2 | 0, 2 => rfl
        | 1, 0 | 2, 0 | 2, 1 => exfalso; (try simp only [Fin.le_def] at *); omega
        | _ + 3, _ => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hi)
        | _, _ + 3 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 _) hj)
      · exact (wk2_2_eq_mk A _).trans rfl
    have hv0 : (Φ.iso.toHom.app 3 t).cochain.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) =
        A.add (η.fn g₂ g₃) (α.fn g₁ g₂ g₃) := by
      have hn := (Φ.iso.toHom.nat (SimpMap.face (m := 2) ⟨0, by decide⟩) t).symm
      rw [hface0, Φ.equivariant] at hn
      exact congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) hn
    have hv1 : (Φ.iso.toHom.app 3 t).cochain.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) =
        η.fn (G.mul g₁ g₂) g₃ := by
      have hn := (Φ.iso.toHom.nat (SimpMap.face (m := 2) ⟨1, by decide⟩) t).symm
      rw [hface1] at hn
      exact congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) hn
    have hv2 : (Φ.iso.toHom.app 3 t).cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) =
        η.fn g₁ (G.mul g₂ g₃) := by
      have hn := (Φ.iso.toHom.nat (SimpMap.face (m := 2) ⟨2, by decide⟩) t).symm
      rw [hface2] at hn
      exact congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) hn
    have hv3 : (Φ.iso.toHom.app 3 t).cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) =
        η.fn g₁ g₂ := by
      have hn := (Φ.iso.toHom.nat (SimpMap.face (m := 2) ⟨3, by decide⟩) t).symm
      rw [hface3] at hn
      exact congrArg (fun s => s.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) hn
    dsimp only [cochain2Coboundary] at hcomp
    rw [hv0, hv1, hv2, hv3] at hcomp
    dsimp only [coboundary2Grp]
    rw [← hcomp]
    dsimp only [AbGrp.sub]
    rw [A.add_assoc (η.fn g₂ g₃) (α.fn g₁ g₂ g₃), A.add_comm (α.fn g₁ g₂ g₃),
      ← A.add_assoc (η.fn g₂ g₃), A.add_assoc _ (α.fn g₁ g₂ g₃), A.add_comm (α.fn g₁ g₂ g₃),
      ← A.add_assoc _ (η.fn g₁ (G.mul g₂ g₃)), A.add_assoc _ (α.fn g₁ g₂ g₃),
      A.add_comm (α.fn g₁ g₂ g₃), ← A.add_assoc _ (A.neg (η.fn g₁ g₂)),
      A.add_assoc, A.add_neg, ab_add_zero]

/-! ### Proof of Pillar 4: `NonTrivial2GroupSeparationWitness` -/

/-- The 4-simplex prism triangulation maps `P₀, P₁, P₂, P₃ : [4] → [3] × [1]`. -/
private def prism4BG (k : Nat) : SimpMap 4 3 where
  fn := fun i =>
    if h : i.val ≤ k ∧ i.val < 4 then ⟨i.val, h.2⟩
    else ⟨i.val - 1, by have := i.isLt; omega⟩
  mono := fun {i j} hij => by
    split <;> split
    · exact hij
    · rename_i h1 h2
      simp only [Fin.le_def] at hij ⊢
      omega
    · rename_i h1 h2
      simp only [Fin.le_def] at hij ⊢
      omega
    · rename_i h1 h2
      simp only [Fin.le_def] at hij ⊢
      omega

private def prism4I (k : Nat) : SimpMap 4 1 where
  fn := fun i => if i.val ≤ k then ⟨0, by decide⟩ else ⟨1, by decide⟩
  mono := fun {i j} hij => by
    split
    · exact Nat.zero_le _
    · split
      · rename_i h1 h2
        exact False.elim (h1 (Nat.le_trans hij h2))
      · exact Nat.le_refl 1

private def sigmaEdge (i j : Fin 4) (hij : i ≤ j) : Bool × Bool :=
  (mkBG_3 z2x2Grp (true, false) (true, false) (true, false)).edge i j hij

private lemma no_homotopy_z2_cocycle (α₁ α₂ : NormCocycle3Grp z2x2Grp z2AbGrp)
    (hdiff : xor (α₁.fn (true, false) (true, false) (true, false))
                 (α₂.fn (true, false) (true, false) (true, false)) = true) :
    ¬ Nonempty (SimpHomotopy (cocycleMap α₁) (cocycleMap α₂)) := by
  rintro ⟨H⟩
  let u : z2x2Grp.Carrier := (true, false)
  let σ : BGSimplex z2x2Grp 3 := mkBG_3 z2x2Grp u u u
  -- Evaluate `K3.cocycle` on the 4 prism 4-simplices `(σ ∘ prism4BG k, prism4I k)` for `k = 0, 1, 2, 3`
  let val4 (k : Nat) (r : Fin 5) : Bool :=
    ((H.hom.app 4 ((BG z2x2Grp).map (prism4BG k) σ, prism4I k))).val
      ((SimpMap.face (m := 3) r).fn ⟨0, by decide⟩)
      ((SimpMap.face (m := 3) r).fn ⟨1, by decide⟩)
      ((SimpMap.face (m := 3) r).fn ⟨2, by decide⟩)
      ((SimpMap.face (m := 3) r).fn ⟨3, by decide⟩)
      ((SimpMap.face (m := 3) r).mono (by decide))
      ((SimpMap.face (m := 3) r).mono (by decide))
      ((SimpMap.face (m := 3) r).mono (by decide))
  have hc : ∀ k : Nat, xor (xor (xor (xor (val4 k ⟨0, by decide⟩) (val4 k ⟨1, by decide⟩))
      (val4 k ⟨2, by decide⟩)) (val4 k ⟨3, by decide⟩)) (val4 k ⟨4, by decide⟩) = false := fun k =>
    (H.hom.app 4 ((BG z2x2Grp).map (prism4BG k) σ, prism4I k)).cocycle
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩
      (by decide) (by decide) (by decide) (by decide)
  have hval4_face : ∀ (k : Nat) (r : Fin 5),
      val4 k r =
      (H.hom.app 3 ((BG z2x2Grp).map (SimpMap.comp (prism4BG k) (SimpMap.face r)) σ,
                    SimpMap.comp (prism4I k) (SimpMap.face r))).val
        ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
        (by decide) (by decide) (by decide) := fun k r => by
    have hn := (H.hom.nat (SimpMap.face r) ((BG z2x2Grp).map (prism4BG k) σ, prism4I k)).symm
    exact congrArg (fun z => z.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      (by decide) (by decide) (by decide)) hn
  -- Helper: comparing two `val4` terms when their `BG` and `Δ¹` projections agree
  have heq_pair : ∀ (k₁ k₂ : Nat) (r₁ r₂ : Fin 5),
      (BG z2x2Grp).map (SimpMap.comp (prism4BG k₁) (SimpMap.face r₁)) σ =
      (BG z2x2Grp).map (SimpMap.comp (prism4BG k₂) (SimpMap.face r₂)) σ →
      SimpMap.comp (prism4I k₁) (SimpMap.face r₁) =
      SimpMap.comp (prism4I k₂) (SimpMap.face r₂) →
      val4 k₁ r₁ = val4 k₂ r₂ := fun k₁ k₂ r₁ r₂ hbg hi => by
    rw [hval4_face k₁ r₁, hval4_face k₂ r₂, hbg, hi]
  -- Helper: if a 3-simplex in `BG × Δ¹` factors through `SimpMap.degen j` (`j : Fin 3`), then `H` vanishes!
  have hdeg_zero : ∀ (k : Nat) (r : Fin 5) (j : Fin 3) (φB : SimpMap 2 3) (φI : SimpMap 2 1),
      (BG z2x2Grp).map (SimpMap.comp (prism4BG k) (SimpMap.face r)) σ =
      (BG z2x2Grp).map (SimpMap.comp φB (SimpMap.degen j)) σ →
      SimpMap.comp (prism4I k) (SimpMap.face r) = SimpMap.comp φI (SimpMap.degen j) →
      val4 k r = false := fun k r j φB φI hbg hi => by
    rw [hval4_face k r, hbg, hi]
    have hn := H.hom.nat (SimpMap.degen j) ((BG z2x2Grp).map φB σ, φI)
    dsimp only [simpCylinder] at hn
    change (H.hom.app 3 ((BG z2x2Grp).map (SimpMap.degen j) ((BG z2x2Grp).map φB σ),
      SimpMap.comp φI (SimpMap.degen j))).val
        ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
        (by decide) (by decide) (by decide) = false
    rw [hn]
    rcases j with ⟨jv, hjv⟩
    match jv, hjv with
    | 0, _ => exact (H.hom.app 2 ((BG z2x2Grp).map φB σ, φI)).zero_01 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    | 1, _ => exact (H.hom.app 2 ((BG z2x2Grp).map φB σ, φI)).zero_12 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    | 2, _ => exact (H.hom.app 2 ((BG z2x2Grp).map φB σ, φI)).zero_23 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  -- Helper to check equality of `SimpMap`s on `Fin 4`
  have sm_ext3 : ∀ {m : Nat} (f g : SimpMap 3 m),
      (∀ i : Fin 4, f.fn i = g.fn i) → f = g := fun f g h =>
    simpMap_ext (funext h)
  -- Helper to check equality of `BG` 3-simplices via `σ` (explicitly typed in `Bool × Bool` for `decide`)
  have bg_eq_on_σ : ∀ (f g : SimpMap 3 3),
      (∀ (i j : Fin 4) (hij : i ≤ j),
        sigmaEdge (f.fn i) (f.fn j) (f.mono hij) =
        sigmaEdge (g.fn i) (g.fn j) (g.mono hij)) →
      (BG z2x2Grp).map f σ = (BG z2x2Grp).map g σ := fun f g h => BGSimplex.ext h
  -- 1. Top face `(0, 0)` = `α₂(u, u, u)` and Bottom face `(3, 4)` = `α₁(u, u, u)`
  have htop : val4 0 ⟨0, by decide⟩ = α₂.fn u u u := by
    rw [hval4_face 0 ⟨0, by decide⟩]
    have h1 : SimpMap.comp (prism4BG 0) (SimpMap.face (m := 3) ⟨0, by decide⟩) = SimpMap.id 3 :=
      sm_ext3 _ _ (by decide)
    have h2 : SimpMap.comp (prism4I 0) (SimpMap.face (m := 3) ⟨0, by decide⟩) = SimpMap.i1 3 :=
      sm_ext3 _ _ (by decide)
    rw [h1, h2, H.at1]
    rfl
  have hbot : val4 3 ⟨4, by decide⟩ = α₁.fn u u u := by
    rw [hval4_face 3 ⟨4, by decide⟩]
    have h1 : SimpMap.comp (prism4BG 3) (SimpMap.face (m := 3) ⟨4, by decide⟩) = SimpMap.id 3 :=
      sm_ext3 _ _ (by decide)
    have h2 : SimpMap.comp (prism4I 3) (SimpMap.face (m := 3) ⟨4, by decide⟩) = SimpMap.i0 3 :=
      sm_ext3 _ _ (by decide)
    rw [h1, h2, H.at0]
    rfl
  -- 2. Interior shared faces: `(0, 1) = (1, 1)`, `(1, 2) = (2, 2)`, `(2, 3) = (3, 3)`
  have hint1 : val4 0 ⟨1, by decide⟩ = val4 1 ⟨1, by decide⟩ :=
    heq_pair 0 1 ⟨1, by decide⟩ ⟨1, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hint2 : val4 1 ⟨2, by decide⟩ = val4 2 ⟨2, by decide⟩ :=
    heq_pair 1 2 ⟨2, by decide⟩ ⟨2, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hint3 : val4 2 ⟨3, by decide⟩ = val4 3 ⟨3, by decide⟩ :=
    heq_pair 2 3 ⟨3, by decide⟩ ⟨3, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  -- 3. Side walls `d₀ σ × Δ¹` and `d₃ σ × Δ¹` cancel pairwise!
  have hside1 : val4 1 ⟨0, by decide⟩ = val4 0 ⟨4, by decide⟩ :=
    heq_pair 1 0 ⟨0, by decide⟩ ⟨4, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hside2 : val4 2 ⟨0, by decide⟩ = val4 1 ⟨4, by decide⟩ :=
    heq_pair 2 1 ⟨0, by decide⟩ ⟨4, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hside3 : val4 3 ⟨0, by decide⟩ = val4 2 ⟨4, by decide⟩ :=
    heq_pair 3 2 ⟨0, by decide⟩ ⟨4, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  -- 4. Side walls `d₁ σ × Δ¹` and `d₂ σ × Δ¹` are ALL degenerate!
  have hd02 : val4 0 ⟨2, by decide⟩ = false :=
    hdeg_zero 0 ⟨2, by decide⟩ ⟨1, by decide⟩
      ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else if i.val = 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩, by decide⟩
      ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hd21 : val4 2 ⟨1, by decide⟩ = false :=
    hdeg_zero 2 ⟨1, by decide⟩ ⟨0, by decide⟩
      ⟨fun i => if i.val ≤ 1 then ⟨0, by decide⟩ else ⟨3, by decide⟩, by decide⟩
      ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hd31 : val4 3 ⟨1, by decide⟩ = false :=
    hdeg_zero 3 ⟨1, by decide⟩ ⟨0, by decide⟩
      ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩, by decide⟩
      ⟨fun i => if i.val ≤ 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hd03 : val4 0 ⟨3, by decide⟩ = false :=
    hdeg_zero 0 ⟨3, by decide⟩ ⟨2, by decide⟩
      ⟨fun i => if i.val ≤ 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hd13 : val4 1 ⟨3, by decide⟩ = false :=
    hdeg_zero 1 ⟨3, by decide⟩ ⟨2, by decide⟩
      ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      ⟨fun i => if i.val ≤ 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hd32 : val4 3 ⟨2, by decide⟩ = false :=
    hdeg_zero 3 ⟨2, by decide⟩ ⟨1, by decide⟩
      ⟨fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      ⟨fun i => if i.val ≤ 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by decide⟩
      (bg_eq_on_σ _ _ (by decide)) (sm_ext3 _ _ (by decide))
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  rw [htop, hd02, hd03] at hc0
  rw [hside1, ← hint1, hd13] at hc1
  rw [hside2, hd21, ← hint2] at hc2
  rw [hside3, hd31, hd32, ← hint3, hbot] at hc3
  revert hc0 hc1 hc2 hc3 hdiff
  generalize α₁.fn u u u = a1
  generalize α₂.fn u u u = a2
  generalize val4 0 ⟨1, by decide⟩ = i1
  generalize val4 1 ⟨2, by decide⟩ = i2
  generalize val4 2 ⟨3, by decide⟩ = i3
  generalize val4 0 ⟨4, by decide⟩ = s1
  generalize val4 1 ⟨4, by decide⟩ = s2
  generalize val4 2 ⟨4, by decide⟩ = s3
  cases a1 <;> cases a2 <;> cases i1 <;> cases i2 <;> cases i3 <;>
    cases s1 <;> cases s2 <;> cases s3 <;> decide

private theorem nonTrivial2GroupSeparation_proof : NonTrivial2GroupSeparationWitness := by
  have hnotcoh : ¬ IsCohomologous3 z2TrivialCocycle z2NonTrivialCocycle := by
    rintro ⟨η, hη⟩
    have h := hη (true, false) (true, false) (true, false)
    dsimp only [z2TrivialCocycle, z2NonTrivialCocycle, coboundary2Grp, AbGrp.sub, z2AbGrp, z2x2Grp] at h
    have h1 : η.fn (false, false) (true, false) = false := η.norm1 (true, false)
    have h2 : η.fn (true, false) (false, false) = false := η.norm2 (true, false)
    change true =
      xor (xor (xor (η.fn (true, false) (true, false)) (η.fn (false, false) (true, false)))
               (η.fn (true, false) (false, false)))
          (η.fn (true, false) (true, false)) at h
    rw [h1, h2] at h
    revert h
    generalize η.fn (true, false) (true, false) = x
    cases x <;> decide
  have hne : z2CoboundaryCocycle.fn (true, false) (true, false) (false, true) ≠
      z2TrivialCocycle.fn (true, false) (true, false) (false, true) := by
    change true ≠ false
    decide
  refine ⟨hne, ?_, hnotcoh, ?_, ?_, ?_⟩
  · exact (cohomologicalClassification_proof z2x2Grp z2AbGrp z2TrivialCocycle z2CoboundaryCocycle).mp
      ⟨z2StepCochain, fun g₁ g₂ g₃ => by
        change xor (coboundary2Grp z2StepCochain g₁ g₂ g₃) false = coboundary2Grp z2StepCochain g₁ g₂ g₃
        cases coboundary2Grp z2StepCochain g₁ g₂ g₃ <;> rfl⟩
  · intro hiso
    exact hnotcoh ((cohomologicalClassification_proof z2x2Grp z2AbGrp z2TrivialCocycle z2NonTrivialCocycle).mpr hiso)
  · exact no_homotopy_z2_cocycle z2TrivialCocycle z2NonTrivialCocycle rfl
  · exact no_homotopy_z2_cocycle z2NonTrivialCocycle z2TrivialCocycle rfl

end Proofs

end OMA.S_mo_409332

theorem OMA.solution : type_of% @OMA.S_mo_409332.main :=
  ⟨OMA.S_mo_409332.doldKanAndUniversalBundle_proof,
   OMA.S_mo_409332.homotopyFiberDuskinNerve_proof,
   OMA.S_mo_409332.cohomologicalClassification_proof,
   OMA.S_mo_409332.nonTrivial2GroupSeparation_proof⟩
