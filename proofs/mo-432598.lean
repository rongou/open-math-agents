import OMAStatements.S_mo_432598

/-!
# Proof of MO-432598: Bar constructions and pushouts
-/

namespace OMA.P_mo_432598

open OMA.S_mo_432598

/-! ## Abelian Group Helpers -/

private lemma ab_add_zero {G : RawAbGrp} (hG : IsAbGrp G) (x : G.car) :
    G.add x G.zero = x := by
  rw [hG.add_comm, hG.zero_add]

private lemma ab_neg_add {G : RawAbGrp} (hG : IsAbGrp G) (x : G.car) :
    G.add (G.neg x) x = G.zero := by
  rw [hG.add_comm, hG.add_neg]

private lemma ab_add_left_cancel {G : RawAbGrp} (hG : IsAbGrp G) {a x y : G.car}
    (h : G.add a x = G.add a y) : x = y := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← hG.add_assoc, ← hG.add_assoc, ab_neg_add hG, hG.zero_add, hG.zero_add] at h1
  exact h1

private lemma ab_neg_unique {G : RawAbGrp} (hG : IsAbGrp G) {x y : G.car}
    (h : G.add x y = G.zero) : y = G.neg x := by
  apply ab_add_left_cancel hG (a := x)
  rw [h, hG.add_neg]

private lemma ab_neg_zero {G : RawAbGrp} (hG : IsAbGrp G) :
    G.neg G.zero = G.zero :=
  (ab_neg_unique hG (hG.zero_add G.zero)).symm

private lemma ab_neg_add_distrib {G : RawAbGrp} (hG : IsAbGrp G) (x y : G.car) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply ab_neg_unique hG
  calc
    G.add (G.add x y) (G.add (G.neg x) (G.neg y))
        = G.add (G.add x (G.neg x)) (G.add y (G.neg y)) := by
          rw [hG.add_assoc, ← hG.add_assoc y, hG.add_comm y (G.neg x), hG.add_assoc (G.neg x), ← hG.add_assoc]
    _ = G.add G.zero G.zero := by rw [hG.add_neg, hG.add_neg]
    _ = G.zero := hG.zero_add G.zero

private lemma ab_hom_zero {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    (f : G.car → H.car) (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) :
    f G.zero = H.zero := by
  apply ab_add_left_cancel hH (a := f G.zero)
  rw [← hf, hG.zero_add, ab_add_zero hH]

private lemma ab_hom_neg {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    (f : G.car → H.car) (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) (x : G.car) :
    f (G.neg x) = H.neg (f x) := by
  apply ab_neg_unique hH
  rw [← hf, hG.add_neg, ab_hom_zero hG hH f hf]

private def rngAbGrp (A : RawRng) : RawAbGrp where
  car := A.car
  zero := A.zero
  add := A.add
  neg := A.neg

private lemma rng_isAbGrp {A : RawRng} (hA : IsRng A) : IsAbGrp (rngAbGrp A) where
  add_assoc := hA.add_assoc
  zero_add := hA.zero_add
  add_neg := hA.add_neg
  add_comm := hA.add_comm

private lemma rng_mul_zero_left {A : RawRng} (hA : IsRng A) (x : A.car) :
    A.mul A.zero x = A.zero :=
  ab_hom_zero (rng_isAbGrp hA) (rng_isAbGrp hA) (fun a => A.mul a x)
    (fun a b => hA.mul_add_left a b x)

private lemma rng_mul_zero_right {A : RawRng} (hA : IsRng A) (x : A.car) :
    A.mul x A.zero = A.zero :=
  ab_hom_zero (rng_isAbGrp hA) (rng_isAbGrp hA) (fun b => A.mul x b)
    (fun a b => hA.mul_add_right x a b)

private lemma rng_hom_zero {A B : RawRng} (hA : IsRng A) (hB : IsRng B)
    (f : RngHom A B) (hf : IsRngHom f) : f.fn A.zero = B.zero :=
  ab_hom_zero (rng_isAbGrp hA) (rng_isAbGrp hB) f.fn hf.map_add

private lemma rng_hom_neg {A B : RawRng} (hA : IsRng A) (hB : IsRng B)
    (f : RngHom A B) (hf : IsRngHom f) (x : A.car) : f.fn (A.neg x) = B.neg (f.fn x) :=
  ab_hom_neg (rng_isAbGrp hA) (rng_isAbGrp hB) f.fn hf.map_add x

private def intAbGrp : RawAbGrp where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg

private lemma intAbGrp_isAbGrp : IsAbGrp intAbGrp where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm

/-! ## BarEq Algebra and Universal Property -/

private lemma barEq_add_congr_left {A : RawRng} {n : Nat} {x₁ x₂ : BarExpr A n}
    (y : BarExpr A n) (h : BarEq A n x₁ x₂) :
    BarEq A n (.add x₁ y) (.add x₂ y) := by
  induction h with
  | step hr => exact .step (.add_congr_left y hr)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private lemma barEq_add_congr_right {A : RawRng} {n : Nat} (x : BarExpr A n)
    {y₁ y₂ : BarExpr A n} (h : BarEq A n y₁ y₂) :
    BarEq A n (.add x y₁) (.add x y₂) := by
  induction h with
  | step hr => exact .step (.add_congr_right x hr)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private lemma barEq_add_congr {A : RawRng} {n : Nat} {x₁ x₂ y₁ y₂ : BarExpr A n}
    (hx : BarEq A n x₁ x₂) (hy : BarEq A n y₁ y₂) :
    BarEq A n (.add x₁ y₁) (.add x₂ y₂) :=
  .trans (barEq_add_congr_left y₁ hx) (barEq_add_congr_right x₂ hy)

private lemma barEq_neg_congr {A : RawRng} {n : Nat} {x₁ x₂ : BarExpr A n}
    (h : BarEq A n x₁ x₂) : BarEq A n (.neg x₁) (.neg x₂) := by
  induction h with
  | step hr => exact .step (.neg_congr hr)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private def barQuotAbGrp (A : RawRng) (n : Nat) : RawAbGrp where
  car := Quot (BarEq A n)
  zero := Quot.mk (BarEq A n) .zero
  add := Quot.lift₂ (fun x y => Quot.mk (BarEq A n) (.add x y))
    (fun _ _ _ h => Quot.sound (barEq_add_congr_right _ h))
    (fun _ _ _ h => Quot.sound (barEq_add_congr_left _ h))
  neg := Quot.lift (fun x => Quot.mk (BarEq A n) (.neg x))
    (fun _ _ h => Quot.sound (barEq_neg_congr h))

private lemma barQuotAbGrp_isAbGrp (A : RawRng) (n : Nat) : IsAbGrp (barQuotAbGrp A n) where
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (.step (.add_assoc a b c))
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (.step (.zero_add a))
  add_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (.step (.add_neg a))
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (.step (.add_comm a b))

private lemma barEq_add_zero {A : RawRng} {n : Nat} (x : BarExpr A n) :
    BarEq A n (.add x .zero) x :=
  .trans (.step (.add_comm x .zero)) (.step (.zero_add x))

private lemma barEq_neg_add {A : RawRng} {n : Nat} (x : BarExpr A n) :
    BarEq A n (.add (.neg x) x) .zero :=
  .trans (.step (.add_comm (.neg x) x)) (.step (.add_neg x))

private lemma barEq_add_left_cancel {A : RawRng} {n : Nat} {a x y : BarExpr A n}
    (h : BarEq A n (.add a x) (.add a y)) : BarEq A n x y := by
  have h1 : BarEq A n (.add (.neg a) (.add a x)) (.add (.neg a) (.add a y)) :=
    barEq_add_congr_right (.neg a) h
  have hL : BarEq A n (.add (.neg a) (.add a x)) x :=
    .trans (.symm (.step (.add_assoc (.neg a) a x)))
      (.trans (barEq_add_congr_left x (barEq_neg_add a)) (.step (.zero_add x)))
  have hR : BarEq A n (.add (.neg a) (.add a y)) y :=
    .trans (.symm (.step (.add_assoc (.neg a) a y)))
      (.trans (barEq_add_congr_left y (barEq_neg_add a)) (.step (.zero_add y)))
  exact .trans (.symm hL) (.trans h1 hR)

private lemma barEq_neg_unique {A : RawRng} {n : Nat} {x y : BarExpr A n}
    (h : BarEq A n (.add x y) .zero) : BarEq A n y (.neg x) :=
  barEq_add_left_cancel (a := x) (.trans h (.symm (.step (.add_neg x))))

private lemma barEq_neg_zero {A : RawRng} {n : Nat} :
    BarEq A n (.neg .zero) .zero :=
  .symm (barEq_neg_unique (.step (.zero_add .zero)))

private lemma barEq_neg_neg {A : RawRng} {n : Nat} (x : BarExpr A n) :
    BarEq A n (.neg (.neg x)) x :=
  .symm (barEq_neg_unique (barEq_neg_add x))

private lemma barEq_neg_add_distrib {A : RawRng} {n : Nat} (x y : BarExpr A n) :
    BarEq A n (.neg (.add x y)) (.add (.neg x) (.neg y)) := by
  apply BarEq.symm
  apply barEq_neg_unique
  have h1 : BarEq A n (.add (.add x y) (.add (.neg x) (.neg y)))
      (.add (.add x (.neg x)) (.add y (.neg y))) := by
    refine .trans (.step (.add_assoc x y (.add (.neg x) (.neg y)))) ?_
    refine .trans (barEq_add_congr_right x (.symm (.step (.add_assoc y (.neg x) (.neg y))))) ?_
    refine .trans (barEq_add_congr_right x (barEq_add_congr_left (.neg y) (.step (.add_comm y (.neg x))))) ?_
    refine .trans (barEq_add_congr_right x (.step (.add_assoc (.neg x) y (.neg y)))) ?_
    exact .symm (.step (.add_assoc x (.neg x) (.add y (.neg y))))
  exact .trans h1 (.trans (barEq_add_congr (.step (.add_neg x)) (.step (.add_neg y))) (.step (.zero_add .zero)))

private lemma barEq_add_four_swap {A : RawRng} {n : Nat} (a b c d : BarExpr A n) :
    BarEq A n (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) := by
  refine .trans (.step (.add_assoc a b (.add c d))) ?_
  refine .trans (barEq_add_congr_right a (.symm (.step (.add_assoc b c d)))) ?_
  refine .trans (barEq_add_congr_right a (barEq_add_congr_left d (.step (.add_comm b c)))) ?_
  refine .trans (barEq_add_congr_right a (.step (.add_assoc c b d))) ?_
  exact .symm (.step (.add_assoc a c (.add b d)))

private lemma updateFin_self_eq {α : Type} {n : Nat} (t : Fin n → α) (i : Fin n) :
    updateFin t i (t i) = t := by
  funext j
  unfold updateFin
  by_cases h : j.val = i.val
  · simp [Fin.ext h]
  · simp [h]

private lemma barEq_pure_zero {A : RawRng} (hA : IsRng A) {n : Nat}
    (t : Fin n → A.car) (i : Fin n) (hi : t i = A.zero) :
    BarEq A n (.pure t) .zero := by
  have ht : t = updateFin t i A.zero := by
    rw [← hi, updateFin_self_eq]
  rw [ht]
  have h1 : BarEq A n (.pure (updateFin t i (A.add A.zero A.zero)))
      (.add (.pure (updateFin t i A.zero)) (.pure (updateFin t i A.zero))) :=
    .step (.multilin_add i t A.zero A.zero)
  rw [hA.zero_add] at h1
  have h2 : BarEq A n (.add (.pure (updateFin t i A.zero)) .zero)
      (.add (.pure (updateFin t i A.zero)) (.pure (updateFin t i A.zero))) :=
    .trans (barEq_add_zero _) h1
  exact .symm (barEq_add_left_cancel h2)

private lemma barEq_pure_neg {A : RawRng} (hA : IsRng A) {n : Nat}
    (t : Fin n → A.car) (i : Fin n) (a : A.car) :
    BarEq A n (.pure (updateFin t i (A.neg a))) (.neg (.pure (updateFin t i a))) := by
  apply barEq_neg_unique
  have h1 : BarEq A n (.add (.pure (updateFin t i a)) (.pure (updateFin t i (A.neg a))))
      (.pure (updateFin t i (A.add a (A.neg a)))) :=
    .symm (.step (.multilin_add i t a (A.neg a)))
  rw [hA.add_neg] at h1
  refine .trans h1 (barEq_pure_zero hA (updateFin t i A.zero) i ?_)
  simp [updateFin]

private def barEval {A : RawRng} {n : Nat} (G : RawAbGrp) (φ : (Fin n → A.car) → G.car) :
    BarExpr A n → G.car
  | .zero => G.zero
  | .pure t => φ t
  | .add x y => G.add (barEval G φ x) (barEval G φ y)
  | .neg x => G.neg (barEval G φ x)

private lemma barEval_respects_barEq {A : RawRng} {n : Nat} (G : RawAbGrp) (hG : IsAbGrp G)
    (φ : (Fin n → A.car) → G.car)
    (hφ : ∀ (i : Fin n) (t : Fin n → A.car) (a b : A.car),
      φ (updateFin t i (A.add a b)) = G.add (φ (updateFin t i a)) (φ (updateFin t i b)))
    {x y : BarExpr A n} (h : BarEq A n x y) :
    barEval G φ x = barEval G φ y := by
  have hRel : ∀ {u v : BarExpr A n}, BarRel A n u v → barEval G φ u = barEval G φ v := by
    intro u v hr
    induction hr with
    | add_assoc a b c => exact hG.add_assoc _ _ _
    | zero_add a => exact hG.zero_add _
    | add_neg a => exact hG.add_neg _
    | add_comm a b => exact hG.add_comm _ _
    | add_congr_left _ _ ih => exact congrArg (fun z => G.add z _) ih
    | add_congr_right _ _ ih => exact congrArg (G.add _) ih
    | neg_congr _ ih => exact congrArg G.neg ih
    | multilin_add i t a b => exact hφ i t a b
  induction h with
  | step hr => exact hRel hr
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Part 1: Bar Differential Well-Definedness, b^2 = 0, Functoriality, and H_1 Pushout -/

private lemma contractTuple_updateFin {A : RawRng} (hA : IsRng A) {n : Nat}
    (k : Fin (n + 1)) (i : Fin (n + 2)) (t : Fin (n + 2) → A.car) (a b : A.car) :
    BarEq A (n + 1)
      (.pure (contractTuple A k (updateFin t i (A.add a b))))
      (.add (.pure (contractTuple A k (updateFin t i a)))
            (.pure (contractTuple A k (updateFin t i b)))) := by
  by_cases hlt : i.val < k.val
  · let i' : Fin (n + 1) := ⟨i.val, by omega⟩
    have hi' : i'.val = i.val := rfl
    have heq : ∀ v : A.car,
        contractTuple A k (updateFin t i v) =
          updateFin (contractTuple A k t) i' v := by
      intro v
      funext j
      unfold contractTuple updateFin
      by_cases hj1 : j.val < k.val
      · simp only [hj1, ↓reduceIte]
        by_cases hji : j.val = i.val <;> simp [i', hji]
      · simp only [hj1, ↓reduceIte]
        by_cases hj2 : j.val = k.val
        · have h1 : k.val ≠ i.val := by omega
          have h2 : k.val + 1 ≠ i.val := by omega
          have h3 : k.val ≠ i'.val := by omega
          simp [hj2, h1, h2, h3]
        · have h1 : j.val + 1 ≠ i.val := by omega
          have h2 : j.val ≠ i'.val := by omega
          simp [hj2, h1, h2]
    rw [heq (A.add a b), heq a, heq b]
    exact .step (.multilin_add i' (contractTuple A k t) a b)
  · by_cases heq_ik : i.val = k.val
    · have heq : ∀ v : A.car,
          contractTuple A k (updateFin t i v) =
            updateFin (contractTuple A k t) k (A.mul v (t ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) := by
        intro v
        funext j
        unfold contractTuple updateFin
        by_cases hj1 : j.val < k.val
        · have hji : j.val ≠ i.val := by omega
          have hjk : j.val ≠ k.val := by omega
          simp [hj1, hji, hjk]
        · simp only [hj1, ↓reduceIte]
          by_cases hj2 : j.val = k.val
          · have h2 : k.val + 1 ≠ i.val := by omega
            simp [hj2, heq_ik]
          · have h1 : j.val + 1 ≠ i.val := by omega
            simp [hj2, h1]
      rw [heq (A.add a b), heq a, heq b, hA.mul_add_left]
      exact .step (.multilin_add k (contractTuple A k t) _ _)
    · by_cases heq_ik1 : i.val = k.val + 1
      · have heq : ∀ v : A.car,
            contractTuple A k (updateFin t i v) =
              updateFin (contractTuple A k t) k
                (A.mul (t ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (n + 1))⟩) v) := by
          intro v
          funext j
          unfold contractTuple updateFin
          by_cases hj1 : j.val < k.val
          · have hji : j.val ≠ i.val := by omega
            have hjk : j.val ≠ k.val := by omega
            simp [hj1, hji, hjk]
          · simp only [hj1, ↓reduceIte]
            by_cases hj2 : j.val = k.val
            · have h1 : k.val ≠ i.val := by omega
              simp [hj2, heq_ik1]
            · have h1 : j.val + 1 ≠ i.val := by omega
              simp [hj2, h1]
        rw [heq (A.add a b), heq a, heq b, hA.mul_add_right]
        exact .step (.multilin_add k (contractTuple A k t) _ _)
      · let i' : Fin (n + 1) := ⟨i.val - 1, by omega⟩
        have hi' : i'.val = i.val - 1 := rfl
        have heq : ∀ v : A.car,
            contractTuple A k (updateFin t i v) =
              updateFin (contractTuple A k t) i' v := by
          intro v
          funext j
          unfold contractTuple updateFin
          by_cases hj1 : j.val < k.val
          · have hji : j.val ≠ i.val := by omega
            have hji' : j.val ≠ i'.val := by omega
            simp [hj1, hji, hji']
          · simp only [hj1, ↓reduceIte]
            by_cases hj2 : j.val = k.val
            · have h1 : k.val ≠ i.val := by omega
              have h2 : k.val + 1 ≠ i.val := by omega
              have h3 : k.val ≠ i'.val := by omega
              simp [hj2, h1, h2, h3]
            · simp only [hj2, ↓reduceIte]
              by_cases hji' : j.val = i'.val
              · have h1 : i'.val + 1 = i.val := by omega
                simp [hji', h1]
              · have h1 : j.val + 1 ≠ i.val := by omega
                simp [hji', h1]
        rw [heq (A.add a b), heq a, heq b]
        exact .step (.multilin_add i' (contractTuple A k t) a b)

private lemma barDiffSum_updateFin {A : RawRng} (hA : IsRng A) {n : Nat}
    (i : Fin (n + 2)) (t : Fin (n + 2) → A.car) (a b : A.car) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      BarEq A (n + 1)
        (barDiffSum A (updateFin t i (A.add a b)) k hk)
        (.add (barDiffSum A (updateFin t i a) k hk)
              (barDiffSum A (updateFin t i b) k hk))
  | 0, _ => .symm (.step (.zero_add .zero))
  | k + 1, hk => by
    dsimp only [barDiffSum]
    have ih := barDiffSum_updateFin hA i t a b k (Nat.le_of_lt hk)
    have hterm := contractTuple_updateFin hA ⟨k, hk⟩ i t a b
    by_cases hpar : k % 2 = 0
    · simp only [hpar, ↓reduceIte]
      exact .trans (barEq_add_congr ih hterm) (barEq_add_four_swap _ _ _ _)
    · simp only [hpar, ↓reduceIte]
      have hneg := BarEq.trans (barEq_neg_congr hterm) (barEq_neg_add_distrib _ _)
      exact .trans (barEq_add_congr ih hneg) (barEq_add_four_swap _ _ _ _)

private lemma barDiff_respects_barEq {A : RawRng} (hA : IsRng A) (n : Nat)
    {x y : BarExpr A (n + 2)} (h : BarEq A (n + 2) x y) :
    BarEq A (n + 1) (barDiff A n x) (barDiff A n y) := by
  have hRel : ∀ {u v : BarExpr A (n + 2)}, BarRel A (n + 2) u v →
      BarEq A (n + 1) (barDiff A n u) (barDiff A n v) := by
    intro u v hr
    induction hr with
    | add_assoc a b c => exact .step (.add_assoc _ _ _)
    | zero_add a => exact .step (.zero_add _)
    | add_neg a => exact .step (.add_neg _)
    | add_comm a b => exact .step (.add_comm _ _)
    | add_congr_left _ _ ih => exact barEq_add_congr_left _ ih
    | add_congr_right _ _ ih => exact barEq_add_congr_right _ ih
    | neg_congr _ ih => exact barEq_neg_congr ih
    | multilin_add i t a b => exact barDiffSum_updateFin hA i t a b (n + 1) (Nat.le_refl _)
  induction h with
  | step hr => exact hRel hr
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private lemma contractTuple_simplicial {A : RawRng} (hA : IsRng A) {n : Nat}
    (t : Fin (n + 3) → A.car) (i j : Nat) (hi : i < n + 1) (hj : j ≤ i) :
    contractTuple A ⟨j, by omega⟩ (contractTuple A ⟨i + 1, by omega⟩ t) =
      contractTuple A ⟨i, hi⟩ (contractTuple A ⟨j, by omega⟩ t) := by
  funext m
  unfold contractTuple
  by_cases hji : j = i
  · subst hji
    by_cases hm1 : m.val < j
    · have hm2 : m.val < j + 1 := by omega
      simp [hm1, hm2]
    · by_cases hm2 : m.val = j
      · have h0 : ¬ (j < j) := Nat.lt_irrefl j
        have h1 : j < j + 1 := by omega
        have h2 : ¬ (j + 1 < j + 1) := by omega
        have h3 : ¬ (j + 1 < j) := by omega
        have h4 : j + 1 ≠ j := by omega
        simp only [hm2, ↓reduceIte, h0, h1, h2, h3, h4]
        exact (hA.mul_assoc _ _ _).symm
      · have h1 : ¬ (m.val + 1 < j + 1) := by omega
        have h2 : m.val + 1 ≠ j + 1 := by omega
        have h3 : ¬ (m.val + 1 < j) := by omega
        have h4 : m.val + 1 ≠ j := by omega
        simp [hm1, hm2, h1, h3, h4]
  · by_cases hm_lt_j : m.val < j
    · have hm_lt_i : m.val < i := by omega
      have hm_lt_i1 : m.val < i + 1 := by omega
      simp [hm_lt_j, hm_lt_i, hm_lt_i1]
    · by_cases hm_eq_j : m.val = j
      · have h1 : j < i := by omega
        have h2 : j < i + 1 := by omega
        have h3 : j + 1 < i + 1 := by omega
        simp [hm_eq_j, h1, h2, h3]
      · by_cases hm_lt_i : m.val < i
        · have h1 : m.val + 1 < i + 1 := by omega
          simp [hm_lt_j, hm_eq_j, hm_lt_i, h1]
        · by_cases hm_eq_i : m.val = i
          · have h1 : ¬ (i + 1 < i + 1) := by omega
            have h2 : ¬ (i < j) := by omega
            have h3 : i ≠ j := by omega
            have h4 : ¬ (i + 1 < j) := by omega
            have h5 : i + 1 ≠ j := by omega
            simp [hm_eq_i, h1, h2, h3, h4, h5]
          · have h1 : ¬ (m.val + 1 < i + 1) := by omega
            have h2 : m.val + 1 ≠ i + 1 := by omega
            have h3 : ¬ (m.val + 1 < j) := by omega
            have h4 : m.val + 1 ≠ j := by omega
            simp [hm_lt_j, hm_eq_j, hm_lt_i, hm_eq_i, h1, h3, h4]

private def barSum {A : RawRng} {m : Nat} (f : Nat → BarExpr A m) : Nat → BarExpr A m
  | 0 => .zero
  | k + 1 => .add (barSum f k) (f k)

private lemma barSum_congr {A : RawRng} {m : Nat} (f g : Nat → BarExpr A m) :
    ∀ k : Nat, (∀ i, i < k → BarEq A m (f i) (g i)) →
      BarEq A m (barSum f k) (barSum g k)
  | 0, _ => .refl .zero
  | k + 1, h =>
    barEq_add_congr
      (barSum_congr f g k (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h k (Nat.lt_succ_self k))

private lemma barSum_zero {A : RawRng} {m : Nat} (f : Nat → BarExpr A m) :
    ∀ k : Nat, (∀ i, i < k → BarEq A m (f i) .zero) →
      BarEq A m (barSum f k) .zero
  | 0, _ => .refl .zero
  | k + 1, h =>
    .trans (barEq_add_congr (barSum_zero f k (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h k (Nat.lt_succ_self k))) (.step (.zero_add .zero))

private lemma barSum_add {A : RawRng} {m : Nat} (f g : Nat → BarExpr A m) :
    ∀ k : Nat, BarEq A m (barSum (fun i => .add (f i) (g i)) k)
      (.add (barSum f k) (barSum g k))
  | 0 => .symm (.step (.zero_add .zero))
  | k + 1 =>
    .trans (barEq_add_congr_left _ (barSum_add f g k)) (barEq_add_four_swap _ _ _ _)

private lemma barSum_neg {A : RawRng} {m : Nat} (f : Nat → BarExpr A m) :
    ∀ k : Nat, BarEq A m (.neg (barSum f k)) (barSum (fun i => .neg (f i)) k)
  | 0 => barEq_neg_zero
  | k + 1 => .trans (barEq_neg_add_distrib _ _) (barEq_add_congr_left _ (barSum_neg f k))

private lemma barSum_antisymm_cancel {A : RawRng} {m : Nat} (F : Nat → Nat → BarExpr A m)
    (hF : ∀ j i, j ≤ i → BarEq A m (F (i + 1) j) (.neg (F j i))) :
    ∀ k : Nat, BarEq A m (barSum (fun i => barSum (fun j => F i j) k) (k + 1)) .zero
  | 0 => .trans (.step (.zero_add .zero)) (.refl .zero)
  | k + 1 => by
    dsimp only [barSum]
    have hsplit : BarEq A m
        (barSum (fun i => .add (barSum (fun j => F i j) k) (F i k)) (k + 1))
        (.add (barSum (fun i => barSum (fun j => F i j) k) (k + 1))
              (barSum (fun i => F i k) (k + 1))) :=
      barSum_add (fun i => barSum (fun j => F i j) k) (fun i => F i k) (k + 1)
    have ih := barSum_antisymm_cancel F hF k
    have h1 : BarEq A m
        (.add (barSum (fun i => .add (barSum (fun j => F i j) k) (F i k)) (k + 1))
              (.add (barSum (fun j => F (k + 1) j) k) (F (k + 1) k)))
        (.add (barSum (fun i => F i k) (k + 1))
              (barSum (fun j => F (k + 1) j) (k + 1))) := by
      refine .trans (barEq_add_congr_left _ (.trans hsplit (.trans (barEq_add_congr_left _ ih) (.step (.zero_add _))))) ?_
      exact .refl _
    have h2 : BarEq A m
        (.add (barSum (fun i => F i k) (k + 1)) (barSum (fun j => F (k + 1) j) (k + 1)))
        (barSum (fun j => .add (F j k) (F (k + 1) j)) (k + 1)) :=
      .symm (barSum_add (fun j => F j k) (fun j => F (k + 1) j) (k + 1))
    have h3 : BarEq A m (barSum (fun j => .add (F j k) (F (k + 1) j)) (k + 1)) .zero := by
      apply barSum_zero
      intro j hj
      exact .trans (barEq_add_congr_right _ (hF j k (by omega))) (.step (.add_neg _))
    exact .trans h1 (.trans h2 h3)

private lemma barDiff_barDiffSum_eq_barSum {A : RawRng} {n : Nat}
    (t : Fin (n + 3) → A.car) :
    ∀ (k : Nat) (hk : k ≤ n + 2),
      BarEq A (n + 1)
        (barDiff A n (barDiffSum A t k hk))
        (barSum (fun i =>
          if hi : i < n + 2 then
            barSum (fun j =>
              if hj : j < n + 1 then
                let term := BarExpr.pure (contractTuple A ⟨j, hj⟩ (contractTuple A ⟨i, hi⟩ t))
                if (i + j) % 2 = 0 then term else .neg term
              else .zero) (n + 1)
          else .zero) k)
  | 0, _ => .refl .zero
  | k + 1, hk => by
    dsimp only [barDiffSum, barDiff, barSum]
    have ih := barDiff_barDiffSum_eq_barSum t k (Nat.le_of_lt hk)
    have hrow : ∀ (m : Nat) (hm : m ≤ n + 1),
        BarEq A (n + 1)
          (barDiffSum A (contractTuple A ⟨k, hk⟩ t) m hm)
          (barSum (fun j =>
            if hj : j < n + 1 then
              let term := BarExpr.pure (contractTuple A ⟨j, hj⟩ (contractTuple A ⟨k, hk⟩ t))
              if j % 2 = 0 then term else .neg term
            else .zero) m) := by
      intro m
      induction m with
      | zero => intro _; exact .refl .zero
      | succ m ihm =>
        intro hm
        dsimp only [barDiffSum, barSum]
        have hm' : m < n + 1 := hm
        simp only [hm', ↓reduceDIte]
        exact barEq_add_congr_left _ (ihm (Nat.le_of_lt hm))
    have hlast : BarEq A (n + 1)
        (barDiff A n (if k % 2 = 0 then BarExpr.pure (contractTuple A ⟨k, hk⟩ t)
                      else BarExpr.neg (BarExpr.pure (contractTuple A ⟨k, hk⟩ t))))
        (if hi : k < n + 2 then
          barSum (fun j =>
            if hj : j < n + 1 then
              let term := BarExpr.pure (contractTuple A ⟨j, hj⟩ (contractTuple A ⟨k, hi⟩ t))
              if (k + j) % 2 = 0 then term else .neg term
            else .zero) (n + 1)
         else .zero) := by
      have hklt : k < n + 2 := hk
      simp only [hklt, ↓reduceDIte]
      by_cases hpar : k % 2 = 0
      · simp only [hpar, ↓reduceIte, barDiff]
        refine .trans (hrow (n + 1) (Nat.le_refl _)) (barSum_congr _ _ (n + 1) ?_)
        intro j hj
        simp only [hj, ↓reduceDIte]
        by_cases hjpar : j % 2 = 0
        · have hkj : (k + j) % 2 = 0 := by omega
          simp only [hjpar, hkj, ↓reduceIte]
          exact .refl _
        · have hkj : (k + j) % 2 ≠ 0 := by omega
          simp only [hjpar, hkj, ↓reduceIte]
          exact .refl _
      · simp only [hpar, ↓reduceIte, barDiff]
        refine .trans (barEq_neg_congr (hrow (n + 1) (Nat.le_refl _))) ?_
        refine .trans (barSum_neg _ (n + 1)) (barSum_congr _ _ (n + 1) ?_)
        intro j hj
        simp only [hj, ↓reduceDIte]
        by_cases hjpar : j % 2 = 0
        · have hkj : (k + j) % 2 ≠ 0 := by omega
          simp only [hjpar, hkj, ↓reduceIte]
          exact .refl _
        · have hkj : (k + j) % 2 = 0 := by omega
          simp only [hjpar, hkj, ↓reduceIte]
          exact barEq_neg_neg _
    exact barEq_add_congr ih hlast

private lemma barDiff_sq_zero {A : RawRng} (hA : IsRng A) (n : Nat) :
    ∀ x : BarExpr A (n + 3), BarEq A (n + 1) (barDiff A n (barDiff A (n + 1) x)) .zero
  | .zero => .refl .zero
  | .add x y =>
    .trans (barEq_add_congr (barDiff_sq_zero hA n x) (barDiff_sq_zero hA n y)) (.step (.zero_add .zero))
  | .neg x => .trans (barEq_neg_congr (barDiff_sq_zero hA n x)) barEq_neg_zero
  | .pure t => by
    dsimp only [barDiff]
    refine .trans (barDiff_barDiffSum_eq_barSum t (n + 2) (Nat.le_refl _)) ?_
    let F : Nat → Nat → BarExpr A (n + 1) := fun i j =>
      if hi : i < n + 2 then
        if hj : j < n + 1 then
          let term := BarExpr.pure (contractTuple A ⟨j, hj⟩ (contractTuple A ⟨i, hi⟩ t))
          if (i + j) % 2 = 0 then term else .neg term
        else .zero
      else .zero
    have heq : BarEq A (n + 1)
        (barSum (fun i =>
          if hi : i < n + 2 then
            barSum (fun j =>
              if hj : j < n + 1 then
                let term := BarExpr.pure (contractTuple A ⟨j, hj⟩ (contractTuple A ⟨i, hi⟩ t))
                if (i + j) % 2 = 0 then term else .neg term
              else .zero) (n + 1)
          else .zero) (n + 2))
        (barSum (fun i => barSum (fun j => F i j) (n + 1)) (n + 2)) := by
      apply barSum_congr
      intro i hi
      simp only [F, hi, ↓reduceDIte]
      exact .refl _
    refine .trans heq (barSum_antisymm_cancel F ?_ (n + 1))
    intro j i hji
    by_cases hi : i < n + 1
    · have hi1 : i + 1 < n + 2 := by omega
      have hj1 : j < n + 1 := by omega
      have hj2 : j < n + 2 := by omega
      simp only [F, hi, hi1, hj1, hj2, ↓reduceDIte]
      rw [contractTuple_simplicial hA t i j hi hji]
      by_cases hpar : (j + i) % 2 = 0
      · have hpar' : (i + 1 + j) % 2 ≠ 0 := by omega
        simp only [hpar, hpar', ↓reduceIte]
        exact .refl _
      · have hpar' : (i + 1 + j) % 2 = 0 := by omega
        simp only [hpar, hpar', ↓reduceIte]
        exact .symm (barEq_neg_neg _)
    · have hi1 : ¬ (i + 1 < n + 2) := by omega
      simp only [F, hi, hi1, ↓reduceDIte]
      by_cases hj2 : j < n + 2
      · simp only [hj2, ↓reduceDIte]
        exact .symm barEq_neg_zero
      · simp only [hj2, ↓reduceDIte]
        exact .symm barEq_neg_zero

private lemma barMap_respects_barEq {A B : RawRng} (f : RngHom A B) (hf : IsRngHom f)
    (n : Nat) {x y : BarExpr A n} (h : BarEq A n x y) :
    BarEq B n (barMap f n x) (barMap f n y) := by
  have hRel : ∀ {u v : BarExpr A n}, BarRel A n u v →
      BarEq B n (barMap f n u) (barMap f n v) := by
    intro u v hr
    induction hr with
    | add_assoc a b c => exact .step (.add_assoc _ _ _)
    | zero_add a => exact .step (.zero_add _)
    | add_neg a => exact .step (.add_neg _)
    | add_comm a b => exact .step (.add_comm _ _)
    | add_congr_left _ _ ih => exact barEq_add_congr_left _ ih
    | add_congr_right _ _ ih => exact barEq_add_congr_right _ ih
    | neg_congr _ ih => exact barEq_neg_congr ih
    | multilin_add i t a b =>
      dsimp only [barMap]
      have hupd : ∀ v : A.car,
          (fun j => f.fn (updateFin t i v j)) = updateFin (fun j => f.fn (t j)) i (f.fn v) := by
        intro v
        funext j
        unfold updateFin
        by_cases hj : j.val = i.val <;> simp [hj]
      rw [hupd (A.add a b), hupd a, hupd b, hf.map_add]
      exact .step (.multilin_add i (fun j => f.fn (t j)) (f.fn a) (f.fn b))
  induction h with
  | step hr => exact hRel hr
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private lemma barMap_barDiffSum {A B : RawRng} (f : RngHom A B) (hf : IsRngHom f) {n : Nat}
    (t : Fin (n + 2) → A.car) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      barDiffSum B (fun i => f.fn (t i)) k hk = barMap f (n + 1) (barDiffSum A t k hk)
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [barDiffSum, barMap]
    have hct : contractTuple B ⟨k, hk⟩ (fun i => f.fn (t i)) =
        fun j => f.fn (contractTuple A ⟨k, hk⟩ t j) := by
      funext j
      unfold contractTuple
      by_cases h1 : j.val < k
      · simp [h1]
      · by_cases h2 : j.val = k
        · simp [h2, hf.map_mul]
        · simp [h1, h2]
    rw [barMap_barDiffSum f hf t k (Nat.le_of_lt hk)]
    by_cases hpar : k % 2 = 0
    · simp [hpar, barMap, hct]
    · simp [hpar, barMap, hct]

private lemma barMap_comm_barDiff {A B : RawRng} (f : RngHom A B) (hf : IsRngHom f) (n : Nat) :
    ∀ x : BarExpr A (n + 2),
      BarEq B (n + 1) (barDiff B n (barMap f (n + 2) x)) (barMap f (n + 1) (barDiff A n x))
  | .zero => .refl .zero
  | .pure t => by
    dsimp only [barMap, barDiff]
    rw [barMap_barDiffSum f hf t (n + 1) (Nat.le_refl _)]
    exact .refl _
  | .add x y => barEq_add_congr (barMap_comm_barDiff f hf n x) (barMap_comm_barDiff f hf n y)
  | .neg x => barEq_neg_congr (barMap_comm_barDiff f hf n x)

private lemma barMap_id (A : RawRng) (n : Nat) :
    ∀ x : BarExpr A n, barMap (rngId A) n x = x
  | .zero => rfl
  | .pure _ => rfl
  | .add x y => by dsimp only [barMap]; rw [barMap_id A n x, barMap_id A n y]
  | .neg x => by dsimp only [barMap]; rw [barMap_id A n x]

private lemma barMap_comp {A B C : RawRng} (g : RngHom B C) (f : RngHom A B) (n : Nat) :
    ∀ x : BarExpr A n, barMap (rngComp g f) n x = barMap g n (barMap f n x)
  | .zero => rfl
  | .pure _ => rfl
  | .add x y => by dsimp only [barMap]; rw [barMap_comp g f n x, barMap_comp g f n y]
  | .neg x => by dsimp only [barMap]; rw [barMap_comp g f n x]

/-! ## H_1(B(-)) Pushout Preservation via Square-Zero Right Adjoint -/

private def sqZeroRng (D : RawAbGrp) : RawRng where
  car := D.car
  zero := D.zero
  add := D.add
  neg := D.neg
  mul _ _ := D.zero

private lemma sqZeroRng_isRng {D : RawAbGrp} (hD : IsAbGrp D) : IsRng (sqZeroRng D) where
  add_assoc := hD.add_assoc
  zero_add := hD.zero_add
  add_neg := hD.add_neg
  add_comm := hD.add_comm
  mul_assoc _ _ _ := rfl
  mul_add_left _ _ _ := (hD.zero_add D.zero).symm
  mul_add_right _ _ _ := (hD.zero_add D.zero).symm

private lemma barH1Map_isAbHom_aux {A B : RawRng} (hA : IsRng A) (hB : IsRng B)
    (f : RngHom A B) (hf : IsRngHom f) :
    ∃ hf1 : AbHom (barH1Grp A) (barH1Grp B),
      IsAbHom hf1 ∧ ∀ a, hf1.fn (barH1Quot A a) = barH1Quot B (f.fn a) := by
  let fn : (barH1Grp A).car → (barH1Grp B).car :=
    Quot.lift (fun a => barH1Quot B (f.fn a)) (by
      intro x y h
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | add_congr _ _ ih1 ih2 =>
        rw [hf.map_add, hf.map_add]
        change (barH1Grp B).add (barH1Quot B (f.fn _)) (barH1Quot B (f.fn _)) =
          (barH1Grp B).add (barH1Quot B (f.fn _)) (barH1Quot B (f.fn _))
        rw [ih1, ih2]
      | neg_congr _ ih =>
        rw [rng_hom_neg hA hB f hf, rng_hom_neg hA hB f hf]
        change (barH1Grp B).neg (barH1Quot B (f.fn _)) = (barH1Grp B).neg (barH1Quot B (f.fn _))
        rw [ih]
      | prod_zero a b =>
        rw [hf.map_mul, rng_hom_zero hA hB f hf]
        exact Quot.sound (H1Rel.prod_zero (f.fn a) (f.fn b)))
  refine ⟨⟨fn⟩, ⟨fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    change barH1Quot B (f.fn (A.add a b)) = barH1Quot B (B.add (f.fn a) (f.fn b))
    rw [hf.map_add]⟩, fun _ => rfl⟩

private lemma barH1_preserves_pushout
    {C A B P : RawRng} (f : RngHom C A) (g : RngHom C B) (iA : RngHom A P) (iB : RngHom B P)
    (hC : IsRng C) (hA : IsRng A) (hB : IsRng B) (hP : IsRng P)
    (hpo : IsRngPushout f g iA iB) :
    ∃ (hf : AbHom (barH1Grp C) (barH1Grp A))
      (hg : AbHom (barH1Grp C) (barH1Grp B))
      (hiA : AbHom (barH1Grp A) (barH1Grp P))
      (hiB : AbHom (barH1Grp B) (barH1Grp P)),
      (∀ c, hf.fn (barH1Quot C c) = barH1Quot A (f.fn c)) ∧
      (∀ c, hg.fn (barH1Quot C c) = barH1Quot B (g.fn c)) ∧
      (∀ a, hiA.fn (barH1Quot A a) = barH1Quot P (iA.fn a)) ∧
      (∀ b, hiB.fn (barH1Quot B b) = barH1Quot P (iB.fn b)) ∧
      IsAbPushout hf hg hiA hiB := by
  rcases hpo with ⟨hf_h, hg_h, hiA_h, hiB_h, hcomm, huniv⟩
  obtain ⟨hf1, hfh1, hfq⟩ := barH1Map_isAbHom_aux hC hA f hf_h
  obtain ⟨hg1, hgh1, hgq⟩ := barH1Map_isAbHom_aux hC hB g hg_h
  obtain ⟨hiA1, hiAh1, hiAq⟩ := barH1Map_isAbHom_aux hA hP iA hiA_h
  obtain ⟨hiB1, hiBh1, hiBq⟩ := barH1Map_isAbHom_aux hB hP iB hiB_h
  refine ⟨hf1, hg1, hiA1, hiB1, hfq, hgq, hiAq, hiBq, hfh1, hgh1, hiAh1, hiBh1, ?_, ?_⟩
  · intro c
    induction c using Quot.ind with | _ x =>
    change hiA1.fn (hf1.fn (barH1Quot C x)) = hiB1.fn (hg1.fn (barH1Quot C x))
    rw [hfq, hiAq, hgq, hiBq, hcomm x]
  · intro D hD uA uB huA huB hcomp
    have hbarA_ab : IsAbGrp (barH1Grp A) :=
      { add_assoc := fun x y z => by
          induction x using Quot.ind with | _ a =>
          induction y using Quot.ind with | _ b =>
          induction z using Quot.ind with | _ c =>
          exact congrArg (barH1Quot A) (hA.add_assoc a b c)
        zero_add := fun x => by
          induction x using Quot.ind with | _ a =>
          exact congrArg (barH1Quot A) (hA.zero_add a)
        add_neg := fun x => by
          induction x using Quot.ind with | _ a =>
          exact congrArg (barH1Quot A) (hA.add_neg a)
        add_comm := fun x y => by
          induction x using Quot.ind with | _ a =>
          induction y using Quot.ind with | _ b =>
          exact congrArg (barH1Quot A) (hA.add_comm a b) }
    have hbarB_ab : IsAbGrp (barH1Grp B) :=
      { add_assoc := fun x y z => by
          induction x using Quot.ind with | _ a =>
          induction y using Quot.ind with | _ b =>
          induction z using Quot.ind with | _ c =>
          exact congrArg (barH1Quot B) (hB.add_assoc a b c)
        zero_add := fun x => by
          induction x using Quot.ind with | _ a =>
          exact congrArg (barH1Quot B) (hB.zero_add a)
        add_neg := fun x => by
          induction x using Quot.ind with | _ a =>
          exact congrArg (barH1Quot B) (hB.add_neg a)
        add_comm := fun x y => by
          induction x using Quot.ind with | _ a =>
          induction y using Quot.ind with | _ b =>
          exact congrArg (barH1Quot B) (hB.add_comm a b) }
    let uA' : RngHom A (sqZeroRng D) := ⟨fun a => uA.fn (barH1Quot A a)⟩
    let uB' : RngHom B (sqZeroRng D) := ⟨fun b => uB.fn (barH1Quot B b)⟩
    have huA' : IsRngHom uA' :=
      { map_add := fun x y => huA.map_add (barH1Quot A x) (barH1Quot A y)
        map_mul := fun x y => by
          dsimp only [uA', sqZeroRng]
          rw [show barH1Quot A (A.mul x y) = (barH1Grp A).zero from Quot.sound (H1Rel.prod_zero x y)]
          exact ab_hom_zero hbarA_ab hD uA.fn huA.map_add }
    have huB' : IsRngHom uB' :=
      { map_add := fun x y => huB.map_add (barH1Quot B x) (barH1Quot B y)
        map_mul := fun x y => by
          dsimp only [uB', sqZeroRng]
          rw [show barH1Quot B (B.mul x y) = (barH1Grp B).zero from Quot.sound (H1Rel.prod_zero x y)]
          exact ab_hom_zero hbarB_ab hD uB.fn huB.map_add }
    have hcomp' : ∀ c, uA'.fn (f.fn c) = uB'.fn (g.fn c) := by
      intro c
      dsimp only [uA', uB']
      rw [← hfq, ← hgq]
      exact hcomp (barH1Quot C c)
    obtain ⟨u', ⟨hu'_hom, hu'_A, hu'_B⟩, hu'_uniq⟩ :=
      huniv (sqZeroRng D) (sqZeroRng_isRng hD) uA' uB' huA' huB' hcomp'
    let u : AbHom (barH1Grp P) D :=
      ⟨Quot.lift u'.fn (by
        intro x y h
        induction h with
        | refl _ => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
        | add_congr _ _ ih1 ih2 =>
          rw [hu'_hom.map_add, hu'_hom.map_add, ih1, ih2]
        | neg_congr _ ih =>
          rw [rng_hom_neg hP (sqZeroRng_isRng hD) u' hu'_hom,
              rng_hom_neg hP (sqZeroRng_isRng hD) u' hu'_hom, ih]
        | prod_zero a b =>
          rw [hu'_hom.map_mul, rng_hom_zero hP (sqZeroRng_isRng hD) u' hu'_hom]
          rfl)⟩
    have hu_hom : IsAbHom u :=
      ⟨fun x y => by
        induction x using Quot.ind with | _ a =>
        induction y using Quot.ind with | _ b =>
        exact hu'_hom.map_add a b⟩
    refine ⟨u, ⟨hu_hom, ?_, ?_⟩, ?_⟩
    · intro a
      induction a using Quot.ind with | _ x =>
      change u.fn (hiA1.fn (barH1Quot A x)) = uA.fn (barH1Quot A x)
      rw [hiAq]
      exact hu'_A x
    · intro b
      induction b using Quot.ind with | _ x =>
      change u.fn (hiB1.fn (barH1Quot B x)) = uB.fn (barH1Quot B x)
      rw [hiBq]
      exact hu'_B x
    · intro v ⟨hv_hom, hv_A, hv_B⟩
      have hbarP_ab : IsAbGrp (barH1Grp P) :=
        { add_assoc := fun x y z => by
            induction x using Quot.ind with | _ a =>
            induction y using Quot.ind with | _ b =>
            induction z using Quot.ind with | _ c =>
            exact congrArg (barH1Quot P) (hP.add_assoc a b c)
          zero_add := fun x => by
            induction x using Quot.ind with | _ a =>
            exact congrArg (barH1Quot P) (hP.zero_add a)
          add_neg := fun x => by
            induction x using Quot.ind with | _ a =>
            exact congrArg (barH1Quot P) (hP.add_neg a)
          add_comm := fun x y => by
            induction x using Quot.ind with | _ a =>
            induction y using Quot.ind with | _ b =>
            exact congrArg (barH1Quot P) (hP.add_comm a b) }
      let v' : RngHom P (sqZeroRng D) := ⟨fun p => v.fn (barH1Quot P p)⟩
      have hv'_hom : IsRngHom v' :=
        { map_add := fun x y => hv_hom.map_add (barH1Quot P x) (barH1Quot P y)
          map_mul := fun x y => by
            dsimp only [v', sqZeroRng]
            rw [show barH1Quot P (P.mul x y) = (barH1Grp P).zero from Quot.sound (H1Rel.prod_zero x y)]
            exact ab_hom_zero hbarP_ab hD v.fn hv_hom.map_add }
      have hv'_eq : v' = u' := hu'_uniq v' ⟨hv'_hom,
        fun a => by dsimp only [v', uA']; rw [← hiAq]; exact hv_A (barH1Quot A a),
        fun b => by dsimp only [v', uB']; rw [← hiBq]; exact hv_B (barH1Quot B b)⟩
      cases v with | mk vfn =>
      dsimp only [u]
      congr 1
      funext q
      induction q using Quot.ind with | _ p =>
      exact congrFun (congrArg RngHom.fn hv'_eq) p

private lemma prove_part1 : part1_bar_functor_and_h1_pushout :=
  ⟨fun _ hA => ⟨fun n _ _ h => barDiff_respects_barEq hA n h, fun n x => barDiff_sq_zero hA n x⟩,
   fun _ _ f _ _ hf => ⟨fun n _ _ h => barMap_respects_barEq f hf n h, fun n x => barMap_comm_barDiff f hf n x⟩,
   barMap_id,
   fun _ _ _ g f n x => barMap_comp g f n x,
   fun _ _ _ _ f g iA iB hC hA hB hP hpo => barH1_preserves_pushout f g iA iB hC hA hB hP hpo⟩

/-! ## Part 2: Free Non-Unital Algebras, Coproduct Pushout, and H_2(B(freeRng α)) = 0 -/

private lemma zeroRng_isRng : IsRng zeroRng where
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  add_comm _ _ := rfl
  mul_assoc _ _ _ := rfl
  mul_add_left _ _ _ := rfl
  mul_add_right _ _ _ := rfl

private lemma dualRng_isRng : IsRng dualRng where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm
  mul_assoc _ _ _ := rfl
  mul_add_left _ _ _ := rfl
  mul_add_right _ _ _ := rfl

private lemma freeRng_isRng (α : Type) : IsRng (freeRng α) where
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (FreeRel.add_assoc a b c)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (FreeRel.zero_add a)
  add_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (FreeRel.add_neg a)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (FreeRel.add_comm a b)
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (FreeRel.mul_assoc a b c)
  mul_add_left := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (FreeRel.mul_add_left a b c)
  mul_add_right := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (FreeRel.mul_add_right a b c)

private def freeEvalExpr {α : Type} (D : RawRng) (φ : α → D.car) : FreeExpr α → D.car
  | .zero => D.zero
  | .gen a => φ a
  | .add x y => D.add (freeEvalExpr D φ x) (freeEvalExpr D φ y)
  | .neg x => D.neg (freeEvalExpr D φ x)
  | .mul x y => D.mul (freeEvalExpr D φ x) (freeEvalExpr D φ y)

private def freeLift {α : Type} (D : RawRng) (hD : IsRng D) (φ : α → D.car) :
    RngHom (freeRng α) D where
  fn := Quot.lift (freeEvalExpr D φ) (by
    intro x y hr
    induction hr with
    | add_assoc _ _ _ => exact hD.add_assoc _ _ _
    | zero_add _ => exact hD.zero_add _
    | add_neg _ => exact hD.add_neg _
    | add_comm _ _ => exact hD.add_comm _ _
    | mul_assoc _ _ _ => exact hD.mul_assoc _ _ _
    | mul_add_left _ _ _ => exact hD.mul_add_left _ _ _
    | mul_add_right _ _ _ => exact hD.mul_add_right _ _ _
    | add_congr_left _ _ ih => exact congrArg (fun z => D.add z _) ih
    | add_congr_right _ _ ih => exact congrArg (D.add _) ih
    | neg_congr _ ih => exact congrArg D.neg ih
    | mul_congr_left _ _ ih => exact congrArg (fun z => D.mul z _) ih
    | mul_congr_right _ _ ih => exact congrArg (D.mul _) ih)

private lemma freeLift_isRngHom {α : Type} (D : RawRng) (hD : IsRng D) (φ : α → D.car) :
    IsRngHom (freeLift D hD φ) where
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    rfl
  map_mul := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    rfl

private lemma freeLift_gen {α : Type} (D : RawRng) (hD : IsRng D) (φ : α → D.car) (a : α) :
    (freeLift D hD φ).fn (freeGen a) = φ a := rfl

private lemma freeLift_unique {α : Type} (D : RawRng) (hD : IsRng D)
    (u v : RngHom (freeRng α) D) (hu : IsRngHom u) (hv : IsRngHom v)
    (hgen : ∀ a : α, u.fn (freeGen a) = v.fn (freeGen a)) :
    u = v := by
  cases u with | mk ufn =>
  cases v with | mk vfn =>
  congr 1
  funext q
  induction q using Quot.ind with | _ e =>
  induction e with
  | zero =>
    change (⟨ufn⟩ : RngHom (freeRng α) D).fn (freeRng α).zero =
      (⟨vfn⟩ : RngHom (freeRng α) D).fn (freeRng α).zero
    rw [rng_hom_zero (freeRng_isRng α) hD ⟨ufn⟩ hu, rng_hom_zero (freeRng_isRng α) hD ⟨vfn⟩ hv]
  | gen a => exact hgen a
  | add x y ihx ihy =>
    let qx : (freeRng α).car := Quot.mk (FreeRel α) x
    let qy : (freeRng α).car := Quot.mk (FreeRel α) y
    change (⟨ufn⟩ : RngHom (freeRng α) D).fn ((freeRng α).add qx qy) =
      (⟨vfn⟩ : RngHom (freeRng α) D).fn ((freeRng α).add qx qy)
    rw [hu.map_add qx qy, hv.map_add qx qy]
    dsimp only [qx, qy]
    rw [ihx, ihy]
  | neg x ihx =>
    let qx : (freeRng α).car := Quot.mk (FreeRel α) x
    change (⟨ufn⟩ : RngHom (freeRng α) D).fn ((freeRng α).neg qx) =
      (⟨vfn⟩ : RngHom (freeRng α) D).fn ((freeRng α).neg qx)
    rw [rng_hom_neg (freeRng_isRng α) hD ⟨ufn⟩ hu qx, rng_hom_neg (freeRng_isRng α) hD ⟨vfn⟩ hv qx]
    dsimp only [qx]
    rw [ihx]
  | mul x y ihx ihy =>
    let qx : (freeRng α).car := Quot.mk (FreeRel α) x
    let qy : (freeRng α).car := Quot.mk (FreeRel α) y
    change (⟨ufn⟩ : RngHom (freeRng α) D).fn ((freeRng α).mul qx qy) =
      (⟨vfn⟩ : RngHom (freeRng α) D).fn ((freeRng α).mul qx qy)
    rw [hu.map_mul qx qy, hv.map_mul qx qy]
    dsimp only [qx, qy]
    rw [ihx, ihy]

private lemma freeTwo_is_coproduct :
    ∃ (f g : RngHom zeroRng (freeRng PUnit))
      (iA iB : RngHom (freeRng PUnit) (freeRng Bool)),
      iA.fn (freeGen PUnit.unit) = freeGen false ∧
      iB.fn (freeGen PUnit.unit) = freeGen true ∧
      IsRngPushout f g iA iB := by
  let f : RngHom zeroRng (freeRng PUnit) := ⟨fun _ => (freeRng PUnit).zero⟩
  let iA : RngHom (freeRng PUnit) (freeRng Bool) :=
    freeLift (freeRng Bool) (freeRng_isRng Bool) (fun _ => freeGen false)
  let iB : RngHom (freeRng PUnit) (freeRng Bool) :=
    freeLift (freeRng Bool) (freeRng_isRng Bool) (fun _ => freeGen true)
  have hf : IsRngHom f :=
    { map_add := fun _ _ => ((freeRng_isRng PUnit).zero_add _).symm
      map_mul := fun _ _ => (rng_mul_zero_left (freeRng_isRng PUnit) _).symm }
  refine ⟨f, f, iA, iB, rfl, rfl, hf, hf,
    freeLift_isRngHom _ _ _, freeLift_isRngHom _ _ _, ?_, ?_⟩
  · intro _
    change iA.fn (freeRng PUnit).zero = iB.fn (freeRng PUnit).zero
    rw [rng_hom_zero (freeRng_isRng PUnit) (freeRng_isRng Bool) iA (freeLift_isRngHom _ _ _),
        rng_hom_zero (freeRng_isRng PUnit) (freeRng_isRng Bool) iB (freeLift_isRngHom _ _ _)]
  · intro D hD uA uB huA huB _
    let u : RngHom (freeRng Bool) D :=
      freeLift D hD (fun b => if b then uB.fn (freeGen PUnit.unit) else uA.fn (freeGen PUnit.unit))
    have hu : IsRngHom u := freeLift_isRngHom D hD _
    refine ⟨u, ⟨hu, ?_, ?_⟩, ?_⟩
    · intro a
      have hcomp : rngComp u iA = uA :=
        freeLift_unique D hD (rngComp u iA) uA
          ⟨fun x y => by dsimp only [rngComp]; rw [(freeLift_isRngHom _ _ _).map_add, hu.map_add],
           fun x y => by dsimp only [rngComp]; rw [(freeLift_isRngHom _ _ _).map_mul, hu.map_mul]⟩
          huA (fun _ => rfl)
      exact congrFun (congrArg RngHom.fn hcomp) a
    · intro b
      have hcomp : rngComp u iB = uB :=
        freeLift_unique D hD (rngComp u iB) uB
          ⟨fun x y => by dsimp only [rngComp]; rw [(freeLift_isRngHom _ _ _).map_add, hu.map_add],
           fun x y => by dsimp only [rngComp]; rw [(freeLift_isRngHom _ _ _).map_mul, hu.map_mul]⟩
          huB (fun _ => rfl)
      exact congrFun (congrArg RngHom.fn hcomp) b
    · intro v ⟨hv, hvA, hvB⟩
      apply freeLift_unique D hD v u hv hu
      intro b
      cases b
      · exact hvA (freeGen PUnit.unit)
      · exact hvB (freeGen PUnit.unit)

private lemma barH2Zero_zeroRng : BarH2Zero zeroRng := by
  intro x _
  refine ⟨.zero, ?_⟩
  have hx0 : ∀ y : BarExpr zeroRng 2, BarEq zeroRng 2 y .zero := by
    intro y
    induction y with
    | zero => exact .refl .zero
    | pure t => exact barEq_pure_zero zeroRng_isRng t ⟨0, by omega⟩ rfl
    | add a b iha ihb => exact .trans (barEq_add_congr iha ihb) (.step (.zero_add .zero))
    | neg a iha => exact .trans (barEq_neg_congr iha) barEq_neg_zero
  exact .symm (hx0 x)

/-! ## Word-Polynomial Model and H_2(B(freeRng α)) = 0 -/

private abbrev NEWord (α : Type) := α × List α

private def wordMul {α : Type} (w₁ w₂ : NEWord α) : NEWord α :=
  (w₁.1, w₁.2 ++ w₂.1 :: w₂.2)

private def wordToRng {α : Type} : NEWord α → (freeRng α).car
  | (c, []) => freeGen c
  | (c, d :: tl) => (freeRng α).mul (freeGen c) (wordToRng (d, tl))

private lemma wordToRng_mul {α : Type} (w₁ w₂ : NEWord α) :
    wordToRng (wordMul w₁ w₂) = (freeRng α).mul (wordToRng w₁) (wordToRng w₂) := by
  rcases w₁ with ⟨c, tl⟩
  rcases w₂ with ⟨w2a, w2l⟩
  induction tl generalizing c with
  | nil => simp only [wordMul, List.nil_append, wordToRng]
  | cons d rest ih =>
    simp only [wordMul, List.cons_append, wordToRng]
    have hstep : wordToRng (d, rest ++ w2a :: w2l) =
        (freeRng α).mul (wordToRng (d, rest)) (wordToRng (w2a, w2l)) := ih d
    rw [hstep, (freeRng_isRng α).mul_assoc]

private def splitWord {α : Type} : NEWord α → List (NEWord α × NEWord α)
  | (_, []) => []
  | (c, d :: rest) =>
    ((c, []), (d, rest)) ::
      (splitWord (d, rest)).map (fun p => ((c, p.1.1 :: p.1.2), p.2))

private def wordFnMul {α : Type} (f g : NEWord α → Int) (w : NEWord α) : Int :=
  (splitWord w).foldl (fun acc p => acc + f p.1 * g p.2) 0

private lemma foldl_add_init {β : Type} (f : β → Int) (l : List β) (a : Int) :
    l.foldl (fun acc p => acc + f p) a = a + l.foldl (fun acc p => acc + f p) 0 := by
  induction l generalizing a with
  | nil => exact (Int.add_zero a).symm
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [ih (a + f x), ih (0 + f x), Int.zero_add, Int.add_assoc]

private lemma wordFnMul_cons {α : Type} (f g : NEWord α → Int) (c d : α) (rest : List α) :
    wordFnMul f g (c, d :: rest) =
      f (c, []) * g (d, rest) +
        (splitWord (d, rest)).foldl (fun acc p => acc + f (c, p.1.1 :: p.1.2) * g p.2) 0 := by
  unfold wordFnMul
  rw [splitWord]
  dsimp only [List.foldl]
  rw [Int.zero_add]
  have h1 := foldl_add_init (fun p : NEWord α × NEWord α => f p.1 * g p.2)
    ((splitWord (d, rest)).map (fun p => ((c, p.1.1 :: p.1.2), p.2))) (f (c, []) * g (d, rest))
  rw [h1]
  have hmap : ∀ (l : List (NEWord α × NEWord α)) (init : Int),
      (l.map (fun p => ((c, p.1.1 :: p.1.2), p.2))).foldl (fun acc p => acc + f p.1 * g p.2) init =
        l.foldl (fun acc p => acc + f (c, p.1.1 :: p.1.2) * g p.2) init := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih => intro init; exact ih _
  rw [hmap (splitWord (d, rest)) 0]

private lemma foldl_add_distrib {β : Type} (f g : β → Int) (l : List β) :
    l.foldl (fun acc p => acc + (f p + g p)) 0 =
      l.foldl (fun acc p => acc + f p) 0 + l.foldl (fun acc p => acc + g p) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [Int.zero_add, Int.zero_add, Int.zero_add,
        foldl_add_init (fun p => f p + g p) xs (f x + g x),
        foldl_add_init f xs (f x),
        foldl_add_init g xs (g x), ih]
    omega

private lemma foldl_mul_left {β : Type} (a : Int) (f : β → Int) (l : List β) :
    l.foldl (fun acc p => acc + a * f p) 0 = a * l.foldl (fun acc p => acc + f p) 0 := by
  induction l with
  | nil => exact (Int.mul_zero a).symm
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [Int.zero_add, Int.zero_add,
        foldl_add_init (fun p => a * f p) xs (a * f x),
        foldl_add_init f xs (f x), ih, Int.mul_add]

private lemma foldl_mul_right {β : Type} (f : β → Int) (b : Int) (l : List β) :
    l.foldl (fun acc p => acc + f p * b) 0 = l.foldl (fun acc p => acc + f p) 0 * b := by
  induction l with
  | nil => exact (Int.zero_mul b).symm
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [Int.zero_add, Int.zero_add,
        foldl_add_init (fun p => f p * b) xs (f x * b),
        foldl_add_init f xs (f x), ih, Int.add_mul]

private def wordFnRng (α : Type) : RawRng where
  car := NEWord α → Int
  zero _ := 0
  add f g w := f w + g w
  neg f w := -(f w)
  mul := wordFnMul

private lemma wordFnMul_assoc {α : Type} (f g h : NEWord α → Int) (w : NEWord α) :
    wordFnMul (wordFnMul f g) h w = wordFnMul f (wordFnMul g h) w := by
  rcases w with ⟨c, tl⟩
  induction tl generalizing c f with
  | nil => simp [wordFnMul, splitWord]
  | cons d rest ih =>
    rw [wordFnMul_cons, wordFnMul_cons]
    have h0 : wordFnMul f g (c, []) = 0 := by simp [wordFnMul, splitWord]
    rw [h0, Int.zero_mul, Int.zero_add]
    have hshift :
        (splitWord (d, rest)).foldl (fun acc p => acc + wordFnMul f g (c, p.1.1 :: p.1.2) * h p.2) 0 =
          f (c, []) * wordFnMul g h (d, rest) +
            (splitWord (d, rest)).foldl (fun acc p =>
              acc + wordFnMul (fun u => f (c, u.1 :: u.2)) g p.1 * h p.2) 0 := by
      have hterm : ∀ p : NEWord α × NEWord α,
          wordFnMul f g (c, p.1.1 :: p.1.2) * h p.2 =
            f (c, []) * (g p.1 * h p.2) +
              wordFnMul (fun u => f (c, u.1 :: u.2)) g p.1 * h p.2 := by
        intro p
        rcases p with ⟨⟨u1, u2⟩, v⟩
        rw [wordFnMul_cons, Int.add_mul, Int.mul_assoc]
        rfl
      have hfun : (fun acc (p : NEWord α × NEWord α) => acc + wordFnMul f g (c, p.1.1 :: p.1.2) * h p.2) =
          (fun acc p => acc + (f (c, []) * (g p.1 * h p.2) +
            wordFnMul (fun u => f (c, u.1 :: u.2)) g p.1 * h p.2)) :=
        funext fun acc => funext fun p => congrArg (acc + ·) (hterm p)
      rw [hfun, foldl_add_distrib, foldl_mul_left]
      rfl
    rw [hshift]
    congr 1
    exact ih (fun u => f (c, u.1 :: u.2)) d

private lemma wordFnRng_isRng (α : Type) : IsRng (wordFnRng α) where
  add_assoc f g h := funext fun w => Int.add_assoc (f w) (g w) (h w)
  zero_add f := funext fun w => Int.zero_add (f w)
  add_neg f := funext fun w => Int.add_right_neg (f w)
  add_comm f g := funext fun w => Int.add_comm (f w) (g w)
  mul_assoc f g h := funext fun w => wordFnMul_assoc f g h w
  mul_add_left f g h := funext fun w => by
    dsimp only [wordFnRng, wordFnMul]
    have hfun : (fun acc (p : NEWord α × NEWord α) => acc + (f p.1 + g p.1) * h p.2) =
        (fun acc p => acc + (f p.1 * h p.2 + g p.1 * h p.2)) :=
      funext fun acc => funext fun p => congrArg (acc + ·) (Int.add_mul _ _ _)
    rw [hfun, foldl_add_distrib]
  mul_add_right f g h := funext fun w => by
    dsimp only [wordFnRng, wordFnMul]
    have hfun : (fun acc (p : NEWord α × NEWord α) => acc + f p.1 * (g p.2 + h p.2)) =
        (fun acc p => acc + (f p.1 * g p.2 + f p.1 * h p.2)) :=
      funext fun acc => funext fun p => congrArg (acc + ·) (Int.mul_add _ _ _)
    rw [hfun, foldl_add_distrib]

private def evalWord {α : Type} [DecidableEq α] : RngHom (freeRng α) (wordFnRng α) :=
  freeLift (wordFnRng α) (wordFnRng_isRng α)
    (fun a w => if w = (a, []) then 1 else 0)

private lemma evalWord_wordToRng {α : Type} [DecidableEq α] (w u : NEWord α) :
    (evalWord (α := α)).fn (wordToRng w) u = if u = w then 1 else 0 := by
  rcases w with ⟨c, tl⟩
  induction tl generalizing c u with
  | nil => simp [wordToRng, evalWord, freeLift, freeGen, freeEvalExpr]
  | cons d rest ih =>
    simp only [wordToRng]
    have hmul : (evalWord (α := α)).fn ((freeRng α).mul (freeGen c) (wordToRng (d, rest))) =
        wordFnMul ((evalWord (α := α)).fn (freeGen c))
          ((evalWord (α := α)).fn (wordToRng (d, rest))) :=
      (freeLift_isRngHom (wordFnRng α) (wordFnRng_isRng α)
        (fun a w => if w = (a, []) then 1 else 0)).map_mul (freeGen c) (wordToRng (d, rest))
    rw [hmul]
    rcases u with ⟨u1, u2⟩
    cases u2 with
    | nil =>
      simp [wordFnMul, splitWord]
    | cons v vs =>
      rw [wordFnMul_cons (f := (evalWord (α := α)).fn (freeGen c))
        (g := (evalWord (α := α)).fn (wordToRng (d, rest)))]
      have htail : (splitWord (v, vs)).foldl
          (fun acc p => acc + (evalWord (α := α)).fn (freeGen c) (u1, p.1.1 :: p.1.2) *
            (evalWord (α := α)).fn (wordToRng (d, rest)) p.2) 0 = 0 := by
        have hzero : ∀ (l : List (NEWord α × NEWord α)),
            l.foldl (fun acc p => acc + (if (u1, p.1.1 :: p.1.2) = (c, []) then (1 : Int) else 0) *
              (evalWord (α := α)).fn (wordToRng (d, rest)) p.2) 0 = 0 := by
          intro l
          induction l with
          | nil => rfl
          | cons x xs ihl =>
            dsimp only [List.foldl]
            have hne : (u1, x.1.1 :: x.1.2) ≠ (c, []) := by simp
            rw [if_neg hne, Int.zero_mul, Int.add_zero]
            exact ihl
        exact hzero (splitWord (v, vs))
      rw [htail, Int.add_zero, ih (v, vs) d]
      change (if (u1, []) = (c, []) then (1 : Int) else 0) *
          (if (v, vs) = (d, rest) then 1 else 0) = if (u1, v :: vs) = (c, d :: rest) then 1 else 0
      by_cases h1 : u1 = c <;> by_cases h2 : (v, vs) = (d, rest)
      · subst h1
        have h2' : v = d ∧ vs = rest := Prod.mk.inj h2
        rw [h2'.1, h2'.2]
        simp
      · simp [h1, h2]
        intro h3 h4
        exact h2 (Prod.ext h3 h4)
      · simp [h1]
      · simp [h1]

/-! ## Constructive Expansion and Peeling Homotopy for H_2(B(freeRng α)) = 0 -/

private def intScaleRng {A : RawRng} (k : Int) (x : A.car) : A.car :=
  match k with
  | Int.ofNat n => Nat.rec A.zero (fun _ acc => A.add acc x) n
  | Int.negSucc n => A.neg (Nat.rec A.zero (fun _ acc => A.add acc x) (n + 1))

private def intScaleBar {A : RawRng} {n : Nat} (k : Int) (x : BarExpr A n) : BarExpr A n :=
  match k with
  | Int.ofNat m => Nat.rec .zero (fun _ acc => .add acc x) m
  | Int.negSucc m => .neg (Nat.rec .zero (fun _ acc => .add acc x) (m + 1))

private lemma intScaleBar_congr {A : RawRng} {n : Nat} (k : Int) {x y : BarExpr A n}
    (h : BarEq A n x y) : BarEq A n (intScaleBar k x) (intScaleBar k y) := by
  have hnat : ∀ m : Nat, BarEq A n
      (Nat.rec .zero (fun _ acc => .add acc x) m)
      (Nat.rec .zero (fun _ acc => .add acc y) m) := by
    intro m
    induction m with
    | zero => exact .refl .zero
    | succ m ih => exact barEq_add_congr ih h
  cases k with
  | ofNat m => exact hnat m
  | negSucc m => exact barEq_neg_congr (hnat (m + 1))

private lemma intScaleBar_add_right {A : RawRng} {n : Nat} (k : Int) (x y : BarExpr A n) :
    BarEq A n (intScaleBar k (.add x y)) (.add (intScaleBar k x) (intScaleBar k y)) := by
  have hnat : ∀ m : Nat, BarEq A n
      (Nat.rec .zero (fun _ acc => .add acc (.add x y)) m)
      (.add (Nat.rec .zero (fun _ acc => .add acc x) m)
            (Nat.rec .zero (fun _ acc => .add acc y) m)) := by
    intro m
    induction m with
    | zero => exact .symm (.step (.zero_add .zero))
    | succ m ih => exact .trans (barEq_add_congr_left _ ih) (barEq_add_four_swap _ _ _ _)
  cases k with
  | ofNat m => exact hnat m
  | negSucc m => exact .trans (barEq_neg_congr (hnat (m + 1))) (barEq_neg_add_distrib _ _)

private lemma intScaleBar_zero {A : RawRng} {n : Nat} (k : Int) :
    BarEq A n (intScaleBar k .zero) .zero := by
  have hnat : ∀ m : Nat, BarEq A n (Nat.rec .zero (fun _ acc => .add acc .zero) m) .zero := by
    intro m
    induction m with
    | zero => exact .refl .zero
    | succ m ih => exact .trans (barEq_add_congr_left .zero ih) (.step (.zero_add .zero))
  cases k with
  | ofNat m => exact hnat m
  | negSucc m => exact .trans (barEq_neg_congr (hnat (m + 1))) barEq_neg_zero

private lemma intScaleBar_neg_right {A : RawRng} {n : Nat} (k : Int) (x : BarExpr A n) :
    BarEq A n (intScaleBar k (.neg x)) (.neg (intScaleBar k x)) := by
  apply barEq_neg_unique
  refine .trans (.symm (intScaleBar_add_right k x (.neg x))) ?_
  exact .trans (intScaleBar_congr k (.step (.add_neg x))) (intScaleBar_zero k)

private lemma intScaleBar_neg_left {A : RawRng} {n : Nat} (k : Int) (x : BarExpr A n) :
    BarEq A n (intScaleBar (-k) x) (.neg (intScaleBar k x)) := by
  cases k with
  | ofNat m =>
    cases m with
    | zero => exact .symm barEq_neg_zero
    | succ m =>
      change BarEq A n (intScaleBar (Int.negSucc m) x) (.neg (intScaleBar (Int.ofNat (m + 1)) x))
      exact .refl _
  | negSucc m =>
    change BarEq A n (intScaleBar (Int.ofNat (m + 1)) x) (.neg (.neg (intScaleBar (Int.ofNat (m + 1)) x)))
    exact .symm (barEq_neg_neg _)

private lemma intScaleBar_add_nat {A : RawRng} {n : Nat} (a b : Nat) (x : BarExpr A n) :
    BarEq A n (intScaleBar (Int.ofNat (a + b)) x)
      (.add (intScaleBar (Int.ofNat a) x) (intScaleBar (Int.ofNat b) x)) := by
  induction b with
  | zero => exact .symm (barEq_add_zero _)
  | succ b ih =>
    change BarEq A n (.add (intScaleBar (Int.ofNat (a + b)) x) x)
      (.add (intScaleBar (Int.ofNat a) x) (.add (intScaleBar (Int.ofNat b) x) x))
    exact .trans (barEq_add_congr_left x ih) (.step (.add_assoc _ _ _))

private lemma intScaleBar_add_left {A : RawRng} {n : Nat} (a b : Int) (x : BarExpr A n) :
    BarEq A n (intScaleBar (a + b) x) (.add (intScaleBar a x) (intScaleBar b x)) := by
  have hsub : ∀ (m k : Nat),
      BarEq A n (intScaleBar ((m : Int) - (k : Int)) x)
        (.add (intScaleBar (Int.ofNat m) x) (.neg (intScaleBar (Int.ofNat k) x))) := by
    intro m k
    by_cases hmk : k ≤ m
    · have hm : m = (m - k) + k := by omega
      have heq : (m : Int) - (k : Int) = Int.ofNat (m - k) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [heq]
      have h1 := intScaleBar_add_nat (m - k) k x
      rw [← hm] at h1
      have h2 := barEq_add_congr_left (.neg (intScaleBar (Int.ofNat k) x)) h1
      refine .symm (.trans h2 ?_)
      refine .trans (.step (.add_assoc _ _ _)) ?_
      exact .trans (barEq_add_congr_right _ (.step (.add_neg _))) (barEq_add_zero _)
    · have hk : k = (k - m) + m := by omega
      have heq : (m : Int) - (k : Int) = -(Int.ofNat (k - m)) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [heq]
      have h1 := intScaleBar_add_nat (k - m) m x
      rw [← hk] at h1
      have h2 := BarEq.trans (barEq_neg_congr h1) (barEq_neg_add_distrib _ _)
      refine .trans (intScaleBar_neg_left _ x) (.symm ?_)
      refine .trans (barEq_add_congr_right _ h2) ?_
      refine .trans (.step (.add_comm _ _)) ?_
      refine .trans (.step (.add_assoc _ _ _)) ?_
      exact .trans (barEq_add_congr_right _ (.trans (barEq_neg_add _) (.refl _))) (barEq_add_zero _)
  cases a with
  | ofNat ma =>
    cases b with
    | ofNat mb => exact intScaleBar_add_nat ma mb x
    | negSucc mb =>
      have heq : Int.ofNat ma + Int.negSucc mb = (ma : Int) - ((mb + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]
      exact hsub ma (mb + 1)
  | negSucc ma =>
    cases b with
    | ofNat mb =>
      have heq : Int.negSucc ma + Int.ofNat mb = (mb : Int) - ((ma + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]
      exact .trans (hsub mb (ma + 1)) (.step (.add_comm _ _))
    | negSucc mb =>
      have heq : Int.negSucc ma + Int.negSucc mb = -(Int.ofNat ((ma + 1) + (mb + 1))) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]
      refine .trans (intScaleBar_neg_left _ x) ?_
      exact .trans (barEq_neg_congr (intScaleBar_add_nat (ma + 1) (mb + 1) x)) (barEq_neg_add_distrib _ _)

private lemma barDiff_intScaleBar {A : RawRng} (n : Nat) (k : Int) (x : BarExpr A (n + 2)) :
    barDiff A n (intScaleBar k x) = intScaleBar k (barDiff A n x) := by
  have hnat : ∀ m : Nat, barDiff A n (Nat.rec .zero (fun _ acc => .add acc x) m) =
      Nat.rec .zero (fun _ acc => .add acc (barDiff A n x)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => dsimp only [barDiff]; rw [ih]
  cases k with
  | ofNat m => exact hnat m
  | negSucc m => exact congrArg BarExpr.neg (hnat (m + 1))

private def barPair {α : Type} (w₁ w₂ : NEWord α) : BarExpr (freeRng α) 2 :=
  .pure (fun i => if i.val = 0 then wordToRng w₁ else wordToRng w₂)

private def barTriple {α : Type} (w₁ w₂ w₃ : NEWord α) : BarExpr (freeRng α) 3 :=
  .pure (fun i =>
    if i.val = 0 then wordToRng w₁
    else if i.val = 1 then wordToRng w₂
    else wordToRng w₃)

private lemma barDiff_barTriple {α : Type} (w₁ w₂ w₃ : NEWord α) :
    BarEq (freeRng α) 2
      (barDiff (freeRng α) 1 (barTriple w₁ w₂ w₃))
      (.add (barPair (wordMul w₁ w₂) w₃) (.neg (barPair w₁ (wordMul w₂ w₃)))) := by
  dsimp only [barDiff, barDiffSum, barTriple]
  have h0 : contractTuple (freeRng α) ⟨0, by omega⟩
      (fun i : Fin 3 => if i.val = 0 then wordToRng w₁ else if i.val = 1 then wordToRng w₂ else wordToRng w₃) =
      (fun j : Fin 2 => if j.val = 0 then wordToRng (wordMul w₁ w₂) else wordToRng w₃) := by
    funext j
    match j with
    | ⟨0, _⟩ => simp [contractTuple, wordToRng_mul]
    | ⟨1, _⟩ => simp [contractTuple]
  have h1 : contractTuple (freeRng α) ⟨1, by omega⟩
      (fun i : Fin 3 => if i.val = 0 then wordToRng w₁ else if i.val = 1 then wordToRng w₂ else wordToRng w₃) =
      (fun j : Fin 2 => if j.val = 0 then wordToRng w₁ else wordToRng (wordMul w₂ w₃)) := by
    funext j
    match j with
    | ⟨0, _⟩ => simp [contractTuple]
    | ⟨1, _⟩ => simp [contractTuple, wordToRng_mul]
  simp only [Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero]
  rw [h0, h1]
  exact barEq_add_congr_left _ (.step (.zero_add _))

private def peelResidue {α : Type} : NEWord α → NEWord α → α × NEWord α
  | (c, []), w₂ => (c, w₂)
  | (c, d :: rest), w₂ => (c, wordMul (d, rest) w₂)

private def peelOne {α : Type} : NEWord α → NEWord α → BarExpr (freeRng α) 3
  | (_, []), _ => .zero
  | (c, d :: rest), w₂ => barTriple (c, []) (d, rest) w₂

private lemma peelOne_eq {α : Type} (w₁ w₂ : NEWord α) :
    BarEq (freeRng α) 2
      (barPair w₁ w₂)
      (.add (barDiff (freeRng α) 1 (peelOne w₁ w₂))
            (barPair ((peelResidue w₁ w₂).1, []) (peelResidue w₁ w₂).2)) := by
  rcases w₁ with ⟨c, tl⟩
  cases tl with
  | nil =>
    dsimp only [peelOne, peelResidue, barDiff]
    exact .symm (.step (.zero_add _))
  | cons d rest =>
    dsimp only [peelOne, peelResidue]
    have h1 := barDiff_barTriple (c, []) (d, rest) w₂
    have hmul : wordMul (c, []) (d, rest) = (c, d :: rest) := rfl
    rw [hmul] at h1
    refine .symm (.trans (barEq_add_congr_left _ h1) ?_)
    refine .trans (.step (.add_assoc _ _ _)) ?_
    exact .trans (barEq_add_congr_right _ (barEq_neg_add _)) (barEq_add_zero _)

private def expandExpr {α : Type} : FreeExpr α → List (Int × NEWord α)
  | .zero => []
  | .gen a => [(1, (a, []))]
  | .add x y => expandExpr x ++ expandExpr y
  | .neg x => (expandExpr x).map (fun p => (-p.1, p.2))
  | .mul x y =>
    (expandExpr x).flatMap (fun p =>
      (expandExpr y).map (fun q => (p.1 * q.1, wordMul p.2 q.2)))

private def listToBar2 {α : Type} : List (Int × NEWord α × NEWord α) → BarExpr (freeRng α) 2
  | [] => .zero
  | (k, w₁, w₂) :: rest => .add (intScaleBar k (barPair w₁ w₂)) (listToBar2 rest)

private lemma listToBar2_append {α : Type} (l₁ l₂ : List (Int × NEWord α × NEWord α)) :
    BarEq (freeRng α) 2 (listToBar2 (l₁ ++ l₂)) (.add (listToBar2 l₁) (listToBar2 l₂)) := by
  induction l₁ with
  | nil => exact .symm (.step (.zero_add _))
  | cons p xs ih =>
    rcases p with ⟨k, w₁, w₂⟩
    dsimp only [List.cons_append, listToBar2]
    exact .trans (barEq_add_congr_right _ ih) (.symm (.step (.add_assoc _ _ _)))

private lemma listToBar2_neg {α : Type} (l : List (Int × NEWord α × NEWord α)) :
    BarEq (freeRng α) 2 (listToBar2 (l.map (fun p => (-p.1, p.2)))) (.neg (listToBar2 l)) := by
  induction l with
  | nil => exact .symm barEq_neg_zero
  | cons p xs ih =>
    rcases p with ⟨k, w₁, w₂⟩
    dsimp only [List.map, listToBar2]
    exact .trans (barEq_add_congr (intScaleBar_neg_left k _) ih) (.symm (barEq_neg_add_distrib _ _))

private lemma rng_add_zero {A : RawRng} (hA : IsRng A) (x : A.car) : A.add x A.zero = x :=
  ab_add_zero (rng_isAbGrp hA) x

private lemma rng_neg_zero {A : RawRng} (hA : IsRng A) : A.neg A.zero = A.zero :=
  ab_neg_zero (rng_isAbGrp hA)

private lemma rng_neg_add_distrib {A : RawRng} (hA : IsRng A) (x y : A.car) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) :=
  ab_neg_add_distrib (rng_isAbGrp hA) x y

private lemma rng_neg_unique {A : RawRng} (hA : IsRng A) {x y : A.car}
    (h : A.add x y = A.zero) : y = A.neg x :=
  ab_neg_unique (rng_isAbGrp hA) h

private lemma intScaleRng_add_left {A : RawRng} (hA : IsRng A) (a b : Int) (x : A.car) :
    intScaleRng (A := A) (a + b) x = A.add (intScaleRng a x) (intScaleRng b x) := by
  have hnat : ∀ (m k : Nat),
      intScaleRng (A := A) (Int.ofNat (m + k)) x =
        A.add (intScaleRng (Int.ofNat m) x) (intScaleRng (Int.ofNat k) x) := by
    intro m k
    induction k with
    | zero => exact (rng_add_zero hA _).symm
    | succ k ih =>
      change A.add (intScaleRng (Int.ofNat (m + k)) x) x =
        A.add (intScaleRng (Int.ofNat m) x) (A.add (intScaleRng (Int.ofNat k) x) x)
      rw [ih, hA.add_assoc]
  have hneg : ∀ (k : Int), intScaleRng (A := A) (-k) x = A.neg (intScaleRng k x) := by
    intro k
    cases k with
    | ofNat m =>
      cases m with
      | zero => exact (rng_neg_zero hA).symm
      | succ m => rfl
    | negSucc m => exact rng_neg_unique hA (ab_neg_add (rng_isAbGrp hA) _)
  have hsub : ∀ (m k : Nat),
      intScaleRng (A := A) ((m : Int) - (k : Int)) x =
        A.add (intScaleRng (Int.ofNat m) x) (A.neg (intScaleRng (Int.ofNat k) x)) := by
    intro m k
    by_cases hmk : k ≤ m
    · have hm : m = (m - k) + k := by omega
      have heq : (m : Int) - (k : Int) = Int.ofNat (m - k) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [heq]
      have h1 := hnat (m - k) k
      rw [← hm] at h1
      rw [h1, hA.add_assoc, hA.add_neg, rng_add_zero hA]
    · have hk : k = (k - m) + m := by omega
      have heq : (m : Int) - (k : Int) = -(Int.ofNat (k - m)) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [heq, hneg]
      have h1 := hnat (k - m) m
      rw [← hk] at h1
      rw [h1, rng_neg_add_distrib hA, hA.add_comm (A.neg (intScaleRng (Int.ofNat (k - m)) x)),
          ← hA.add_assoc, hA.add_neg, hA.zero_add]
  cases a with
  | ofNat ma =>
    cases b with
    | ofNat mb => exact hnat ma mb
    | negSucc mb =>
      have heq : Int.ofNat ma + Int.negSucc mb = (ma : Int) - ((mb + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]; exact hsub ma (mb + 1)
  | negSucc ma =>
    cases b with
    | ofNat mb =>
      have heq : Int.negSucc ma + Int.ofNat mb = (mb : Int) - ((ma + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq, hsub mb (ma + 1), hA.add_comm]
      rfl
    | negSucc mb =>
      have heq : Int.negSucc ma + Int.negSucc mb = -(Int.ofNat ((ma + 1) + (mb + 1))) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq, hneg, hnat (ma + 1) (mb + 1), rng_neg_add_distrib hA]
      rfl


private lemma intScaleRng_zero_right {A : RawRng} (hA : IsRng A) (k : Int) :
    intScaleRng (A := A) k A.zero = A.zero := by
  have hnat : ∀ m : Nat, Nat.rec A.zero (fun _ acc => A.add acc A.zero) m = A.zero := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact (congrArg (fun z => A.add z A.zero) ih).trans (hA.zero_add A.zero)
  cases k with
  | ofNat m => exact hnat m
  | negSucc m => exact (congrArg A.neg (hnat (m + 1))).trans (ab_neg_zero (rng_isAbGrp hA))

private lemma intScaleRng_add_right {A : RawRng} (hA : IsRng A) (k : Int) (x y : A.car) :
    intScaleRng (A := A) k (A.add x y) = A.add (intScaleRng k x) (intScaleRng k y) := by
  have hnat : ∀ m : Nat,
      Nat.rec A.zero (fun _ acc => A.add acc (A.add x y)) m =
        A.add (Nat.rec A.zero (fun _ acc => A.add acc x) m)
              (Nat.rec A.zero (fun _ acc => A.add acc y) m) := by
    intro m
    induction m with
    | zero => exact (hA.zero_add A.zero).symm
    | succ m ih =>
      change A.add (Nat.rec A.zero (fun _ acc => A.add acc (A.add x y)) m) (A.add x y) =
        A.add (A.add (Nat.rec A.zero (fun _ acc => A.add acc x) m) x)
              (A.add (Nat.rec A.zero (fun _ acc => A.add acc y) m) y)
      rw [ih]
      have hswap : ∀ a b c d : A.car, A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
        intro a b c d
        rw [hA.add_assoc a b (A.add c d), ← hA.add_assoc b c d, hA.add_comm b c,
            hA.add_assoc c b d, ← hA.add_assoc a c (A.add b d)]
      exact hswap _ _ _ _
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    exact (congrArg A.neg (hnat (m + 1))).trans (ab_neg_add_distrib (rng_isAbGrp hA) _ _)

private lemma intScaleRng_neg_left {A : RawRng} (hA : IsRng A) (k : Int) (x : A.car) :
    intScaleRng (A := A) (-k) x = A.neg (intScaleRng k x) := by
  cases k with
  | ofNat m =>
    cases m with
    | zero => exact (ab_neg_zero (rng_isAbGrp hA)).symm
    | succ m => rfl
  | negSucc m =>
    exact ab_neg_unique (rng_isAbGrp hA) (ab_neg_add (rng_isAbGrp hA) _)

private lemma intScaleRng_neg_right {A : RawRng} (hA : IsRng A) (k : Int) (x : A.car) :
    intScaleRng (A := A) k (A.neg x) = A.neg (intScaleRng k x) := by
  apply rng_neg_unique hA
  rw [← intScaleRng_add_right hA k x (A.neg x), hA.add_neg, intScaleRng_zero_right hA]

private lemma rng_mul_neg_left {A : RawRng} (hA : IsRng A) (x y : A.car) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  apply rng_neg_unique hA
  rw [← hA.mul_add_left, hA.add_neg, rng_mul_zero_left hA]

private lemma rng_mul_neg_right {A : RawRng} (hA : IsRng A) (x y : A.car) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  apply rng_neg_unique hA
  rw [← hA.mul_add_right, hA.add_neg, rng_mul_zero_right hA]

private lemma intScaleRng_mul_left {A : RawRng} (hA : IsRng A) (k : Int) (x y : A.car) :
    A.mul (intScaleRng k x) y = intScaleRng k (A.mul x y) := by
  have hnat : ∀ m : Nat,
      A.mul (Nat.rec A.zero (fun _ acc => A.add acc x) m) y =
        Nat.rec A.zero (fun _ acc => A.add acc (A.mul x y)) m := by
    intro m
    induction m with
    | zero => exact rng_mul_zero_left hA y
    | succ m ih =>
      change A.mul (A.add (Nat.rec A.zero (fun _ acc => A.add acc x) m) x) y =
        A.add (Nat.rec A.zero (fun _ acc => A.add acc (A.mul x y)) m) (A.mul x y)
      rw [hA.mul_add_left, ih]
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    change A.mul (A.neg (Nat.rec A.zero (fun _ acc => A.add acc x) (m + 1))) y =
      A.neg (Nat.rec A.zero (fun _ acc => A.add acc (A.mul x y)) (m + 1))
    rw [rng_mul_neg_left hA, hnat (m + 1)]

private lemma intScaleRng_mul_right {A : RawRng} (hA : IsRng A) (k : Int) (x y : A.car) :
    A.mul x (intScaleRng k y) = intScaleRng k (A.mul x y) := by
  have hnat : ∀ m : Nat,
      A.mul x (Nat.rec A.zero (fun _ acc => A.add acc y) m) =
        Nat.rec A.zero (fun _ acc => A.add acc (A.mul x y)) m := by
    intro m
    induction m with
    | zero => exact rng_mul_zero_right hA x
    | succ m ih =>
      change A.mul x (A.add (Nat.rec A.zero (fun _ acc => A.add acc y) m) y) =
        A.add (Nat.rec A.zero (fun _ acc => A.add acc (A.mul x y)) m) (A.mul x y)
      rw [hA.mul_add_right, ih]
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    change A.mul x (A.neg (Nat.rec A.zero (fun _ acc => A.add acc y) (m + 1))) =
      A.neg (Nat.rec A.zero (fun _ acc => A.add acc (A.mul x y)) (m + 1))
    rw [rng_mul_neg_right hA, hnat (m + 1)]

private lemma intScaleRng_mul_assoc {A : RawRng} (hA : IsRng A) (a b : Int) (x : A.car) :
    intScaleRng (A := A) (a * b) x = intScaleRng a (intScaleRng b x) := by
  have hnat : ∀ m : Nat, intScaleRng (A := A) (Int.ofNat m * b) x = intScaleRng (Int.ofNat m) (intScaleRng b x) := by
    intro m
    induction m with
    | zero =>
      have h0 : Int.ofNat 0 * b = 0 := Int.zero_mul b
      rw [h0]
      rfl
    | succ m ih =>
      have hstep : Int.ofNat (m + 1) * b = Int.ofNat m * b + b := by
        change ((m : Int) + 1) * b = (m : Int) * b + b
        rw [Int.add_mul, Int.one_mul]
      rw [hstep, intScaleRng_add_left hA, ih]
      rfl
  cases a with
  | ofNat m => exact hnat m
  | negSucc m =>
    have hneg : Int.negSucc m * b = -(Int.ofNat (m + 1) * b) := by
      change (-(Int.ofNat (m + 1))) * b = -(Int.ofNat (m + 1) * b)
      exact Int.neg_mul _ _
    rw [hneg, intScaleRng_neg_left hA, hnat (m + 1)]
    rfl

private def evalWordList {α : Type} : List (Int × NEWord α) → (freeRng α).car
  | [] => (freeRng α).zero
  | (k, w) :: rest => (freeRng α).add (intScaleRng k (wordToRng w)) (evalWordList rest)

private lemma evalWordList_append {α : Type} (l₁ l₂ : List (Int × NEWord α)) :
    evalWordList (l₁ ++ l₂) = (freeRng α).add (evalWordList l₁) (evalWordList l₂) := by
  induction l₁ with
  | nil => exact ((freeRng_isRng α).zero_add _).symm
  | cons p xs ih =>
    rcases p with ⟨k, w⟩
    dsimp only [List.cons_append, evalWordList]
    rw [ih, (freeRng_isRng α).add_assoc]

private lemma evalWordList_neg {α : Type} (l : List (Int × NEWord α)) :
    evalWordList (l.map (fun p => (-p.1, p.2))) = (freeRng α).neg (evalWordList l) := by
  induction l with
  | nil => exact (ab_neg_zero (rng_isAbGrp (freeRng_isRng α))).symm
  | cons p xs ih =>
    rcases p with ⟨k, w⟩
    dsimp only [List.map, evalWordList]
    rw [intScaleRng_neg_left (freeRng_isRng α), ih, rng_neg_add_distrib (freeRng_isRng α)]

private lemma evalWordList_mul_single {α : Type} (k : Int) (w : NEWord α) (l : List (Int × NEWord α)) :
    evalWordList (l.map (fun q => (k * q.1, wordMul w q.2))) =
      (freeRng α).mul (intScaleRng k (wordToRng w)) (evalWordList l) := by
  induction l with
  | nil => exact (rng_mul_zero_right (freeRng_isRng α) _).symm
  | cons q xs ih =>
    rcases q with ⟨m, u⟩
    dsimp only [List.map, evalWordList]
    rw [ih, (freeRng_isRng α).mul_add_right]
    congr 1
    rw [wordToRng_mul, intScaleRng_mul_left (freeRng_isRng α), intScaleRng_mul_right (freeRng_isRng α),
        intScaleRng_mul_assoc (freeRng_isRng α)]

private lemma evalWordList_mul {α : Type} (l₁ l₂ : List (Int × NEWord α)) :
    evalWordList (l₁.flatMap (fun p => l₂.map (fun q => (p.1 * q.1, wordMul p.2 q.2)))) =
      (freeRng α).mul (evalWordList l₁) (evalWordList l₂) := by
  induction l₁ with
  | nil => exact (rng_mul_zero_left (freeRng_isRng α) _).symm
  | cons p xs ih =>
    rcases p with ⟨k, w⟩
    rw [List.flatMap_cons, evalWordList_append, evalWordList_mul_single, ih]
    exact ((freeRng_isRng α).mul_add_left _ _ _).symm

private lemma expandExpr_eval {α : Type} (e : FreeExpr α) :
    Quot.mk (FreeRel α) e = evalWordList (expandExpr e) := by
  induction e with
  | zero => rfl
  | gen a =>
    simp only [expandExpr, evalWordList, intScaleRng, wordToRng]
    rw [rng_add_zero (freeRng_isRng α), (freeRng_isRng α).zero_add]
    rfl
  | add x y ihx ihy =>
    change (freeRng α).add (Quot.mk (FreeRel α) x) (Quot.mk (FreeRel α) y) =
      evalWordList (expandExpr x ++ expandExpr y)
    rw [evalWordList_append, ihx, ihy]
  | neg x ihx =>
    change (freeRng α).neg (Quot.mk (FreeRel α) x) =
      evalWordList ((expandExpr x).map (fun p => (-p.1, p.2)))
    rw [evalWordList_neg, ihx]
  | mul x y ihx ihy =>
    change (freeRng α).mul (Quot.mk (FreeRel α) x) (Quot.mk (FreeRel α) y) =
      evalWordList ((expandExpr x).flatMap (fun p => (expandExpr y).map (fun q => (p.1 * q.1, wordMul p.2 q.2))))
    rw [evalWordList_mul, ihx, ihy]

private lemma barPure_intScale_slot {A : RawRng} (hA : IsRng A) {n : Nat}
    (t : Fin n → A.car) (i : Fin n) (k : Int) (v : A.car) :
    BarEq A n (.pure (updateFin t i (intScaleRng k v)))
      (intScaleBar k (.pure (updateFin t i v))) := by
  have hnat : ∀ m : Nat,
      BarEq A n (.pure (updateFin t i (Nat.rec A.zero (fun _ acc => A.add acc v) m)))
        (Nat.rec .zero (fun _ acc => .add acc (.pure (updateFin t i v))) m) := by
    intro m
    induction m with
    | zero =>
      apply barEq_pure_zero hA _ i
      simp [updateFin]
      rfl
    | succ m ih =>
      refine .trans (.step (.multilin_add i t _ v)) (barEq_add_congr_left _ ih)
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    exact .trans (barEq_pure_neg hA t i _) (barEq_neg_congr (hnat (m + 1)))

private lemma intScaleBar_mul_assoc {A : RawRng} {n : Nat} (a b : Int) (x : BarExpr A n) :
    BarEq A n (intScaleBar (a * b) x) (intScaleBar a (intScaleBar b x)) := by
  have hnat : ∀ m : Nat,
      BarEq A n (intScaleBar (Int.ofNat m * b) x) (intScaleBar (Int.ofNat m) (intScaleBar b x)) := by
    intro m
    induction m with
    | zero =>
      have h0 : Int.ofNat 0 * b = 0 := Int.zero_mul b
      rw [h0]
      exact .refl .zero
    | succ m ih =>
      have hstep : Int.ofNat (m + 1) * b = Int.ofNat m * b + b := by
        change ((m : Int) + 1) * b = (m : Int) * b + b
        rw [Int.add_mul, Int.one_mul]
      rw [hstep]
      exact .trans (intScaleBar_add_left _ _ x) (barEq_add_congr_left _ ih)
  cases a with
  | ofNat m => exact hnat m
  | negSucc m =>
    have hneg : Int.negSucc m * b = -(Int.ofNat (m + 1) * b) := by
      change (-(Int.ofNat (m + 1))) * b = -(Int.ofNat (m + 1) * b)
      exact Int.neg_mul _ _
    rw [hneg]
    exact .trans (intScaleBar_neg_left _ x) (barEq_neg_congr (hnat (m + 1)))

private lemma listToBar2_scale {α : Type} (k : Int) (l : List (Int × NEWord α × NEWord α)) :
    BarEq (freeRng α) 2
      (listToBar2 (l.map (fun p => (k * p.1, p.2))))
      (intScaleBar k (listToBar2 l)) := by
  induction l with
  | nil => exact .symm (intScaleBar_zero k)
  | cons p xs ih =>
    rcases p with ⟨m, w₁, w₂⟩
    dsimp only [List.map, listToBar2]
    exact .trans (barEq_add_congr (intScaleBar_mul_assoc k m _) ih) (.symm (intScaleBar_add_right k _ _))

private lemma barPure_evalWordList_right {α : Type} (w₁ : NEWord α) (l₂ : List (Int × NEWord α)) :
    BarEq (freeRng α) 2
      (.pure (fun i : Fin 2 => if i.val = 0 then wordToRng w₁ else evalWordList l₂))
      (listToBar2 (l₂.map (fun q => (q.1, w₁, q.2)))) := by
  induction l₂ with
  | nil =>
    exact barEq_pure_zero (freeRng_isRng α) _ ⟨1, by omega⟩ rfl
  | cons q xs ih =>
    rcases q with ⟨m, w₂⟩
    dsimp only [evalWordList, List.map, listToBar2]
    have hupd : ∀ v : (freeRng α).car,
        (fun i : Fin 2 => if i.val = 0 then wordToRng w₁ else v) =
          updateFin (fun _ : Fin 2 => wordToRng w₁) ⟨1, by omega⟩ v := by
      intro v; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hupd ((freeRng α).add _ _)]
    refine .trans (.step (.multilin_add ⟨1, by omega⟩ _ _ _)) ?_
    refine barEq_add_congr ?_ ?_
    · refine .trans (barPure_intScale_slot (freeRng_isRng α) _ ⟨1, by omega⟩ m (wordToRng w₂)) ?_
      rw [← hupd (wordToRng w₂)]
      exact .refl _
    · rw [← hupd (evalWordList xs)]
      exact ih

private lemma barPure_evalWordList_both {α : Type} (l₁ l₂ : List (Int × NEWord α)) :
    BarEq (freeRng α) 2
      (.pure (fun i : Fin 2 => if i.val = 0 then evalWordList l₁ else evalWordList l₂))
      (listToBar2 (l₁.flatMap (fun p => l₂.map (fun q => (p.1 * q.1, p.2, q.2))))) := by
  induction l₁ with
  | nil =>
    exact barEq_pure_zero (freeRng_isRng α) _ ⟨0, by omega⟩ rfl
  | cons p xs ih =>
    rcases p with ⟨k, w₁⟩
    dsimp only [evalWordList, List.flatMap]
    have hupd : ∀ v : (freeRng α).car,
        (fun i : Fin 2 => if i.val = 0 then v else evalWordList l₂) =
          updateFin (fun _ : Fin 2 => evalWordList l₂) ⟨0, by omega⟩ v := by
      intro v; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hupd ((freeRng α).add _ _)]
    refine .trans (.step (.multilin_add ⟨0, by omega⟩ _ _ _)) ?_
    refine .trans (barEq_add_congr ?_ ?_) (.symm (listToBar2_append _ _))
    · refine .trans (barPure_intScale_slot (freeRng_isRng α) _ ⟨0, by omega⟩ k (wordToRng w₁)) ?_
      rw [← hupd (wordToRng w₁)]
      refine .trans (intScaleBar_congr k (barPure_evalWordList_right w₁ l₂)) ?_
      have hmap : l₂.map (fun q => (k * q.1, w₁, q.2)) =
          (l₂.map (fun q => (q.1, w₁, q.2))).map (fun r => (k * r.1, r.2)) := by
        rw [List.map_map]
        rfl
      dsimp only
      rw [hmap]
      exact .symm (listToBar2_scale k _)
    · rw [← hupd (evalWordList xs)]
      exact ih

private lemma bar2_expand_exists {α : Type} (x : BarExpr (freeRng α) 2) :
    ∃ L : List (Int × NEWord α × NEWord α), BarEq (freeRng α) 2 x (listToBar2 L) := by
  induction x with
  | zero => exact ⟨[], .refl .zero⟩
  | add a b iha ihb =>
    rcases iha with ⟨La, ha⟩
    rcases ihb with ⟨Lb, hb⟩
    exact ⟨La ++ Lb, .trans (barEq_add_congr ha hb) (.symm (listToBar2_append La Lb))⟩
  | neg a iha =>
    rcases iha with ⟨La, ha⟩
    exact ⟨La.map (fun p => (-p.1, p.2)), .trans (barEq_neg_congr ha) (.symm (listToBar2_neg La))⟩
  | pure t =>
    let ht0 := t ⟨0, by omega⟩
    let ht1 := t ⟨1, by omega⟩
    have hfun : t = (fun i : Fin 2 => if i.val = 0 then ht0 else ht1) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hfun]
    induction ht0 using Quot.ind with | _ e₁ =>
    induction ht1 using Quot.ind with | _ e₂ =>
    rw [expandExpr_eval e₁, expandExpr_eval e₂]
    exact ⟨(expandExpr e₁).flatMap (fun p => (expandExpr e₂).map (fun q => (p.1 * q.1, p.2, q.2))),
      barPure_evalWordList_both (expandExpr e₁) (expandExpr e₂)⟩

private def ofReducedList {α : Type} : List (Int × α × NEWord α) → BarExpr (freeRng α) 2
  | [] => .zero
  | (k, c, w) :: rest => .add (intScaleBar k (barPair (c, []) w)) (ofReducedList rest)

private def peelListHomotopy {α : Type} : List (Int × NEWord α × NEWord α) → BarExpr (freeRng α) 3
  | [] => .zero
  | (k, w₁, w₂) :: rest => .add (intScaleBar k (peelOne w₁ w₂)) (peelListHomotopy rest)

private def peelListResidue {α : Type} : List (Int × NEWord α × NEWord α) → List (Int × α × NEWord α)
  | [] => []
  | (k, w₁, w₂) :: rest => (k, (peelResidue w₁ w₂).1, (peelResidue w₁ w₂).2) :: peelListResidue rest

private lemma peelList_eq {α : Type} (L : List (Int × NEWord α × NEWord α)) :
    BarEq (freeRng α) 2
      (listToBar2 L)
      (.add (barDiff (freeRng α) 1 (peelListHomotopy L)) (ofReducedList (peelListResidue L))) := by
  induction L with
  | nil => exact .symm (.step (.zero_add .zero))
  | cons p rest ih =>
    rcases p with ⟨k, w₁, w₂⟩
    dsimp only [listToBar2, peelListHomotopy, peelListResidue, ofReducedList, barDiff]
    have hhead : BarEq (freeRng α) 2
        (intScaleBar k (barPair w₁ w₂))
        (.add (barDiff (freeRng α) 1 (intScaleBar k (peelOne w₁ w₂)))
              (intScaleBar k (barPair ((peelResidue w₁ w₂).1, []) (peelResidue w₁ w₂).2))) := by
      rw [barDiff_intScaleBar]
      exact .trans (intScaleBar_congr k (peelOne_eq w₁ w₂)) (intScaleBar_add_right k _ _)
    exact .trans (barEq_add_congr hhead ih) (barEq_add_four_swap _ _ _ _)

private def barEvalInt {A : RawRng} {n : Nat} (φ : (Fin n → A.car) → Int) : BarExpr A n → Int
  | .zero => 0
  | .pure t => φ t
  | .add x y => barEvalInt φ x + barEvalInt φ y
  | .neg x => -(barEvalInt φ x)

private lemma barEvalInt_respects_barEq {A : RawRng} {n : Nat} (φ : (Fin n → A.car) → Int)
    (hφ : ∀ (i : Fin n) (t : Fin n → A.car) (a b : A.car),
      φ (updateFin t i (A.add a b)) = φ (updateFin t i a) + φ (updateFin t i b))
    {x y : BarExpr A n} (h : BarEq A n x y) :
    barEvalInt φ x = barEvalInt φ y := by
  have hRel : ∀ {u v : BarExpr A n}, BarRel A n u v → barEvalInt φ u = barEvalInt φ v := by
    intro u v hr
    induction hr with
    | add_assoc a b c => exact Int.add_assoc _ _ _
    | zero_add a => exact Int.zero_add _
    | add_neg a => exact Int.add_right_neg _
    | add_comm a b => exact Int.add_comm _ _
    | add_congr_left _ _ ih => exact congrArg (· + _) ih
    | add_congr_right _ _ ih => exact congrArg (_ + ·) ih
    | neg_congr _ ih => exact congrArg (-·) ih
    | multilin_add i t a b => exact hφ i t a b
  induction h with
  | step hr => exact hRel hr
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma barEvalInt_intScaleBar {A : RawRng} {n : Nat} (φ : (Fin n → A.car) → Int)
    (k : Int) (x : BarExpr A n) :
    barEvalInt φ (intScaleBar k x) = k * barEvalInt φ x := by
  have hnat : ∀ m : Nat,
      barEvalInt φ (Nat.rec .zero (fun _ acc => .add acc x) m) = Int.ofNat m * barEvalInt φ x := by
    intro m
    induction m with
    | zero => exact (Int.zero_mul _).symm
    | succ m ih =>
      change barEvalInt φ (Nat.rec .zero (fun _ acc => .add acc x) m) + barEvalInt φ x =
        Int.ofNat (m + 1) * barEvalInt φ x
      rw [ih, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
      have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    change -(barEvalInt φ (Nat.rec .zero (fun _ acc => .add acc x) (m + 1))) =
      (-(Int.ofNat (m + 1))) * barEvalInt φ x
    rw [hnat (m + 1), Int.neg_mul]

private def coeffOf {α : Type} [DecidableEq α] :
    List (Int × α × NEWord α) → α → NEWord α → Int
  | [], _, _ => 0
  | (k, c, w) :: rest, a, u => (if c = a ∧ w = u then k else 0) + coeffOf rest a u

private lemma barEvalInt_ofReducedList_diff {α : Type} [DecidableEq α]
    (L : List (Int × α × NEWord α)) (a : α) (u : NEWord α) :
    barEvalInt (fun t : Fin 1 → (freeRng α).car =>
      (evalWord (α := α)).fn (t ⟨0, by omega⟩) (a, u.1 :: u.2))
      (barDiff (freeRng α) 0 (ofReducedList L)) = coeffOf L a u := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, c, w⟩
    dsimp only [ofReducedList, barDiff, barEvalInt, coeffOf]
    rw [barDiff_intScaleBar, barEvalInt_intScaleBar, ih]
    congr 1
    dsimp only [barDiff, barDiffSum, barPair, barEvalInt]
    simp only [Nat.zero_mod, ↓reduceIte, barEvalInt, Int.zero_add]
    have hct : contractTuple (freeRng α) ⟨0, by omega⟩
        (fun i : Fin 2 => if i.val = 0 then wordToRng (c, []) else wordToRng w) ⟨0, by omega⟩ =
        wordToRng (c, w.1 :: w.2) := by
      dsimp only [contractTuple]
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
      rcases w with ⟨w1, w2⟩
      simp only [wordToRng]
    rw [hct, evalWord_wordToRng]
    by_cases h : c = a ∧ w = u
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have hne : (a, u.1 :: u.2) ≠ (c, w.1 :: w.2) := by
        intro heq
        apply h
        have h1 : a = c := congrArg Prod.fst heq
        have h2 : u.1 :: u.2 = w.1 :: w.2 := congrArg Prod.snd heq
        have h3 : u.1 = w.1 := List.cons.inj h2 |>.1
        have h4 : u.2 = w.2 := List.cons.inj h2 |>.2
        exact ⟨h1.symm, (Prod.ext h3 h4).symm⟩
      simp [h, hne]

private lemma ofReducedList_filter_split {α : Type} [DecidableEq α]
    (L : List (Int × α × NEWord α)) (c : α) (w : NEWord α) :
    BarEq (freeRng α) 2
      (ofReducedList L)
      (.add (intScaleBar (coeffOf L c w) (barPair (c, []) w))
            (ofReducedList (L.filter (fun p => decide (¬(p.2.1 = c ∧ p.2.2 = w)))))) := by
  induction L with
  | nil => exact .symm (.step (.zero_add .zero))
  | cons p rest ih =>
    rcases p with ⟨k, c', w'⟩
    dsimp only [ofReducedList, coeffOf, List.filter]
    by_cases h : c' = c ∧ w' = w
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, not_true_eq_false, decide_false]
      refine .trans (barEq_add_congr_right _ ih) ?_
      refine .trans (.symm (.step (.add_assoc _ _ _))) ?_
      exact barEq_add_congr_left _ (.symm (intScaleBar_add_left k (coeffOf rest c' w') _))
    · simp only [h, ↓reduceIte, not_false_eq_true, decide_true, Int.zero_add, ofReducedList]
      refine .trans (barEq_add_congr_right _ ih) ?_
      refine .trans (.symm (.step (.add_assoc _ _ _))) ?_
      refine .trans (barEq_add_congr_left _ (.step (.add_comm _ _))) ?_
      exact .step (.add_assoc _ _ _)

private lemma coeffOf_filter {α : Type} [DecidableEq α]
    (L : List (Int × α × NEWord α)) (c : α) (w : NEWord α) (a : α) (u : NEWord α) :
    coeffOf (L.filter (fun p => decide (¬(p.2.1 = c ∧ p.2.2 = w)))) a u =
      if a = c ∧ u = w then 0 else coeffOf L a u := by
  induction L with
  | nil =>
    by_cases h : a = c ∧ u = w <;> simp [coeffOf, h]
  | cons p rest ih =>
    rcases p with ⟨k, c', w'⟩
    dsimp only [List.filter, coeffOf]
    by_cases h1 : c' = c ∧ w' = w
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, not_true_eq_false, decide_false]
      rw [ih]
      by_cases h2 : a = c' ∧ u = w'
      · rcases h2 with ⟨rfl, rfl⟩; simp
      · have h2' : ¬(c' = a ∧ w' = u) := fun ⟨hc, hw⟩ => h2 ⟨hc.symm, hw.symm⟩
        simp [h2, h2']
    · simp only [h1, not_false_eq_true, decide_true, coeffOf]
      rw [ih]
      by_cases h2 : a = c ∧ u = w
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h1]
      · simp [h2]

private lemma length_filter_le {β : Type} (p : β → Bool) (l : List β) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    dsimp only [List.filter]
    cases p x <;> simp only [List.length] <;> omega

private lemma ofReducedList_zero_of_coeff_zero {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (L : List (Int × α × NEWord α)),
      L.length ≤ n → (∀ a u, coeffOf L a u = 0) →
      BarEq (freeRng α) 2 (ofReducedList L) .zero
  | 0, [], _, _ => .refl .zero
  | 0, _ :: _, hlen, _ => False.elim (by simp at hlen)
  | n + 1, [], _, _ => .refl .zero
  | n + 1, (k, c, w) :: rest, hlen, hcoeff => by
    let L := (k, c, w) :: rest
    have hsplit := ofReducedList_filter_split L c w
    have hzero : coeffOf L c w = 0 := hcoeff c w
    rw [hzero] at hsplit
    have hfilt_eq : L.filter (fun p => decide (¬(p.2.1 = c ∧ p.2.2 = w))) =
        rest.filter (fun p => decide (¬(p.2.1 = c ∧ p.2.2 = w))) := by
      simp [L, List.filter]
    rw [hfilt_eq] at hsplit
    have hfilt_len : (rest.filter (fun p => decide (¬(p.2.1 = c ∧ p.2.2 = w)))).length ≤ n := by
      have h1 := length_filter_le (fun p : Int × α × NEWord α => decide (¬(p.2.1 = c ∧ p.2.2 = w))) rest
      simp only [List.length] at hlen
      omega
    have hfilt_coeff : ∀ a u, coeffOf (rest.filter (fun p => decide (¬(p.2.1 = c ∧ p.2.2 = w)))) a u = 0 := by
      intro a u
      rw [← hfilt_eq, coeffOf_filter L c w a u, hcoeff a u]
      by_cases h : a = c ∧ u = w <;> simp [h]
    have ih := ofReducedList_zero_of_coeff_zero n _ hfilt_len hfilt_coeff
    refine .trans hsplit ?_
    exact .trans (.step (.zero_add _)) ih

private lemma barH2Zero_freeRng {α : Type} [DecidableEq α] : BarH2Zero (freeRng α) := by
  intro x hx
  obtain ⟨L, hL⟩ := bar2_expand_exists x
  let y : BarExpr (freeRng α) 3 := peelListHomotopy L
  let R : List (Int × α × NEWord α) := peelListResidue L
  have hpeel : BarEq (freeRng α) 2 x (.add (barDiff (freeRng α) 1 y) (ofReducedList R)) :=
    .trans hL (peelList_eq L)
  have hdiff_R : BarEq (freeRng α) 1 (barDiff (freeRng α) 0 (ofReducedList R)) .zero := by
    have hd1 : BarEq (freeRng α) 1 (barDiff (freeRng α) 0 x)
        (.add (barDiff (freeRng α) 0 (barDiff (freeRng α) 1 y))
              (barDiff (freeRng α) 0 (ofReducedList R))) :=
      barDiff_respects_barEq (freeRng_isRng α) 0 hpeel
    have hd2 : BarEq (freeRng α) 1
        (.add (barDiff (freeRng α) 0 (barDiff (freeRng α) 1 y))
              (barDiff (freeRng α) 0 (ofReducedList R)))
        (barDiff (freeRng α) 0 (ofReducedList R)) :=
      .trans (barEq_add_congr_left _ (barDiff_sq_zero (freeRng_isRng α) 0 y)) (.step (.zero_add _))
    exact .trans (.symm hd2) (.trans (.symm hd1) hx)
  have hcoeff : ∀ a u, coeffOf R a u = 0 := by
    intro a u
    let φ : (Fin 1 → (freeRng α).car) → Int :=
      fun t => (evalWord (α := α)).fn (t ⟨0, by omega⟩) (a, u.1 :: u.2)
    have hφ : ∀ (i : Fin 1) (t : Fin 1 → (freeRng α).car) (p q : (freeRng α).car),
        φ (updateFin t i ((freeRng α).add p q)) = φ (updateFin t i p) + φ (updateFin t i q) := by
      intro i t p q
      match i with
      | ⟨0, _⟩ =>
        dsimp only [φ, updateFin]
        have hm := (freeLift_isRngHom (wordFnRng α) (wordFnRng_isRng α)
          (fun b w => if w = (b, []) then 1 else 0)).map_add p q
        exact congrFun hm (a, u.1 :: u.2)
    have hev := barEvalInt_respects_barEq φ hφ hdiff_R
    rw [barEvalInt_ofReducedList_diff R a u] at hev
    exact hev
  have hR0 : BarEq (freeRng α) 2 (ofReducedList R) .zero :=
    ofReducedList_zero_of_coeff_zero R.length R (Nat.le_refl _) hcoeff
  refine ⟨y, .symm (.trans hpeel (.trans (barEq_add_congr_right _ hR0) (barEq_add_zero _)))⟩

private lemma prove_part2 : part2_coproduct_free_product_witness :=
  ⟨zeroRng_isRng, freeRng_isRng PUnit, freeRng_isRng Bool, freeTwo_is_coproduct,
   barH2Zero_zeroRng, barH2Zero_freeRng, barH2Zero_freeRng⟩

/-! ## Part 3: Pushout Failure Non-Example Z[x]/(x^2) -/

private lemma rng_hom_intScale {A B : RawRng} (hA : IsRng A) (hB : IsRng B)
    (f : RngHom A B) (hf : IsRngHom f) (k : Int) (x : A.car) :
    f.fn (intScaleRng k x) = intScaleRng k (f.fn x) := by
  have hnat : ∀ m : Nat,
      f.fn (Nat.rec A.zero (fun _ acc => A.add acc x) m) =
        Nat.rec B.zero (fun _ acc => B.add acc (f.fn x)) m := by
    intro m
    induction m with
    | zero => exact rng_hom_zero hA hB f hf
    | succ m ih =>
      change f.fn (A.add (Nat.rec A.zero (fun _ acc => A.add acc x) m) x) =
        B.add (Nat.rec B.zero (fun _ acc => B.add acc (f.fn x)) m) (f.fn x)
      rw [hf.map_add, ih]
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    change f.fn (A.neg (Nat.rec A.zero (fun _ acc => A.add acc x) (m + 1))) =
      B.neg (Nat.rec B.zero (fun _ acc => B.add acc (f.fn x)) (m + 1))
    rw [rng_hom_neg hA hB f hf, hnat (m + 1)]

private lemma intScaleRng_dual_id (k : Int) :
    intScaleRng (A := dualRng) k (1 : Int) = k := by
  have hnat : ∀ m : Nat, Nat.rec (0 : Int) (fun _ acc => acc + 1) m = Int.ofNat m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change Nat.rec (0 : Int) (fun _ acc => acc + 1) m + 1 = Int.ofNat (m + 1)
      rw [ih, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
      omega
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    change -(Nat.rec (0 : Int) (fun _ acc => acc + 1) (m + 1)) = Int.negSucc m
    rw [hnat (m + 1), Int.ofNat_eq_natCast, Int.negSucc_eq]
    omega

private lemma barEvalInt_dual_diff {n : Nat} (φ : (Fin (n + 1) → Int) → Int)
    (hφ0 : ∀ (t : Fin (n + 1) → Int) (i : Fin (n + 1)), t i = 0 → φ t = 0)
    (x : BarExpr dualRng (n + 2)) :
    barEvalInt φ (barDiff dualRng n x) = 0 := by
  induction x with
  | zero => rfl
  | add a b iha ihb =>
    dsimp only [barDiff, barEvalInt]
    rw [iha, ihb, Int.add_zero]
  | neg a iha =>
    dsimp only [barDiff, barEvalInt]
    rw [iha]
    rfl
  | pure t =>
    dsimp only [barDiff]
    have hsum : ∀ (k : Nat) (hk : k ≤ n + 1), barEvalInt φ (barDiffSum dualRng t k hk) = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        dsimp only [barDiffSum, barEvalInt]
        rw [ihk (Nat.le_of_lt hk), Int.zero_add]
        have hterm : φ (contractTuple dualRng ⟨k, hk⟩ t) = 0 := by
          apply hφ0 _ ⟨k, hk⟩
          dsimp only [contractTuple]
          have hlt : ¬ (k < k) := Nat.lt_irrefl k
          simp [hlt, dualRng]
        by_cases hpar : k % 2 = 0
        · simp [hpar, barEvalInt, hterm]
        · simp [hpar, barEvalInt, hterm]
    exact hsum (n + 1) (Nat.le_refl _)

private lemma prove_part3 : part3_pushout_failure_non_example := by
  refine ⟨dualRng_isRng, ?_⟩
  let f : RngHom (freeRng PUnit) zeroRng := ⟨fun _ => PUnit.unit⟩
  let g : RngHom (freeRng PUnit) (freeRng PUnit) :=
    freeLift (freeRng PUnit) (freeRng_isRng PUnit)
      (fun _ => (freeRng PUnit).mul (freeGen PUnit.unit) (freeGen PUnit.unit))
  let iA : RngHom zeroRng dualRng := ⟨fun _ => (0 : Int)⟩
  let iB : RngHom (freeRng PUnit) dualRng :=
    freeLift dualRng dualRng_isRng (fun _ => (1 : Int))
  have hf : IsRngHom f := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hg : IsRngHom g := freeLift_isRngHom _ _ _
  have hiA : IsRngHom iA := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hiB : IsRngHom iB := freeLift_isRngHom _ _ _
  have hcomm : ∀ c, iA.fn (f.fn c) = iB.fn (g.fn c) := by
    have heq : rngComp iA f = rngComp iB g :=
      freeLift_unique dualRng dualRng_isRng (rngComp iA f) (rngComp iB g)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        ⟨fun x y => by dsimp only [rngComp]; rw [hg.map_add, hiB.map_add],
         fun x y => by dsimp only [rngComp]; rw [hg.map_mul, hiB.map_mul]⟩
        (fun _ => by
          change (0 : Int) = iB.fn ((freeRng PUnit).mul (freeGen PUnit.unit) (freeGen PUnit.unit))
          rw [hiB.map_mul]
          rfl)
    intro c
    exact congrFun (congrArg RngHom.fn heq) c
  have hpo : IsRngPushout f g iA iB := by
    refine ⟨hf, hg, hiA, hiB, hcomm, ?_⟩
    intro D hD uA uB huA huB hcomp
    let x : D.car := uB.fn (freeGen PUnit.unit)
    have hx2 : D.mul x x = D.zero := by
      have h1 : uB.fn (g.fn (freeGen PUnit.unit)) = uA.fn (f.fn (freeGen PUnit.unit)) :=
        (hcomp (freeGen PUnit.unit)).symm
      have h2 : uB.fn (g.fn (freeGen PUnit.unit)) = D.mul x x := by
        change uB.fn ((freeRng PUnit).mul (freeGen PUnit.unit) (freeGen PUnit.unit)) = D.mul x x
        exact huB.map_mul (freeGen PUnit.unit) (freeGen PUnit.unit)
      have h3 : uA.fn PUnit.unit = D.zero := rng_hom_zero zeroRng_isRng hD uA huA
      rw [← h2, h1]
      exact h3
    let u : RngHom dualRng D := ⟨fun k => intScaleRng (A := D) k x⟩
    have hu : IsRngHom u :=
      { map_add := fun (a b : Int) => intScaleRng_add_left hD a b x
        map_mul := fun (a b : Int) => by
          change D.zero = D.mul (intScaleRng a x) (intScaleRng b x)
          rw [intScaleRng_mul_left hD, intScaleRng_mul_right hD, hx2,
              intScaleRng_zero_right hD, intScaleRng_zero_right hD] }
    refine ⟨u, ⟨hu, ?_, ?_⟩, ?_⟩
    · intro a
      change D.zero = uA.fn a
      exact (rng_hom_zero zeroRng_isRng hD uA huA).symm
    · intro b
      have heq : rngComp u iB = uB :=
        freeLift_unique D hD (rngComp u iB) uB
          ⟨fun p q => by dsimp only [rngComp]; rw [hiB.map_add, hu.map_add],
           fun p q => by dsimp only [rngComp]; rw [hiB.map_mul, hu.map_mul]⟩
          huB (fun _ => hD.zero_add x)
      exact congrFun (congrArg RngHom.fn heq) b
    · intro v ⟨hv, _, hvB⟩
      cases v with | mk vfn =>
      dsimp only [u]
      congr 1
      funext (k : Int)
      have hv1 : vfn (1 : Int) = x := hvB (freeGen PUnit.unit)
      have hk : vfn (intScaleRng (A := dualRng) k (1 : Int)) = intScaleRng (A := D) k (vfn (1 : Int)) :=
        rng_hom_intScale dualRng_isRng hD ⟨vfn⟩ hv k (1 : Int)
      rw [intScaleRng_dual_id k, hv1] at hk
      exact hk
  refine ⟨f, g, iA, iB, rfl, rfl, hpo, barH2Zero_zeroRng, barH2Zero_freeRng, ?_, ?_⟩
  · -- z2 = [1 | 1] is a 2-cycle and not a 2-boundary
    let z2 : BarExpr dualRng 2 := .pure (fun _ => (1 : Int))
    refine ⟨z2, ?_, ?_⟩
    · dsimp only [IsBarCycle, barDiff, barDiffSum, z2]
      refine .trans (.step (.zero_add _)) ?_
      apply barEq_pure_zero dualRng_isRng _ ⟨0, by omega⟩
      rfl
    · rintro ⟨y, hy⟩
      let φ2 : (Fin 2 → Int) → Int := fun t => t ⟨0, by omega⟩ * t ⟨1, by omega⟩
      have hφ2 : ∀ (i : Fin 2) (t : Fin 2 → Int) (a b : Int),
          φ2 (updateFin t i (a + b)) = φ2 (updateFin t i a) + φ2 (updateFin t i b) := by
        intro i t a b
        match i with
        | ⟨0, _⟩ => exact Int.add_mul a b (t ⟨1, by omega⟩)
        | ⟨1, _⟩ => exact Int.mul_add (t ⟨0, by omega⟩) a b
      have hev := barEvalInt_respects_barEq φ2 hφ2 hy
      have hbd : barEvalInt φ2 (barDiff dualRng 1 y) = 0 := by
        apply barEvalInt_dual_diff φ2
        intro t i hi
        match i with
        | ⟨0, _⟩ => dsimp only [φ2]; rw [hi]; exact Int.zero_mul _
        | ⟨1, _⟩ => dsimp only [φ2]; rw [hi]; exact Int.mul_zero _
      rw [hbd] at hev
      have hz2 : barEvalInt φ2 z2 = 1 := rfl
      rw [hz2] at hev
      exact Int.zero_ne_one hev
  · -- z3 = [1 | 1 | 1] is a 3-cycle, not a 3-boundary, and has no lifting cycle modulo im(B_2(g))
    let z3 : BarExpr dualRng 3 := .pure (fun _ => (1 : Int))
    let φ3 : (Fin 3 → Int) → Int := fun t => t ⟨0, by omega⟩ * t ⟨1, by omega⟩ * t ⟨2, by omega⟩
    have hφ3 : ∀ (i : Fin 3) (t : Fin 3 → Int) (a b : Int),
        φ3 (updateFin t i (a + b)) = φ3 (updateFin t i a) + φ3 (updateFin t i b) := by
      intro i t a b
      match i with
      | ⟨0, _⟩ =>
        dsimp only [φ3, updateFin]
        simp only [↓reduceIte, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by omega]
        rw [Int.add_mul a b (t ⟨1, by omega⟩), Int.add_mul]
      | ⟨1, _⟩ =>
        dsimp only [φ3, updateFin]
        simp only [↓reduceIte, Nat.zero_ne_one, show (2 : Nat) ≠ 1 by omega]
        rw [Int.mul_add (t ⟨0, by omega⟩) a b, Int.add_mul]
      | ⟨2, _⟩ =>
        dsimp only [φ3, updateFin]
        simp only [↓reduceIte, show (0 : Nat) ≠ 2 by omega, show (1 : Nat) ≠ 2 by omega]
        exact Int.mul_add (t ⟨0, by omega⟩ * t ⟨1, by omega⟩) a b
      | ⟨_ + 3, h⟩ => exact False.elim (by omega)
    have hφ3_zero : ∀ (t : Fin 3 → Int) (i : Fin 3), t i = 0 → φ3 t = 0 := by
      intro t i hi
      match i with
      | ⟨0, _⟩ => dsimp only [φ3]; rw [hi, Int.zero_mul, Int.zero_mul]
      | ⟨1, _⟩ => dsimp only [φ3]; rw [hi, Int.mul_zero, Int.zero_mul]
      | ⟨2, _⟩ => dsimp only [φ3]; rw [hi, Int.mul_zero]
      | ⟨_ + 3, h⟩ => exact False.elim (by omega)
    refine ⟨z3, ?_, ?_, ?_⟩
    · dsimp only [IsBarCycle, barDiff, barDiffSum, z3]
      have h0 : BarEq dualRng 2 (.pure (contractTuple dualRng ⟨0, by omega⟩ (fun _ => (1 : Int)))) .zero :=
        barEq_pure_zero dualRng_isRng _ ⟨0, by omega⟩ rfl
      have h1 : BarEq dualRng 2 (.pure (contractTuple dualRng ⟨1, by omega⟩ (fun _ => (1 : Int)))) .zero :=
        barEq_pure_zero dualRng_isRng _ ⟨1, by omega⟩ rfl
      refine .trans (barEq_add_congr (.trans (.step (.zero_add _)) h0) (.trans (barEq_neg_congr h1) barEq_neg_zero)) ?_
      exact .step (.zero_add .zero)
    · rintro ⟨u, hu⟩
      have hev := barEvalInt_respects_barEq φ3 hφ3 hu
      rw [barEvalInt_dual_diff φ3 hφ3_zero u] at hev
      have hz3 : barEvalInt φ3 z3 = 1 := rfl
      rw [hz3] at hev
      exact Int.zero_ne_one hev
    · rintro ⟨w, c, hwc, u, hu⟩
      let deg1 : (freeRng PUnit).car → Int := fun a => (evalWord (α := PUnit)).fn a (PUnit.unit, [])
      let deg2 : (freeRng PUnit).car → Int := fun a => (evalWord (α := PUnit)).fn a (PUnit.unit, [PUnit.unit])
      have hevHom : IsRngHom (evalWord (α := PUnit)) :=
        freeLift_isRngHom (wordFnRng PUnit) (wordFnRng_isRng PUnit)
          (fun a w => if w = (a, []) then 1 else 0)
      have hdeg1_hom : IsRngHom (⟨deg1⟩ : RngHom (freeRng PUnit) dualRng) :=
        { map_add := fun a b => congrFun (hevHom.map_add a b) (PUnit.unit, [])
          map_mul := fun a b => by
            change (evalWord (α := PUnit)).fn ((freeRng PUnit).mul a b) (PUnit.unit, []) = (0 : Int)
            rw [hevHom.map_mul]
            simp [wordFnRng, wordFnMul, splitWord] }
      have hiB_deg1 : ∀ a, iB.fn a = deg1 a := by
        have heq : iB = ⟨deg1⟩ := freeLift_unique dualRng dualRng_isRng iB ⟨deg1⟩ hiB hdeg1_hom (fun _ => rfl)
        intro a
        exact congrFun (congrArg RngHom.fn heq) a
      have hdeg1_g : ∀ a, deg1 (g.fn a) = 0 := by
        intro a
        rw [← hiB_deg1, ← hcomm a]
      have hdeg1_mul : ∀ a b, deg1 ((freeRng PUnit).mul a b) = 0 := by
        intro a b
        exact hdeg1_hom.map_mul a b
      have hdeg2_add : ∀ a b, deg2 ((freeRng PUnit).add a b) = deg2 a + deg2 b := fun a b =>
        congrFun (hevHom.map_add a b) (PUnit.unit, [PUnit.unit])
      have hdeg2_mul : ∀ a b, deg2 ((freeRng PUnit).mul a b) = deg1 a * deg1 b := by
        intro a b
        have hm := congrFun (hevHom.map_mul a b) (PUnit.unit, [PUnit.unit])
        change deg2 ((freeRng PUnit).mul a b) =
          wordFnMul ((evalWord (α := PUnit)).fn a) ((evalWord (α := PUnit)).fn b) (PUnit.unit, [PUnit.unit]) at hm
        rw [hm, wordFnMul_cons (f := (evalWord (α := PUnit)).fn a) (g := (evalWord (α := PUnit)).fn b)]
        have hsp : splitWord (PUnit.unit, ([] : List PUnit)) = [] := by simp [splitWord]
        rw [hsp]
        dsimp only [List.foldl]
        rw [Int.add_zero]
      let ψ2 : (Fin 2 → (freeRng PUnit).car) → Int :=
        fun t => deg2 (t ⟨0, by omega⟩) * deg1 (t ⟨1, by omega⟩)
      have hψ2 : ∀ (i : Fin 2) (t : Fin 2 → (freeRng PUnit).car) (a b : (freeRng PUnit).car),
          ψ2 (updateFin t i ((freeRng PUnit).add a b)) = ψ2 (updateFin t i a) + ψ2 (updateFin t i b) := by
        intro i t a b
        match i with
        | ⟨0, _⟩ =>
          dsimp only [ψ2, updateFin]
          simp only [↓reduceIte, Nat.one_ne_zero]
          rw [hdeg2_add, Int.add_mul]
        | ⟨1, _⟩ =>
          dsimp only [ψ2, updateFin]
          simp only [↓reduceIte, Nat.zero_ne_one]
          have hadd : deg1 ((freeRng PUnit).add a b) = deg1 a + deg1 b := hdeg1_hom.map_add a b
          rw [hadd, Int.mul_add]
      have hψ2_g : ∀ x : BarExpr (freeRng PUnit) 2, barEvalInt ψ2 (barMap g 2 x) = 0 := by
        intro x
        induction x with
        | zero => rfl
        | add a b iha ihb => dsimp only [barMap, barEvalInt]; rw [iha, ihb, Int.add_zero]
        | neg a iha => dsimp only [barMap, barEvalInt]; rw [iha]; rfl
        | pure t =>
          dsimp only [barMap, barEvalInt, ψ2]
          rw [hdeg1_g, Int.mul_zero]
      have hψ2_diff : ∀ x : BarExpr (freeRng PUnit) 3,
          barEvalInt ψ2 (barDiff (freeRng PUnit) 1 x) = barEvalInt φ3 (barMap iB 3 x) := by
        intro x
        induction x with
        | zero => rfl
        | add a b iha ihb => dsimp only [barDiff, barMap, barEvalInt]; rw [iha, ihb]
        | neg a iha => dsimp only [barDiff, barMap, barEvalInt]; rw [iha]
        | pure t =>
          dsimp only [barDiff, barDiffSum, barMap, barEvalInt, ψ2, φ3]
          simp only [Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero, barEvalInt]
          have hct0_0 : contractTuple (freeRng PUnit) ⟨0, by omega⟩ t ⟨0, by omega⟩ =
              (freeRng PUnit).mul (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) := rfl
          have hct0_1 : contractTuple (freeRng PUnit) ⟨0, by omega⟩ t ⟨1, by omega⟩ =
              t ⟨2, by omega⟩ := rfl
          have hct1_0 : contractTuple (freeRng PUnit) ⟨1, by omega⟩ t ⟨0, by omega⟩ =
              t ⟨0, by omega⟩ := rfl
          have hct1_1 : contractTuple (freeRng PUnit) ⟨1, by omega⟩ t ⟨1, by omega⟩ =
              (freeRng PUnit).mul (t ⟨1, by omega⟩) (t ⟨2, by omega⟩) := rfl
          rw [hct0_0, hct0_1, hct1_0, hct1_1, hdeg2_mul, hdeg1_mul, Int.mul_zero, Int.zero_add,
              hiB_deg1, hiB_deg1, hiB_deg1]
          omega
      have h1 : barEvalInt ψ2 (barDiff (freeRng PUnit) 1 w) = 0 := by
        rw [barEvalInt_respects_barEq ψ2 hψ2 hwc, hψ2_g c]
      have h2 : barEvalInt φ3 (barMap iB 3 w) = 0 := by
        rw [← hψ2_diff w, h1]
      have h3 : barEvalInt φ3 (.add (barMap iB 3 w) (.neg z3)) = 0 := by
        rw [barEvalInt_respects_barEq φ3 hφ3 hu, barEvalInt_dual_diff φ3 hφ3_zero u]
      dsimp only [barEvalInt] at h3
      rw [h2] at h3
      have hz3 : barEvalInt φ3 z3 = 1 := rfl
      rw [hz3] at h3
      omega

end OMA.P_mo_432598

theorem OMA.solution : type_of% @OMA.S_mo_432598.main :=
  ⟨OMA.P_mo_432598.prove_part1,
   OMA.P_mo_432598.prove_part2,
   OMA.P_mo_432598.prove_part3⟩
