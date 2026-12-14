import OMAStatements.S_mo_345056

open OMA.S_mo_345056

namespace OMA.P_mo_345056

universe u

/-! ### Abelian group, sign action, and finite sum lemmas -/

private theorem ab_add_right_neg (A : AbGrp.{u}) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp.{u}) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_unique (A : AbGrp.{u}) {a b : A.Carrier}
    (h : A.add b a = A.zero) : b = A.neg a := by
  have h1 := congrArg (fun z => A.add z (A.neg a)) h
  rw [A.add_assoc, ab_add_right_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem ab_neg_neg (A : AbGrp.{u}) (a : A.Carrier) :
    A.neg (A.neg a) = a :=
  (ab_neg_unique A (ab_add_right_neg A a)).symm

private theorem ab_neg_add (A : AbGrp.{u}) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique A
  rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a,
      A.add_assoc a, A.add_left_neg, A.add_zero, A.add_left_neg]

private theorem ab_add_four (A : AbGrp.{u}) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem ab_eq_of_sub_zero (A : AbGrp.{u}) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun z => A.add z b) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem signAct_mod2 {A : AbGrp.{u}} {j k : Nat} (h : j % 2 = k % 2) (x : A.Carrier) :
    signAct (A := A) j x = signAct (A := A) k x := by
  unfold signAct
  rw [h]

private theorem signAct_zero {A : AbGrp.{u}} (k : Nat) :
    signAct (A := A) k A.zero = A.zero := by
  unfold signAct
  cases k % 2 with
  | zero => rfl
  | succ _ => exact ab_neg_zero A

private theorem signAct_add {A : AbGrp.{u}} (k : Nat) (x y : A.Carrier) :
    signAct (A := A) k (A.add x y) = A.add (signAct k x) (signAct k y) := by
  unfold signAct
  cases k % 2 with
  | zero => rfl
  | succ _ => exact ab_neg_add A x y

private theorem signAct_neg {A : AbGrp.{u}} (k : Nat) (x : A.Carrier) :
    signAct (A := A) k (A.neg x) = A.neg (signAct k x) := by
  unfold signAct
  cases k % 2 with
  | zero => rfl
  | succ _ => rfl

private theorem signAct_signAct {A : AbGrp.{u}} (j k : Nat) (x : A.Carrier) :
    signAct (A := A) j (signAct (A := A) k x) = signAct (A := A) (j + k) x := by
  unfold signAct
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hj with hj | hj <;> rcases hk with hk | hk
  · have hjk : (j + k) % 2 = 0 := by omega
    rw [hj, hk, hjk]; rfl
  · have hjk : (j + k) % 2 = 1 := by omega
    rw [hj, hk, hjk]; rfl
  · have hjk : (j + k) % 2 = 1 := by omega
    rw [hj, hk, hjk]; rfl
  · have hjk : (j + k) % 2 = 0 := by omega
    rw [hj, hk, hjk]
    exact ab_neg_neg A x

private theorem signAct_succ_cancel {A : AbGrp.{u}} (k : Nat) (x : A.Carrier) :
    A.add (signAct (A := A) (k + 1) x) (signAct (A := A) k x) = A.zero := by
  unfold signAct
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have hk1 : (k + 1) % 2 = 1 := by omega
    rw [hk1, hk]
    exact A.add_left_neg x
  · have hk1 : (k + 1) % 2 = 0 := by omega
    rw [hk1, hk]
    exact ab_add_right_neg A x

private theorem signAct_d {C : CochainComplex.{u}} (k n : Nat) (x : (C.obj n).Carrier) :
    C.d n (signAct k x) = signAct k (C.d n x) := by
  unfold signAct
  cases k % 2 with
  | zero => rfl
  | succ _ => exact C.d_neg n x

private theorem abSum_zero {A : AbGrp.{u}} :
    ∀ (m : Nat) (f : Nat → A.Carrier), (∀ i, i ≤ m → f i = A.zero) → abSum m f = A.zero
  | 0, f, hf => hf 0 (Nat.le_refl 0)
  | m + 1, f, hf => by
    show A.add (abSum m f) (f (m + 1)) = A.zero
    rw [abSum_zero m f (fun i hi => hf i (Nat.le_succ_of_le hi)),
        hf (m + 1) (Nat.le_refl _), A.add_zero]

private theorem abSum_congr {A : AbGrp.{u}} :
    ∀ (m : Nat) (f g : Nat → A.Carrier), (∀ i, i ≤ m → f i = g i) → abSum m f = abSum m g
  | 0, f, g, h => h 0 (Nat.le_refl 0)
  | m + 1, f, g, h => by
    show A.add (abSum m f) (f (m + 1)) = A.add (abSum m g) (g (m + 1))
    rw [abSum_congr m f g (fun i hi => h i (Nat.le_succ_of_le hi)), h (m + 1) (Nat.le_refl _)]

private theorem abSum_add {A : AbGrp.{u}} :
    ∀ (m : Nat) (f g : Nat → A.Carrier),
      abSum m (fun i => A.add (f i) (g i)) = A.add (abSum m f) (abSum m g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    show A.add (abSum m (fun i => A.add (f i) (g i))) (A.add (f (m + 1)) (g (m + 1))) =
      A.add (A.add (abSum m f) (f (m + 1))) (A.add (abSum m g) (g (m + 1)))
    rw [abSum_add m f g, ab_add_four]

private theorem abSum_signAct {A : AbGrp.{u}} (k : Nat) :
    ∀ (m : Nat) (f : Nat → A.Carrier),
      signAct (A := A) k (abSum m f) = abSum m (fun i => signAct (A := A) k (f i))
  | 0, _ => rfl
  | m + 1, f => by
    show signAct k (A.add (abSum m f) (f (m + 1))) =
      A.add (abSum m (fun i => signAct k (f i))) (signAct k (f (m + 1)))
    rw [signAct_add, abSum_signAct k m f]

private theorem abSum_shift {A : AbGrp.{u}} :
    ∀ (m : Nat) (f : Nat → A.Carrier),
      abSum (m + 1) f = A.add (f 0) (abSum m (fun i => f (i + 1)))
  | 0, _ => rfl
  | m + 1, f => by
    show A.add (abSum (m + 1) f) (f (m + 2)) =
      A.add (f 0) (A.add (abSum m (fun i => f (i + 1))) (f (m + 2)))
    rw [abSum_shift m f, A.add_assoc]

private theorem abSum_single {A : AbGrp.{u}} :
    ∀ (m k : Nat) (_ : k ≤ m) (f : Nat → A.Carrier),
      (∀ i, i ≤ m → i ≠ k → f i = A.zero) → abSum m f = f k
  | 0, k, hk, f, _ => by
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | m + 1, k, hk, f, hz => by
    show A.add (abSum m f) (f (m + 1)) = f k
    by_cases hkm : k = m + 1
    · subst hkm
      rw [abSum_zero m f (fun i hi => hz i (Nat.le_succ_of_le hi) (by omega)), A.zero_add]
    · have hk' : k ≤ m := by omega
      rw [abSum_single m k hk' f (fun i hi hne => hz i (Nat.le_succ_of_le hi) hne),
          hz (m + 1) (Nat.le_refl _) (by omega), A.add_zero]

/-! ### Part 1: Cohomology cup-wedge product and naturality -/

private theorem obj_cast_zero {C : CochainComplex.{u}} {m n : Nat} (e : m = n) :
    (e ▸ (C.obj m).zero) = (C.obj n).zero := by
  cases e; rfl

private theorem cocycle_cup_proof {A B C : CochainComplex.{u}} (μ : CochainPairing A B C)
    {q₁ q₂ : Nat} (a : Cocycle A q₁) (b : Cocycle B q₂) :
    C.d (q₁ + q₂) (μ.cup a.val b.val) = (C.obj (q₁ + q₂ + 1)).zero := by
  rw [μ.leibniz, a.property, b.property, μ.cup_zero_left, μ.cup_zero_right]
  rw [obj_cast_zero (C := C) (Nat.add_right_comm q₁ 1 q₂),
      signAct_zero (A := C.obj (q₁ + (q₂ + 1)))]
  exact (C.obj (q₁ + q₂ + 1)).add_zero _

private def cocycleCup {A B C : CochainComplex.{u}} (μ : CochainPairing A B C)
    {q₁ q₂ : Nat} (a : Cocycle A q₁) (b : Cocycle B q₂) : Cocycle C (q₁ + q₂) :=
  ⟨μ.cup a.val b.val, cocycle_cup_proof μ a b⟩

private theorem cohomRel_cup_left {A B C : CochainComplex.{u}} (μ : CochainPairing A B C)
    {q₁ q₂ : Nat} {a₁ a₂ : Cocycle A q₁} (ha : CohomRel A q₁ a₁ a₂) (b : Cocycle B q₂) :
    CohomRel C (q₁ + q₂) (cocycleCup μ a₁ b) (cocycleCup μ a₂ b) := by
  cases q₁ with
  | zero =>
    have heq : (cocycleCup μ a₁ b).val = (cocycleCup μ a₂ b).val := by
      show μ.cup a₁.val b.val = μ.cup a₂.val b.val
      rw [ha]
    cases q₂ with
    | zero => exact heq
    | succ r =>
      refine ⟨(C.obj (0 + r)).zero, ?_⟩
      show (C.obj (0 + (r + 1))).add (cocycleCup μ a₁ b).val
          ((C.obj (0 + (r + 1))).neg (cocycleCup μ a₂ b).val) = C.d (0 + r) (C.obj (0 + r)).zero
      rw [heq, ab_add_right_neg, C.d_zero]; rfl
  | succ p =>
    rcases ha with ⟨z, hz⟩
    have hcomm : p + 1 + q₂ = p + q₂ + 1 := Nat.add_right_comm p 1 q₂
    have hsub : (C.obj (p + 1 + q₂)).add (μ.cup a₁.val b.val)
        ((C.obj (p + 1 + q₂)).neg (μ.cup a₂.val b.val)) = μ.cup (A.d p z) b.val := by
      rw [← μ.cup_neg_left, ← μ.cup_add_left, hz]
    have hleib : C.d (p + q₂) (μ.cup z b.val) =
        Nat.add_right_comm p 1 q₂ ▸ μ.cup (p := p + 1) (q := q₂) (A.d p z) b.val := by
      rw [μ.leibniz, b.property, μ.cup_zero_right,
          signAct_zero (A := C.obj (p + (q₂ + 1)))]
      exact (C.obj (p + q₂ + 1)).add_zero _
    have hgoal : ∀ (m : Nat) (e : m = p + q₂ + 1)
        (x₁ x₂ : Cocycle C m),
        (C.obj m).add x₁.val ((C.obj m).neg x₂.val) =
          e.symm ▸ C.d (p + q₂) (μ.cup z b.val) →
        CohomRel C m x₁ x₂ := by
      intro m e x₁ x₂ h
      cases e
      exact ⟨μ.cup z b.val, h⟩
    apply hgoal (p + 1 + q₂) hcomm (cocycleCup μ a₁ b) (cocycleCup μ a₂ b)
    show (C.obj (p + 1 + q₂)).add (μ.cup a₁.val b.val)
        ((C.obj (p + 1 + q₂)).neg (μ.cup a₂.val b.val)) = _
    rw [hsub, hleib]
    have hsymm : ∀ (m k : Nat) (e : m = k) (v : (C.obj m).Carrier),
        v = e.symm ▸ (e ▸ v) := by
      intro m k e v; cases e; rfl
    exact hsymm (p + 1 + q₂) (p + q₂ + 1) hcomm (μ.cup (A.d p z) b.val)

private theorem cohomRel_cup_right {A B C : CochainComplex.{u}} (μ : CochainPairing A B C)
    {q₁ q₂ : Nat} (a : Cocycle A q₁) {b₁ b₂ : Cocycle B q₂} (hb : CohomRel B q₂ b₁ b₂) :
    CohomRel C (q₁ + q₂) (cocycleCup μ a b₁) (cocycleCup μ a b₂) := by
  cases q₂ with
  | zero =>
    have heq : (cocycleCup μ a b₁).val = (cocycleCup μ a b₂).val := by
      show μ.cup a.val b₁.val = μ.cup a.val b₂.val
      rw [hb]
    cases q₁ with
    | zero => exact heq
    | succ p =>
      refine ⟨(C.obj p).zero, ?_⟩
      show (C.obj (p + 1 + 0)).add (cocycleCup μ a b₁).val
          ((C.obj (p + 1 + 0)).neg (cocycleCup μ a b₂).val) = C.d p (C.obj p).zero
      rw [heq, ab_add_right_neg, C.d_zero]
  | succ r =>
    rcases hb with ⟨w, hw⟩
    refine ⟨signAct q₁ (μ.cup a.val w), ?_⟩
    show (C.obj (q₁ + (r + 1))).add (μ.cup a.val b₁.val)
        ((C.obj (q₁ + (r + 1))).neg (μ.cup a.val b₂.val)) =
      C.d (q₁ + r) (signAct q₁ (μ.cup a.val w))
    rw [← μ.cup_neg_right, ← μ.cup_add_right, hw, signAct_d, μ.leibniz, a.property,
        μ.cup_zero_left]
    rw [obj_cast_zero (C := C) (Nat.add_right_comm q₁ 1 r),
        (C.obj (q₁ + r + 1)).zero_add, signAct_signAct]
    have h2 : (q₁ + q₁) % 2 = 0 := by omega
    unfold signAct
    rw [h2]
    rfl

private def cohomCup {A B C : CochainComplex.{u}} (μ : CochainPairing A B C)
    {q₁ q₂ : Nat} (α : Cohom A q₁) (β : Cohom B q₂) : Cohom C (q₁ + q₂) :=
  Quot.lift
    (fun a => Quot.lift (fun b => cohomMk (cocycleCup μ a b))
      (fun _ _ hb => Quot.sound (cohomRel_cup_right μ a hb)) β)
    (fun _ _ ha => by
      induction β using Quot.ind with | _ b =>
      exact Quot.sound (cohomRel_cup_left μ ha b))
    α

/-! ### Part 2: Double complex transport, `totD` laws, `totCup` Leibniz rule, and edge inclusions -/

private theorem castB_rfl (B : BigradedDGA.{u}) {p r s : Nat} (x : (B.obj p r s).Carrier) :
    castB B rfl rfl x = x := rfl

private theorem castB_castB (B : BigradedDGA.{u}) {p r₁ r₂ r₃ s₁ s₂ s₃ : Nat}
    (hr₁ : r₁ = r₂) (hs₁ : s₁ = s₂) (hr₂ : r₂ = r₃) (hs₂ : s₂ = s₃)
    (x : (B.obj p r₁ s₁).Carrier) :
    castB B hr₂ hs₂ (castB B hr₁ hs₁ x) = castB B (hr₁.trans hr₂) (hs₁.trans hs₂) x := by
  cases hr₁; cases hs₁; cases hr₂; cases hs₂; rfl

private theorem castB_zero (B : BigradedDGA.{u}) {p r₁ r₂ s₁ s₂ : Nat}
    (hr : r₁ = r₂) (hs : s₁ = s₂) :
    castB B hr hs (B.obj p r₁ s₁).zero = (B.obj p r₂ s₂).zero := by
  cases hr; cases hs; rfl

private theorem castB_add (B : BigradedDGA.{u}) {p r₁ r₂ s₁ s₂ : Nat}
    (hr : r₁ = r₂) (hs : s₁ = s₂) (x y : (B.obj p r₁ s₁).Carrier) :
    castB B hr hs ((B.obj p r₁ s₁).add x y) =
      (B.obj p r₂ s₂).add (castB B hr hs x) (castB B hr hs y) := by
  cases hr; cases hs; rfl

private theorem castB_neg (B : BigradedDGA.{u}) {p r₁ r₂ s₁ s₂ : Nat}
    (hr : r₁ = r₂) (hs : s₁ = s₂) (x : (B.obj p r₁ s₁).Carrier) :
    castB B hr hs ((B.obj p r₁ s₁).neg x) = (B.obj p r₂ s₂).neg (castB B hr hs x) := by
  cases hr; cases hs; rfl

private theorem castB_signAct (B : BigradedDGA.{u}) {p r₁ r₂ s₁ s₂ : Nat}
    (hr : r₁ = r₂) (hs : s₁ = s₂) (k : Nat) (x : (B.obj p r₁ s₁).Carrier) :
    castB B hr hs (signAct k x) = signAct k (castB B hr hs x) := by
  cases hr; cases hs; rfl

private theorem dh_castB (B : BigradedDGA.{u}) {p r₁ r₂ s₁ s₂ : Nat}
    (hr : r₁ = r₂) (hs : s₁ = s₂) (x : (B.obj p r₁ s₁).Carrier) :
    B.dh (castB B hr hs x) = castB B (congrArg (· + 1) hr) hs (B.dh x) := by
  cases hr; cases hs; rfl

private theorem dv_castB (B : BigradedDGA.{u}) {p r₁ r₂ s₁ s₂ : Nat}
    (hr : r₁ = r₂) (hs : s₁ = s₂) (x : (B.obj p r₁ s₁).Carrier) :
    B.dv (castB B hr hs x) = castB B hr (congrArg (· + 1) hs) (B.dv x) := by
  cases hr; cases hs; rfl

private theorem dh_abSum (B : BigradedDGA.{u}) {p r s : Nat} :
    ∀ (m : Nat) (f : Nat → (B.obj p r s).Carrier),
      B.dh (abSum (A := B.obj p r s) m f) =
        abSum (A := B.obj p (r + 1) s) m (fun i => B.dh (f i))
  | 0, _ => rfl
  | m + 1, f => by
    show B.dh ((B.obj p r s).add (abSum m f) (f (m + 1))) =
      (B.obj p (r + 1) s).add (abSum m (fun i => B.dh (f i))) (B.dh (f (m + 1)))
    rw [B.dh_add, dh_abSum B m f]

private theorem dv_abSum (B : BigradedDGA.{u}) {p r s : Nat} :
    ∀ (m : Nat) (f : Nat → (B.obj p r s).Carrier),
      B.dv (abSum (A := B.obj p r s) m f) =
        abSum (A := B.obj p r (s + 1)) m (fun i => B.dv (f i))
  | 0, _ => rfl
  | m + 1, f => by
    show B.dv ((B.obj p r s).add (abSum m f) (f (m + 1))) =
      (B.obj p r (s + 1)).add (abSum m (fun i => B.dv (f i))) (B.dv (f (m + 1)))
    rw [B.dv_add, dv_abSum B m f]

private theorem dh_signAct (B : BigradedDGA.{u}) {p r s : Nat} (k : Nat)
    (x : (B.obj p r s).Carrier) :
    B.dh (signAct k x) = signAct k (B.dh x) := by
  unfold signAct
  cases k % 2 with
  | zero => rfl
  | succ _ => exact B.dh_neg x

private theorem dv_signAct (B : BigradedDGA.{u}) {p r s : Nat} (k : Nat)
    (x : (B.obj p r s).Carrier) :
    B.dv (signAct k x) = signAct k (B.dv x) := by
  unfold signAct
  cases k % 2 with
  | zero => rfl
  | succ _ => exact B.dv_neg x

private theorem cup_signAct_left (B : BigradedDGA.{u}) {p₁ p₂ r₁ r₂ s₁ s₂ : Nat} (k : Nat)
    (a : (B.obj p₁ r₁ s₁).Carrier) (b : (B.obj p₂ r₂ s₂).Carrier) :
    B.cup (signAct k a) b = signAct k (B.cup a b) := by
  unfold signAct
  cases k % 2 with
  | zero => rfl
  | succ _ => exact B.cup_neg_left a b

private theorem cup_signAct_right (B : BigradedDGA.{u}) {p₁ p₂ r₁ r₂ s₁ s₂ : Nat} (k : Nat)
    (a : (B.obj p₁ r₁ s₁).Carrier) (b : (B.obj p₂ r₂ s₂).Carrier) :
    B.cup a (signAct k b) = signAct k (B.cup a b) := by
  unfold signAct
  cases k % 2 with
  | zero => rfl
  | succ _ => exact B.cup_neg_right a b

private theorem totD_add (B : BigradedDGA.{u}) (p n : Nat) (x y : TotObj B p n) :
    totD B p n ((totAbGrp B p n).add x y) =
      (totAbGrp B p (n + 1)).add (totD B p n x) (totD B p n y) := by
  funext r s h
  unfold totD totAbGrp
  cases r with
  | zero =>
    cases s with
    | zero => omega
    | succ s' =>
      dsimp only
      rw [B.dv_add, signAct_add, (B.obj p 0 (s' + 1)).zero_add,
          (B.obj p 0 (s' + 1)).zero_add, (B.obj p 0 (s' + 1)).zero_add]
  | succ r' =>
    cases s with
    | zero =>
      dsimp only
      rw [B.dh_add, (B.obj p (r' + 1) 0).add_zero,
          (B.obj p (r' + 1) 0).add_zero, (B.obj p (r' + 1) 0).add_zero]
    | succ s' =>
      dsimp only
      rw [B.dh_add, B.dv_add, signAct_add, ab_add_four]

private theorem totD_zero (B : BigradedDGA.{u}) (p n : Nat) :
    totD B p n (totAbGrp B p n).zero = (totAbGrp B p (n + 1)).zero := by
  funext r s h
  unfold totD totAbGrp
  cases r with
  | zero =>
    cases s with
    | zero => omega
    | succ s' =>
      dsimp only
      rw [B.dv_zero, signAct_zero, (B.obj p 0 (s' + 1)).add_zero]
  | succ r' =>
    cases s with
    | zero =>
      dsimp only
      rw [B.dh_zero, (B.obj p (r' + 1) 0).add_zero]
    | succ s' =>
      dsimp only
      rw [B.dh_zero, B.dv_zero, signAct_zero, (B.obj p (r' + 1) (s' + 1)).add_zero]

private theorem totD_neg (B : BigradedDGA.{u}) (p n : Nat) (x : TotObj B p n) :
    totD B p n ((totAbGrp B p n).neg x) =
      (totAbGrp B p (n + 1)).neg (totD B p n x) := by
  funext r s h
  unfold totD totAbGrp
  cases r with
  | zero =>
    cases s with
    | zero => omega
    | succ s' =>
      dsimp only
      rw [B.dv_neg, signAct_neg, (B.obj p 0 (s' + 1)).zero_add, (B.obj p 0 (s' + 1)).zero_add]
  | succ r' =>
    cases s with
    | zero =>
      dsimp only
      rw [B.dh_neg, (B.obj p (r' + 1) 0).add_zero, (B.obj p (r' + 1) 0).add_zero]
    | succ s' =>
      dsimp only
      rw [B.dh_neg, B.dv_neg, signAct_neg, ab_neg_add]

private theorem totD_sq (B : BigradedDGA.{u}) (p n : Nat) (x : TotObj B p n) :
    totD B p (n + 1) (totD B p n x) = (totAbGrp B p (n + 2)).zero := by
  funext r s h
  unfold totD totAbGrp
  cases r with
  | zero =>
    cases s with
    | zero => omega
    | succ s' =>
      cases s' with
      | zero => omega
      | succ s'' =>
        dsimp only
        rw [(B.obj p 0 (s'' + 1)).zero_add, (B.obj p 0 (s'' + 2)).zero_add,
            dv_signAct, B.dv_sq, signAct_zero, signAct_zero]
  | succ r' =>
    cases s with
    | zero =>
      cases r' with
      | zero => omega
      | succ r'' =>
        dsimp only
        rw [(B.obj p (r'' + 1) 0).add_zero, (B.obj p (r'' + 2) 0).add_zero, B.dh_sq]
    | succ s' =>
      cases r' with
      | zero =>
        cases s' with
        | zero =>
          dsimp only
          rw [(B.obj p 0 1).zero_add, (B.obj p 1 0).add_zero,
              dh_signAct, B.dh_dv, (B.obj p 1 1).add_comm, signAct_succ_cancel]
        | succ s'' =>
          dsimp only
          rw [(B.obj p 0 (s'' + 2)).zero_add, B.dv_add, dv_signAct, B.dv_sq,
              signAct_zero, (B.obj p 1 (s'' + 2)).add_zero, dh_signAct, B.dh_dv,
              (B.obj p 1 (s'' + 2)).add_comm, signAct_succ_cancel]
      | succ r'' =>
        cases s' with
        | zero =>
          dsimp only
          rw [(B.obj p (r'' + 2) 0).add_zero, B.dh_add, B.dh_sq,
              (B.obj p (r'' + 2) 1).zero_add, dh_signAct, B.dh_dv,
              (B.obj p (r'' + 2) 1).add_comm, signAct_succ_cancel]
        | succ s'' =>
          dsimp only
          rw [B.dh_add, B.dh_sq, (B.obj p (r'' + 2) (s'' + 2)).zero_add,
              B.dv_add, dv_signAct, B.dv_sq, signAct_zero,
              (B.obj p (r'' + 2) (s'' + 2)).add_zero, dh_signAct, B.dh_dv,
              (B.obj p (r'' + 2) (s'' + 2)).add_comm, signAct_succ_cancel]

private theorem totObj_cast_apply (B : BigradedDGA.{u}) {p m k : Nat} (e : m = k)
    (x : TotObj B p m) (r s : Nat) (h : r + s = k) :
    (e ▸ x) r s h = x r s (e ▸ h) := by
  cases e; rfl

private theorem totAbGrp_signAct_apply (B : BigradedDGA.{u}) {p n : Nat} (k : Nat)
    (x : TotObj B p n) (r s : Nat) (h : r + s = n) :
    signAct (A := totAbGrp B p n) k x r s h = signAct (A := B.obj p r s) k (x r s h) := by
  unfold signAct
  cases k % 2 <;> rfl

/-- Helper: graded Leibniz rule for `totCup` evaluated at bidegree `(r, s)`. -/
private theorem totD_eq (B : BigradedDGA.{u}) (p n : Nat) (x : TotObj B p n)
    (r s : Nat) (h : r + s = n + 1) :
    totD B p n x r s h =
      (B.obj p r s).add
        (if hr : 1 ≤ r then
          castB B (by omega : r - 1 + 1 = r) rfl (B.dh (x (r - 1) s (by omega)))
         else (B.obj p r s).zero)
        (if hs : 1 ≤ s then
          signAct r (castB B rfl (by omega : s - 1 + 1 = s) (B.dv (x r (s - 1) (by omega))))
         else (B.obj p r s).zero) := by
  unfold totD
  cases r with
  | zero =>
    cases s with
    | zero => omega
    | succ s' => rfl
  | succ r' =>
    cases s with
    | zero => rfl
    | succ s' => rfl

private theorem totCup_leibniz (B : BigradedDGA.{u}) (p₁ p₂ n₁ n₂ : Nat)
    (a : TotObj B p₁ n₁) (b : TotObj B p₂ n₂) :
    totD B (p₁ + p₂) (n₁ + n₂) (totCup B a b) =
      (totAbGrp B (p₁ + p₂) (n₁ + n₂ + 1)).add
        (Nat.add_right_comm n₁ 1 n₂ ▸ totCup B (n₁ := n₁ + 1) (n₂ := n₂) (totD B p₁ n₁ a) b)
        (signAct (A := totAbGrp B (p₁ + p₂) (n₁ + n₂ + 1)) n₁
          (totCup B (n₁ := n₁) (n₂ := n₂ + 1) a (totD B p₂ n₂ b))) := by
  funext r s h
  let A := B.obj (p₁ + p₂) r s
  -- Define the four elementary summands at index `r₁` for `(r, s)`
  let termDH_a : Nat → A.Carrier := fun r₁ =>
    if hc : 1 ≤ r₁ ∧ r₁ ≤ r ∧ r₁ ≤ n₁ + 1 ∧ n₁ + 1 - r₁ ≤ s then
      let r₁' := r₁ - 1
      let r₂ := r - r₁
      let s₁ := n₁ + 1 - r₁
      let s₂ := s - s₁
      have h1 : r₁' + s₁ = n₁ := by omega
      have h2 : r₂ + s₂ = n₂ := by omega
      have hr : (r₁' + 1) + r₂ = r := by omega
      have hs : s₁ + s₂ = s := by omega
      signAct (s₁ * r₂) (castB B hr hs (B.cup (B.dh (a r₁' s₁ h1)) (b r₂ s₂ h2)))
    else A.zero
  let termDV_a : Nat → A.Carrier := fun r₁ =>
    if hc : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ 1 ≤ n₁ + 1 - r₁ ∧ n₁ + 1 - r₁ ≤ s then
      let r₂ := r - r₁
      let s₁' := n₁ - r₁
      let s₂ := s - (s₁' + 1)
      have h1 : r₁ + s₁' = n₁ := by omega
      have h2 : r₂ + s₂ = n₂ := by omega
      have hr : r₁ + r₂ = r := by omega
      have hs : (s₁' + 1) + s₂ = s := by omega
      signAct ((s₁' + 1) * r₂ + r₁) (castB B hr hs (B.cup (B.dv (a r₁ s₁' h1)) (b r₂ s₂ h2)))
    else A.zero
  let termDH_b : Nat → A.Carrier := fun r₁ =>
    if hc : r₁ < r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s then
      let r₂' := r - r₁ - 1
      let s₁ := n₁ - r₁
      let s₂ := s - s₁
      have h1 : r₁ + s₁ = n₁ := by omega
      have h2 : r₂' + s₂ = n₂ := by omega
      have hr : r₁ + (r₂' + 1) = r := by omega
      have hs : s₁ + s₂ = s := by omega
      signAct (n₁ + s₁ * (r₂' + 1)) (castB B hr hs (B.cup (a r₁ s₁ h1) (B.dh (b r₂' s₂ h2))))
    else A.zero
  let termDV_b : Nat → A.Carrier := fun r₁ =>
    if hc : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ < s then
      let r₂ := r - r₁
      let s₁ := n₁ - r₁
      let s₂' := s - s₁ - 1
      have h1 : r₁ + s₁ = n₁ := by omega
      have h2 : r₂ + s₂' = n₂ := by omega
      have hr : r₁ + r₂ = r := by omega
      have hs : s₁ + (s₂' + 1) = s := by omega
      signAct (n₁ + s₁ * r₂ + r₂) (castB B hr hs (B.cup (a r₁ s₁ h1) (B.dv (b r₂ s₂' h2))))
    else A.zero
  -- Step 1: Decompose RHS term 1 = abSum r termDH_a + abSum r termDV_a
  have hRHS1 : (Nat.add_right_comm n₁ 1 n₂ ▸
        totCup B (n₁ := n₁ + 1) (n₂ := n₂) (totD B p₁ n₁ a) b) r s h =
      A.add (abSum r termDH_a) (abSum r termDV_a) := by
    rw [totObj_cast_apply B (Nat.add_right_comm n₁ 1 n₂)]
    unfold totCup
    rw [← abSum_add]
    apply abSum_congr
    intro r₁ hr₁
    dsimp only [termDH_a, termDV_a]
    by_cases hc : r₁ ≤ r ∧ r₁ ≤ n₁ + 1 ∧ n₁ + 1 - r₁ ≤ s
    · rw [dif_pos hc, totD_eq, B.cup_add_left, castB_add, signAct_add]
      congr 1
      · by_cases hr1_pos : 1 ≤ r₁
        · have hyes : 1 ≤ r₁ ∧ r₁ ≤ r ∧ r₁ ≤ n₁ + 1 ∧ n₁ + 1 - r₁ ≤ s := by omega
          rw [dif_pos hr1_pos, dif_pos hyes]
          have hcast_r : ∀ (k : Nat) (hk : k = r₁) (hr_sub : r₁ - 1 + 1 = k)
              (hr_sum : k + (r - r₁) = r) (hs_sum : n₁ + 1 - r₁ + (s - (n₁ + 1 - r₁)) = s),
              castB B hr_sum hs_sum
                (B.cup (castB B hr_sub rfl (B.dh (a (r₁ - 1) (n₁ + 1 - r₁) (by omega))))
                  (b (r - r₁) (s - (n₁ + 1 - r₁)) (by omega))) =
              castB B (by omega) hs_sum
                (B.cup (B.dh (a (r₁ - 1) (n₁ + 1 - r₁) (by omega)))
                  (b (r - r₁) (s - (n₁ + 1 - r₁)) (by omega))) := by
            intro k hk hr_sub hr_sum hs_sum
            cases hr_sub; rfl
          rw [hcast_r r₁ rfl (by omega) (by omega) (by omega)]
        · have hno : ¬(1 ≤ r₁ ∧ r₁ ≤ r ∧ r₁ ≤ n₁ + 1 ∧ n₁ + 1 - r₁ ≤ s) := by omega
          rw [dif_neg hr1_pos, dif_neg hno, B.cup_zero_left, castB_zero, signAct_zero]
      · by_cases hs1_pos : 1 ≤ n₁ + 1 - r₁
        · have hyes : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ 1 ≤ n₁ + 1 - r₁ ∧ n₁ + 1 - r₁ ≤ s := by omega
          rw [dif_pos hs1_pos, dif_pos hyes, cup_signAct_left, castB_signAct, signAct_signAct]
          have hcast_s : ∀ (k : Nat) (hk : k = n₁ + 1 - r₁) (hs_sub : n₁ - r₁ + 1 = k)
              (hr_sum : r₁ + (r - r₁) = r) (hs_sum : k + (s - (n₁ + 1 - r₁)) = s)
              (h1 : r₁ + (n₁ + 1 - r₁ - 1) = n₁) (h2 : r - r₁ + (s - (n₁ + 1 - r₁)) = n₂),
              signAct ((n₁ + 1 - r₁) * (r - r₁) + r₁)
                (castB B hr_sum hs_sum
                  (B.cup (castB B rfl (by omega : n₁ + 1 - r₁ - 1 + 1 = k)
                      (B.dv (a r₁ (n₁ + 1 - r₁ - 1) h1)))
                    (b (r - r₁) (s - (n₁ + 1 - r₁)) h2))) =
              signAct ((n₁ - r₁ + 1) * (r - r₁) + r₁)
                (castB B hr_sum (by omega)
                  (B.cup (B.dv (a r₁ (n₁ - r₁) (by omega)))
                    (b (r - r₁) (s - (n₁ - r₁ + 1)) (by omega)))) := by
            intro k hk hs_sub hr_sum hs_sum h1 h2
            have heq_sub : n₁ + 1 - r₁ - 1 = n₁ - r₁ := by omega
            have heq_k : n₁ + 1 - r₁ = n₁ - r₁ + 1 := by omega
            have hgen : ∀ (k1 k2 : Nat) (ek1 : k1 = n₁ - r₁) (ek2 : k2 = n₁ - r₁ + 1)
                (hs_sub' : k1 + 1 = k2) (hr_sum' : r₁ + (r - r₁) = r)
                (hs_sum' : k2 + (s - k2) = s) (h1' : r₁ + k1 = n₁) (h2' : r - r₁ + (s - k2) = n₂),
                signAct (k2 * (r - r₁) + r₁)
                  (castB B hr_sum' hs_sum'
                    (B.cup (castB B rfl hs_sub' (B.dv (a r₁ k1 h1')))
                      (b (r - r₁) (s - k2) h2'))) =
                signAct ((n₁ - r₁ + 1) * (r - r₁) + r₁)
                  (castB B hr_sum' (by omega)
                    (B.cup (B.dv (a r₁ (n₁ - r₁) (by omega)))
                      (b (r - r₁) (s - (n₁ - r₁ + 1)) (by omega)))) := by
              intro k1 k2 ek1 ek2 hs_sub' hr_sum' hs_sum' h1' h2'
              subst ek1; subst ek2; rfl
            subst hk
            exact hgen (n₁ + 1 - r₁ - 1) (n₁ + 1 - r₁) heq_sub heq_k (by omega) hr_sum hs_sum h1 h2
          exact hcast_s (n₁ + 1 - r₁) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
        · have hno : ¬(r₁ ≤ r ∧ r₁ ≤ n₁ ∧ 1 ≤ n₁ + 1 - r₁ ∧ n₁ + 1 - r₁ ≤ s) := by omega
          rw [dif_neg hs1_pos, dif_neg hno, B.cup_zero_left, castB_zero, signAct_zero]
    · rw [dif_neg hc]
      have hno1 : ¬(1 ≤ r₁ ∧ r₁ ≤ r ∧ r₁ ≤ n₁ + 1 ∧ n₁ + 1 - r₁ ≤ s) := by omega
      have hno2 : ¬(r₁ ≤ r ∧ r₁ ≤ n₁ ∧ 1 ≤ n₁ + 1 - r₁ ∧ n₁ + 1 - r₁ ≤ s) := by omega
      rw [dif_neg hno1, dif_neg hno2, A.add_zero]
  -- Step 2: Decompose RHS term 2 = abSum r termDH_b + abSum r termDV_b
  have hRHS2 : signAct (A := totAbGrp B (p₁ + p₂) (n₁ + n₂ + 1)) n₁
        (totCup B (n₁ := n₁) (n₂ := n₂ + 1) a (totD B p₂ n₂ b)) r s h =
      A.add (abSum r termDH_b) (abSum r termDV_b) := by
    rw [totAbGrp_signAct_apply]
    unfold totCup
    rw [abSum_signAct, ← abSum_add]
    apply abSum_congr
    intro r₁ hr₁
    dsimp only [termDH_b, termDV_b]
    by_cases hc : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s
    · rw [dif_pos hc, totD_eq, B.cup_add_right, castB_add, signAct_add, signAct_add]
      congr 1
      · by_cases hr2 : 1 ≤ r - r₁
        · have hyes : r₁ < r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s := by omega
          rw [dif_pos hr2, dif_pos hyes, signAct_signAct]
          have hcast_r : ∀ (k : Nat) (hk : k = r - r₁) (hr_sub : r - r₁ - 1 + 1 = k)
              (hr_sum : r₁ + k = r) (hs_sum : n₁ - r₁ + (s - (n₁ - r₁)) = s),
              castB B hr_sum hs_sum
                (B.cup (a r₁ (n₁ - r₁) (by omega))
                  (castB B hr_sub rfl (B.dh (b (r - r₁ - 1) (s - (n₁ - r₁)) (by omega))))) =
              castB B (by omega) hs_sum
                (B.cup (a r₁ (n₁ - r₁) (by omega))
                  (B.dh (b (r - r₁ - 1) (s - (n₁ - r₁)) (by omega)))) := by
            intro k hk hr_sub hr_sum hs_sum
            cases hr_sub; rfl
          rw [hcast_r (r - r₁) rfl (by omega) (by omega) (by omega)]
          have heq : r - r₁ = r - r₁ - 1 + 1 := by omega
          apply signAct_mod2
          exact congrArg (fun k => (n₁ + (n₁ - r₁) * k) % 2) heq
        · have hno : ¬(r₁ < r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s) := by omega
          rw [dif_neg hr2, dif_neg hno, B.cup_zero_right, castB_zero, signAct_zero, signAct_zero]
      · by_cases hs2 : 1 ≤ s - (n₁ - r₁)
        · have hyes : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ < s := by omega
          rw [dif_pos hs2, dif_pos hyes, cup_signAct_right, castB_signAct, signAct_signAct, signAct_signAct]
          have hcast_s : ∀ (k : Nat) (hk : k = s - (n₁ - r₁)) (hs_sub : s - (n₁ - r₁) - 1 + 1 = k)
              (hr_sum : r₁ + (r - r₁) = r) (hs_sum : n₁ - r₁ + k = s),
              castB B hr_sum hs_sum
                (B.cup (a r₁ (n₁ - r₁) (by omega))
                  (castB B rfl hs_sub (B.dv (b (r - r₁) (s - (n₁ - r₁) - 1) (by omega))))) =
              castB B hr_sum (by omega)
                (B.cup (a r₁ (n₁ - r₁) (by omega))
                  (B.dv (b (r - r₁) (s - (n₁ - r₁) - 1) (by omega)))) := by
            intro k hk hs_sub hr_sum hs_sum
            cases hs_sub; rfl
          rw [hcast_s (s - (n₁ - r₁)) rfl (by omega) (by omega) (by omega)]
        · have hno : ¬(r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ < s) := by omega
          rw [dif_neg hs2, dif_neg hno, B.cup_zero_right, castB_zero, signAct_zero, signAct_zero]
    · rw [dif_neg hc, signAct_zero]
      have hno1 : ¬(r₁ < r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s) := by omega
      have hno2 : ¬(r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ < s) := by omega
      rw [dif_neg hno1, dif_neg hno2, A.add_zero]
  -- Step 3 & 4: Rewrite RHS into four sums, then match horizontal and vertical parts
  change totD B (p₁ + p₂) (n₁ + n₂) (totCup B a b) r s h =
    A.add ((Nat.add_right_comm n₁ 1 n₂ ▸ totCup B (totD B p₁ n₁ a) b) r s h)
      (signAct (A := totAbGrp B (p₁ + p₂) (n₁ + n₂ + 1)) n₁
        (totCup B (n₁ := n₁) (n₂ := n₂ + 1) a (totD B p₂ n₂ b)) r s h)
  rw [hRHS1, hRHS2, ab_add_four]
  unfold totD
  dsimp only
  congr 1
  · cases r with
    | zero =>
      have hz1 : abSum (A := B.obj (p₁ + p₂) 0 s) 0 termDH_a = (B.obj (p₁ + p₂) 0 s).zero := by
        show termDH_a 0 = (B.obj (p₁ + p₂) 0 s).zero
        have hno : ¬(1 ≤ 0 ∧ 0 ≤ 0 ∧ 0 ≤ n₁ + 1 ∧ n₁ + 1 - 0 ≤ s) := by omega
        exact dif_neg hno
      have hz2 : abSum (A := B.obj (p₁ + p₂) 0 s) 0 termDH_b = (B.obj (p₁ + p₂) 0 s).zero := by
        show termDH_b 0 = (B.obj (p₁ + p₂) 0 s).zero
        have hno : ¬(0 < 0 ∧ 0 ≤ n₁ ∧ n₁ - 0 ≤ s) := by omega
        exact dif_neg hno
      rw [hz1, hz2, (B.obj (p₁ + p₂) 0 s).add_zero]
    | succ r' =>
      dsimp only
      have hA_shift : abSum (r' + 1) termDH_a = abSum r' (fun r₁ => termDH_a (r₁ + 1)) := by
        rw [abSum_shift]
        have hz0 : termDH_a 0 = A.zero := by
          have hno : ¬(1 ≤ 0 ∧ 0 ≤ r' + 1 ∧ 0 ≤ n₁ + 1 ∧ n₁ + 1 - 0 ≤ s) := by omega
          exact dif_neg hno
        rw [hz0, A.zero_add]
      have hB_trunc : abSum (r' + 1) termDH_b = abSum r' termDH_b := by
        show A.add (abSum r' termDH_b) (termDH_b (r' + 1)) = abSum r' termDH_b
        have hzl : termDH_b (r' + 1) = A.zero := by
          have hno : ¬(r' + 1 < r' + 1 ∧ r' + 1 ≤ n₁ ∧ n₁ - (r' + 1) ≤ s) := by omega
          exact dif_neg hno
        rw [hzl, A.add_zero]
      rw [hA_shift, hB_trunc, ← abSum_add]
      unfold totCup
      rw [dh_abSum]
      apply abSum_congr
      intro r₁ hr₁
      dsimp only [termDH_a, termDH_b]
      by_cases hc : r₁ ≤ r' ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s
      · rw [dif_pos hc]
        rw [dh_signAct, dh_castB, B.dh_cup, castB_add, signAct_add]
        have hyesA : 1 ≤ r₁ + 1 ∧ r₁ + 1 ≤ r' + 1 ∧ r₁ + 1 ≤ n₁ + 1 ∧ n₁ + 1 - (r₁ + 1) ≤ s := by omega
        have hyesB : r₁ < r' + 1 ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s := by omega
        rw [dif_pos hyesA, dif_pos hyesB]
        congr 1
        · have hcast : ∀ (r₂ s₁ s₂ : Nat) (hr2 : r₂ = r' - r₁) (hs1 : s₁ = n₁ - r₁)
              (hs2 : s₂ = s - (n₁ - r₁))
              (h1 : r₁ + s₁ = n₁) (h2 : r₂ + s₂ = n₂)
              (hr1 : r₁ + (r' - r₁) = r') (hr_rhs : r₁ + 1 + r₂ = r' + 1)
              (hs_lhs : n₁ - r₁ + (s - (n₁ - r₁)) = s) (hs_rhs : s₁ + s₂ = s),
              signAct ((n₁ - r₁) * (r' - r₁))
                (castB B (congrArg (· + 1) hr1) hs_lhs
                  (Nat.add_right_comm r₁ 1 (r' - r₁) ▸
                    B.cup (B.dh (a r₁ (n₁ - r₁) (by omega))) (b (r' - r₁) (s - (n₁ - r₁)) (by omega)))) =
              signAct (s₁ * r₂)
                (castB B hr_rhs hs_rhs (B.cup (B.dh (a r₁ s₁ h1)) (b r₂ s₂ h2))) := by
            intro r₂ s₁ s₂ hr2 hs1 hs2 h1 h2 hr1 hr_rhs hs_lhs hs_rhs
            subst hr2; subst hs1; subst hs2
            congr 1
            have htrans : ∀ (u : (B.obj (p₁ + p₂) (r₁ + 1 + (r' - r₁)) (n₁ - r₁ + (s - (n₁ - r₁)))).Carrier),
                castB B (congrArg (· + 1) hr1) hs_lhs (Nat.add_right_comm r₁ 1 (r' - r₁) ▸ u) =
                  castB B hr_rhs hs_rhs u := by
              intro u
              have : Nat.add_right_comm r₁ 1 (r' - r₁) ▸ u =
                  castB B (Nat.add_right_comm r₁ 1 (r' - r₁)) rfl u := rfl
              rw [this, castB_castB]
            exact htrans _
          exact hcast (r' + 1 - (r₁ + 1)) (n₁ + 1 - (r₁ + 1)) (s - (n₁ + 1 - (r₁ + 1)))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [castB_signAct, signAct_signAct]
          have hcast2 : ∀ (k : Nat) (hk : k = r' - r₁) (h2 : k + (s - (n₁ - r₁)) = n₂)
              (hr_rhs : r₁ + (k + 1) = r' + 1) (hs_sum : n₁ - r₁ + (s - (n₁ - r₁)) = s),
              castB B hr_rhs hs_sum (B.cup (a r₁ (n₁ - r₁) (by omega)) (B.dh (b k (s - (n₁ - r₁)) h2))) =
                castB B (by omega) hs_sum (B.cup (a r₁ (n₁ - r₁) (by omega)) (B.dh (b (r' - r₁) (s - (n₁ - r₁)) (by omega)))) := by
            intro k hk h2 hr_rhs hs_sum
            subst hk; rfl
          rw [hcast2 (r' + 1 - r₁ - 1) (by omega) (by omega) (by omega) (by omega)]
          apply signAct_mod2
          have hsub1 : r' + 1 - r₁ - 1 = r' - r₁ := by omega
          have hpar : (n₁ + (n₁ - r₁) * (r' - r₁ + 1)) % 2 =
              ((n₁ - r₁) * (r' - r₁) + r₁) % 2 := by
            have heq : n₁ + (n₁ - r₁) * (r' - r₁ + 1) =
                2 * (n₁ - r₁) + ((n₁ - r₁) * (r' - r₁) + r₁) := by
              have hmul : (n₁ - r₁) * (r' - r₁ + 1) = (n₁ - r₁) * (r' - r₁) + (n₁ - r₁) :=
                Nat.mul_succ (n₁ - r₁) (r' - r₁)
              omega
            omega
          exact hpar.symm.trans (congrArg (fun k => (n₁ + (n₁ - r₁) * (k + 1)) % 2) hsub1.symm)
      · rw [dif_neg hc, B.dh_zero]
        have hnoA : ¬(1 ≤ r₁ + 1 ∧ r₁ + 1 ≤ r' + 1 ∧ r₁ + 1 ≤ n₁ + 1 ∧ n₁ + 1 - (r₁ + 1) ≤ s) := by omega
        have hnoB : ¬(r₁ < r' + 1 ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s) := by omega
        rw [dif_neg hnoA, dif_neg hnoB, A.add_zero]
  · cases s with
    | zero =>
      have hz1 : abSum (A := B.obj (p₁ + p₂) r 0) r termDV_a = (B.obj (p₁ + p₂) r 0).zero := by
        apply abSum_zero
        intro r₁ _
        have hno : ¬(r₁ ≤ r ∧ r₁ ≤ n₁ ∧ 1 ≤ n₁ + 1 - r₁ ∧ n₁ + 1 - r₁ ≤ 0) := by omega
        exact dif_neg hno
      have hz2 : abSum (A := B.obj (p₁ + p₂) r 0) r termDV_b = (B.obj (p₁ + p₂) r 0).zero := by
        apply abSum_zero
        intro r₁ _
        have hno : ¬(r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ < 0) := by omega
        exact dif_neg hno
      rw [hz1, hz2, (B.obj (p₁ + p₂) r 0).add_zero]
    | succ s' =>
      dsimp only
      unfold totCup
      rw [dv_abSum, abSum_signAct, ← abSum_add]
      apply abSum_congr
      intro r₁ hr₁
      dsimp only [termDV_a, termDV_b]
      by_cases hc : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s'
      · rw [dif_pos hc]
        rw [dv_signAct, dv_castB, B.dv_cup, castB_add, signAct_add, signAct_add]
        have hyesA : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ 1 ≤ n₁ + 1 - r₁ ∧ n₁ + 1 - r₁ ≤ s' + 1 := by omega
        have hyesB : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ < s' + 1 := by omega
        rw [dif_pos hyesA, dif_pos hyesB]
        congr 1
        · rw [signAct_signAct]
          have hcast : ∀ (s₂ : Nat) (hs2_eq : s₂ = s' - (n₁ - r₁))
              (h2 : (r - r₁) + s₂ = n₂)
              (hr1 : r₁ + (r - r₁) = r) (hs1 : n₁ - r₁ + (s' - (n₁ - r₁)) = s')
              (hs_rhs : (n₁ - r₁ + 1) + s₂ = s' + 1),
              castB B hr1 (congrArg (· + 1) hs1)
                (Nat.add_right_comm (n₁ - r₁) 1 (s' - (n₁ - r₁)) ▸
                  B.cup (B.dv (a r₁ (n₁ - r₁) (by omega))) (b (r - r₁) (s' - (n₁ - r₁)) (by omega))) =
              castB B hr1 hs_rhs
                (B.cup (B.dv (a r₁ (n₁ - r₁) (by omega))) (b (r - r₁) s₂ h2)) := by
            intro s₂ hs2_eq h2 hr1 hs1 hs_rhs
            subst hs2_eq
            have htrans : ∀ (u : (B.obj (p₁ + p₂) (r₁ + (r - r₁)) (n₁ - r₁ + 1 + (s' - (n₁ - r₁)))).Carrier),
                castB B hr1 (congrArg (· + 1) hs1) (Nat.add_right_comm (n₁ - r₁) 1 (s' - (n₁ - r₁)) ▸ u) =
                  castB B hr1 hs_rhs u := by
              intro u
              have : Nat.add_right_comm (n₁ - r₁) 1 (s' - (n₁ - r₁)) ▸ u =
                  castB B rfl (Nat.add_right_comm (n₁ - r₁) 1 (s' - (n₁ - r₁))) u := rfl
              rw [this, castB_castB]
            exact htrans _
          rw [hcast (s' + 1 - (n₁ - r₁ + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)]
          apply signAct_mod2
          have hmul : (n₁ - r₁ + 1) * (r - r₁) = (n₁ - r₁) * (r - r₁) + (r - r₁) :=
            Nat.succ_mul (n₁ - r₁) (r - r₁)
          omega
        · rw [castB_signAct, signAct_signAct, signAct_signAct]
          have hcast2 : ∀ (k : Nat) (hk : k = s' - (n₁ - r₁)) (h2 : (r - r₁) + k = n₂)
              (hr_sum : r₁ + (r - r₁) = r) (hs_rhs : n₁ - r₁ + (k + 1) = s' + 1),
              castB B hr_sum hs_rhs (B.cup (a r₁ (n₁ - r₁) (by omega)) (B.dv (b (r - r₁) k h2))) =
                castB B hr_sum (by omega) (B.cup (a r₁ (n₁ - r₁) (by omega)) (B.dv (b (r - r₁) (s' - (n₁ - r₁)) (by omega)))) := by
            intro k hk h2 hr_sum hs_rhs
            subst hk; rfl
          rw [hcast2 (s' + 1 - (n₁ - r₁) - 1) (by omega) (by omega) (by omega) (by omega)]
          apply signAct_mod2
          omega
      · rw [dif_neg hc, B.dv_zero, signAct_zero]
        have hnoA : ¬(r₁ ≤ r ∧ r₁ ≤ n₁ ∧ 1 ≤ n₁ + 1 - r₁ ∧ n₁ + 1 - r₁ ≤ s' + 1) := by omega
        have hnoB : ¬(r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ < s' + 1) := by omega
        rw [dif_neg hnoA, dif_neg hnoB, A.add_zero]

private theorem cechIncl_comm_d (B : BigradedDGA.{u}) (p n : Nat) (x : CechEdgeObj B p n) :
    cechInclFn B p (n + 1) ((cechEdgeComplex B p).d n x) =
      totD B p n (cechInclFn B p n x) := by
  funext r s h
  unfold cechInclFn totD
  cases s with
  | zero =>
    have hnr : n + 1 = r := by omega
    rw [dif_pos rfl]
    cases r with
    | zero => omega
    | succ r' =>
      dsimp only
      rw [(B.obj p (r' + 1) 0).add_zero, dif_pos rfl, dh_castB]
      rfl
  | succ s' =>
    rw [dif_neg (Nat.succ_ne_zero s')]
    cases s' with
    | zero =>
      cases r with
      | zero =>
        dsimp only
        rw [(B.obj p 0 1).zero_add, dif_pos rfl, dv_castB, x.property, castB_zero, signAct_zero]
      | succ r' =>
        dsimp only
        rw [dif_neg (Nat.succ_ne_zero 0), B.dh_zero, (B.obj p (r' + 1) 1).zero_add,
            dif_pos rfl, dv_castB, x.property, castB_zero, signAct_zero]
    | succ s'' =>
      cases r with
      | zero =>
        dsimp only
        rw [dif_neg (Nat.succ_ne_zero s''), B.dv_zero, signAct_zero, (B.obj p 0 (s'' + 2)).add_zero]
      | succ r' =>
        dsimp only
        rw [dif_neg (Nat.succ_ne_zero (s'' + 1)), B.dh_zero,
            dif_neg (Nat.succ_ne_zero s''), B.dv_zero, signAct_zero,
            (B.obj p (r' + 1) (s'' + 2)).add_zero]

private theorem cechIncl_cup (B : BigradedDGA.{u}) (p₁ p₂ q₁ q₂ : Nat)
    (a : CechEdgeObj B p₁ q₁) (b : CechEdgeObj B p₂ q₂) :
    cechInclFn B (p₁ + p₂) (q₁ + q₂) ((cechEdgePairing B p₁ p₂).cup a b) =
      totCup B (cechInclFn B p₁ q₁ a) (cechInclFn B p₂ q₂ b) := by
  funext r s h
  unfold cechInclFn totCup
  cases s with
  | zero =>
    have hq : q₁ + q₂ = r := by omega
    rw [dif_pos rfl]
    symm
    have hle : q₁ ≤ r := by omega
    rw [abSum_single r q₁ hle]
    · have hc : q₁ ≤ r ∧ q₁ ≤ q₁ ∧ q₁ - q₁ ≤ 0 := by omega
      rw [dif_pos hc]
      dsimp only
      have hs1 : q₁ - q₁ = 0 := by omega
      have hs2 : 0 - (q₁ - q₁) = 0 := by omega
      rw [dif_pos hs1, dif_pos hs2]
      have hcup_cast : ∀ (r₁ r₂ s₁ s₂ : Nat) (hr₁ : q₁ = r₁) (hs₁ : 0 = s₁)
          (hr₂ : q₂ = r₂) (hs₂ : 0 = s₂) (hr : r₁ + r₂ = r) (hs : s₁ + s₂ = 0)
          (hr_out : q₁ + q₂ = r) (hs_out : 0 = 0),
          signAct (s₁ * r₂) (castB B hr hs (B.cup (castB B hr₁ hs₁ a.val) (castB B hr₂ hs₂ b.val))) =
            castB B hr_out hs_out ((cechEdgePairing B p₁ p₂).cup a b).val := by
        intro r₁ r₂ s₁ s₂ hr₁ hs₁ hr₂ hs₂ hr hs hr_out hs_out
        cases hr₁; cases hs₁; cases hr₂; cases hs₂; rw [Nat.zero_mul]; rfl
      exact hcup_cast q₁ (r - q₁) (q₁ - q₁) (0 - (q₁ - q₁))
        rfl hs1.symm (by omega) hs2.symm (by omega) (by omega) hq rfl
    · intro r₁ hr₁ hne
      by_cases hc : r₁ ≤ r ∧ r₁ ≤ q₁ ∧ q₁ - r₁ ≤ 0
      · omega
      · exact dif_neg hc
  | succ s' =>
    rw [dif_neg (Nat.succ_ne_zero s')]
    symm
    apply abSum_zero
    intro r₁ _
    by_cases hc : r₁ ≤ r ∧ r₁ ≤ q₁ ∧ q₁ - r₁ ≤ s' + 1
    · rw [dif_pos hc]
      dsimp only
      by_cases h1 : q₁ - r₁ = 0
      · have h2 : s' + 1 - (q₁ - r₁) ≠ 0 := by omega
        rw [dif_neg h2, B.cup_zero_right, castB_zero, signAct_zero]
      · rw [dif_neg h1, B.cup_zero_left, castB_zero, signAct_zero]
    · exact dif_neg hc

private theorem dolbIncl_comm_d (B : BigradedDGA.{u}) (p n : Nat) (x : DolbEdgeObj B p n) :
    dolbInclFn B p (n + 1) ((dolbEdgeComplex B p).d n x) =
      totD B p n (dolbInclFn B p n x) := by
  funext r s h
  unfold dolbInclFn totD
  cases r with
  | zero =>
    have hns : n + 1 = s := by omega
    rw [dif_pos rfl]
    cases s with
    | zero => omega
    | succ s' =>
      dsimp only
      rw [(B.obj p 0 (s' + 1)).zero_add, dif_pos rfl, dv_castB]
      rfl
  | succ r' =>
    rw [dif_neg (Nat.succ_ne_zero r')]
    cases r' with
    | zero =>
      cases s with
      | zero =>
        dsimp only
        rw [(B.obj p 1 0).add_zero, dif_pos rfl, dh_castB, x.property, castB_zero]
      | succ s' =>
        dsimp only
        rw [dif_pos rfl, dh_castB, x.property, castB_zero, (B.obj p 1 (s' + 1)).zero_add,
            dif_neg (Nat.succ_ne_zero 0), B.dv_zero, signAct_zero]
    | succ r'' =>
      cases s with
      | zero =>
        dsimp only
        rw [dif_neg (Nat.succ_ne_zero r''), B.dh_zero, (B.obj p (r'' + 2) 0).add_zero]
      | succ s' =>
        dsimp only
        rw [dif_neg (Nat.succ_ne_zero r''), B.dh_zero,
            dif_neg (Nat.succ_ne_zero (r'' + 1)), B.dv_zero, signAct_zero,
            (B.obj p (r'' + 2) (s' + 1)).add_zero]

private theorem dolbIncl_cup (B : BigradedDGA.{u}) (p₁ p₂ q₁ q₂ : Nat)
    (a : DolbEdgeObj B p₁ q₁) (b : DolbEdgeObj B p₂ q₂) :
    dolbInclFn B (p₁ + p₂) (q₁ + q₂) ((dolbEdgePairing B p₁ p₂).cup a b) =
      totCup B (dolbInclFn B p₁ q₁ a) (dolbInclFn B p₂ q₂ b) := by
  funext r s h
  unfold dolbInclFn totCup
  cases r with
  | zero =>
    have hq : q₁ + q₂ = s := by omega
    rw [dif_pos rfl]
    symm
    show (if hc : 0 ≤ 0 ∧ 0 ≤ q₁ ∧ q₁ - 0 ≤ s then _ else _) = _
    have hc : 0 ≤ 0 ∧ 0 ≤ q₁ ∧ q₁ - 0 ≤ s := by omega
    rw [dif_pos hc]
    dsimp only
    rw [dif_pos rfl, dif_pos rfl]
    have hcup_cast : ∀ (s₁ s₂ : Nat) (hs₁ : q₁ = s₁) (hs₂ : q₂ = s₂)
        (hs : s₁ + s₂ = s),
        castB B rfl hs (B.cup (castB B rfl hs₁ a.val) (castB B rfl hs₂ b.val)) =
          castB B rfl hq (B.cup a.val b.val) := by
      intro s₁ s₂ hs₁ hs₂ hs
      cases hs₁; cases hs₂; rfl
    exact hcup_cast (q₁ - 0) (s - (q₁ - 0)) (by omega) (by omega) (by omega)
  | succ r' =>
    rw [dif_neg (Nat.succ_ne_zero r')]
    symm
    apply abSum_zero
    intro r₁ _
    by_cases hc : r₁ ≤ r' + 1 ∧ r₁ ≤ q₁ ∧ q₁ - r₁ ≤ s
    · rw [dif_pos hc]
      dsimp only
      cases r₁ with
      | zero =>
        have h2 : r' + 1 - 0 ≠ 0 := by omega
        rw [dif_neg h2, B.cup_zero_right, castB_zero, signAct_zero]
      | succ r₁' =>
        rw [dif_neg (Nat.succ_ne_zero r₁'), B.cup_zero_left, castB_zero, signAct_zero]
    · exact dif_neg hc

end OMA.P_mo_345056

/-- Complete constructive proof of MO 345056 (zero `Classical.choice`). -/
theorem OMA.solution : type_of% @OMA.S_mo_345056.main := by
  refine ⟨?_, ?_⟩
  · intro A B C μ
    refine ⟨OMA.P_mo_345056.cohomCup μ, ?_, ?_⟩
    · intro q₁ q₂ a b
      exact ⟨OMA.P_mo_345056.cocycle_cup_proof μ a b, rfl⟩
    · intro A' B' C' μ' cupH' hcupH' f g h hinter q₁ q₂ α β
      induction α using Quot.ind with | _ a =>
      induction β using Quot.ind with | _ b =>
      rcases hcupH' (cocycleMap f q₁ a) (cocycleMap g q₂ b) with ⟨hc', hEq'⟩
      show cohomMk (cocycleMap h (q₁ + q₂) (OMA.P_mo_345056.cocycleCup μ a b)) =
        cupH' (cohomMk (cocycleMap f q₁ a)) (cohomMk (cocycleMap g q₂ b))
      rw [hEq']
      apply congrArg cohomMk
      apply Subtype.ext
      exact hinter a.val b.val
  · intro B
    exact ⟨OMA.P_mo_345056.totD_add B,
           OMA.P_mo_345056.totD_zero B,
           OMA.P_mo_345056.totD_neg B,
           OMA.P_mo_345056.totD_sq B,
           OMA.P_mo_345056.totCup_leibniz B,
           OMA.P_mo_345056.cechIncl_comm_d B,
           OMA.P_mo_345056.cechIncl_cup B,
           OMA.P_mo_345056.dolbIncl_comm_d B,
           OMA.P_mo_345056.dolbIncl_cup B⟩
