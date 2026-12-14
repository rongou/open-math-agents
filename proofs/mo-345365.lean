import OMAStatements.S_mo_345365

/-!
# Proof of MathOverflow 345365: Fiber of normalisation morphism

We prove `OMA.S_mo_345365.main`, showing that although normalization commutes with
passage to the completion of the strict Henselization `O^{sh,hat}_{X,x}`, the bijection
with `eta^{-1}(x)` fails whenever a point of `eta^{-1}(x)` has a nontrivial separable
residue field extension.
-/

namespace OMA_mo_345365

/-! ## Section 1: Generic Finite-Sum Helpers -/

private def sumL {α : Type} (zeroL : α) (addL : α → α → α) :
    Nat → (Nat → α) → α := fun n f =>
  Nat.rec zeroL (fun k acc => addL acc (f k)) n

private theorem sumL_zero {α : Type} (zeroL : α) (addL : α → α → α) (f : Nat → α) :
    sumL zeroL addL 0 f = zeroL := rfl

private theorem sumL_succ {α : Type} (zeroL : α) (addL : α → α → α) (n : Nat) (f : Nat → α) :
    sumL zeroL addL (n + 1) f = addL (sumL zeroL addL n f) (f n) := rfl

private theorem sumL_congr {α : Type} (zeroL : α) (addL : α → α → α)
    (n : Nat) (f g : Nat → α) (h : ∀ k, k < n → f k = g k) :
    sumL zeroL addL n f = sumL zeroL addL n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumL_succ, sumL_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h n (Nat.lt_succ_self n)]

private theorem sumL_const_zero {α : Type} (zeroL : α) (addL : α → α → α)
    (hadd_zero : ∀ x, addL x zeroL = x) (n : Nat) :
    sumL zeroL addL n (fun _ => zeroL) = zeroL := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumL_succ, ih, hadd_zero]

private theorem sumL_eq_zero_of_all {α : Type} (zeroL : α) (addL : α → α → α)
    (hadd_zero : ∀ x, addL x zeroL = x) (n : Nat) (f : Nat → α)
    (hf : ∀ k, k < n → f k = zeroL) :
    sumL zeroL addL n f = zeroL := by
  rw [sumL_congr zeroL addL n f (fun _ => zeroL) hf]
  exact sumL_const_zero zeroL addL hadd_zero n

private theorem sumL_add {α : Type} (zeroL : α) (addL : α → α → α)
    (hadd_assoc : ∀ x y z, addL (addL x y) z = addL x (addL y z))
    (hadd_comm : ∀ x y, addL x y = addL y x)
    (hzero_add : ∀ x, addL zeroL x = x)
    (n : Nat) (f g : Nat → α) :
    sumL zeroL addL n (fun k => addL (f k) (g k)) =
      addL (sumL zeroL addL n f) (sumL zeroL addL n g) := by
  induction n with
  | zero => exact (hzero_add zeroL).symm
  | succ n ih =>
    rw [sumL_succ, sumL_succ, sumL_succ, ih]
    have h4 : ∀ a b c d, addL (addL a b) (addL c d) = addL (addL a c) (addL b d) := by
      intro a b c d
      rw [hadd_assoc, ← hadd_assoc b c d, hadd_comm b c, hadd_assoc c b d, ← hadd_assoc]
    exact h4 _ _ _ _

private theorem sumL_mul_left {α : Type} (zeroL : α) (addL mulL : α → α → α)
    (hmul_zero : ∀ x, mulL x zeroL = zeroL)
    (hmul_add : ∀ x y z, mulL x (addL y z) = addL (mulL x y) (mulL x z))
    (c : α) (n : Nat) (f : Nat → α) :
    mulL c (sumL zeroL addL n f) = sumL zeroL addL n (fun k => mulL c (f k)) := by
  induction n with
  | zero => exact hmul_zero c
  | succ n ih => rw [sumL_succ, sumL_succ, hmul_add, ih]

private theorem sumL_mul_right {α : Type} (zeroL : α) (addL mulL : α → α → α)
    (hzero_mul : ∀ x, mulL zeroL x = zeroL)
    (hadd_mul : ∀ x y z, mulL (addL x y) z = addL (mulL x z) (mulL y z))
    (c : α) (n : Nat) (f : Nat → α) :
    mulL (sumL zeroL addL n f) c = sumL zeroL addL n (fun k => mulL (f k) c) := by
  induction n with
  | zero => exact hzero_mul c
  | succ n ih => rw [sumL_succ, sumL_succ, hadd_mul, ih]

private theorem sumL_split_zero {α : Type} (zeroL : α) (addL : α → α → α)
    (hadd_assoc : ∀ x y z, addL (addL x y) z = addL x (addL y z))
    (hzero_add : ∀ x, addL zeroL x = x)
    (hadd_zero : ∀ x, addL x zeroL = x)
    (n : Nat) (f : Nat → α) :
    sumL zeroL addL (n + 1) f = addL (f 0) (sumL zeroL addL n (fun k => f (k + 1))) := by
  induction n with
  | zero => rw [sumL_succ, sumL_zero, sumL_zero, hzero_add, hadd_zero]
  | succ n ih =>
    rw [sumL_succ, ih, sumL_succ, hadd_assoc]

private theorem sumL_rev {α : Type} (zeroL : α) (addL : α → α → α)
    (hadd_assoc : ∀ x y z, addL (addL x y) z = addL x (addL y z))
    (hadd_comm : ∀ x y, addL x y = addL y x)
    (hzero_add : ∀ x, addL zeroL x = x)
    (hadd_zero : ∀ x, addL x zeroL = x)
    (n : Nat) (f : Nat → α) :
    sumL zeroL addL (n + 1) (fun k => f (n - k)) = sumL zeroL addL (n + 1) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumL_split_zero zeroL addL hadd_assoc hzero_add hadd_zero (n + 1) (fun k => f (n + 1 - k))]
    have h1 : (n + 1 - 0) = n + 1 := rfl
    rw [h1]
    have h2 : sumL zeroL addL (n + 1) (fun k => f (n + 1 - (k + 1))) =
        sumL zeroL addL (n + 1) (fun k => f (n - k)) :=
      sumL_congr zeroL addL (n + 1) _ _ (fun k _ => by simp)
    rw [h2, ih f, hadd_comm]; rfl

private theorem sumL_swap {α : Type} (zeroL : α) (addL : α → α → α)
    (hadd_assoc : ∀ x y z, addL (addL x y) z = addL x (addL y z))
    (hadd_comm : ∀ x y, addL x y = addL y x)
    (hzero_add : ∀ x, addL zeroL x = x)
    (n : Nat) (F : Nat → Nat → α) :
    sumL zeroL addL (n + 1) (fun i => sumL zeroL addL (i + 1) (fun j => F j (i - j))) =
      sumL zeroL addL (n + 1) (fun j => sumL zeroL addL (n - j + 1) (fun k => F j k)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumL_succ, ih]
    have hlast :
        sumL zeroL addL (n + 1 + 1) (fun j => F j (n + 1 - j)) =
          addL (sumL zeroL addL (n + 1) (fun j => F j (n + 1 - j))) (F (n + 1) 0) := by
      rw [sumL_succ, Nat.sub_self]
    rw [hlast, ← hadd_assoc]
    rw [← sumL_add zeroL addL hadd_assoc hadd_comm hzero_add (n + 1)
          (fun j => sumL zeroL addL (n - j + 1) (fun k => F j k))
          (fun j => F j (n + 1 - j))]
    have hcongr :
        sumL zeroL addL (n + 1) (fun j => addL (sumL zeroL addL (n - j + 1) (fun k => F j k)) (F j (n + 1 - j))) =
          sumL zeroL addL (n + 1) (fun j => sumL zeroL addL (n + 1 - j + 1) (fun k => F j k)) := by
      apply sumL_congr
      intro j hj
      have hsub : n + 1 - j = n - j + 1 := by omega
      rw [hsub]; rfl
    rw [hcongr]
    have hrhs :
        sumL zeroL addL (n + 1 + 1) (fun j => sumL zeroL addL (n + 1 - j + 1) (fun k => F j k)) =
          addL (sumL zeroL addL (n + 1) (fun j => sumL zeroL addL (n + 1 - j + 1) (fun k => F j k)))
               (F (n + 1) 0) := by
      rw [sumL_succ, Nat.sub_self]
      have h01 : sumL zeroL addL (0 + 1) (fun k => F (n + 1) k) = F (n + 1) 0 := by
        rw [sumL_succ, sumL_zero, hzero_add]
      rw [h01]
    rw [hrhs]

private theorem sumL_single {α : Type} (zeroL : α) (addL : α → α → α)
    (hzero_add : ∀ x, addL zeroL x = x)
    (hadd_zero : ∀ x, addL x zeroL = x)
    (n j : Nat) (hj : j < n) (f : Nat → α)
    (hf : ∀ k, k < n → k ≠ j → f k = zeroL) :
    sumL zeroL addL n f = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    rw [sumL_succ]
    by_cases hjn : j = n
    · subst hjn
      rw [sumL_eq_zero_of_all zeroL addL hadd_zero j f (fun k hk => hf k (Nat.lt_succ_of_lt hk) (by omega))]
      exact hzero_add (f j)
    · have hj' : j < n := by omega
      rw [ih hj' (fun k hk hkj => hf k (Nat.lt_succ_of_lt hk) hkj)]
      rw [hf n (Nat.lt_succ_self n) (fun h => hjn h.symm), hadd_zero]

/-! ## Section 2: General Counterexample Proof (Parts 1, 2, 3) -/

theorem general_parts
    (K : Type) (zero one : K) (add mul : K → K → K) (neg inv : K → K)
    (hadd_assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hadd_comm : ∀ x y, add x y = add y x)
    (hzero_add : ∀ x, add zero x = x)
    (hneg_add_cancel : ∀ x, add (neg x) x = zero)
    (hmul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hmul_comm : ∀ x y, mul x y = mul y x)
    (hone_mul : ∀ x, mul one x = x)
    (hmul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (hinv_mul : ∀ x, x ≠ zero → mul (inv x) x = one)
    (h2ne0 : add one one ≠ zero)
    (hnosq : ∀ c : K, add (mul c c) one ≠ zero) :
    let zeroL : K × K := (zero, zero)
    let oneL : K × K := (one, zero)
    let iL : K × K := (zero, one)
    let addL : K × K → K × K → K × K := fun u v => (add u.1 v.1, add u.2 v.2)
    let negL : K × K → K × K := fun u => (neg u.1, neg u.2)
    let mulL : K × K → K × K → K × K := fun u v =>
      (add (mul u.1 v.1) (neg (mul u.2 v.2)), add (mul u.1 v.2) (mul u.2 v.1))
    let sumLK : Nat → (Nat → K × K) → K × K := fun n f =>
      Nat.rec zeroL (fun k acc => addL acc (f k)) n
    let zeroPS : Nat → K × K := fun _ => zeroL
    let onePS : Nat → K × K := fun n => if n = 0 then oneL else zeroL
    let tPS : Nat → K × K := fun n => if n = 1 then oneL else zeroL
    let addPS : (Nat → K × K) → (Nat → K × K) → (Nat → K × K) := fun f g n =>
      addL (f n) (g n)
    let mulPS : (Nat → K × K) → (Nat → K × K) → (Nat → K × K) := fun f g n =>
      sumLK (n + 1) (fun k => mulL (f k) (g (n - k)))
    let isPoly : (Nat → K × K) → Prop := fun f => ∃ N : Nat, ∀ n, N ≤ n → f n = zeroL
    let inA : (Nat → K × K) → Prop := fun f => isPoly f ∧ (f 0).2 = zero
    let inM : (Nat → K × K) → Prop := fun f => isPoly f ∧ f 0 = zeroL
    let inAhat : (Nat → K × K) → Prop := fun f => (f 0).2 = zero
    let inMhat : (Nat → K × K) → Prop := fun f => f 0 = zeroL
    let zeroP : (Nat → K × K) × (Nat → K × K) := (zeroPS, zeroPS)
    let oneP : (Nat → K × K) × (Nat → K × K) := (onePS, onePS)
    let addP : ((Nat → K × K) × (Nat → K × K)) →
        ((Nat → K × K) × (Nat → K × K)) → ((Nat → K × K) × (Nat → K × K)) :=
      fun p q => (addPS p.1 q.1, addPS p.2 q.2)
    let mulP : ((Nat → K × K) × (Nat → K × K)) →
        ((Nat → K × K) × (Nat → K × K)) → ((Nat → K × K) × (Nat → K × K)) :=
      fun p q => (mulPS p.1 q.1, mulPS p.2 q.2)
    let inAsh : ((Nat → K × K) × (Nat → K × K)) → Prop := fun p => p.1 0 = p.2 0
    let inMsh : ((Nat → K × K) × (Nat → K × K)) → Prop := fun p =>
      p.1 0 = zeroL ∧ p.2 0 = zeroL
    let inM1 : ((Nat → K × K) × (Nat → K × K)) → Prop := fun p => p.1 0 = zeroL
    let inM2 : ((Nat → K × K) × (Nat → K × K)) → Prop := fun p => p.2 0 = zeroL
    ((∀ f g, isPoly f → isPoly g → mulPS f g = zeroPS → f = zeroPS ∨ g = zeroPS) ∧
     (∀ f, isPoly f → ∃ a1 a0, inA a1 ∧ inA a0 ∧
        addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS) ∧
     (inA tPS ∧ tPS ≠ zeroPS ∧ ∀ f, isPoly f → inA (mulPS tPS f)) ∧
     (∀ f, inA f → ¬ inM f → ∃ g h, inA g ∧ inM h ∧ addPS (mulPS f g) h = onePS) ∧
     (∀ P : (Nat → K × K) → Prop,
        (∀ f g, isPoly f → isPoly g → P f → P g → P (addPS f g)) →
        (∀ f g, isPoly f → isPoly g → P g → P (mulPS f g)) →
        (∀ f, inA f → (P f ↔ inM f)) →
        ∀ f, isPoly f → (P f ↔ inM f))) ∧
    ((∀ f, inAhat f → ¬ inMhat f → ∃ g, inAhat g ∧ mulPS f g = onePS) ∧
     (∀ f, ∃ a1 a0, inAhat a1 ∧ inAhat a0 ∧
        addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS) ∧
     (inAhat tPS ∧ (∀ f, mulPS tPS f = zeroPS → f = zeroPS) ∧
        ∀ f, inAhat (mulPS tPS f)) ∧
     (∀ P : (Nat → K × K) → Prop,
        (∀ f g, P f → P g → P (addPS f g)) →
        (∀ f g, P g → P (mulPS f g)) →
        (∀ f, inAhat f → (P f ↔ inMhat f)) →
        ∀ f, P f ↔ inMhat f)) ∧
    ((∃ invSplit : (K × K) × (K × K) → (K × K) × (K × K),
        let split : (K × K) × (K × K) → (K × K) × (K × K) := fun z =>
          (addL z.1 (mulL z.2 iL), addL z.1 (negL (mulL z.2 iL)))
        (∀ z, invSplit (split z) = z) ∧
        (∀ w, split (invSplit w) = w) ∧
        (∀ z1 z2,
          let mulLT : (K × K) × (K × K) → (K × K) × (K × K) → (K × K) × (K × K) :=
            fun u v => (addL (mulL u.1 v.1) (negL (mulL u.2 v.2)),
                        addL (mulL u.1 v.2) (mulL u.2 v.1))
          split (mulLT z1 z2) =
            (mulL (split z1).1 (split z2).1, mulL (split z1).2 (split z2).2))) ∧
     (∀ p, inAsh p → ¬ inMsh p → ∃ q, inAsh q ∧ mulP p q = oneP) ∧
     (∀ p, ∃ a1 a0, inAsh a1 ∧ inAsh a0 ∧
        addP (mulP p p) (addP (mulP a1 p) a0) = zeroP) ∧
     (inAsh (tPS, tPS) ∧ (∀ p, mulP (tPS, tPS) p = zeroP → p = zeroP) ∧
        ∀ p, inAsh (mulP (tPS, tPS) p)) ∧
     (∀ p, inAsh p → (inM1 p ↔ inMsh p)) ∧
     (∀ p, ¬ inM1 p → ∃ q r, inM1 r ∧ addP (mulP p q) r = oneP) ∧
     (∀ p, inAsh p → (inM2 p ↔ inMsh p)) ∧
     (∀ p, ¬ inM2 p → ∃ q r, inM2 r ∧ addP (mulP p q) r = oneP) ∧
     (∃ p, inM1 p ∧ ¬ inM2 p) ∧
     (∀ P : ((Nat → K × K) × (Nat → K × K)) → Prop,
        (∀ p q, P p → P q → P (addP p q)) →
        (∀ p q, P q → P (mulP p q)) →
        (∀ p q, P (mulP p q) → P p ∨ P q) →
        (∀ p, inAsh p → (P p ↔ inMsh p)) →
        (∀ p, P p ↔ inM1 p) ∨ (∀ p, P p ↔ inM2 p)) ∧
     (¬ ∃ φ : ((Nat → K × K) → Prop) → (((Nat → K × K) × (Nat → K × K)) → Prop),
        (∀ Q : ((Nat → K × K) × (Nat → K × K)) → Prop,
          ((∀ p, Q p ↔ inM1 p) ∨ (∀ p, Q p ↔ inM2 p)) →
          ∃ P : (Nat → K × K) → Prop,
            (∀ f, isPoly f → (P f ↔ inM f)) ∧
            (∀ f, P f → isPoly f) ∧
            (∀ p, φ P p ↔ Q p)))) := by
  intro zeroL oneL iL addL negL mulL sumLK zeroPS onePS tPS addPS mulPS isPoly
    inA inM inAhat inMhat zeroP oneP addP mulP inAsh inMsh inM1 inM2
  let negPS : (Nat → K × K) → (Nat → K × K) := fun f n => negL (f n)
  -- Basic field laws in K
  have hadd_zero : ∀ x, add x zero = x := fun x => by rw [hadd_comm, hzero_add]
  have hadd_neg_cancel : ∀ x, add x (neg x) = zero := fun x => by rw [hadd_comm, hneg_add_cancel]
  have hadd_left_comm : ∀ x y z, add x (add y z) = add y (add x z) := fun x y z => by
    rw [← hadd_assoc, hadd_comm x y, hadd_assoc]
  have hadd4 : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d) := fun a b c d => by
    rw [hadd_assoc, hadd_left_comm b c d, ← hadd_assoc]
  have hneg_unique : ∀ x y, add x y = zero → y = neg x := fun x y hxy => by
    calc y = add zero y := (hzero_add y).symm
      _ = add (add (neg x) x) y := by rw [hneg_add_cancel]
      _ = add (neg x) (add x y) := hadd_assoc _ _ _
      _ = add (neg x) zero := by rw [hxy]
      _ = neg x := hadd_zero _
  have hneg_zero : neg zero = zero := (hneg_unique zero zero (hzero_add zero)).symm
  have hneg_neg : ∀ x, neg (neg x) = x := fun x => (hneg_unique (neg x) x (hneg_add_cancel x)).symm
  have hneg_add : ∀ x y, neg (add x y) = add (neg x) (neg y) := fun x y => by
    symm
    apply hneg_unique
    rw [hadd4, hadd_neg_cancel, hadd_neg_cancel, hzero_add]
  have hadd_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z) := fun x y z => by
    rw [hmul_comm, hmul_add, hmul_comm z x, hmul_comm z y]
  have hmul_zero : ∀ x, mul x zero = zero := fun x => by
    have h : add (mul x zero) (mul x zero) = add (mul x zero) zero := by
      rw [← hmul_add, hzero_add, hadd_zero]
    calc mul x zero = add (neg (mul x zero)) (add (mul x zero) (mul x zero)) := by
            rw [← hadd_assoc, hneg_add_cancel, hzero_add]
      _ = add (neg (mul x zero)) (add (mul x zero) zero) := by rw [h]
      _ = zero := by rw [← hadd_assoc, hneg_add_cancel, hzero_add]
  have hzero_mul : ∀ x, mul zero x = zero := fun x => by rw [hmul_comm, hmul_zero]
  have hmul_neg : ∀ x y, mul x (neg y) = neg (mul x y) := fun x y => by
    apply hneg_unique
    rw [← hmul_add, hadd_neg_cancel, hmul_zero]
  have hneg_mul : ∀ x y, mul (neg x) y = neg (mul x y) := fun x y => by
    rw [hmul_comm, hmul_neg, hmul_comm]
  have hmul_one : ∀ x, mul x one = x := fun x => by rw [hmul_comm, hone_mul]
  have hmul_inv : ∀ x, x ≠ zero → mul x (inv x) = one := fun x hx => by
    rw [hmul_comm]; exact hinv_mul x hx
  have hone_ne_zero : one ≠ zero := by
    have h := hnosq zero
    rw [hmul_zero, hzero_add] at h
    exact h
  have hmul_eq_zero : ∀ x y, mul x y = zero → x = zero ∨ y = zero := by
    intro x y hxy
    by_cases hx : x = zero
    · exact Or.inl hx
    · right
      calc y = mul one y := (hone_mul y).symm
        _ = mul (mul (inv x) x) y := by rw [hinv_mul x hx]
        _ = mul (inv x) (mul x y) := hmul_assoc _ _ _
        _ = mul (inv x) zero := by rw [hxy]
        _ = zero := hmul_zero _
  have hnorm_ne_zero : ∀ a b : K, (a, b) ≠ zeroL → add (mul a a) (mul b b) ≠ zero := by
    intro a b hab hN
    by_cases hb : b = zero
    · subst hb
      rw [hmul_zero, hadd_zero] at hN
      rcases hmul_eq_zero a a hN with ha | ha
      · exact hab (by rw [ha])
      · exact hab (by rw [ha])
    · have hc : mul (mul b b) (add (mul (mul a (inv b)) (mul a (inv b))) one) =
          add (mul a a) (mul b b) := by
        rw [hmul_add, hmul_one]
        have h1 : mul (mul b b) (mul (mul a (inv b)) (mul a (inv b))) = mul a a := by
          have hba : mul b (mul a (inv b)) = a := by
            rw [hmul_comm a (inv b), ← hmul_assoc, hmul_inv b hb, hone_mul]
          calc mul (mul b b) (mul (mul a (inv b)) (mul a (inv b)))
              = mul (mul b (mul a (inv b))) (mul b (mul a (inv b))) := by
                  rw [hmul_assoc b b, ← hmul_assoc b (mul a (inv b)),
                      hmul_comm b (mul a (inv b)), hmul_assoc (mul a (inv b)) b,
                      ← hmul_assoc, hmul_comm (mul a (inv b)) b]
            _ = mul a a := by rw [hba]
        rw [h1]
      rw [hN] at hc
      rcases hmul_eq_zero (mul b b) _ hc with hbb | hsq
      · rcases hmul_eq_zero b b hbb with h | h <;> exact hb h
      · exact hnosq (mul a (inv b)) hsq
  -- Field laws in L = K x K
  have haddL_assoc : ∀ u v w, addL (addL u v) w = addL u (addL v w) := fun u v w =>
    Prod.ext (hadd_assoc u.1 v.1 w.1) (hadd_assoc u.2 v.2 w.2)
  have haddL_comm : ∀ u v, addL u v = addL v u := fun u v =>
    Prod.ext (hadd_comm u.1 v.1) (hadd_comm u.2 v.2)
  have hzeroL_add : ∀ u, addL zeroL u = u := fun u =>
    Prod.ext (hzero_add u.1) (hzero_add u.2)
  have haddL_zero : ∀ u, addL u zeroL = u := fun u =>
    Prod.ext (hadd_zero u.1) (hadd_zero u.2)
  have hnegL_add_cancel : ∀ u, addL (negL u) u = zeroL := fun u =>
    Prod.ext (hneg_add_cancel u.1) (hneg_add_cancel u.2)
  have haddL_neg_cancel : ∀ u, addL u (negL u) = zeroL := fun u =>
    Prod.ext (hadd_neg_cancel u.1) (hadd_neg_cancel u.2)
  have hnegL_add : ∀ u v, negL (addL u v) = addL (negL u) (negL v) := fun u v =>
    Prod.ext (hneg_add u.1 v.1) (hneg_add u.2 v.2)
  have hmulL_comm : ∀ u v, mulL u v = mulL v u := fun u v =>
    Prod.ext (by dsimp only [mulL]; rw [hmul_comm u.1 v.1, hmul_comm u.2 v.2])
             (by dsimp only [mulL]; rw [hadd_comm, hmul_comm u.2 v.1, hmul_comm u.1 v.2])
  have hmulL_assoc : ∀ u v w, mulL (mulL u v) w = mulL u (mulL v w) := fun u v w => by
    apply Prod.ext
    · dsimp only [mulL]
      rw [hadd_mul, hneg_mul, hadd_mul, hneg_add, hmul_add, hmul_neg, hmul_add, hneg_add,
          hmul_assoc, hmul_assoc, hmul_assoc, hmul_assoc,
          hadd_assoc, hadd_assoc,
          hadd_left_comm (neg (mul u.2 (mul v.2 w.1)))
            (neg (mul u.1 (mul v.2 w.2))) (neg (mul u.2 (mul v.1 w.2))),
          hadd_comm (neg (mul u.2 (mul v.2 w.1))) (neg (mul u.2 (mul v.1 w.2)))]
    · dsimp only [mulL]
      rw [hadd_mul, hneg_mul, hadd_mul, hmul_add, hmul_add, hmul_neg,
          hmul_assoc, hmul_assoc, hmul_assoc, hmul_assoc,
          hadd_assoc, hadd_assoc,
          hadd_left_comm (neg (mul u.2 (mul v.2 w.2)))
            (mul u.1 (mul v.2 w.1)) (mul u.2 (mul v.1 w.1)),
          hadd_comm (neg (mul u.2 (mul v.2 w.2))) (mul u.2 (mul v.1 w.1))]
  have honeL_mul : ∀ u, mulL oneL u = u := fun u =>
    Prod.ext (by dsimp only [mulL, oneL]; rw [hone_mul, hzero_mul, hneg_zero, hadd_zero])
             (by dsimp only [mulL, oneL]; rw [hone_mul, hzero_mul, hadd_zero])
  have hmulL_one : ∀ u, mulL u oneL = u := fun u => by rw [hmulL_comm, honeL_mul]
  have hmulL_add : ∀ u v w, mulL u (addL v w) = addL (mulL u v) (mulL u w) := fun u v w =>
    Prod.ext
      (by dsimp only [mulL, addL]; rw [hmul_add, hmul_add, hneg_add, hadd4])
      (by dsimp only [mulL, addL]; rw [hmul_add, hmul_add, hadd4])
  have haddL_mul : ∀ u v w, mulL (addL u v) w = addL (mulL u w) (mulL v w) := fun u v w => by
    rw [hmulL_comm, hmulL_add, hmulL_comm w u, hmulL_comm w v]
  have hmulL_zero : ∀ u, mulL u zeroL = zeroL := fun u =>
    Prod.ext (by dsimp only [mulL, zeroL]; rw [hmul_zero, hmul_zero, hneg_zero, hzero_add])
             (by dsimp only [mulL, zeroL]; rw [hmul_zero, hmul_zero, hzero_add])
  have hzeroL_mul : ∀ u, mulL zeroL u = zeroL := fun u => by rw [hmulL_comm, hmulL_zero]
  have hmulL_neg : ∀ u v, mulL u (negL v) = negL (mulL u v) := fun u v =>
    Prod.ext (by dsimp only [mulL, negL]; rw [hmul_neg, hmul_neg, hneg_add])
             (by dsimp only [mulL, negL]; rw [hmul_neg, hmul_neg, hneg_add])
  have hnegL_mul : ∀ u v, mulL (negL u) v = negL (mulL u v) := fun u v => by
    rw [hmulL_comm, hmulL_neg, hmulL_comm]
  have honeL_ne_zeroL : oneL ≠ zeroL := fun h => hone_ne_zero (congrArg Prod.fst h)
  let invL : K × K → K × K := fun u =>
    (mul u.1 (inv (add (mul u.1 u.1) (mul u.2 u.2))),
     mul (neg u.2) (inv (add (mul u.1 u.1) (mul u.2 u.2))))
  have hinvL_mul : ∀ u, u ≠ zeroL → mulL (invL u) u = oneL := by
    intro u hu
    have hN : add (mul u.1 u.1) (mul u.2 u.2) ≠ zero := hnorm_ne_zero u.1 u.2 hu
    apply Prod.ext
    · dsimp only [mulL, invL, oneL]
      rw [hmul_comm (mul u.1 _), ← hmul_assoc, hmul_comm u.1 u.1,
          hmul_comm (mul (neg u.2) _), ← hmul_assoc, hmul_neg, hneg_mul, hneg_neg,
          ← hadd_mul, hmul_comm, hinv_mul _ hN]
    · dsimp only [mulL, invL, oneL]
      rw [hmul_comm (mul u.1 _), ← hmul_assoc,
          hmul_comm (mul (neg u.2) _), ← hmul_assoc, hmul_neg, hneg_mul,
          hmul_comm u.2 u.1, hadd_neg_cancel]
  have hmulL_inv : ∀ u, u ≠ zeroL → mulL u (invL u) = oneL := fun u hu => by
    rw [hmulL_comm]; exact hinvL_mul u hu
  have hmulL_eq_zero : ∀ u v, mulL u v = zeroL → u = zeroL ∨ v = zeroL := by
    intro u v huv
    by_cases hu : u = zeroL
    · exact Or.inl hu
    · right
      calc v = mulL oneL v := (honeL_mul v).symm
        _ = mulL (mulL (invL u) u) v := by rw [hinvL_mul u hu]
        _ = mulL (invL u) (mulL u v) := hmulL_assoc _ _ _
        _ = mulL (invL u) zeroL := by rw [huv]
        _ = zeroL := hmulL_zero _
  -- Note sumLK = sumL zeroL addL definitionally
  have hsumLK_eq : sumLK = sumL zeroL addL := rfl
  -- Power series ring laws in L[[t]]
  have haddPS_assoc : ∀ f g h, addPS (addPS f g) h = addPS f (addPS g h) := fun f g h =>
    funext fun n => haddL_assoc (f n) (g n) (h n)
  have haddPS_comm : ∀ f g, addPS f g = addPS g f := fun f g =>
    funext fun n => haddL_comm (f n) (g n)
  have hzeroPS_add : ∀ f, addPS zeroPS f = f := fun f => funext fun n => hzeroL_add (f n)
  have haddPS_zero : ∀ f, addPS f zeroPS = f := fun f => funext fun n => haddL_zero (f n)
  have haddPS_neg_cancel : ∀ f, addPS f (negPS f) = zeroPS := fun f =>
    funext fun n => haddL_neg_cancel (f n)
  have hmulPS_comm : ∀ f g, mulPS f g = mulPS g f := by
    intro f g
    funext n
    dsimp only [mulPS]
    rw [hsumLK_eq, ← sumL_rev zeroL addL haddL_assoc haddL_comm hzeroL_add haddL_zero n]
    apply sumL_congr
    intro k hk
    have hsub : n - (n - k) = k := by omega
    rw [hsub, hmulL_comm]
  have hmulPS_assoc : ∀ f g h, mulPS (mulPS f g) h = mulPS f (mulPS g h) := by
    intro f g h
    funext n
    dsimp only [mulPS]
    rw [hsumLK_eq]
    have h1 :
        sumL zeroL addL (n + 1) (fun i => mulL (sumL zeroL addL (i + 1) (fun j => mulL (f j) (g (i - j)))) (h (n - i))) =
          sumL zeroL addL (n + 1) (fun i => sumL zeroL addL (i + 1) (fun j => mulL (f j) (mulL (g (i - j)) (h (n - i))))) := by
      apply sumL_congr
      intro i _
      rw [sumL_mul_right zeroL addL mulL hzeroL_mul haddL_mul]
      apply sumL_congr
      intro j _
      exact hmulL_assoc _ _ _
    have h2 :
        sumL zeroL addL (n + 1) (fun j => mulL (f j) (sumL zeroL addL (n - j + 1) (fun k => mulL (g k) (h (n - j - k))))) =
          sumL zeroL addL (n + 1) (fun j => sumL zeroL addL (n - j + 1) (fun k => mulL (f j) (mulL (g k) (h (n - j - k))))) := by
      apply sumL_congr
      intro j _
      rw [sumL_mul_left zeroL addL mulL hmulL_zero hmulL_add]
    rw [h1, h2]
    have h3 :
        sumL zeroL addL (n + 1) (fun i => sumL zeroL addL (i + 1) (fun j => mulL (f j) (mulL (g (i - j)) (h (n - i))))) =
          sumL zeroL addL (n + 1) (fun i => sumL zeroL addL (i + 1) (fun j => mulL (f j) (mulL (g (i - j)) (h (n - j - (i - j)))))) := by
      apply sumL_congr
      intro i hi
      apply sumL_congr
      intro j hj
      have hidx : n - i = n - j - (i - j) := by omega
      rw [hidx]
    rw [h3]
    exact sumL_swap zeroL addL haddL_assoc haddL_comm hzeroL_add n
      (fun j k => mulL (f j) (mulL (g k) (h (n - j - k))))
  have hmulPS_add : ∀ f g h, mulPS f (addPS g h) = addPS (mulPS f g) (mulPS f h) := by
    intro f g h
    funext n
    dsimp only [mulPS, addPS]
    rw [hsumLK_eq]
    rw [← sumL_add zeroL addL haddL_assoc haddL_comm hzeroL_add]
    apply sumL_congr
    intro k _
    exact hmulL_add _ _ _
  have haddPS_mul : ∀ f g h, mulPS (addPS f g) h = addPS (mulPS f h) (mulPS g h) := fun f g h => by
    rw [hmulPS_comm, hmulPS_add, hmulPS_comm h f, hmulPS_comm h g]
  have hmulPS_neg : ∀ f g, mulPS f (negPS g) = negPS (mulPS f g) := by
    intro f g
    have h0 : addPS (mulPS f g) (mulPS f (negPS g)) = zeroPS := by
      rw [← hmulPS_add, haddPS_neg_cancel]
      funext n
      dsimp only [mulPS, zeroPS]
      rw [hsumLK_eq]
      exact sumL_eq_zero_of_all zeroL addL haddL_zero (n + 1) _ (fun k _ => hmulL_zero _)
    funext n
    have hn : addL (mulPS f g n) (mulPS f (negPS g) n) = zeroL := congrFun h0 n
    calc mulPS f (negPS g) n
        = addL zeroL (mulPS f (negPS g) n) := (hzeroL_add _).symm
      _ = addL (addL (negL (mulPS f g n)) (mulPS f g n)) (mulPS f (negPS g) n) := by
            rw [hnegL_add_cancel]
      _ = addL (negL (mulPS f g n)) (addL (mulPS f g n) (mulPS f (negPS g) n)) := haddL_assoc _ _ _
      _ = addL (negL (mulPS f g n)) zeroL := by rw [hn]
      _ = negPS (mulPS f g) n := haddL_zero _
  have hnegPS_mul : ∀ f g, mulPS (negPS f) g = negPS (mulPS f g) := fun f g => by
    rw [hmulPS_comm, hmulPS_neg, hmulPS_comm]
  have hmulPS_eval_zero : ∀ f g, mulPS f g 0 = mulL (f 0) (g 0) := by
    intro f g
    dsimp only [mulPS]
    rw [hsumLK_eq, sumL_succ, sumL_zero, hzeroL_add]
  let constPS : K × K → (Nat → K × K) := fun c n => if n = 0 then c else zeroL
  have hmulPS_const : ∀ c f n, mulPS (constPS c) f n = mulL c (f n) := by
    intro c f n
    dsimp only [mulPS]
    rw [hsumLK_eq]
    rw [sumL_single zeroL addL hzeroL_add haddL_zero (n + 1) 0 (Nat.zero_lt_succ n)]
    · simp [constPS]
    · intro k _ hk0
      simp [constPS, hk0, hzeroL_mul]
  have honePS_mul : ∀ f, mulPS onePS f = f := fun f =>
    funext fun n => by
      have : onePS = constPS oneL := rfl
      rw [this, hmulPS_const, honeL_mul]
  have hmulPS_one : ∀ f, mulPS f onePS = f := fun f => by rw [hmulPS_comm, honePS_mul]
  have hmulPS_tPS_zero : ∀ f, mulPS tPS f 0 = zeroL := by
    intro f
    rw [hmulPS_eval_zero]
    simp [tPS, hzeroL_mul]
  have hmulPS_tPS_succ : ∀ f n, mulPS tPS f (n + 1) = f n := by
    intro f n
    dsimp only [mulPS]
    rw [hsumLK_eq]
    rw [sumL_single zeroL addL hzeroL_add haddL_zero (n + 2) 1 (by omega)]
    · simp [tPS, honeL_mul]
    · intro k _ hk1
      simp [tPS, hk1, hzeroL_mul]
  have hmulPS_tPS_inj : ∀ f, mulPS tPS f = zeroPS → f = zeroPS := by
    intro f hf
    funext n
    have h := congrFun hf (n + 1)
    rw [hmulPS_tPS_succ] at h
    exact h
  have hmulPS_zero : ∀ f, mulPS f zeroPS = zeroPS := fun f =>
    funext fun n => by
      dsimp only [mulPS, zeroPS]
      rw [hsumLK_eq]
      exact sumL_eq_zero_of_all zeroL addL haddL_zero (n + 1) _ (fun _ _ => hmulL_zero _)
  -- Polynomial closure
  have hisPoly_const : ∀ c, isPoly (constPS c) := fun c => ⟨1, fun n hn => by
    have : n ≠ 0 := by omega
    simp [constPS, this]⟩
  have hisPoly_tPS : isPoly tPS := ⟨2, fun n hn => by
    have : n ≠ 1 := by omega
    simp [tPS, this]⟩
  have hisPoly_add : ∀ f g, isPoly f → isPoly g → isPoly (addPS f g) := by
    rintro f g ⟨Nf, hNf⟩ ⟨Ng, hNg⟩
    refine ⟨max Nf Ng, fun n hn => ?_⟩
    dsimp only [addPS]
    rw [hNf n (Nat.le_trans (Nat.le_max_left _ _) hn),
        hNg n (Nat.le_trans (Nat.le_max_right _ _) hn), hzeroL_add]
  have hisPoly_neg : ∀ f, isPoly f → isPoly (negPS f) := by
    rintro f ⟨Nf, hNf⟩
    refine ⟨Nf, fun n hn => ?_⟩
    dsimp only [negPS]
    rw [hNf n hn]
    exact Prod.ext hneg_zero hneg_zero
  have hisPoly_mul : ∀ f g, isPoly f → isPoly g → isPoly (mulPS f g) := by
    rintro f g ⟨Nf, hNf⟩ ⟨Ng, hNg⟩
    refine ⟨Nf + Ng, fun n hn => ?_⟩
    dsimp only [mulPS]
    rw [hsumLK_eq]
    apply sumL_eq_zero_of_all zeroL addL haddL_zero
    intro k hk
    by_cases hkf : Nf ≤ k
    · rw [hNf k hkf, hzeroL_mul]
    · rw [hNg (n - k) (by omega), hmulL_zero]
  -- Power series integral domain (implies L[t] is an integral domain)
  have hmulPS_eq_zero : ∀ f g, mulPS f g = zeroPS → f = zeroPS ∨ g = zeroPS := by
    intro f g hfg
    by_cases hf : f = zeroPS
    · exact Or.inl hf
    · by_cases hg : g = zeroPS
      · exact Or.inr hg
      · exfalso
        have hex_f : ∃ n, f n ≠ zeroL := by
          apply Classical.byContradiction; intro hall
          apply hf
          funext n
          apply Classical.byContradiction; intro hfn
          exact hall ⟨n, hfn⟩
        have hex_g : ∃ n, g n ≠ zeroL := by
          apply Classical.byContradiction; intro hall
          apply hg
          funext n
          apply Classical.byContradiction; intro hgn
          exact hall ⟨n, hgn⟩
        have hmin : ∀ (P : Nat → Prop), (∃ n, P n) → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
          intro P ⟨n, hn⟩
          induction n using Nat.strongRecOn with
          | ind n ih =>
            by_cases hlt : ∃ k, k < n ∧ P k
            · rcases hlt with ⟨k, hkn, hk⟩
              exact ih k hkn hk
            · exact ⟨n, hn, fun k hkn hpk => hlt ⟨k, hkn, hpk⟩⟩
        rcases hmin (fun n => f n ≠ zeroL) hex_f with ⟨mf, hmf, hmf_min⟩
        rcases hmin (fun n => g n ≠ zeroL) hex_g with ⟨mg, hmg, hmg_min⟩
        have hcoeff := congrFun hfg (mf + mg)
        dsimp only [mulPS, zeroPS] at hcoeff
        rw [hsumLK_eq] at hcoeff
        rw [sumL_single zeroL addL hzeroL_add haddL_zero (mf + mg + 1) mf (by omega)] at hcoeff
        · have hsub : mf + mg - mf = mg := by omega
          rw [hsub] at hcoeff
          rcases hmulL_eq_zero _ _ hcoeff with h1 | h2
          · exact hmf h1
          · exact hmg h2
        · intro k hk hkm
          by_cases hkl : k < mf
          · have hfk : f k = zeroL := by
              apply Classical.byContradiction; intro h
              exact hmf_min k hkl h
            rw [hfk, hzeroL_mul]
          · have hgl : mf + mg - k < mg := by omega
            have hgk : g (mf + mg - k) = zeroL := by
              apply Classical.byContradiction; intro h
              exact hmg_min (mf + mg - k) hgl h
            rw [hgk, hmulL_zero]
  -- Explicit monic quadratic integrality of f over A / A_hat
  have hint_quad : ∀ f,
      let a : Nat → K × K := addPS f (constPS (zero, neg (f 0).2))
      let a1 : Nat → K × K := negPS (addPS a a)
      let a0 : Nat → K × K := addPS (mulPS a a) (constPS (mul (f 0).2 (f 0).2, zero))
      (a1 0).2 = zero ∧ (a0 0).2 = zero ∧
      (isPoly f → isPoly a1 ∧ isPoly a0) ∧
      addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS := by
    intro f
    let v : K := (f 0).2
    let a : Nat → K × K := addPS f (constPS (zero, neg v))
    let a1 : Nat → K × K := negPS (addPS a a)
    let a0 : Nat → K × K := addPS (mulPS a a) (constPS (mul v v, zero))
    have ha0_2 : (a 0).2 = zero := by
      dsimp only [a, addPS, constPS, addL, v]
      simp [hadd_neg_cancel]
    have ha1_2 : (a1 0).2 = zero := by
      dsimp only [a1, negPS, addPS, negL, addL]
      rw [ha0_2, hzero_add, hneg_zero]
    have ha0_eq2 : (a0 0).2 = zero := by
      dsimp only [a0, addPS, constPS, addL]
      rw [hmulPS_eval_zero]
      dsimp only [mulL]
      rw [ha0_2, hmul_zero, hzero_mul, hzero_add, if_pos rfl, hzero_add]
    have hpoly : isPoly f → isPoly a1 ∧ isPoly a0 := by
      intro hf
      have ha : isPoly a := hisPoly_add f _ hf (hisPoly_const _)
      exact ⟨hisPoly_neg _ (hisPoly_add _ _ ha ha),
             hisPoly_add _ _ (hisPoly_mul _ _ ha ha) (hisPoly_const _)⟩
    have heq : addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS := by
      have hfa : addPS f (negPS a) = constPS (zero, v) := by
        funext n
        dsimp only [a, addPS, negPS, constPS]
        by_cases hn : n = 0
        · subst hn
          simp only [↓reduceIte]
          apply Prod.ext
          · dsimp only [addL, negL]
            rw [hadd_zero, hadd_neg_cancel]
          · dsimp only [addL, negL, v]
            rw [hadd_neg_cancel, hneg_zero, hadd_zero]
        · simp only [if_neg hn]
          apply Prod.ext
          · dsimp only [addL, negL, zeroL]
            rw [hadd_zero, hadd_neg_cancel]
          · dsimp only [addL, negL, zeroL]
            rw [hadd_zero, hadd_neg_cancel]
      have hsq1 : mulPS (addPS f (negPS a)) (addPS f (negPS a)) =
          addPS (mulPS f f) (addPS (mulPS a1 f) (mulPS a a)) := by
        rw [haddPS_mul, hmulPS_add, hmulPS_add, hmulPS_neg, hnegPS_mul, hnegPS_mul,
            hmulPS_neg, hmulPS_comm a f]
        have hneg_neg_ps : negPS (negPS (mulPS a a)) = mulPS a a :=
          funext fun n => Prod.ext (hneg_neg _) (hneg_neg _)
        rw [hneg_neg_ps]
        have ha1f : mulPS a1 f = addPS (negPS (mulPS f a)) (negPS (mulPS f a)) := by
          dsimp only [a1]
          rw [hnegPS_mul, haddPS_mul, hmulPS_comm a f]
          funext n
          exact hnegL_add _ _
        rw [ha1f, haddPS_assoc (mulPS f f), haddPS_assoc (negPS (mulPS f a))]
      have hsq2 : mulPS (constPS (zero, v)) (constPS (zero, v)) =
          constPS (neg (mul v v), zero) := by
        funext n
        rw [hmulPS_const]
        by_cases hn : n = 0
        · subst hn
          simp only [constPS, if_pos rfl]
          apply Prod.ext
          · dsimp only [mulL]; rw [hmul_zero, hzero_add]
          · dsimp only [mulL]; rw [hzero_mul, hmul_zero, hzero_add]
        · simp only [constPS, if_neg hn, hmulL_zero]
      have hzero_c : addPS (constPS (neg (mul v v), zero)) (constPS (mul v v, zero)) = zeroPS := by
        funext n
        dsimp only [addPS, constPS, zeroPS]
        by_cases hn : n = 0
        · subst hn
          simp only [↓reduceIte]
          exact Prod.ext (hneg_add_cancel _) (hzero_add _)
        · simp only [if_neg hn, hzeroL_add]
      calc addPS (mulPS f f) (addPS (mulPS a1 f) a0)
          = addPS (addPS (mulPS f f) (addPS (mulPS a1 f) (mulPS a a)))
                  (constPS (mul v v, zero)) := by
              dsimp only [a0]
              rw [haddPS_assoc (mulPS f f), haddPS_assoc (mulPS a1 f)]
        _ = addPS (mulPS (addPS f (negPS a)) (addPS f (negPS a)))
                  (constPS (mul v v, zero)) := by rw [← hsq1]
        _ = addPS (constPS (neg (mul v v), zero)) (constPS (mul v v, zero)) := by
              rw [hfa, hsq2]
        _ = zeroPS := hzero_c
    exact ⟨ha1_2, ha0_eq2, hpoly, heq⟩
  -- Explicit power series inverse for f 0 ≠ zeroL
  let invPS : (Nat → K × K) → (Nat → K × K) := fun f n =>
    Nat.strongRecOn (motive := fun _ => K × K) n (fun n rec =>
      match n with
      | 0 => invL (f 0)
      | m + 1 =>
        negL (mulL (invL (f 0))
          (sumLK (m + 1) (fun k => mulL (f (k + 1)) (rec (m - k) (by omega))))))
  have hinvPS_zero : ∀ f, invPS f 0 = invL (f 0) := fun f => by
    dsimp only [invPS]
    rw [Nat.strongRecOn, WellFounded.fix_eq]
  have hinvPS_succ : ∀ f m, invPS f (m + 1) =
      negL (mulL (invL (f 0)) (sumLK (m + 1) (fun k => mulL (f (k + 1)) (invPS f (m - k))))) := by
    intro f m
    dsimp only [invPS]
    rw [Nat.strongRecOn, WellFounded.fix_eq]
    rfl
  have hmulPS_invPS : ∀ f, f 0 ≠ zeroL → mulPS f (invPS f) = onePS := by
    intro f hf0
    funext n
    cases n with
    | zero =>
      rw [hmulPS_eval_zero, hinvPS_zero, hmulL_inv _ hf0]
      rfl
    | succ m =>
      dsimp only [mulPS, onePS]
      rw [if_neg (Nat.succ_ne_zero m), hsumLK_eq]
      rw [sumL_split_zero zeroL addL haddL_assoc hzeroL_add haddL_zero (m + 1)]
      have htail :
          sumL zeroL addL (m + 1) (fun k => mulL (f (k + 1)) (invPS f (m + 1 - (k + 1)))) =
            sumL zeroL addL (m + 1) (fun k => mulL (f (k + 1)) (invPS f (m - k))) :=
        sumL_congr zeroL addL (m + 1) _ _ (fun k _ => by simp)
      rw [htail, Nat.sub_zero, hinvPS_succ]
      rw [hmulL_neg, ← hmulL_assoc, hmulL_inv _ hf0, honeL_mul, hsumLK_eq, hnegL_add_cancel]
  -- Shift helper: if f 0 = zeroL, then f = mulPS tPS (fun n => f (n + 1))
  have hshift_eq : ∀ f, f 0 = zeroL → f = mulPS tPS (fun n => f (n + 1)) := by
    intro f hf0
    funext n
    cases n with
    | zero => rw [hf0]; exact (hmulPS_tPS_zero (fun n => f (n + 1))).symm
    | succ m => exact (hmulPS_tPS_succ (fun n => f (n + 1)) m).symm
  -- Now assemble Parts 1, 2, 3
  refine ⟨?_, ?_, ?_⟩
  · -- PART 1: A = K + t*L[t] inside A~ = L[t]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Integral domain
      intro f g _ _ hfg
      exact hmulPS_eq_zero f g hfg
    · -- Integral over A
      intro f hf
      rcases hint_quad f with ⟨ha1, ha0, hpoly, heq⟩
      rcases hpoly hf with ⟨hp1, hp0⟩
      exact ⟨_, _, ⟨hp1, ha1⟩, ⟨hp0, ha0⟩, heq⟩
    · -- A~ ⊆ Frac(A) via tPS
      refine ⟨⟨hisPoly_tPS, by simp [tPS, zeroL]⟩, ?_, ?_⟩
      · intro h
        have h1 := congrFun h 1
        simp [tPS, zeroPS] at h1
        exact honeL_ne_zeroL h1
      · intro f hf
        exact ⟨hisPoly_mul tPS f hisPoly_tPS hf, by rw [hmulPS_tPS_zero]⟩
    · -- m is maximal in A
      intro f ⟨hpf, hf2⟩ hnotm
      have hf0 : f 0 ≠ zeroL := fun h => hnotm ⟨hpf, h⟩
      have hf1 : (f 0).1 ≠ zero := fun h1 => hf0 (Prod.ext h1 hf2)
      let c : K × K := (inv (f 0).1, zero)
      let g : Nat → K × K := constPS c
      let h : Nat → K × K := addPS onePS (negPS (mulPS f g))
      have hcg : mulL (f 0) c = oneL := by
        apply Prod.ext
        · dsimp only [mulL, c, oneL]; rw [hmul_zero, hneg_zero, hadd_zero, hmul_inv _ hf1]
        · dsimp only [mulL, c, oneL]; rw [hmul_zero, hf2, hzero_mul, hzero_add]
      refine ⟨g, h, ⟨hisPoly_const c, by simp [g, constPS, c]⟩, ⟨?_, ?_⟩, ?_⟩
      · exact hisPoly_add onePS _ (hisPoly_const oneL) (hisPoly_neg _ (hisPoly_mul f g hpf (hisPoly_const c)))
      · dsimp only [h, addPS, negPS, onePS]
        rw [if_pos rfl, hmulPS_eval_zero]
        have hg0 : g 0 = c := rfl
        rw [hg0, hcg, haddL_neg_cancel]
      · dsimp only [h]
        rw [haddPS_comm onePS, ← haddPS_assoc, haddPS_neg_cancel, hzeroPS_add]
    · -- Unique prime ideal (t) of L[t] lying over m
      intro P _ hPmul hPcontr f hf
      constructor
      · intro hPf
        refine ⟨hf, ?_⟩
        apply Classical.byContradiction; intro hf0
        let c : Nat → K × K := constPS (invL (f 0))
        have hc_poly : isPoly c := hisPoly_const _
        have hcf_P : P (mulPS c f) := hPmul c f hc_poly hf hPf
        have hcf_0 : mulPS c f 0 = oneL := by
          rw [hmulPS_eval_zero]
          have : c 0 = invL (f 0) := rfl
          rw [this, hinvL_mul _ hf0]
        have hcf_A : inA (mulPS c f) := ⟨hisPoly_mul c f hc_poly hf, by rw [hcf_0]⟩
        have hcf_m : inM (mulPS c f) := (hPcontr _ hcf_A).mp hcf_P
        dsimp only [inM] at hcf_m
        rw [hcf_0] at hcf_m
        exact honeL_ne_zeroL hcf_m.2
      · intro ⟨_, hf0⟩
        have ht_P : P tPS := (hPcontr tPS ⟨hisPoly_tPS, by simp [tPS, zeroL]⟩).mpr ⟨hisPoly_tPS, by simp [tPS]⟩
        have hsh_poly : isPoly (fun n => f (n + 1)) := by
          rcases hf with ⟨N, hN⟩
          exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
        have h1 := hPmul (fun n => f (n + 1)) tPS hsh_poly hisPoly_tPS ht_P
        rw [hmulPS_comm, ← hshift_eq f hf0] at h1
        exact h1
  · -- PART 2: Completion A_hat = K + t*L[[t]] inside L[[t]]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- A_hat is local: every f ∈ A_hat \ m_hat is a unit in A_hat
      intro f hf2 hnotm
      have hf0 : f 0 ≠ zeroL := hnotm
      refine ⟨invPS f, ?_, hmulPS_invPS f hf0⟩
      dsimp only [inAhat]
      rw [hinvPS_zero]
      dsimp only [invL]
      rw [hf2, hneg_zero, hzero_mul]
    · -- L[[t]] is integral over A_hat
      intro f
      rcases hint_quad f with ⟨ha1, ha0, _, heq⟩
      exact ⟨_, _, ha1, ha0, heq⟩
    · -- L[[t]] ⊆ Frac(A_hat) via tPS
      exact ⟨by simp [inAhat, tPS, zeroL], hmulPS_tPS_inj, fun f => by dsimp only [inAhat]; rw [hmulPS_tPS_zero]⟩
    · -- Unique prime ideal (t) of L[[t]] lying over m_hat
      intro P _ hPmul hPcontr f
      constructor
      · intro hPf
        apply Classical.byContradiction; intro hf0
        let c : Nat → K × K := constPS (invL (f 0))
        have hcf_P : P (mulPS c f) := hPmul c f hPf
        have hcf_0 : mulPS c f 0 = oneL := by
          rw [hmulPS_eval_zero]
          have : c 0 = invL (f 0) := rfl
          rw [this, hinvL_mul _ hf0]
        have hcf_A : inAhat (mulPS c f) := by dsimp only [inAhat]; rw [hcf_0]
        have hcf_m : inMhat (mulPS c f) := (hPcontr _ hcf_A).mp hcf_P
        dsimp only [inMhat] at hcf_m
        rw [hcf_0] at hcf_m
        exact honeL_ne_zeroL hcf_m
      · intro hf0
        have ht_P : P tPS := (hPcontr tPS (by simp [inAhat, tPS, zeroL])).mpr (by simp [inMhat, tPS])
        have h1 := hPmul (fun n => f (n + 1)) tPS ht_P
        rw [hmulPS_comm, ← hshift_eq f hf0] at h1
        exact h1
  · -- PART 3: Strict Henselization completion A_sh_hat inside L[[t]] x L[[t]]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (a) Explicit splitting L[T]/(T^2 + 1) ~= L x L
      let twoL : K × K := addL oneL oneL
      have htwoL_ne : twoL ≠ zeroL := fun h => h2ne0 (congrArg Prod.fst h)
      have htwoLi_ne : mulL twoL iL ≠ zeroL := fun h =>
        htwoL_ne (by
          rcases hmulL_eq_zero twoL iL h with h1 | h2
          · exact h1
          · exact absurd (congrArg Prod.snd h2) hone_ne_zero)
      let inv2 : K × K := invL twoL
      let inv2i : K × K := invL (mulL twoL iL)
      refine ⟨fun w => (mulL inv2 (addL w.1 w.2), mulL inv2i (addL w.1 (negL w.2))), ?_, ?_, ?_⟩
      · intro ⟨a, b⟩
        apply Prod.ext
        · dsimp only
          have h1 : addL (addL a (mulL b iL)) (addL a (negL (mulL b iL))) = mulL twoL a := by
            have h4 : ∀ x y z w, addL (addL x y) (addL z w) = addL (addL x z) (addL y w) := by
              intro x y z w
              rw [haddL_assoc, ← haddL_assoc y z w, haddL_comm y z, haddL_assoc z y w, ← haddL_assoc]
            rw [h4, haddL_neg_cancel, haddL_zero]
            dsimp only [twoL]
            rw [haddL_mul, honeL_mul]
          rw [h1, ← hmulL_assoc, hinvL_mul twoL htwoL_ne, honeL_mul]
        · dsimp only
          have h2 : addL (addL a (mulL b iL)) (negL (addL a (negL (mulL b iL)))) =
              mulL (mulL twoL iL) b := by
            have h4 : ∀ x y z w, addL (addL x y) (addL z w) = addL (addL x z) (addL y w) := by
              intro x y z w
              rw [haddL_assoc, ← haddL_assoc y z w, haddL_comm y z, haddL_assoc z y w, ← haddL_assoc]
            have hneg_neg_L : ∀ x, negL (negL x) = x := fun x => Prod.ext (hneg_neg x.1) (hneg_neg x.2)
            rw [hnegL_add, hneg_neg_L, h4, haddL_neg_cancel, hzeroL_add]
            dsimp only [twoL]
            rw [haddL_mul, honeL_mul, haddL_mul, hmulL_comm iL b]
          rw [h2, ← hmulL_assoc, hinvL_mul (mulL twoL iL) htwoLi_ne, honeL_mul]
      · intro ⟨u, v⟩
        have hmul_two_inv2 : mulL twoL inv2 = oneL := hmulL_inv twoL htwoL_ne
        have hmul_i_inv2i : mulL inv2i iL = inv2 := by
          have hi_mul : mulL twoL (mulL inv2i iL) = oneL := by
            rw [← hmulL_assoc, hmulL_comm twoL inv2i, hmulL_assoc, hinvL_mul (mulL twoL iL) htwoLi_ne]
          calc mulL inv2i iL = mulL oneL (mulL inv2i iL) := (honeL_mul _).symm
            _ = mulL (mulL inv2 twoL) (mulL inv2i iL) := by rw [hinvL_mul twoL htwoL_ne]
            _ = mulL inv2 (mulL twoL (mulL inv2i iL)) := hmulL_assoc _ _ _
            _ = mulL inv2 oneL := by rw [hi_mul]
            _ = inv2 := hmulL_one _
        apply Prod.ext
        · dsimp only
          rw [hmulL_assoc, hmulL_comm (addL u (negL v)) iL, ← hmulL_assoc, hmul_i_inv2i, ← hmulL_add]
          have hsum : addL (addL u v) (addL u (negL v)) = mulL twoL u := by
            have h4 : ∀ x y z w, addL (addL x y) (addL z w) = addL (addL x z) (addL y w) := by
              intro x y z w
              rw [haddL_assoc, ← haddL_assoc y z w, haddL_comm y z, haddL_assoc z y w, ← haddL_assoc]
            rw [h4, haddL_neg_cancel, haddL_zero]
            dsimp only [twoL]
            rw [haddL_mul, honeL_mul]
          rw [hsum, ← hmulL_assoc, hinvL_mul twoL htwoL_ne, honeL_mul]
        · dsimp only
          rw [hmulL_assoc, hmulL_comm (addL u (negL v)) iL, ← hmulL_assoc, hmul_i_inv2i, ← hmulL_neg, ← hmulL_add]
          have hdiff : addL (addL u v) (negL (addL u (negL v))) = mulL twoL v := by
            have h4 : ∀ x y z w, addL (addL x y) (addL z w) = addL (addL x z) (addL y w) := by
              intro x y z w
              rw [haddL_assoc, ← haddL_assoc y z w, haddL_comm y z, haddL_assoc z y w, ← haddL_assoc]
            have hneg_neg_L : ∀ x, negL (negL x) = x := fun x => Prod.ext (hneg_neg x.1) (hneg_neg x.2)
            rw [hnegL_add, hneg_neg_L, h4, haddL_neg_cancel, hzeroL_add]
            dsimp only [twoL]
            rw [haddL_mul, honeL_mul]
          rw [hdiff, ← hmulL_assoc, hinvL_mul twoL htwoL_ne, honeL_mul]
      · intro ⟨a1, b1⟩ ⟨a2, b2⟩
        have hi2 : mulL iL iL = negL oneL :=
          Prod.ext (by dsimp only [mulL, iL, negL, oneL]; rw [hmul_zero, hone_mul, hzero_add])
                   (by dsimp only [mulL, iL, negL, oneL]; rw [hzero_mul, hmul_zero, hzero_add, hneg_zero])
        have hneg_neg_L : ∀ x, negL (negL x) = x := fun x => Prod.ext (hneg_neg x.1) (hneg_neg x.2)
        apply Prod.ext
        · dsimp only
          rw [haddL_mul, hmulL_add, haddL_mul, haddL_mul]
          rw [hmulL_assoc b1 iL a2, hmulL_comm iL a2, ← hmulL_assoc b1 a2 iL,
              ← hmulL_assoc a1 b2 iL,
              hmulL_assoc b1 iL (mulL b2 iL), ← hmulL_assoc iL b2 iL, hmulL_comm iL b2,
              hmulL_assoc b2 iL iL, hi2, hmulL_neg, hmulL_one, hmulL_neg]
          have h4 : ∀ x y z w, addL (addL x y) (addL z w) = addL (addL x z) (addL y w) := by
            intro x y z w
            rw [haddL_assoc, ← haddL_assoc y z w, haddL_comm y z, haddL_assoc z y w, ← haddL_assoc]
          rw [h4, haddL_comm (negL (mulL b1 b2)), h4]
        · dsimp only
          rw [haddL_mul, hmulL_add, haddL_mul, haddL_mul]
          rw [hmulL_neg, hnegL_mul, hnegL_mul, hmulL_neg, hneg_neg_L, hnegL_add,
              hmulL_assoc b1 iL a2, hmulL_comm iL a2, ← hmulL_assoc b1 a2 iL,
              ← hmulL_assoc a1 b2 iL,
              hmulL_assoc b1 iL (mulL b2 iL), ← hmulL_assoc iL b2 iL, hmulL_comm iL b2,
              hmulL_assoc b2 iL iL, hi2, hmulL_neg, hmulL_one, hmulL_neg]
          have h4 : ∀ x y z w, addL (addL x y) (addL z w) = addL (addL x z) (addL y w) := by
            intro x y z w
            rw [haddL_assoc, ← haddL_assoc y z w, haddL_comm y z, haddL_assoc z y w, ← haddL_assoc]
          rw [h4, haddL_comm (negL (mulL b1 b2)), h4]
    · -- (b1) A_sh_hat is local
      intro ⟨f, g⟩ hfg hnotm
      dsimp only [inAsh] at hfg
      have hf0 : f 0 ≠ zeroL := fun h => hnotm ⟨h, by dsimp only; rw [← hfg, h]⟩
      have hg0 : g 0 ≠ zeroL := by rw [← hfg]; exact hf0
      refine ⟨(invPS f, invPS g), ?_, Prod.ext (hmulPS_invPS f hf0) (hmulPS_invPS g hg0)⟩
      dsimp only [inAsh]
      rw [hinvPS_zero, hinvPS_zero, hfg]
    · -- (b2) L[[t]] x L[[t]] is integral over A_sh_hat
      intro ⟨f, g⟩
      refine ⟨(negPS (addPS f g), negPS (addPS f g)), (mulPS f g, mulPS f g), rfl, rfl, ?_⟩
      have hcomp : ∀ x y, addPS (mulPS x x) (addPS (mulPS (negPS (addPS x y)) x) (mulPS x y)) = zeroPS := by
        intro x y
        rw [hnegPS_mul, haddPS_mul]
        have hneg_add_ps : ∀ u v, negPS (addPS u v) = addPS (negPS u) (negPS v) := fun u v =>
          funext fun n => hnegL_add (u n) (v n)
        rw [hneg_add_ps, hmulPS_comm y x,
            ← haddPS_assoc (mulPS x x) (addPS (negPS (mulPS x x)) (negPS (mulPS x y))),
            ← haddPS_assoc (mulPS x x) (negPS (mulPS x x)),
            haddPS_neg_cancel, hzeroPS_add, haddPS_comm (negPS (mulPS x y)), haddPS_neg_cancel]
      apply Prod.ext
      · exact hcomp f g
      · rw [haddPS_comm f g, hmulPS_comm f g]
        exact hcomp g f
    · -- (b3) L[[t]] x L[[t]] ⊆ Frac(A_sh_hat) via non-zerodivisor (tPS, tPS)
      refine ⟨rfl, ?_, ?_⟩
      · intro ⟨f, g⟩ h
        exact Prod.ext (hmulPS_tPS_inj f (congrArg Prod.fst h))
                       (hmulPS_tPS_inj g (congrArg Prod.snd h))
      · intro ⟨f, g⟩
        dsimp only [inAsh, mulP]
        rw [hmulPS_tPS_zero, hmulPS_tPS_zero]
    · -- (c1) inM1 ∩ A_sh_hat = inMsh
      intro ⟨f, g⟩ hfg
      dsimp only [inAsh, inM1, inMsh] at hfg ⊢
      constructor
      · intro h; exact ⟨h, by rw [← hfg, h]⟩
      · exact fun h => h.1
    · -- (c2) inM1 is maximal
      intro ⟨f, g⟩ hnot
      dsimp only [inM1] at hnot
      refine ⟨(invPS f, zeroPS), (zeroPS, onePS), rfl, ?_⟩
      apply Prod.ext
      · dsimp only [addP, mulP]; rw [hmulPS_invPS f hnot, haddPS_zero]
      · dsimp only [addP, mulP]; rw [hmulPS_zero, hzeroPS_add]
    · -- (c3) inM2 ∩ A_sh_hat = inMsh
      intro ⟨f, g⟩ hfg
      dsimp only [inAsh, inM2, inMsh] at hfg ⊢
      constructor
      · intro h; exact ⟨by rw [hfg, h], h⟩
      · exact fun h => h.2
    · -- (c4) inM2 is maximal
      intro ⟨f, g⟩ hnot
      dsimp only [inM2] at hnot
      refine ⟨(zeroPS, invPS g), (onePS, zeroPS), rfl, ?_⟩
      apply Prod.ext
      · dsimp only [addP, mulP]; rw [hmulPS_zero, hzeroPS_add]
      · dsimp only [addP, mulP]; rw [hmulPS_invPS g hnot, haddPS_zero]
    · -- (c5) inM1 ≠ inM2
      exact ⟨(zeroPS, onePS), rfl, fun h => honeL_ne_zeroL h⟩
    · -- (d) Every prime ideal of L[[t]] x L[[t]] lying over m_sh is M_1 or M_2
      intro P hPadd hPmul hPprime hPcontr
      have h0_P : P zeroP := (hPcontr zeroP rfl).mpr ⟨rfl, rfl⟩
      have hprod_id : mulP (onePS, zeroPS) (zeroPS, onePS) = zeroP :=
        Prod.ext (hmulPS_zero onePS) (by dsimp only [mulP, zeroP]; rw [hmulPS_comm, hmulPS_zero])
      have htt_P : P (tPS, tPS) :=
        (hPcontr (tPS, tPS) rfl).mpr ⟨by simp [tPS], by simp [tPS]⟩
      rcases hPprime (onePS, zeroPS) (zeroPS, onePS) (by rw [hprod_id]; exact h0_P) with h10 | h01
      · -- (1, 0) ∈ P ⇒ P = M_2
        right
        intro ⟨f, g⟩
        constructor
        · intro hPfg
          dsimp only [inM2]
          apply Classical.byContradiction; intro hg0
          let c : Nat → K × K := constPS (invL (g 0))
          have h1 : P (zeroPS, mulPS c g) := by
            have heq : mulP (zeroPS, c) (f, g) = (zeroPS, mulPS c g) :=
              Prod.ext (by dsimp only [mulP]; rw [hmulPS_comm, hmulPS_zero]) rfl
            rw [← heq]
            exact hPmul (zeroPS, c) (f, g) hPfg
          have h2 : P (onePS, mulPS c g) := by
            have heq : addP (onePS, zeroPS) (zeroPS, mulPS c g) = (onePS, mulPS c g) :=
              Prod.ext (haddPS_zero onePS) (hzeroPS_add _)
            rw [← heq]
            exact hPadd _ _ h10 h1
          have hcg0 : mulPS c g 0 = oneL := by
            rw [hmulPS_eval_zero]
            have : c 0 = invL (g 0) := rfl
            rw [this, hinvL_mul _ hg0]
          have hAsh : inAsh (onePS, mulPS c g) := by
            dsimp only [inAsh]; rw [hcg0]; rfl
          have hMsh := (hPcontr _ hAsh).mp h2
          exact honeL_ne_zeroL hMsh.1
        · intro hg0
          dsimp only [inM2] at hg0
          have h1 : P (f, zeroPS) := by
            have heq : mulP (f, zeroPS) (onePS, zeroPS) = (f, zeroPS) :=
              Prod.ext (hmulPS_one f) (hmulPS_zero zeroPS)
            rw [← heq]
            exact hPmul (f, zeroPS) (onePS, zeroPS) h10
          have h2 : P (zeroPS, g) := by
            have heq : mulP (zeroPS, fun n => g (n + 1)) (tPS, tPS) = (zeroPS, g) := by
              apply Prod.ext
              · dsimp only [mulP]; rw [hmulPS_comm, hmulPS_zero]
              · dsimp only [mulP]; rw [hmulPS_comm, ← hshift_eq g hg0]
            rw [← heq]
            exact hPmul _ (tPS, tPS) htt_P
          have hsum : addP (f, zeroPS) (zeroPS, g) = (f, g) :=
            Prod.ext (haddPS_zero f) (hzeroPS_add g)
          rw [← hsum]
          exact hPadd _ _ h1 h2
      · -- (0, 1) ∈ P ⇒ P = M_1
        left
        intro ⟨f, g⟩
        constructor
        · intro hPfg
          dsimp only [inM1]
          apply Classical.byContradiction; intro hf0
          let c : Nat → K × K := constPS (invL (f 0))
          have h1 : P (mulPS c f, zeroPS) := by
            have heq : mulP (c, zeroPS) (f, g) = (mulPS c f, zeroPS) :=
              Prod.ext rfl (by dsimp only [mulP]; rw [hmulPS_comm, hmulPS_zero])
            rw [← heq]
            exact hPmul (c, zeroPS) (f, g) hPfg
          have h2 : P (mulPS c f, onePS) := by
            have heq : addP (mulPS c f, zeroPS) (zeroPS, onePS) = (mulPS c f, onePS) :=
              Prod.ext (haddPS_zero _) (hzeroPS_add onePS)
            rw [← heq]
            exact hPadd _ _ h1 h01
          have hcf0 : mulPS c f 0 = oneL := by
            rw [hmulPS_eval_zero]
            have : c 0 = invL (f 0) := rfl
            rw [this, hinvL_mul _ hf0]
          have hAsh : inAsh (mulPS c f, onePS) := by
            dsimp only [inAsh]; rw [hcf0]; rfl
          have hMsh := (hPcontr _ hAsh).mp h2
          exact honeL_ne_zeroL hMsh.2
        · intro hf0
          dsimp only [inM1] at hf0
          have h1 : P (zeroPS, g) := by
            have heq : mulP (zeroPS, g) (zeroPS, onePS) = (zeroPS, g) :=
              Prod.ext (hmulPS_zero zeroPS) (hmulPS_one g)
            rw [← heq]
            exact hPmul (zeroPS, g) (zeroPS, onePS) h01
          have h2 : P (f, zeroPS) := by
            have heq : mulP (fun n => f (n + 1), zeroPS) (tPS, tPS) = (f, zeroPS) := by
              apply Prod.ext
              · dsimp only [mulP]; rw [hmulPS_comm, ← hshift_eq f hf0]
              · dsimp only [mulP]; rw [hmulPS_comm, hmulPS_zero]
            rw [← heq]
            exact hPmul _ (tPS, tPS) htt_P
          have hsum : addP (f, zeroPS) (zeroPS, g) = (f, g) :=
            Prod.ext (haddPS_zero f) (hzeroPS_add g)
          rw [← hsum]
          exact hPadd _ _ h2 h1
    · -- (e) No surjection from 1-point fiber eta^{-1}(m) onto 2-point fiber {M_1, M_2}
      intro ⟨φ, hsurj⟩
      rcases hsurj inM1 (Or.inl fun _ => Iff.rfl) with ⟨P1, hP1m, hP1p, hφ1⟩
      rcases hsurj inM2 (Or.inr fun _ => Iff.rfl) with ⟨P2, hP2m, hP2p, hφ2⟩
      have hPeq : P1 = P2 := by
        funext f
        apply propext
        constructor
        · intro h
          exact (hP2m f (hP1p f h)).mpr ((hP1m f (hP1p f h)).mp h)
        · intro h
          exact (hP1m f (hP2p f h)).mpr ((hP2m f (hP2p f h)).mp h)
      rw [hPeq] at hφ1
      have h12 : inM1 (zeroPS, onePS) ↔ inM2 (zeroPS, onePS) :=
        (hφ1 (zeroPS, onePS)).symm.trans (hφ2 (zeroPS, onePS))
      exact honeL_ne_zeroL (h12.mp rfl)

/-! ## Section 3: Concrete Witness `K = F_3 = Fin 3` (Part 4) -/

theorem f3_witness :
    ∃ (K : Type) (zero one : K) (add mul : K → K → K) (neg inv : K → K),
      (∀ x y z, add (add x y) z = add x (add y z)) ∧
      (∀ x y, add x y = add y x) ∧
      (∀ x, add zero x = x) ∧
      (∀ x, add (neg x) x = zero) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x y, mul x y = mul y x) ∧
      (∀ x, mul one x = x) ∧
      (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) ∧
      (∀ x, x ≠ zero → mul (inv x) x = one) ∧
      add one one ≠ zero ∧
      (∀ c : K, add (mul c c) one ≠ zero) := by
  refine ⟨Fin 3, ⟨0, by decide⟩, ⟨1, by decide⟩,
          fun x y => ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩,
          fun x y => ⟨(x.val * y.val) % 3, Nat.mod_lt _ (by decide)⟩,
          fun x => ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩,
          fun x => x,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Section 4: Main Theorem -/

end OMA_mo_345365

theorem OMA.solution : type_of% @OMA.S_mo_345365.main :=
  ⟨fun K zero one add mul neg inv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      OMA_mo_345365.general_parts K zero one add mul neg inv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
   OMA_mo_345365.f3_witness⟩
