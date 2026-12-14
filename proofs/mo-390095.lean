import OMAStatements.S_mo_390095

/-!
# Proof for MathOverflow 390095 (*Constructions with Superschemes via Kan extensions*)

Proves all six parts of the main theorem:
1. Base adjoint triple `i^op ⊣ L^op`, `R^op ⊣ i^op`, and full faithfulness of `i^op`.
2. Induced adjoint quintuple `L_! ⊣ L^* ⊣ i^* ⊣ R^* ⊣ R_*` on presheaf categories and full
   faithfulness of `L^*` and `R^*`.
3. Restriction of `L_!`, `L^*`, and `i^*` to affine (super)schemes.
4. Preservation of Zariski and Super-Zariski sheaves by `R^*` and `R_*`.
5. Main negative answer: for every field `k`, `R^*(𝔸¹_k)` is a Super-Zariski sheaf that is not
   a superscheme (via the exterior-algebra monomorphism `i^op(k[ε]/(ε²)) ↪ Λ_k(θ₁, θ₂)`).
6. Concrete descriptions of `R_*` on `𝔸^{0|1}`, `𝔸^{1|0}` over `ℤ[x]`, and `𝔸^{1|0}_2` over
   `𝔽₂[x]/(x²)`.
-/

namespace MO390095Proof

open OMA.S_mo_390095

/-! ## Section 0: Core Algebraic Helpers -/

private theorem cring_add_zero (B : CRing) (a : B.Carrier) : B.add a B.zero = a := by
  rw [B.add_comm, B.zero_add]

private theorem cring_add_neg (B : CRing) (a : B.Carrier) : B.add a (B.neg a) = B.zero := by
  rw [B.add_comm, B.neg_add]

private theorem cring_add_left_cancel (B : CRing) {a b c : B.Carrier}
    (h : B.add a b = B.add a c) : b = c := by
  have h1 := congrArg (B.add (B.neg a)) h
  rw [← B.add_assoc, ← B.add_assoc, B.neg_add, B.zero_add, B.zero_add] at h1
  exact h1

private theorem cring_neg_zero (B : CRing) : B.neg B.zero = B.zero := by
  have h := B.neg_add B.zero
  rw [cring_add_zero] at h
  exact h

private theorem cring_neg_neg (B : CRing) (a : B.Carrier) : B.neg (B.neg a) = a := by
  apply cring_add_left_cancel B (a := B.neg a)
  rw [cring_add_neg, B.neg_add]

private theorem cring_neg_add (B : CRing) (a b : B.Carrier) :
    B.neg (B.add a b) = B.add (B.neg a) (B.neg b) := by
  apply cring_add_left_cancel B (a := B.add a b)
  rw [cring_add_neg, B.add_assoc, ← B.add_assoc b (B.neg a), B.add_comm b (B.neg a),
    B.add_assoc (B.neg a) b, cring_add_neg, cring_add_zero, cring_add_neg]

private theorem cring_sub_eq_zero (B : CRing) {a b : B.Carrier}
    (h : B.add a (B.neg b) = B.zero) : a = b := by
  have h1 := congrArg (fun t => B.add t b) h
  rw [B.add_assoc, B.neg_add, cring_add_zero, B.zero_add] at h1
  exact h1

private theorem cring_mul_one (B : CRing) (a : B.Carrier) : B.mul a B.one = a := by
  rw [B.mul_comm, B.one_mul]

private theorem cring_mul_zero (B : CRing) (a : B.Carrier) : B.mul a B.zero = B.zero := by
  have h := B.mul_add a B.zero B.zero
  rw [B.zero_add] at h
  apply cring_add_left_cancel B (a := B.mul a B.zero)
  rw [cring_add_zero]
  exact h.symm

private theorem cring_zero_mul (B : CRing) (a : B.Carrier) : B.mul B.zero a = B.zero := by
  rw [B.mul_comm, cring_mul_zero]

private theorem cring_add_mul (B : CRing) (a b c : B.Carrier) :
    B.mul (B.add a b) c = B.add (B.mul a c) (B.mul b c) := by
  rw [B.mul_comm, B.mul_add, B.mul_comm c a, B.mul_comm c b]

private theorem cring_mul_neg (B : CRing) (a b : B.Carrier) :
    B.mul a (B.neg b) = B.neg (B.mul a b) := by
  apply cring_add_left_cancel B (a := B.mul a b)
  rw [← B.mul_add, cring_add_neg, cring_mul_zero, cring_add_neg]

private theorem cring_neg_mul (B : CRing) (a b : B.Carrier) :
    B.mul (B.neg a) b = B.neg (B.mul a b) := by
  rw [B.mul_comm, cring_mul_neg, B.mul_comm]

private theorem cringPow_add (B : CRing) (f : B.Carrier) (m n : Nat) :
    cringPow B f (m + n) = B.mul (cringPow B f m) (cringPow B f n) := by
  induction n with
  | zero => exact (cring_mul_one B _).symm
  | succ n ih =>
    show B.mul (cringPow B f (m + n)) f = B.mul (cringPow B f m) (B.mul (cringPow B f n) f)
    rw [ih, B.mul_assoc]

private theorem cringPow_mul (B : CRing) (f g : B.Carrier) (n : Nat) :
    cringPow B (B.mul f g) n = B.mul (cringPow B f n) (cringPow B g n) := by
  induction n with
  | zero => exact (B.one_mul B.one).symm
  | succ n ih =>
    show B.mul (cringPow B (B.mul f g) n) (B.mul f g) =
      B.mul (B.mul (cringPow B f n) f) (B.mul (cringPow B g n) g)
    rw [ih, B.mul_assoc (cringPow B f n), ← B.mul_assoc (cringPow B g n) f g,
      B.mul_comm (cringPow B g n) f, B.mul_assoc f (cringPow B g n) g,
      ← B.mul_assoc (cringPow B f n) f]

private theorem cringPow_one (B : CRing) (n : Nat) : cringPow B B.one n = B.one := by
  induction n with
  | zero => rfl
  | succ n ih => show B.mul (cringPow B B.one n) B.one = B.one; rw [ih, B.one_mul]

private theorem cringPow_zero_succ (B : CRing) (n : Nat) : cringPow B B.zero (n + 1) = B.zero := by
  show B.mul (cringPow B B.zero n) B.zero = B.zero
  exact cring_mul_zero B _

private theorem cringHom_ext {A B : CRing} {f g : CRingHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf; rfl

private theorem cringHom_map_zero {A B : CRing} (f : CRingHom A B) :
    f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  apply cring_add_left_cancel B (a := f.toFun A.zero)
  rw [cring_add_zero]
  exact h.symm

private theorem cringHom_map_neg {A B : CRing} (f : CRingHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply cring_add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, cring_add_neg, cringHom_map_zero, cring_add_neg]

private theorem cringHom_map_pow {A B : CRing} (f : CRingHom A B) (a : A.Carrier) (n : Nat) :
    f.toFun (cringPow A a n) = cringPow B (f.toFun a) n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih =>
    show f.toFun (A.mul (cringPow A a n) a) = B.mul (cringPow B (f.toFun a) n) (f.toFun a)
    rw [f.map_mul, ih]

private theorem cringFinSum_congr (B : CRing) {n : Nat} {f g : Fin n → B.Carrier}
    (h : ∀ i, f i = g i) : cringFinSum B f = cringFinSum B g :=
  congrArg (cringFinSum B) (funext h)

private theorem cringFinSum_zero (B : CRing) {n : Nat} (f : Fin n → B.Carrier)
    (h : ∀ i, f i = B.zero) : cringFinSum B f = B.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show B.add (cringFinSum B (fun i => f i.castSucc)) (f (Fin.last n)) = B.zero
    rw [ih _ (fun i => h i.castSucc), h (Fin.last n), B.zero_add]

private theorem cringFinSum_add (B : CRing) {n : Nat} (f g : Fin n → B.Carrier) :
    cringFinSum B (fun i => B.add (f i) (g i)) = B.add (cringFinSum B f) (cringFinSum B g) := by
  induction n with
  | zero => exact (B.zero_add B.zero).symm
  | succ n ih =>
    show B.add (cringFinSum B (fun i => B.add (f i.castSucc) (g i.castSucc)))
        (B.add (f (Fin.last n)) (g (Fin.last n))) =
      B.add (B.add (cringFinSum B (fun i => f i.castSucc)) (f (Fin.last n)))
        (B.add (cringFinSum B (fun i => g i.castSucc)) (g (Fin.last n)))
    rw [ih, B.add_assoc, B.add_assoc, ← B.add_assoc (cringFinSum B (fun i => g i.castSucc)),
      B.add_comm (cringFinSum B (fun i => g i.castSucc)) (f (Fin.last n)),
      B.add_assoc (f (Fin.last n))]

private theorem cringFinSum_mul_left (B : CRing) {n : Nat} (c : B.Carrier)
    (f : Fin n → B.Carrier) :
    B.mul c (cringFinSum B f) = cringFinSum B (fun i => B.mul c (f i)) := by
  induction n with
  | zero => exact cring_mul_zero B c
  | succ n ih =>
    show B.mul c (B.add (cringFinSum B (fun i => f i.castSucc)) (f (Fin.last n))) =
      B.add (cringFinSum B (fun i => B.mul c (f i.castSucc))) (B.mul c (f (Fin.last n)))
    rw [B.mul_add, ih]

private theorem cringFinSum_mul_right (B : CRing) {n : Nat} (f : Fin n → B.Carrier)
    (c : B.Carrier) :
    B.mul (cringFinSum B f) c = cringFinSum B (fun i => B.mul (f i) c) := by
  rw [B.mul_comm, cringFinSum_mul_left]
  exact cringFinSum_congr B fun i => B.mul_comm _ _

private theorem cringHom_map_finSum {A B : CRing} (φ : CRingHom A B) {n : Nat}
    (f : Fin n → A.Carrier) :
    φ.toFun (cringFinSum A f) = cringFinSum B (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact cringHom_map_zero φ
  | succ n ih =>
    show φ.toFun (A.add (cringFinSum A (fun i => f i.castSucc)) (f (Fin.last n))) =
      B.add (cringFinSum B (fun i => φ.toFun (f i.castSucc))) (φ.toFun (f (Fin.last n)))
    rw [φ.map_add, ih]

private theorem cringHom_comp_id {A B : CRing} (f : CRingHom A B) :
    CRingHom.comp f (CRingHom.id A) = f :=
  cringHom_ext fun _ => rfl

private theorem cringHom_id_comp {A B : CRing} (f : CRingHom A B) :
    CRingHom.comp (CRingHom.id B) f = f :=
  cringHom_ext fun _ => rfl

private theorem cringHom_comp_assoc {A B C D : CRing}
    (h : CRingHom C D) (g : CRingHom B C) (f : CRingHom A B) :
    CRingHom.comp (CRingHom.comp h g) f = CRingHom.comp h (CRingHom.comp g f) :=
  cringHom_ext fun _ => rfl

private theorem super_odd_add_zero (A : SuperCRing) (x : A.Odd) :
    A.oddAdd x A.oddZero = x := by
  rw [A.odd_add_comm, A.odd_zero_add]

private theorem super_odd_add_neg (A : SuperCRing) (x : A.Odd) :
    A.oddAdd x (A.oddNeg x) = A.oddZero := by
  rw [A.odd_add_comm, A.odd_neg_add]

private theorem super_odd_add_left_cancel (A : SuperCRing) {x y z : A.Odd}
    (h : A.oddAdd x y = A.oddAdd x z) : y = z := by
  have h1 := congrArg (A.oddAdd (A.oddNeg x)) h
  rw [← A.odd_add_assoc, ← A.odd_add_assoc, A.odd_neg_add, A.odd_zero_add, A.odd_zero_add] at h1
  exact h1

private theorem super_smul_oddZero (A : SuperCRing) (a : A.even.Carrier) :
    A.smul a A.oddZero = A.oddZero := by
  have h := A.smul_add a A.oddZero A.oddZero
  rw [A.odd_zero_add] at h
  apply super_odd_add_left_cancel A (x := A.smul a A.oddZero)
  rw [super_odd_add_zero]
  exact h.symm

private theorem super_zero_smul (A : SuperCRing) (x : A.Odd) :
    A.smul A.even.zero x = A.oddZero := by
  have h := A.add_smul A.even.zero A.even.zero x
  rw [A.even.zero_add] at h
  apply super_odd_add_left_cancel A (x := A.smul A.even.zero x)
  rw [super_odd_add_zero]
  exact h.symm

private theorem super_smul_oddNeg (A : SuperCRing) (a : A.even.Carrier) (x : A.Odd) :
    A.smul a (A.oddNeg x) = A.oddNeg (A.smul a x) := by
  apply super_odd_add_left_cancel A (x := A.smul a x)
  rw [← A.smul_add, super_odd_add_neg, super_smul_oddZero, super_odd_add_neg]

private theorem super_mulOO_smul_right (A : SuperCRing) (a : A.even.Carrier) (x y : A.Odd) :
    A.mulOO x (A.smul a y) = A.even.mul a (A.mulOO x y) := by
  rw [A.mulOO_antisymm x (A.smul a y), A.mulOO_smul_left, A.mulOO_antisymm x y,
    cring_mul_neg]

private theorem super_mulOO_zero_left (A : SuperCRing) (x : A.Odd) :
    A.mulOO A.oddZero x = A.even.zero := by
  have h := A.mulOO_add_left A.oddZero A.oddZero x
  rw [A.odd_zero_add] at h
  apply cring_add_left_cancel A.even (a := A.mulOO A.oddZero x)
  rw [cring_add_zero]
  exact h.symm

private theorem super_mulOO_zero_right (A : SuperCRing) (x : A.Odd) :
    A.mulOO x A.oddZero = A.even.zero := by
  rw [A.mulOO_antisymm, super_mulOO_zero_left, cring_neg_zero]

private theorem super_mulOO_neg_left (A : SuperCRing) (x y : A.Odd) :
    A.mulOO (A.oddNeg x) y = A.even.neg (A.mulOO x y) := by
  apply cring_add_left_cancel A.even (a := A.mulOO x y)
  rw [← A.mulOO_add_left, super_odd_add_neg, super_mulOO_zero_left, cring_add_neg]

private theorem super_mulOO_neg_right (A : SuperCRing) (x y : A.Odd) :
    A.mulOO x (A.oddNeg y) = A.even.neg (A.mulOO x y) := by
  rw [A.mulOO_antisymm x (A.oddNeg y), super_mulOO_neg_left, A.mulOO_antisymm x y]

private theorem superHom_ext {A B : SuperCRing} {f g : SuperCRingHom A B}
    (he : f.evenHom = g.evenHom) (ho : ∀ x, f.oddFun x = g.oddFun x) : f = g := by
  cases f; cases g
  dsimp only at he ho
  subst he
  have hof : _ = _ := funext ho
  cases hof; rfl

private theorem superHom_map_oddZero {A B : SuperCRing} (f : SuperCRingHom A B) :
    f.oddFun A.oddZero = B.oddZero := by
  have h := f.map_oddAdd A.oddZero A.oddZero
  rw [A.odd_zero_add] at h
  apply super_odd_add_left_cancel B (x := f.oddFun A.oddZero)
  rw [super_odd_add_zero]
  exact h.symm

private theorem superHom_comp_id {A B : SuperCRing} (f : SuperCRingHom A B) :
    SuperCRingHom.comp f (SuperCRingHom.id A) = f :=
  superHom_ext (cringHom_comp_id _) fun _ => rfl

private theorem superHom_id_comp {A B : SuperCRing} (f : SuperCRingHom A B) :
    SuperCRingHom.comp (SuperCRingHom.id B) f = f :=
  superHom_ext (cringHom_id_comp _) fun _ => rfl

private theorem superHom_comp_assoc {A B C D : SuperCRing}
    (h : SuperCRingHom C D) (g : SuperCRingHom B C) (f : SuperCRingHom A B) :
    SuperCRingHom.comp (SuperCRingHom.comp h g) f =
      SuperCRingHom.comp h (SuperCRingHom.comp g f) :=
  superHom_ext (cringHom_comp_assoc _ _ _) fun _ => rfl

private theorem affNat_ext {F G : AffPSh} {α β : AffNat F G}
    (h : ∀ B x, α.app B x = β.app B x) : α = β := by
  cases α; cases β
  have hf : _ = _ := funext fun B => funext fun x => h B x
  cases hf; rfl

private theorem saffNat_ext {F G : SAffPSh} {α β : SAffNat F G}
    (h : ∀ A x, α.app A x = β.app A x) : α = β := by
  cases α; cases β
  have hf : _ = _ := funext fun A => funext fun x => h A x
  cases hf; rfl

/-! ### `InOddSq`, `ROp`, and Nilpotency Helpers -/

private theorem inOddSq_neg {A : SuperCRing} {a : A.even.Carrier} (h : InOddSq A a) :
    InOddSq A (A.even.neg a) := by
  induction h with
  | zero => rw [cring_neg_zero]; exact InOddSq.zero
  | prod x y => rw [← A.mulOO_antisymm y x]; exact InOddSq.prod y x
  | add _ _ iha ihb => rw [cring_neg_add]; exact InOddSq.add iha ihb

private theorem inOddSq_mul_left {A : SuperCRing} (r : A.even.Carrier) {a : A.even.Carrier}
    (h : InOddSq A a) : InOddSq A (A.even.mul r a) := by
  induction h with
  | zero => rw [cring_mul_zero]; exact InOddSq.zero
  | prod x y => rw [← A.mulOO_smul_left r x y]; exact InOddSq.prod (A.smul r x) y
  | add _ _ iha ihb => rw [A.even.mul_add]; exact InOddSq.add iha ihb

private theorem inOddSq_map {A B : SuperCRing} (f : SuperCRingHom A B) {a : A.even.Carrier}
    (h : InOddSq A a) : InOddSq B (f.evenHom.toFun a) := by
  induction h with
  | zero => rw [cringHom_map_zero]; exact InOddSq.zero
  | prod x y => rw [f.map_mulOO]; exact InOddSq.prod (f.oddFun x) (f.oddFun y)
  | add _ _ iha ihb => rw [f.evenHom.map_add]; exact InOddSq.add iha ihb

private theorem oddSqRel_refl (A : SuperCRing) (a : A.even.Carrier) : oddSqRel A a a := by
  show InOddSq A (A.even.add a (A.even.neg a))
  rw [cring_add_neg]; exact InOddSq.zero

private theorem oddSqRel_symm (A : SuperCRing) {a b : A.even.Carrier} (h : oddSqRel A a b) :
    oddSqRel A b a := by
  show InOddSq A (A.even.add b (A.even.neg a))
  have h1 := inOddSq_neg h
  rw [cring_neg_add, cring_neg_neg, A.even.add_comm] at h1
  exact h1

private theorem oddSqRel_trans (A : SuperCRing) {a b c : A.even.Carrier}
    (hab : oddSqRel A a b) (hbc : oddSqRel A b c) : oddSqRel A a c := by
  show InOddSq A (A.even.add a (A.even.neg c))
  have h := InOddSq.add hab hbc
  have heq : A.even.add (A.even.add a (A.even.neg b)) (A.even.add b (A.even.neg c)) =
      A.even.add a (A.even.neg c) := by
    rw [A.even.add_assoc, ← A.even.add_assoc (A.even.neg b) b, A.even.neg_add, A.even.zero_add]
  rw [heq] at h
  exact h

private theorem oddSqRel_of_quot_eq {A : SuperCRing} {a b : A.even.Carrier}
    (h : Quot.mk (oddSqRel A) a = Quot.mk (oddSqRel A) b) : oddSqRel A a b := by
  have hP : Quot.lift (fun x => oddSqRel A a x) (fun x y hxy =>
      propext ⟨fun hax => oddSqRel_trans A hax hxy,
        fun hay => oddSqRel_trans A hay (oddSqRel_symm A hxy)⟩) (Quot.mk (oddSqRel A) a) :=
    oddSqRel_refl A a
  rw [h] at hP
  exact hP

/-- Inductive characterization of linear combinations of monomials `u^i v^j` of total degree `k`. -/
private inductive CombPow (B : CRing) (u v : B.Carrier) : Nat → B.Carrier → Prop
  | zero {k : Nat} : CombPow B u v k B.zero
  | term {k : Nat} (i j : Nat) (h : i + j = k) (c : B.Carrier) :
      CombPow B u v k (B.mul c (B.mul (cringPow B u i) (cringPow B v j)))
  | add {k : Nat} {x y : B.Carrier} :
      CombPow B u v k x → CombPow B u v k y → CombPow B u v k (B.add x y)

private theorem combPow_step (B : CRing) (u v : B.Carrier) {k : Nat} {w : B.Carrier}
    (hw : CombPow B u v k w) : CombPow B u v (k + 1) (B.mul w (B.add u v)) := by
  induction hw with
  | zero => rw [cring_zero_mul]; exact CombPow.zero
  | term i j hij c =>
    rw [B.mul_add]
    apply CombPow.add
    · have h1 : B.mul (B.mul c (B.mul (cringPow B u i) (cringPow B v j))) u =
          B.mul c (B.mul (cringPow B u (i + 1)) (cringPow B v j)) := by
        show _ = B.mul c (B.mul (B.mul (cringPow B u i) u) (cringPow B v j))
        rw [B.mul_assoc c, B.mul_assoc (cringPow B u i), B.mul_comm (cringPow B v j) u,
          ← B.mul_assoc (cringPow B u i) u]
      rw [h1]
      exact CombPow.term (i + 1) j (by omega) c
    · have h2 : B.mul (B.mul c (B.mul (cringPow B u i) (cringPow B v j))) v =
          B.mul c (B.mul (cringPow B u i) (cringPow B v (j + 1))) := by
        show _ = B.mul c (B.mul (cringPow B u i) (B.mul (cringPow B v j) v))
        rw [B.mul_assoc c, B.mul_assoc (cringPow B u i)]
      rw [h2]
      exact CombPow.term i (j + 1) (by omega) c
  | add _ _ ihx ihy =>
    rw [cring_add_mul]
    exact CombPow.add ihx ihy

private theorem combPow_pow_add (B : CRing) (u v : B.Carrier) (k : Nat) :
    CombPow B u v k (cringPow B (B.add u v) k) := by
  induction k with
  | zero =>
    have h1 : B.one = B.mul B.one (B.mul (cringPow B u 0) (cringPow B v 0)) := by
      show B.one = B.mul B.one (B.mul B.one B.one)
      rw [B.one_mul, B.one_mul]
    show CombPow B u v 0 B.one
    rw [h1]
    exact CombPow.term 0 0 rfl B.one
  | succ k ih =>
    exact combPow_step B u v ih

private theorem cringPow_eq_zero_of_le (B : CRing) (u : B.Carrier) {m i : Nat}
    (hm : cringPow B u m = B.zero) (hmi : m ≤ i) : cringPow B u i = B.zero := by
  have heq : i = m + (i - m) := by omega
  rw [heq, cringPow_add, hm, cring_zero_mul]

private theorem nilpotent_add (B : CRing) {u v : B.Carrier}
    (hu : ∃ m, cringPow B u m = B.zero) (hv : ∃ n, cringPow B v n = B.zero) :
    ∃ k, cringPow B (B.add u v) k = B.zero := by
  rcases hu with ⟨m, hm⟩
  rcases hv with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  have hcomb := combPow_pow_add B u v (m + n)
  have hzero : ∀ {w}, CombPow B u v (m + n) w → w = B.zero := by
    intro w hw
    induction hw with
    | zero => rfl
    | term i j hij c =>
      cases Nat.decLe m i with
      | isTrue hmi =>
        rw [cringPow_eq_zero_of_le B u hm hmi, cring_zero_mul, cring_mul_zero]
      | isFalse hmi =>
        have hnj : n ≤ j := by omega
        rw [cringPow_eq_zero_of_le B v hn hnj, cring_mul_zero, cring_mul_zero]
    | add _ _ ihx ihy => rw [ihx, ihy, B.zero_add]
  exact hzero hcomb

private theorem inOddSq_nilpotent {A : SuperCRing} {u : A.even.Carrier} (h : InOddSq A u) :
    ∃ m : Nat, cringPow A.even u m = A.even.zero := by
  induction h with
  | zero => exact ⟨1, by show A.even.mul A.even.one A.even.zero = A.even.zero; exact A.even.one_mul _⟩
  | prod x y =>
    refine ⟨2, ?_⟩
    show A.even.mul (A.even.mul A.even.one (A.mulOO x y)) (A.mulOO x y) = A.even.zero
    rw [A.even.one_mul, ← super_mulOO_smul_right, A.mulOO_assoc x y y, A.mulOO_self,
      super_zero_smul, super_mulOO_zero_right]
  | add _ _ iha ihb => exact nilpotent_add A.even iha ihb

/-- Geometric-series inverse of `1 - u` when `u^m = 0`. -/
private def geomSeries (B : CRing) (u : B.Carrier) : Nat → B.Carrier
  | 0 => B.zero
  | m + 1 => B.add (geomSeries B u m) (cringPow B u m)

private theorem geomSeries_mul (B : CRing) (u : B.Carrier) (m : Nat) :
    B.mul (B.add B.one (B.neg u)) (geomSeries B u m) =
      B.add B.one (B.neg (cringPow B u m)) := by
  induction m with
  | zero =>
    show B.mul (B.add B.one (B.neg u)) B.zero = B.add B.one (B.neg B.one)
    rw [cring_mul_zero, cring_add_neg]
  | succ m ih =>
    show B.mul (B.add B.one (B.neg u)) (B.add (geomSeries B u m) (cringPow B u m)) =
      B.add B.one (B.neg (B.mul (cringPow B u m) u))
    rw [B.mul_add, ih, cring_add_mul, B.one_mul, cring_neg_mul, B.mul_comm u,
      B.add_assoc, ← B.add_assoc (B.neg (cringPow B u m)), B.neg_add, B.zero_add]

private theorem unit_of_one_sub_nilpotent (B : CRing) (a : B.Carrier)
    (h : ∃ m, cringPow B (B.add B.one (B.neg a)) m = B.zero) :
    ∃ inv : B.Carrier, B.mul a inv = B.one := by
  rcases h with ⟨m, hm⟩
  refine ⟨geomSeries B (B.add B.one (B.neg a)) m, ?_⟩
  have h1 := geomSeries_mul B (B.add B.one (B.neg a)) m
  have ha : B.add B.one (B.neg (B.add B.one (B.neg a))) = a := by
    rw [cring_neg_add, cring_neg_neg, ← B.add_assoc, cring_add_neg, B.zero_add]
  rw [ha, hm, cring_neg_zero, cring_add_zero] at h1
  exact h1

private theorem ROpHom_id (A : SuperCRing) :
    ROpHom (SuperCRingHom.id A) = CRingHom.id (ROp A) :=
  cringHom_ext fun x => Quot.inductionOn x fun _ => rfl

private theorem ROpHom_comp {A B C : SuperCRing}
    (g : SuperCRingHom B C) (f : SuperCRingHom A B) :
    ROpHom (SuperCRingHom.comp g f) = CRingHom.comp (ROpHom g) (ROpHom f) :=
  cringHom_ext fun x => Quot.inductionOn x fun _ => rfl

private theorem ROpHom_quot {A B : SuperCRing} (f : SuperCRingHom A B) :
    CRingHom.comp (ROpHom f) (ROpQuot A) = CRingHom.comp (ROpQuot B) f.evenHom :=
  cringHom_ext fun _ => rfl

private theorem inOddSq_zero_of_mulOO_zero {A : SuperCRing} {a : A.even.Carrier}
    (h : InOddSq A a) (hodd : ∀ x y : A.Odd, A.mulOO x y = A.even.zero) : a = A.even.zero := by
  induction h with
  | zero => rfl
  | prod x y => exact hodd x y
  | add _ _ iha ihb => rw [iha, ihb, A.even.zero_add]

private theorem inOddSq_iOp {B : CRing} {a : B.Carrier} (h : InOddSq (iOp B) a) :
    a = B.zero :=
  inOddSq_zero_of_mulOO_zero h fun _ _ => rfl

/-- Inverse isomorphism `R^op(i^op(B)) → B`. -/
private def ROp_iOp_inv (B : CRing) : CRingHom (ROp (iOp B)) B where
  toFun := Quot.lift (fun b => b) (fun _ _ h => cring_sub_eq_zero B (inOddSq_iOp h))
  map_one := rfl
  map_add x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_mul x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private theorem ROp_iOp_inv_quot (B : CRing) :
    CRingHom.comp (ROp_iOp_inv B) (ROpQuot (iOp B)) = CRingHom.id B :=
  cringHom_ext fun _ => rfl

private theorem ROp_iOp_quot_inv (B : CRing) :
    CRingHom.comp (ROpQuot (iOp B)) (ROp_iOp_inv B) = CRingHom.id (ROp (iOp B)) :=
  cringHom_ext fun x => Quot.inductionOn x fun _ => rfl

private theorem ROp_iOp_inv_nat {B C : CRing} (f : CRingHom B C) :
    CRingHom.comp (ROp_iOp_inv C) (ROpHom (iOpHom f)) = CRingHom.comp f (ROp_iOp_inv B) :=
  cringHom_ext fun x => Quot.inductionOn x fun _ => rfl

/-! ## Section 1: Part 1 — Base Adjoint Triple (`i^op ⊣ L^op`, `R^op ⊣ i^op`, `i^op` fully faithful) -/

private def evenToSuper (A : SuperCRing) : SuperCRingHom (iOp (LOp A)) A where
  evenHom := CRingHom.id A.even
  oddFun _ := A.oddZero
  map_oddAdd _ _ := (A.odd_zero_add A.oddZero).symm
  map_smul a _ := (super_smul_oddZero A a).symm
  map_mulOO _ _ := (super_mulOO_zero_left A A.oddZero).symm

private def superToROp (A : SuperCRing) : SuperCRingHom A (iOp (ROp A)) where
  evenHom := ROpQuot A
  oddFun _ := PUnit.unit
  map_oddAdd _ _ := rfl
  map_smul _ _ := rfl
  map_mulOO x y := Quot.sound (by
    show InOddSq A (A.even.add (A.mulOO x y) (A.even.neg A.even.zero))
    rw [cring_neg_zero, cring_add_zero]
    exact InOddSq.prod x y)

private def adj_iOp_LOp (B : CRing) (A : SuperCRing) :
    Bijection (SuperCRingHom (iOp B) A) (CRingHom B (LOp A)) where
  toFun f := f.evenHom
  invFun g := {
    evenHom := g
    oddFun := fun _ => A.oddZero
    map_oddAdd := fun _ _ => (A.odd_zero_add A.oddZero).symm
    map_smul := fun a _ => (super_smul_oddZero A (g.toFun a)).symm
    map_mulOO := fun _ _ => by
      change g.toFun B.zero = A.mulOO A.oddZero A.oddZero
      rw [cringHom_map_zero, super_mulOO_zero_left]; rfl
  }
  left_inv f := superHom_ext rfl fun x => by
    cases x
    exact (superHom_map_oddZero f).symm
  right_inv _ := rfl

private def adj_ROp_iOp (A : SuperCRing) (B : CRing) :
    Bijection (SuperCRingHom A (iOp B)) (CRingHom (ROp A) B) where
  toFun f := {
    toFun := Quot.lift f.evenHom.toFun fun a₁ a₂ ha => by
      have hmap : ∀ {u}, InOddSq A u → f.evenHom.toFun u = B.zero := fun hu =>
        inOddSq_iOp (inOddSq_map f hu)
      have h0 := hmap ha
      rw [f.evenHom.map_add, cringHom_map_neg] at h0
      exact cring_sub_eq_zero B h0
    map_one := f.evenHom.map_one
    map_add := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
      f.evenHom.map_add a b
    map_mul := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
      f.evenHom.map_mul a b
  }
  invFun g := {
    evenHom := CRingHom.comp g (ROpQuot A)
    oddFun := fun _ => PUnit.unit
    map_oddAdd := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_mulOO := fun x y => by
      change g.toFun (Quot.mk (oddSqRel A) (A.mulOO x y)) = B.zero
      have hq : Quot.mk (oddSqRel A) (A.mulOO x y) = (ROp A).zero := Quot.sound (by
        show InOddSq A (A.even.add (A.mulOO x y) (A.even.neg A.even.zero))
        rw [cring_neg_zero, cring_add_zero]; exact InOddSq.prod x y)
      rw [hq, cringHom_map_zero]
  }
  left_inv f := superHom_ext (cringHom_ext fun _ => rfl) fun _ => rfl
  right_inv g := cringHom_ext fun x => Quot.inductionOn x fun _ => rfl

private def ff_iOp (B C : CRing) :
    Bijection (CRingHom B C) (SuperCRingHom (iOp B) (iOp C)) where
  toFun := iOpHom
  invFun f := f.evenHom
  left_inv _ := rfl
  right_inv _ := superHom_ext rfl fun _ => rfl

/-! ## Section 2: Part 2 — Adjoint Quintuple `L_! ⊣ L^* ⊣ i^* ⊣ R^* ⊣ R_*` -/

private def adj_LShriek_LPull (F : SAffPSh) (G : AffPSh) :
    Bijection (AffNat (LShriek F) G) (SAffNat F (LPull G)) where
  toFun α := {
    app := fun A x => α.app (LOp A) (Quot.mk (LShriekRel F (LOp A)) ⟨A, CRingHom.id (LOp A), x⟩)
    naturality := fun {A₁ A₂} u x => by
      have hstep : Quot.mk (LShriekRel F (LOp A₂)) ⟨A₁, LOpHom u, x⟩ =
          Quot.mk (LShriekRel F (LOp A₂)) ⟨A₂, CRingHom.id (LOp A₂), F.map u x⟩ := by
        have hs := LShriekRel.step u (CRingHom.id (LOp A₂)) x
        rw [cringHom_id_comp] at hs
        exact Quot.sound hs
      have hnat := α.naturality (LOpHom u) (Quot.mk (LShriekRel F (LOp A₁)) ⟨A₁, CRingHom.id (LOp A₁), x⟩)
      show α.app (LOp A₂) (Quot.mk _ ⟨A₂, CRingHom.id (LOp A₂), F.map u x⟩) =
        G.map (LOpHom u) (α.app (LOp A₁) (Quot.mk _ ⟨A₁, CRingHom.id (LOp A₁), x⟩))
      rw [← hstep]
      have hcomp : CRingHom.comp (LOpHom u) (CRingHom.id (LOp A₁)) = LOpHom u := cringHom_comp_id _
      have h1 : (LShriek F).map (LOpHom u) (Quot.mk (LShriekRel F (LOp A₁)) ⟨A₁, CRingHom.id (LOp A₁), x⟩) =
          Quot.mk (LShriekRel F (LOp A₂)) ⟨A₁, LOpHom u, x⟩ := by
        show Quot.mk (LShriekRel F (LOp A₂)) ⟨A₁, CRingHom.comp (LOpHom u) (CRingHom.id (LOp A₁)), x⟩ = _
        rw [hcomp]
      rw [← h1]
      exact hnat
  }
  invFun β := {
    app := fun B => Quot.lift (fun t => G.map t.hom (β.app t.src t.elem)) fun _ _ hr => by
      cases hr with
      | @step A₁ _ u g x =>
        exact (G.map_comp g (LOpHom u) (β.app A₁ x)).trans (congrArg (G.map g) (β.naturality u x).symm)
    naturality := fun {B C} h q => Quot.inductionOn q fun t => by
      show G.map (CRingHom.comp h t.hom) (β.app t.src t.elem) = G.map h (G.map t.hom (β.app t.src t.elem))
      exact G.map_comp h t.hom _
  }
  left_inv α := affNat_ext fun B q => Quot.inductionOn q fun t => by
    have hnat := α.naturality t.hom (Quot.mk (LShriekRel F (LOp t.src)) ⟨t.src, CRingHom.id (LOp t.src), t.elem⟩)
    refine hnat.symm.trans (congrArg (α.app B) ?_)
    show Quot.mk (LShriekRel F B) ⟨t.src, CRingHom.comp t.hom (CRingHom.id (LOp t.src)), t.elem⟩ =
      Quot.mk (LShriekRel F B) t
    rw [cringHom_comp_id]
  right_inv β := saffNat_ext fun A x => G.map_id (LOp A) (β.app A x)

private def adj_LPull_IPull (G : AffPSh) (F : SAffPSh) :
    Bijection (SAffNat (LPull G) F) (AffNat G (IPull F)) where
  toFun α := {
    app := fun B x => α.app (iOp B) x
    naturality := fun f x => α.naturality (iOpHom f) x
  }
  invFun β := {
    app := fun A x => F.map (evenToSuper A) (β.app (LOp A) x)
    naturality := fun {A₁ A₂} f x => by
      have hcomm : SuperCRingHom.comp (evenToSuper A₂) (iOpHom (LOpHom f)) =
          SuperCRingHom.comp f (evenToSuper A₁) :=
        superHom_ext (cringHom_ext fun _ => rfl) fun _ => (superHom_map_oddZero f).symm
      have h1 : F.map (evenToSuper A₂) (β.app (LOp A₂) (G.map (LOpHom f) x)) =
          F.map (evenToSuper A₂) (F.map (iOpHom (LOpHom f)) (β.app (LOp A₁) x)) :=
        congrArg (F.map (evenToSuper A₂)) (β.naturality (LOpHom f) x)
      exact h1.trans ((F.map_comp _ _ _).symm.trans ((congrArg (fun m => F.map m _) hcomm).trans (F.map_comp _ _ _)))
  }
  left_inv α := saffNat_ext fun A x =>
    (α.naturality (evenToSuper A) x).symm.trans (congrArg (α.app A) (G.map_id (LOp A) x))
  right_inv β := affNat_ext fun B x => by
    dsimp only
    have hid : evenToSuper (iOp B) = SuperCRingHom.id (iOp B) :=
      superHom_ext rfl fun _ => rfl
    rw [hid]
    exact F.map_id (iOp B) (β.app B x)

private def adj_IPull_RPull (F : SAffPSh) (G : AffPSh) :
    Bijection (AffNat (IPull F) G) (SAffNat F (RPull G)) where
  toFun α := {
    app := fun A x => α.app (ROp A) (F.map (superToROp A) x)
    naturality := fun {A₁ A₂} f x => by
      have hcomm : SuperCRingHom.comp (superToROp A₂) f =
          SuperCRingHom.comp (iOpHom (ROpHom f)) (superToROp A₁) :=
        superHom_ext (ROpHom_quot f).symm fun _ => rfl
      have h1 : F.map (superToROp A₂) (F.map f x) =
          F.map (iOpHom (ROpHom f)) (F.map (superToROp A₁) x) :=
        (F.map_comp _ _ _).symm.trans ((congrArg (fun m => F.map m x) hcomm).trans (F.map_comp _ _ _))
      exact (congrArg (α.app (ROp A₂)) h1).trans (α.naturality (ROpHom f) (F.map (superToROp A₁) x))
  }
  invFun β := {
    app := fun B x => G.map (ROp_iOp_inv B) (β.app (iOp B) x)
    naturality := fun {B C} f x => by
      have h1 : G.map (ROp_iOp_inv C) (β.app (iOp C) (F.map (iOpHom f) x)) =
          G.map (ROp_iOp_inv C) (G.map (ROpHom (iOpHom f)) (β.app (iOp B) x)) :=
        congrArg (G.map (ROp_iOp_inv C)) (β.naturality (iOpHom f) x)
      exact h1.trans ((G.map_comp _ _ _).symm.trans ((congrArg (fun m => G.map m _) (ROp_iOp_inv_nat f)).trans (G.map_comp _ _ _)))
  }
  left_inv α := affNat_ext fun B x => by
    have hid : SuperCRingHom.comp (iOpHom (ROp_iOp_inv B)) (superToROp (iOp B)) =
        SuperCRingHom.id (iOp B) :=
      superHom_ext (ROp_iOp_inv_quot B) fun _ => rfl
    have h1 := (α.naturality (ROp_iOp_inv B) (F.map (superToROp (iOp B)) x)).symm
    refine h1.trans (congrArg (α.app B) ?_)
    exact (F.map_comp _ _ _).symm.trans ((congrArg (fun m => F.map m x) hid).trans (F.map_id (iOp B) x))
  right_inv β := saffNat_ext fun A x => by
    have hid : CRingHom.comp (ROp_iOp_inv (ROp A)) (ROpHom (superToROp A)) =
        CRingHom.id (ROp A) :=
      cringHom_ext fun q => Quot.inductionOn q fun _ => rfl
    have h1 : G.map (ROp_iOp_inv (ROp A)) (β.app (iOp (ROp A)) (F.map (superToROp A) x)) =
        G.map (ROp_iOp_inv (ROp A)) (G.map (ROpHom (superToROp A)) (β.app A x)) :=
      congrArg (G.map (ROp_iOp_inv (ROp A))) (β.naturality (superToROp A) x)
    exact h1.trans ((G.map_comp _ _ _).symm.trans ((congrArg (fun m => G.map m _) hid).trans (G.map_id (ROp A) _)))

private def adj_RPull_RStar (G : AffPSh) (F : SAffPSh) :
    Bijection (SAffNat (RPull G) F) (AffNat G (RStar F)) where
  toFun α := {
    app := fun B x => {
      app := fun A y => α.app A (G.map y.down x)
      naturality := fun {A₁ A₂} f y =>
        (congrArg (α.app A₂) (G.map_comp (ROpHom f) y.down x)).trans (α.naturality f (G.map y.down x))
    }
    naturality := fun {B C} f x => saffNat_ext fun A y => by
      show α.app A (G.map y.down (G.map f x)) = α.app A (G.map (CRingHom.comp y.down f) x)
      rw [G.map_comp]
  }
  invFun β := {
    app := fun A x => (β.app (ROp A) x).app A (ULift.up (CRingHom.id (ROp A)))
    naturality := fun {A₁ A₂} f x => by
      have h1 := congrArg (fun η => η.app A₂ (ULift.up (CRingHom.id (ROp A₂)))) (β.naturality (ROpHom f) x)
      have h2 := (β.app (ROp A₁) x).naturality f (ULift.up (CRingHom.id (ROp A₁)))
      refine h1.trans (Eq.trans ?_ h2)
      apply congrArg ((β.app (ROp A₁) x).app A₂)
      exact congrArg ULift.up ((cringHom_id_comp _).trans (cringHom_comp_id _).symm)
  }
  left_inv α := saffNat_ext fun A x => congrArg (α.app A) (G.map_id (ROp A) x)
  right_inv β := affNat_ext fun B x => saffNat_ext fun A y => by
    have h1 := congrArg (fun η => η.app A (ULift.up (CRingHom.id (ROp A)))) (β.naturality y.down x)
    refine h1.trans (congrArg ((β.app B x).app A) ?_)
    cases y
    exact congrArg ULift.up (cringHom_id_comp _)

private def iso_IPull_LPull (G : AffPSh) : AffIso (IPull (LPull G)) G where
  hom := AffNat.id G
  inv := AffNat.id G
  hom_inv := rfl
  inv_hom := rfl

private def iso_IPull_RPull (G : AffPSh) : AffIso (IPull (RPull G)) G where
  hom := {
    app := fun B x => G.map (ROp_iOp_inv B) x
    naturality := fun {B C} f x =>
      (G.map_comp (ROp_iOp_inv C) (ROpHom (iOpHom f)) x).symm.trans
        ((congrArg (fun m => G.map m x) (ROp_iOp_inv_nat f)).trans (G.map_comp f (ROp_iOp_inv B) x))
  }
  inv := {
    app := fun B x => G.map (ROpQuot (iOp B)) x
    naturality := fun {B C} f x =>
      (G.map_comp (ROpQuot (iOp C)) f x).symm.trans
        ((congrArg (fun m => G.map m x) (ROpHom_quot (iOpHom f)).symm).trans
          (G.map_comp (ROpHom (iOpHom f)) (ROpQuot (iOp B)) x))
  }
  hom_inv := affNat_ext fun B x =>
    (G.map_comp (ROpQuot (iOp B)) (ROp_iOp_inv B) x).symm.trans
      ((congrArg (fun m => G.map m x) (ROp_iOp_quot_inv B)).trans (G.map_id (ROp (iOp B)) x))
  inv_hom := affNat_ext fun B x =>
    (G.map_comp (ROp_iOp_inv B) (ROpQuot (iOp B)) x).symm.trans
      ((congrArg (fun m => G.map m x) (ROp_iOp_inv_quot B)).trans (G.map_id B x))

/-! ## Section 3: Part 3 — Top Three Functors Restrict on Affine (Super)schemes -/

private def iso_LShriek_specSAff (A : SuperCRing) :
    AffIso (LShriek (specSAff A)) (specAff (LOp A)) where
  hom := {
    app := fun _ => Quot.lift (fun t => ULift.up (CRingHom.comp t.hom (LOpHom t.elem.down)))
      fun _ _ hr => by
        cases hr with
        | step u g x => exact congrArg ULift.up (cringHom_comp_assoc g (LOpHom u) (LOpHom x.down))
    naturality := fun _ q => Quot.inductionOn q fun _ =>
      congrArg ULift.up (cringHom_comp_assoc _ _ _).symm
  }
  inv := {
    app := fun B x => Quot.mk (LShriekRel (specSAff A) B) ⟨A, x.down, ULift.up (SuperCRingHom.id A)⟩
    naturality := fun _ _ => rfl
  }
  hom_inv := affNat_ext fun B q => Quot.inductionOn q fun t => by
    show Quot.mk (LShriekRel (specSAff A) B)
      ⟨A, CRingHom.comp t.hom (LOpHom t.elem.down), ULift.up (SuperCRingHom.id A)⟩ = Quot.mk _ t
    have hs := LShriekRel.step (F := specSAff A) t.elem.down t.hom (ULift.up (SuperCRingHom.id A))
    have hcomp : SuperCRingHom.comp t.elem.down (SuperCRingHom.id A) = t.elem.down :=
      superHom_comp_id _
    have hs' : LShriekRel (specSAff A) B
        ⟨A, CRingHom.comp t.hom (LOpHom t.elem.down), ULift.up (SuperCRingHom.id A)⟩ t := by
      cases t with
      | mk src hom elem =>
        cases elem with
        | up f =>
          have hmap : (specSAff A).map f (ULift.up (SuperCRingHom.id A)) = ULift.up f :=
            congrArg ULift.up hcomp
          rw [← hmap]
          exact hs
    exact Quot.sound hs'
  inv_hom := affNat_ext fun _ x => congrArg ULift.up (cringHom_comp_id x.down)

private def iso_LPull_specAff (B : CRing) :
    SAffIso (LPull (specAff B)) (specSAff (iOp B)) where
  hom := {
    app := fun A x => ULift.up ((adj_iOp_LOp B A).invFun x.down)
    naturality := fun f _ => congrArg ULift.up (superHom_ext rfl fun _ =>
      (superHom_map_oddZero f).symm)
  }
  inv := {
    app := fun A x => ULift.up ((adj_iOp_LOp B A).toFun x.down)
    naturality := fun _ _ => rfl
  }
  hom_inv := saffNat_ext fun _ _ => rfl
  inv_hom := saffNat_ext fun A x => congrArg ULift.up ((adj_iOp_LOp B A).left_inv x.down)

private def iso_IPull_specSAff (A : SuperCRing) :
    AffIso (IPull (specSAff A)) (specAff (ROp A)) where
  hom := {
    app := fun B x => ULift.up ((adj_ROp_iOp A B).toFun x.down)
    naturality := fun _ _ => congrArg ULift.up (cringHom_ext fun q => Quot.inductionOn q fun _ => rfl)
  }
  inv := {
    app := fun B x => ULift.up ((adj_ROp_iOp A B).invFun x.down)
    naturality := fun _ _ => congrArg ULift.up (superHom_ext (cringHom_comp_assoc _ _ _).symm fun _ => rfl)
  }
  hom_inv := affNat_ext fun B x => congrArg ULift.up ((adj_ROp_iOp A B).left_inv x.down)
  inv_hom := affNat_ext fun B x => congrArg ULift.up ((adj_ROp_iOp A B).right_inv x.down)

/-! ## Section 4: Part 4 — `R^*` and `R_*` Preserve Zariski / Super-Zariski Sheaves -/

private theorem cringPow_mul_inv (C : CRing) (a b : C.Carrier) (hab : C.mul a b = C.one) (n : Nat) :
    C.mul (cringPow C a n) (cringPow C b n) = C.one := by
  rw [← cringPow_mul, hab, cringPow_one]

/-- Universal property of `locRing B f`: extending `φ : B → C` when `φ(f)` is invertible. -/
private def locRingLift (B C : CRing) (f : B.Carrier) (φ : CRingHom B C)
    (inv_f : C.Carrier) (hinv : C.mul (φ.toFun f) inv_f = C.one) : CRingHom (locRing B f) C where
  toFun := Quot.lift (fun p => C.mul (φ.toFun p.1) (cringPow C inv_f p.2))
    fun p q ⟨k, hk⟩ => by
      have hφ := congrArg φ.toFun hk
      simp only [φ.map_mul, cringHom_map_pow] at hφ
      have hmul := congrArg (fun t => C.mul t (cringPow C inv_f (k + p.2 + q.2))) hφ
      have hsimp : ∀ (x : C.Carrier) (m n : Nat),
          C.mul (C.mul (cringPow C (φ.toFun f) k) (C.mul (cringPow C (φ.toFun f) m) x))
            (cringPow C inv_f (k + n + m)) = C.mul x (cringPow C inv_f n) := by
        intro x m n
        have hc : ∀ (a b c d e : C.Carrier),
            C.mul a d = C.one → C.mul b e = C.one →
            C.mul (C.mul a (C.mul b x)) (C.mul (C.mul d c) e) = C.mul x c := by
          intro a b c d e had hbe
          rw [C.mul_assoc a (C.mul b x), C.mul_comm (C.mul b x),
            ← C.mul_assoc a (C.mul (C.mul d c) e),
            ← C.mul_assoc a (C.mul d c) e, ← C.mul_assoc a d c, had, C.one_mul,
            C.mul_assoc c e (C.mul b x), C.mul_comm c,
            ← C.mul_assoc e b x, C.mul_comm e b, hbe, C.one_mul]
        rw [cringPow_add, cringPow_add]
        exact hc _ _ _ _ _ (cringPow_mul_inv C _ _ hinv k) (cringPow_mul_inv C _ _ hinv m)
      have h1 := hsimp (φ.toFun p.1) q.2 p.2
      have h2 := hsimp (φ.toFun q.1) p.2 q.2
      have hcomm : k + p.2 + q.2 = k + q.2 + p.2 := by omega
      rw [h1] at hmul
      rw [hcomm, h2] at hmul
      exact hmul
  map_one := by
    show C.mul (φ.toFun B.one) C.one = C.one
    rw [φ.map_one, C.one_mul]
  map_add x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    show C.mul (φ.toFun (B.add (B.mul (cringPow B f q.2) p.1) (B.mul (cringPow B f p.2) q.1)))
        (cringPow C inv_f (p.2 + q.2)) =
      C.add (C.mul (φ.toFun p.1) (cringPow C inv_f p.2)) (C.mul (φ.toFun q.1) (cringPow C inv_f q.2))
    rw [φ.map_add, φ.map_mul, φ.map_mul, cringHom_map_pow, cringHom_map_pow,
      cringPow_add, cring_add_mul]
    have hL : C.mul (C.mul (cringPow C (φ.toFun f) q.2) (φ.toFun p.1))
        (C.mul (cringPow C inv_f p.2) (cringPow C inv_f q.2)) =
      C.mul (φ.toFun p.1) (cringPow C inv_f p.2) := by
      rw [C.mul_comm (cringPow C inv_f p.2) (cringPow C inv_f q.2),
        C.mul_assoc (cringPow C (φ.toFun f) q.2) (φ.toFun p.1),
        C.mul_comm (φ.toFun p.1), ← C.mul_assoc (cringPow C (φ.toFun f) q.2),
        ← C.mul_assoc (cringPow C (φ.toFun f) q.2) (cringPow C inv_f q.2),
        cringPow_mul_inv C _ _ hinv q.2, C.one_mul, C.mul_comm]
    have hR : C.mul (C.mul (cringPow C (φ.toFun f) p.2) (φ.toFun q.1))
        (C.mul (cringPow C inv_f p.2) (cringPow C inv_f q.2)) =
      C.mul (φ.toFun q.1) (cringPow C inv_f q.2) := by
      rw [C.mul_assoc (cringPow C (φ.toFun f) p.2) (φ.toFun q.1),
        C.mul_comm (φ.toFun q.1), ← C.mul_assoc (cringPow C (φ.toFun f) p.2),
        ← C.mul_assoc (cringPow C (φ.toFun f) p.2) (cringPow C inv_f p.2),
        cringPow_mul_inv C _ _ hinv p.2, C.one_mul, C.mul_comm]
    rw [hL, hR]
  map_mul x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    show C.mul (φ.toFun (B.mul p.1 q.1)) (cringPow C inv_f (p.2 + q.2)) =
      C.mul (C.mul (φ.toFun p.1) (cringPow C inv_f p.2)) (C.mul (φ.toFun q.1) (cringPow C inv_f q.2))
    rw [φ.map_mul, cringPow_add, C.mul_assoc (φ.toFun p.1),
      ← C.mul_assoc (φ.toFun q.1) (cringPow C inv_f p.2),
      C.mul_comm (φ.toFun q.1) (cringPow C inv_f p.2),
      C.mul_assoc (cringPow C inv_f p.2) (φ.toFun q.1),
      ← C.mul_assoc (φ.toFun p.1) (cringPow C inv_f p.2)]

private theorem locRingLift_comp (B C : CRing) (f : B.Carrier) (φ : CRingHom B C)
    (inv_f : C.Carrier) (hinv : C.mul (φ.toFun f) inv_f = C.one) :
    CRingHom.comp (locRingLift B C f φ inv_f hinv) (locRingHom B f) = φ :=
  cringHom_ext fun b => cring_mul_one C (φ.toFun b)

private theorem locRingLift_unique {B C : CRing} {f : B.Carrier}
    (ψ₁ ψ₂ : CRingHom (locRing B f) C)
    (h : CRingHom.comp ψ₁ (locRingHom B f) = CRingHom.comp ψ₂ (locRingHom B f)) :
    ψ₁ = ψ₂ := by
  have h1 : ∀ b, ψ₁.toFun (Quot.mk (locRel B f) (b, 0)) = ψ₂.toFun (Quot.mk (locRel B f) (b, 0)) :=
    fun b => congrArg (fun m => m.toFun b) h
  let mkLoc : B.Carrier × Nat → (locRing B f).Carrier := Quot.mk (locRel B f)
  have hinv_eq : ∀ n : Nat,
      C.mul (ψ₁.toFun (mkLoc (cringPow B f n, 0))) (ψ₁.toFun (mkLoc (B.one, n))) = C.one := by
    intro n
    rw [← ψ₁.map_mul]
    have hq : (locRing B f).mul (mkLoc (cringPow B f n, 0)) (mkLoc (B.one, n)) = (locRing B f).one :=
      Quot.sound ⟨0, by
        show B.mul B.one (B.mul B.one (B.mul (cringPow B f n) B.one)) =
          B.mul B.one (B.mul (cringPow B f (0 + n)) B.one)
        rw [Nat.zero_add, B.one_mul, B.one_mul]⟩
    rw [hq, ψ₁.map_one]
  have hinv_eq2 : ∀ n : Nat,
      C.mul (ψ₂.toFun (mkLoc (cringPow B f n, 0))) (ψ₂.toFun (mkLoc (B.one, n))) = C.one := by
    intro n
    rw [← ψ₂.map_mul]
    have hq : (locRing B f).mul (mkLoc (cringPow B f n, 0)) (mkLoc (B.one, n)) = (locRing B f).one :=
      Quot.sound ⟨0, by
        show B.mul B.one (B.mul B.one (B.mul (cringPow B f n) B.one)) =
          B.mul B.one (B.mul (cringPow B f (0 + n)) B.one)
        rw [Nat.zero_add, B.one_mul, B.one_mul]⟩
    rw [hq, ψ₂.map_one]
  refine cringHom_ext fun x => Quot.inductionOn x fun p => ?_
  have hsplit : mkLoc p = (locRing B f).mul (mkLoc (p.1, 0)) (mkLoc (B.one, p.2)) :=
    Quot.sound ⟨0, by
      show B.mul B.one (B.mul (cringPow B f (0 + p.2)) p.1) =
        B.mul B.one (B.mul (cringPow B f p.2) (B.mul p.1 B.one))
      rw [Nat.zero_add, cring_mul_one]⟩
  change ψ₁.toFun (mkLoc p) = ψ₂.toFun (mkLoc p)
  rw [hsplit, ψ₁.map_mul, ψ₂.map_mul, h1 p.1]
  congr 1
  have hfn := h1 (cringPow B f p.2)
  have hL := hinv_eq p.2
  have hR := hinv_eq2 p.2
  rw [← hfn] at hR
  calc
    ψ₁.toFun (Quot.mk (locRel B f) (B.one, p.2))
        = C.mul C.one (ψ₁.toFun (Quot.mk (locRel B f) (B.one, p.2))) := (C.one_mul _).symm
    _ = C.mul (C.mul (ψ₁.toFun (Quot.mk (locRel B f) (cringPow B f p.2, 0)))
          (ψ₂.toFun (Quot.mk (locRel B f) (B.one, p.2))))
          (ψ₁.toFun (Quot.mk (locRel B f) (B.one, p.2))) := by rw [hR]
    _ = C.mul (ψ₂.toFun (Quot.mk (locRel B f) (B.one, p.2)))
          (C.mul (ψ₁.toFun (Quot.mk (locRel B f) (cringPow B f p.2, 0)))
            (ψ₁.toFun (Quot.mk (locRel B f) (B.one, p.2)))) := by
        rw [C.mul_comm (ψ₁.toFun (Quot.mk (locRel B f) (cringPow B f p.2, 0))), C.mul_assoc]
    _ = ψ₂.toFun (Quot.mk (locRel B f) (B.one, p.2)) := by rw [hL, cring_mul_one]

/-- Universal property of `locSuperRing A f`. -/
private def locSuperRingLift (A C : SuperCRing) (f : A.even.Carrier) (φ : SuperCRingHom A C)
    (inv_f : C.even.Carrier) (hinv : C.even.mul (φ.evenHom.toFun f) inv_f = C.even.one) :
    SuperCRingHom (locSuperRing A f) C where
  evenHom := locRingLift A.even C.even f φ.evenHom inv_f hinv
  oddFun := Quot.lift (fun p => C.smul (cringPow C.even inv_f p.2) (φ.oddFun p.1))
    fun p q ⟨k, hk⟩ => by
      have hφ := congrArg φ.oddFun hk
      simp only [φ.map_smul, cringHom_map_pow] at hφ
      have hmul := congrArg (C.smul (cringPow C.even inv_f (k + p.2 + q.2))) hφ
      have hsimp : ∀ (x : C.Odd) (m n : Nat),
          C.smul (cringPow C.even inv_f (k + n + m))
            (C.smul (cringPow C.even (φ.evenHom.toFun f) k)
              (C.smul (cringPow C.even (φ.evenHom.toFun f) m) x)) =
          C.smul (cringPow C.even inv_f n) x := by
        intro x m n
        rw [← C.smul_mul, ← C.smul_mul]
        congr 1
        have hc : ∀ (a b c d e : C.even.Carrier),
            C.even.mul a d = C.even.one → C.even.mul b e = C.even.one →
            C.even.mul (C.even.mul (C.even.mul (C.even.mul d c) e) a) b = c := by
          intro a b c d e had hbe
          rw [C.even.mul_assoc (C.even.mul (C.even.mul d c) e) a b,
            C.even.mul_assoc (C.even.mul d c) e (C.even.mul a b),
            ← C.even.mul_assoc e a b, C.even.mul_comm e a,
            C.even.mul_assoc a e b, C.even.mul_comm e b, hbe, cring_mul_one,
            C.even.mul_comm (C.even.mul d c) a, ← C.even.mul_assoc a d c, had, C.even.one_mul]
        rw [cringPow_add, cringPow_add]
        exact hc _ _ _ _ _ (cringPow_mul_inv C.even _ _ hinv k) (cringPow_mul_inv C.even _ _ hinv m)
      have h1 := hsimp (φ.oddFun p.1) q.2 p.2
      have h2 := hsimp (φ.oddFun q.1) p.2 q.2
      have hcomm : k + p.2 + q.2 = k + q.2 + p.2 := by omega
      rw [h1] at hmul
      rw [hcomm, h2] at hmul
      exact hmul
  map_oddAdd x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    show C.smul (cringPow C.even inv_f (p.2 + q.2))
        (φ.oddFun (A.oddAdd (A.smul (cringPow A.even f q.2) p.1) (A.smul (cringPow A.even f p.2) q.1))) =
      C.oddAdd (C.smul (cringPow C.even inv_f p.2) (φ.oddFun p.1))
        (C.smul (cringPow C.even inv_f q.2) (φ.oddFun q.1))
    rw [φ.map_oddAdd, φ.map_smul, φ.map_smul, cringHom_map_pow, cringHom_map_pow,
      cringPow_add, C.smul_add, ← C.smul_mul, ← C.smul_mul]
    have hL : C.even.mul (C.even.mul (cringPow C.even inv_f p.2) (cringPow C.even inv_f q.2))
        (cringPow C.even (φ.evenHom.toFun f) q.2) = cringPow C.even inv_f p.2 := by
      rw [C.even.mul_assoc, C.even.mul_comm (cringPow C.even inv_f q.2),
        cringPow_mul_inv C.even _ _ hinv q.2, cring_mul_one]
    have hR : C.even.mul (C.even.mul (cringPow C.even inv_f p.2) (cringPow C.even inv_f q.2))
        (cringPow C.even (φ.evenHom.toFun f) p.2) = cringPow C.even inv_f q.2 := by
      rw [C.even.mul_comm (cringPow C.even inv_f p.2) (cringPow C.even inv_f q.2),
        C.even.mul_assoc, C.even.mul_comm (cringPow C.even inv_f p.2),
        cringPow_mul_inv C.even _ _ hinv p.2, cring_mul_one]
    rw [hL, hR]
  map_smul a x := Quot.inductionOn a fun p => Quot.inductionOn x fun q => by
    show C.smul (cringPow C.even inv_f (p.2 + q.2)) (φ.oddFun (A.smul p.1 q.1)) =
      C.smul (C.even.mul (φ.evenHom.toFun p.1) (cringPow C.even inv_f p.2))
        (C.smul (cringPow C.even inv_f q.2) (φ.oddFun q.1))
    rw [φ.map_smul, cringPow_add, ← C.smul_mul, ← C.smul_mul]
    congr 1
    rw [C.even.mul_comm (C.even.mul (cringPow C.even inv_f p.2) (cringPow C.even inv_f q.2)),
      C.even.mul_assoc (φ.evenHom.toFun p.1)]
  map_mulOO x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    show C.even.mul (φ.evenHom.toFun (A.mulOO p.1 q.1)) (cringPow C.even inv_f (p.2 + q.2)) =
      C.mulOO (C.smul (cringPow C.even inv_f p.2) (φ.oddFun p.1))
        (C.smul (cringPow C.even inv_f q.2) (φ.oddFun q.1))
    rw [φ.map_mulOO, cringPow_add, C.mulOO_smul_left, super_mulOO_smul_right,
      C.even.mul_comm (C.mulOO (φ.oddFun p.1) (φ.oddFun q.1)), C.even.mul_assoc]

private theorem locSuperRingLift_comp (A C : SuperCRing) (f : A.even.Carrier) (φ : SuperCRingHom A C)
    (inv_f : C.even.Carrier) (hinv : C.even.mul (φ.evenHom.toFun f) inv_f = C.even.one) :
    SuperCRingHom.comp (locSuperRingLift A C f φ inv_f hinv) (locSuperRingHom A f) = φ :=
  superHom_ext (locRingLift_comp A.even C.even f φ.evenHom inv_f hinv) fun x => C.smul_one (φ.oddFun x)

/-- Inverse of `f/1` in `locRing B f`. -/
private def locRingInv (B : CRing) (f : B.Carrier) : (locRing B f).Carrier :=
  Quot.mk (locRel B f) (B.one, 1)

private theorem locRing_mul_inv (B : CRing) (f : B.Carrier) :
    (locRing B f).mul ((locRingHom B f).toFun f) (locRingInv B f) = (locRing B f).one :=
  Quot.sound ⟨0, by
    show B.mul B.one (B.mul B.one (B.mul f B.one)) = B.mul B.one (B.mul (B.mul B.one f) B.one)
    rw [B.one_mul, B.one_mul, B.one_mul, B.one_mul, cring_mul_one]⟩

/-- Canonical isomorphism `R^op(A_f) → R^op(A)_{[f]}`. -/
private def ROp_locSuperRing_to (A : SuperCRing) (f : A.even.Carrier) :
    CRingHom (ROp (locSuperRing A f)) (locRing (ROp A) ((ROpQuot A).toFun f)) :=
  let φ : CRingHom A.even (locRing (ROp A) ((ROpQuot A).toFun f)) :=
    CRingHom.comp (locRingHom (ROp A) ((ROpQuot A).toFun f)) (ROpQuot A)
  let hinv : (locRing (ROp A) ((ROpQuot A).toFun f)).mul (φ.toFun f)
      (locRingInv (ROp A) ((ROpQuot A).toFun f)) = (locRing (ROp A) ((ROpQuot A).toFun f)).one :=
    locRing_mul_inv (ROp A) ((ROpQuot A).toFun f)
  let ψ : CRingHom (locRing A.even f) (locRing (ROp A) ((ROpQuot A).toFun f)) :=
    locRingLift A.even _ f φ (locRingInv (ROp A) ((ROpQuot A).toFun f)) hinv
  { toFun := Quot.lift ψ.toFun fun a₁ a₂ ha => by
      have hkill : ∀ {u}, InOddSq (locSuperRing A f) u →
          ψ.toFun u = (locRing (ROp A) ((ROpQuot A).toFun f)).zero := by
        intro u hu
        induction hu with
        | zero => exact cringHom_map_zero ψ
        | prod x y =>
          refine Quot.inductionOn x fun p => Quot.inductionOn y fun q => ?_
          show (locRing (ROp A) ((ROpQuot A).toFun f)).mul
              (Quot.mk _ (Quot.mk (oddSqRel A) (A.mulOO p.1 q.1), 0))
              (cringPow _ (locRingInv (ROp A) ((ROpQuot A).toFun f)) (p.2 + q.2)) =
            (locRing (ROp A) ((ROpQuot A).toFun f)).zero
          have h0 : Quot.mk (oddSqRel A) (A.mulOO p.1 q.1) = (ROp A).zero := Quot.sound (by
            show InOddSq A (A.even.add (A.mulOO p.1 q.1) (A.even.neg A.even.zero))
            rw [cring_neg_zero, cring_add_zero]; exact InOddSq.prod p.1 q.1)
          rw [h0]
          exact cring_zero_mul (locRing (ROp A) ((ROpQuot A).toFun f)) _
        | add _ _ iha ihb =>
          exact (ψ.map_add _ _).trans (by rw [iha, ihb, (locRing (ROp A) ((ROpQuot A).toFun f)).zero_add])
      have h0 := hkill ha
      have h1 : (locRing (ROp A) ((ROpQuot A).toFun f)).add (ψ.toFun a₁)
          ((locRing (ROp A) ((ROpQuot A).toFun f)).neg (ψ.toFun a₂)) =
          (locRing (ROp A) ((ROpQuot A).toFun f)).zero :=
        (congrArg ((locRing (ROp A) ((ROpQuot A).toFun f)).add (ψ.toFun a₁)) (cringHom_map_neg ψ a₂).symm).trans
          ((ψ.map_add a₁ ((locRing A.even f).neg a₂)).symm.trans h0)
      exact cring_sub_eq_zero _ h1
    map_one := ψ.map_one
    map_add := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => ψ.map_add a b
    map_mul := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => ψ.map_mul a b }

/-- Canonical inverse isomorphism `R^op(A)_{[f]} → R^op(A_f)`. -/
private def ROp_locSuperRing_from (A : SuperCRing) (f : A.even.Carrier) :
    CRingHom (locRing (ROp A) ((ROpQuot A).toFun f)) (ROp (locSuperRing A f)) :=
  locRingLift (ROp A) (ROp (locSuperRing A f)) ((ROpQuot A).toFun f)
    (ROpHom (locSuperRingHom A f))
    ((ROpQuot (locSuperRing A f)).toFun (locRingInv A.even f))
    (by
      change (ROpQuot (locSuperRing A f)).toFun
        ((locRing A.even f).mul ((locRingHom A.even f).toFun f) (locRingInv A.even f)) =
        (ROp (locSuperRing A f)).one
      rw [locRing_mul_inv A.even f]
      exact (ROpQuot (locSuperRing A f)).map_one)

private theorem ROp_locSuperRing_to_hom (A : SuperCRing) (f : A.even.Carrier) :
    CRingHom.comp (ROp_locSuperRing_to A f) (ROpHom (locSuperRingHom A f)) =
      locRingHom (ROp A) ((ROpQuot A).toFun f) :=
  cringHom_ext fun q => Quot.inductionOn q fun a =>
    cring_mul_one (locRing (ROp A) ((ROpQuot A).toFun f))
      ((locRingHom (ROp A) ((ROpQuot A).toFun f)).toFun ((ROpQuot A).toFun a))

private theorem ROp_locSuperRing_from_hom_aux (A : SuperCRing) (f : A.even.Carrier) :
    CRingHom.comp (ROp_locSuperRing_from A f) (locRingHom (ROp A) ((ROpQuot A).toFun f)) =
      ROpHom (locSuperRingHom A f) :=
  locRingLift_comp _ _ _ _ _ _

private theorem ROp_locSuperRing_to_from (A : SuperCRing) (f : A.even.Carrier) :
    CRingHom.comp (ROp_locSuperRing_to A f) (ROp_locSuperRing_from A f) =
      CRingHom.id (locRing (ROp A) ((ROpQuot A).toFun f)) := by
  apply locRingLift_unique
  rw [cringHom_comp_assoc, ROp_locSuperRing_from_hom_aux, ROp_locSuperRing_to_hom, cringHom_id_comp]

private theorem ROp_locSuperRing_from_to (A : SuperCRing) (f : A.even.Carrier) :
    CRingHom.comp (ROp_locSuperRing_from A f) (ROp_locSuperRing_to A f) =
      CRingHom.id (ROp (locSuperRing A f)) := by
  refine cringHom_ext fun x => Quot.inductionOn x fun y => ?_
  have hL : CRingHom.comp (CRingHom.comp (ROp_locSuperRing_from A f) (ROp_locSuperRing_to A f))
      (ROpQuot (locSuperRing A f)) = ROpQuot (locSuperRing A f) := by
    apply locRingLift_unique
    refine cringHom_ext fun a => ?_
    have h1 := congrArg (fun m => m.toFun ((ROpQuot A).toFun a)) (ROp_locSuperRing_to_hom A f)
    have h2 := congrArg (fun m => m.toFun ((ROpQuot A).toFun a)) (ROp_locSuperRing_from_hom_aux A f)
    exact (congrArg (ROp_locSuperRing_from A f).toFun h1).trans h2
  exact congrArg (fun m => m.toFun y) hL

private theorem ROp_locSuperRing_from_hom (A : SuperCRing) (f : A.even.Carrier) :
    CRingHom.comp (ROp_locSuperRing_from A f) (locRingHom (ROp A) ((ROpQuot A).toFun f)) =
      ROpHom (locSuperRingHom A f) :=
  locRingLift_comp _ _ _ _ _ _

private theorem ROp_locSuperRing_to_mul (A : SuperCRing) (f g : A.even.Carrier) :
    CRingHom.comp (ROp_locSuperRing_to A (A.even.mul f g)) (ROpHom (locSuperRingMulHom A f g)) =
      CRingHom.comp (locRingMulHom (ROp A) ((ROpQuot A).toFun f) ((ROpQuot A).toFun g))
        (ROp_locSuperRing_to A f) := by
  have h1 : CRingHom.comp
      (CRingHom.comp (ROp_locSuperRing_to A (A.even.mul f g)) (ROpHom (locSuperRingMulHom A f g)))
      (ROpQuot (locSuperRing A f)) =
    CRingHom.comp
      (CRingHom.comp (locRingMulHom (ROp A) ((ROpQuot A).toFun f) ((ROpQuot A).toFun g))
        (ROp_locSuperRing_to A f))
      (ROpQuot (locSuperRing A f)) := by
    apply locRingLift_unique
    refine cringHom_ext fun a => ?_
    have hL : (ROp_locSuperRing_to A (A.even.mul f g)).toFun
        ((ROpHom (locSuperRingMulHom A f g)).toFun
          ((ROpQuot (locSuperRing A f)).toFun ((locRingHom A.even f).toFun a))) =
        (locRingHom (ROp A) ((ROpQuot A).toFun (A.even.mul f g))).toFun ((ROpQuot A).toFun (A.even.mul A.even.one a)) :=
      congrArg (fun m => m.toFun ((ROpQuot A).toFun (A.even.mul A.even.one a)))
        (ROp_locSuperRing_to_hom A (A.even.mul f g))
    have hR : (ROp_locSuperRing_to A f).toFun
        ((ROpQuot (locSuperRing A f)).toFun ((locRingHom A.even f).toFun a)) =
        (locRingHom (ROp A) ((ROpQuot A).toFun f)).toFun ((ROpQuot A).toFun a) :=
      congrArg (fun m => m.toFun ((ROpQuot A).toFun a)) (ROp_locSuperRing_to_hom A f)
    change (ROp_locSuperRing_to A (A.even.mul f g)).toFun
        ((ROpHom (locSuperRingMulHom A f g)).toFun
          ((ROpQuot (locSuperRing A f)).toFun ((locRingHom A.even f).toFun a))) =
      (locRingMulHom (ROp A) ((ROpQuot A).toFun f) ((ROpQuot A).toFun g)).toFun
        ((ROp_locSuperRing_to A f).toFun
          ((ROpQuot (locSuperRing A f)).toFun ((locRingHom A.even f).toFun a)))
    rw [hL, hR, A.even.one_mul]
    exact Quot.sound ⟨0, by
      show (ROp A).mul (ROp A).one ((ROp A).mul (ROp A).one ((ROpQuot A).toFun a)) =
        (ROp A).mul (ROp A).one ((ROp A).mul (ROp A).one ((ROp A).mul (ROp A).one ((ROpQuot A).toFun a)))
      rw [(ROp A).one_mul, (ROp A).one_mul, (ROp A).one_mul]⟩
  exact cringHom_ext fun x => Quot.inductionOn x fun y => congrArg (fun m => m.toFun y) h1

private theorem ROp_locSuperRing_to_comm (A : SuperCRing) (f g : A.even.Carrier) :
    CRingHom.comp (ROp_locSuperRing_to A (A.even.mul f g)) (ROpHom (locSuperRingCommHom A f g)) =
      CRingHom.comp (locRingCommHom (ROp A) ((ROpQuot A).toFun f) ((ROpQuot A).toFun g))
        (ROp_locSuperRing_to A (A.even.mul g f)) := by
  have h1 : CRingHom.comp
      (CRingHom.comp (ROp_locSuperRing_to A (A.even.mul f g)) (ROpHom (locSuperRingCommHom A f g)))
      (ROpQuot (locSuperRing A (A.even.mul g f))) =
    CRingHom.comp
      (CRingHom.comp (locRingCommHom (ROp A) ((ROpQuot A).toFun f) ((ROpQuot A).toFun g))
        (ROp_locSuperRing_to A (A.even.mul g f)))
      (ROpQuot (locSuperRing A (A.even.mul g f))) := by
    apply locRingLift_unique
    refine cringHom_ext fun a => ?_
    have hL : (ROp_locSuperRing_to A (A.even.mul f g)).toFun
        ((ROpHom (locSuperRingCommHom A f g)).toFun
          ((ROpQuot (locSuperRing A (A.even.mul g f))).toFun ((locRingHom A.even (A.even.mul g f)).toFun a))) =
        (locRingHom (ROp A) ((ROpQuot A).toFun (A.even.mul f g))).toFun ((ROpQuot A).toFun a) :=
      congrArg (fun m => m.toFun ((ROpQuot A).toFun a)) (ROp_locSuperRing_to_hom A (A.even.mul f g))
    have hR : (ROp_locSuperRing_to A (A.even.mul g f)).toFun
        ((ROpQuot (locSuperRing A (A.even.mul g f))).toFun ((locRingHom A.even (A.even.mul g f)).toFun a)) =
        (locRingHom (ROp A) ((ROpQuot A).toFun (A.even.mul g f))).toFun ((ROpQuot A).toFun a) :=
      congrArg (fun m => m.toFun ((ROpQuot A).toFun a)) (ROp_locSuperRing_to_hom A (A.even.mul g f))
    change (ROp_locSuperRing_to A (A.even.mul f g)).toFun
        ((ROpHom (locSuperRingCommHom A f g)).toFun
          ((ROpQuot (locSuperRing A (A.even.mul g f))).toFun ((locRingHom A.even (A.even.mul g f)).toFun a))) =
      (locRingCommHom (ROp A) ((ROpQuot A).toFun f) ((ROpQuot A).toFun g)).toFun
        ((ROp_locSuperRing_to A (A.even.mul g f)).toFun
          ((ROpQuot (locSuperRing A (A.even.mul g f))).toFun ((locRingHom A.even (A.even.mul g f)).toFun a)))
    rw [hL, hR]
    rfl
  exact cringHom_ext fun x => Quot.inductionOn x fun y => congrArg (fun m => m.toFun y) h1

/-- Pushing a Zariski cover forward along a ring homomorphism. -/
private def pushZarCover {B C : CRing} (φ : CRingHom B C) (cov : ZarCover B) : ZarCover C where
  n := cov.n
  elems i := φ.toFun (cov.elems i)
  coeffs i := φ.toFun (cov.coeffs i)
  gen_one := by
    have h := congrArg φ.toFun cov.gen_one
    rw [cringHom_map_finSum, φ.map_one] at h
    rw [← h]
    exact cringFinSum_congr C fun i => (φ.map_mul _ _).symm

/-- Part 4a: `R^*` preserves Zariski sheaves (`IsZarSheaf G → IsSZarSheaf (RPull G)`). -/
private theorem RPull_isSZarSheaf (G : AffPSh) (hG : IsZarSheaf G) : IsSZarSheaf (RPull G) := by
  intro A cov
  let cov' : ZarCover (ROp A) := pushZarCover (ROpQuot A) cov
  rcases hG (ROp A) cov' with ⟨hsep, hglue⟩
  constructor
  · intro x y hxy
    apply hsep x y
    intro i
    have hi := congrArg (G.map (ROp_locSuperRing_to A (cov.elems i))) (hxy i)
    have hL := (G.map_comp (ROp_locSuperRing_to A (cov.elems i))
        (ROpHom (locSuperRingHom A (cov.elems i))) x).symm.trans
      (congrArg (fun m => G.map m x) (ROp_locSuperRing_to_hom A (cov.elems i)))
    have hR := (G.map_comp (ROp_locSuperRing_to A (cov.elems i))
        (ROpHom (locSuperRingHom A (cov.elems i))) y).symm.trans
      (congrArg (fun m => G.map m y) (ROp_locSuperRing_to_hom A (cov.elems i)))
    exact hL.symm.trans (hi.trans hR)
  · intro s hs
    let s' : ∀ i : Fin cov'.n, G.obj (locRing (ROp A) (cov'.elems i)) :=
      fun i => G.map (ROp_locSuperRing_to A (cov.elems i)) (s i)
    have hs' : ∀ i j : Fin cov'.n,
        G.map (locRingMulHom (ROp A) (cov'.elems i) (cov'.elems j)) (s' i) =
        G.map (locRingCommHom (ROp A) (cov'.elems i) (cov'.elems j))
          (G.map (locRingMulHom (ROp A) (cov'.elems j) (cov'.elems i)) (s' j)) := by
      intro i j
      have hL : G.map (locRingMulHom (ROp A) (cov'.elems i) (cov'.elems j)) (s' i) =
          G.map (ROp_locSuperRing_to A (A.even.mul (cov.elems i) (cov.elems j)))
            (G.map (ROpHom (locSuperRingMulHom A (cov.elems i) (cov.elems j))) (s i)) :=
        (G.map_comp _ _ _).symm.trans
          ((congrArg (fun m => G.map m (s i)) (ROp_locSuperRing_to_mul A (cov.elems i) (cov.elems j)).symm).trans
            (G.map_comp _ _ _))
      have hR1 : G.map (locRingMulHom (ROp A) (cov'.elems j) (cov'.elems i)) (s' j) =
          G.map (ROp_locSuperRing_to A (A.even.mul (cov.elems j) (cov.elems i)))
            (G.map (ROpHom (locSuperRingMulHom A (cov.elems j) (cov.elems i))) (s j)) :=
        (G.map_comp _ _ _).symm.trans
          ((congrArg (fun m => G.map m (s j)) (ROp_locSuperRing_to_mul A (cov.elems j) (cov.elems i)).symm).trans
            (G.map_comp _ _ _))
      have hR2 : G.map (locRingCommHom (ROp A) (cov'.elems i) (cov'.elems j))
          (G.map (ROp_locSuperRing_to A (A.even.mul (cov.elems j) (cov.elems i)))
            (G.map (ROpHom (locSuperRingMulHom A (cov.elems j) (cov.elems i))) (s j))) =
          G.map (ROp_locSuperRing_to A (A.even.mul (cov.elems i) (cov.elems j)))
            (G.map (ROpHom (locSuperRingCommHom A (cov.elems i) (cov.elems j)))
              (G.map (ROpHom (locSuperRingMulHom A (cov.elems j) (cov.elems i))) (s j))) :=
        (G.map_comp _ _ _).symm.trans
          ((congrArg (fun m => G.map m _) (ROp_locSuperRing_to_comm A (cov.elems i) (cov.elems j)).symm).trans
            (G.map_comp _ _ _))
      exact hL.trans ((congrArg (G.map (ROp_locSuperRing_to A (A.even.mul (cov.elems i) (cov.elems j)))) (hs i j)).trans
        (hR2.symm.trans (congrArg (G.map (locRingCommHom (ROp A) (cov'.elems i) (cov'.elems j))) hR1.symm)))
    rcases hglue s' hs' with ⟨x, hx⟩
    refine ⟨x, fun i => ?_⟩
    have hi := congrArg (G.map (ROp_locSuperRing_from A (cov.elems i))) (hx i)
    have hL : G.map (ROp_locSuperRing_from A (cov.elems i))
        (G.map (locRingHom (ROp A) (cov'.elems i)) x) =
      G.map (ROpHom (locSuperRingHom A (cov.elems i))) x :=
      (G.map_comp _ _ _).symm.trans (congrArg (fun m => G.map m x) (ROp_locSuperRing_from_hom A (cov.elems i)))
    have hR : G.map (ROp_locSuperRing_from A (cov.elems i)) (s' i) = s i :=
      (G.map_comp _ _ _).symm.trans
        ((congrArg (fun m => G.map m (s i)) (ROp_locSuperRing_from_to A (cov.elems i))).trans
          (G.map_id _ (s i)))
    exact hL.symm.trans (hi.trans hR)

/-- Lifting a Zariski cover along `φ : B → R^op(A)` to an even Zariski cover of `A`. -/
private theorem liftCover_exists {B : CRing} (cov : ZarCover B) (A : SuperCRing)
    (φ : CRingHom B (ROp A)) :
    ∃ (covA : ZarCover A.even),
      covA.n = cov.n ∧
      ∀ (i : Fin cov.n) (hi : i.1 < covA.n),
        (ROpQuot A).toFun (covA.elems ⟨i.1, hi⟩) = φ.toFun (cov.elems i) := by
  let a : Fin cov.n → A.even.Carrier := fun i => Classical.choose (Quot.exists_rep (φ.toFun (cov.elems i)))
  let c : Fin cov.n → A.even.Carrier := fun i => Classical.choose (Quot.exists_rep (φ.toFun (cov.coeffs i)))
  have ha : ∀ i, (ROpQuot A).toFun (a i) = φ.toFun (cov.elems i) :=
    fun i => Classical.choose_spec (Quot.exists_rep (φ.toFun (cov.elems i)))
  have hc : ∀ i, (ROpQuot A).toFun (c i) = φ.toFun (cov.coeffs i) :=
    fun i => Classical.choose_spec (Quot.exists_rep (φ.toFun (cov.coeffs i)))
  let s : A.even.Carrier := cringFinSum A.even (fun i => A.even.mul (c i) (a i))
  have hs : (ROpQuot A).toFun s = (ROp A).one := by
    show (ROpQuot A).toFun (cringFinSum A.even (fun i => A.even.mul (c i) (a i))) = (ROp A).one
    rw [cringHom_map_finSum]
    have h1 : cringFinSum (ROp A) (fun i => (ROpQuot A).toFun (A.even.mul (c i) (a i))) =
        cringFinSum (ROp A) (fun i => (ROp A).mul (φ.toFun (cov.coeffs i)) (φ.toFun (cov.elems i))) :=
      cringFinSum_congr (ROp A) fun i => by rw [(ROpQuot A).map_mul, ha i, hc i]
    rw [h1]
    have h2 := congrArg φ.toFun cov.gen_one
    rw [cringHom_map_finSum, φ.map_one] at h2
    rw [← h2]
    exact cringFinSum_congr (ROp A) fun i => (φ.map_mul _ _).symm
  have hrel : oddSqRel A A.even.one s := oddSqRel_of_quot_eq hs.symm
  have hunit := unit_of_one_sub_nilpotent A.even s (inOddSq_nilpotent hrel)
  rcases hunit with ⟨sInv, hsInv⟩
  refine ⟨{
    n := cov.n
    elems := a
    coeffs := fun i => A.even.mul sInv (c i)
    gen_one := by
      have h1 : cringFinSum A.even (fun i => A.even.mul (A.even.mul sInv (c i)) (a i)) =
          A.even.mul sInv s := by
        rw [cringFinSum_mul_left]
        exact cringFinSum_congr A.even fun i => A.even.mul_assoc sInv (c i) (a i)
      rw [h1, A.even.mul_comm, hsInv]
  }, rfl, fun i _ => ha i⟩

/-- If `a` and `b` have the same image in `R^op(A)`, then `a` is invertible in `A_b`. -/
private theorem locSuperRing_inv_of_ROp_eq (A : SuperCRing) (a b : A.even.Carrier)
    (h : (ROpQuot A).toFun a = (ROpQuot A).toFun b) :
    ∃ inv : (locRing A.even b).Carrier,
      (locRing A.even b).mul ((locRingHom A.even b).toFun a) inv = (locRing A.even b).one := by
  have hrel : oddSqRel A b a := oddSqRel_of_quot_eq h.symm
  rcases inOddSq_nilpotent hrel with ⟨m, hm⟩
  let u : (locRing A.even b).Carrier :=
    (locRing A.even b).mul ((locRingHom A.even b).toFun (A.even.add b (A.even.neg a)))
      (locRingInv A.even b)
  have hu_nil : cringPow (locRing A.even b) u m = (locRing A.even b).zero := by
    rw [cringPow_mul, ← cringHom_map_pow, hm, cringHom_map_zero, cring_zero_mul]
  have h1 : (locRing A.even b).add (locRing A.even b).one ((locRing A.even b).neg u) =
      (locRing A.even b).mul ((locRingHom A.even b).toFun a) (locRingInv A.even b) := by
    have hba : (locRingHom A.even b).toFun (A.even.add b (A.even.neg a)) =
        (locRing A.even b).add ((locRingHom A.even b).toFun b)
          ((locRing A.even b).neg ((locRingHom A.even b).toFun a)) := by
      rw [(locRingHom A.even b).map_add, cringHom_map_neg]
    dsimp only [u]
    rw [hba, cring_add_mul, locRing_mul_inv, cring_neg_mul,
      cring_neg_add, cring_neg_neg, ← (locRing A.even b).add_assoc,
      cring_add_neg, (locRing A.even b).zero_add]
  rcases unit_of_one_sub_nilpotent (locRing A.even b)
      ((locRing A.even b).mul ((locRingHom A.even b).toFun a) (locRingInv A.even b))
      ⟨m, by
        have heq : (locRing A.even b).add (locRing A.even b).one
            ((locRing A.even b).neg
              ((locRing A.even b).mul ((locRingHom A.even b).toFun a) (locRingInv A.even b))) = u := by
          rw [← h1, cring_neg_add, cring_neg_neg, ← (locRing A.even b).add_assoc,
            cring_add_neg, (locRing A.even b).zero_add]
        rw [heq]; exact hu_nil⟩ with ⟨w, hw⟩
  refine ⟨(locRing A.even b).mul (locRingInv A.even b) w, ?_⟩
  rw [← (locRing A.even b).mul_assoc]
  exact hw

/-- Helper: given `φ : B → R^op(A)` and `a ∈ A₀` lifting `φ(f)`, lift `R^op(A → A_a) ∘ φ` to `B_f → R^op(A_a)`. -/
private def liftLocHom {B : CRing} {A : SuperCRing} (f : B.Carrier) (a : A.even.Carrier)
    (φ : CRingHom B (ROp A)) (ha : (ROpQuot A).toFun a = φ.toFun f) :
    CRingHom (locRing B f) (ROp (locSuperRing A a)) :=
  locRingLift B (ROp (locSuperRing A a)) f
    (CRingHom.comp (ROpHom (locSuperRingHom A a)) φ)
    ((ROpQuot (locSuperRing A a)).toFun (locRingInv A.even a))
    (by
      have h1 : (CRingHom.comp (ROpHom (locSuperRingHom A a)) φ).toFun f =
          (ROpQuot (locSuperRing A a)).toFun ((locRingHom A.even a).toFun a) := by
        show (ROpHom (locSuperRingHom A a)).toFun (φ.toFun f) = _
        rw [← ha]; rfl
      rw [h1]
      exact ((ROpQuot (locSuperRing A a)).map_mul ((locRingHom A.even a).toFun a) (locRingInv A.even a)).symm.trans
        ((congrArg (ROpQuot (locSuperRing A a)).toFun (locRing_mul_inv A.even a)).trans
          (ROpQuot (locSuperRing A a)).map_one))

private theorem liftLocHom_comp {B : CRing} {A : SuperCRing} (f : B.Carrier) (a : A.even.Carrier)
    (φ : CRingHom B (ROp A)) (ha : (ROpQuot A).toFun a = φ.toFun f) :
    CRingHom.comp (liftLocHom f a φ ha) (locRingHom B f) =
      CRingHom.comp (ROpHom (locSuperRingHom A a)) φ :=
  locRingLift_comp _ _ _ _ _ _

/-- Part 4b: `R_*` preserves Super-Zariski sheaves (`IsSZarSheaf F → IsZarSheaf (RStar F)`). -/
private theorem RStar_isZarSheaf (F : SAffPSh) (hF : IsSZarSheaf F) : IsZarSheaf (RStar F) := by
  intro B cov
  constructor
  · -- Separation
    intro η₁ η₂ hη
    refine saffNat_ext fun A ⟨φ⟩ => ?_
    rcases liftCover_exists cov A φ with ⟨covA, hn, ha⟩
    apply (hF A covA).1
    intro i
    let i' : Fin cov.n := ⟨i.1, hn ▸ i.2⟩
    have hai : (ROpQuot A).toFun (covA.elems i) = φ.toFun (cov.elems i') := ha i' i.2
    let ψ := liftLocHom (cov.elems i') (covA.elems i) φ hai
    have h1 := (η₁.naturality (locSuperRingHom A (covA.elems i)) (ULift.up φ)).symm
    have h2 := (η₂.naturality (locSuperRingHom A (covA.elems i)) (ULift.up φ)).symm
    have hfac : (RPull (specAff B)).map (locSuperRingHom A (covA.elems i)) (ULift.up φ) =
        (RPullNat (specAffMap (locRingHom B (cov.elems i')))).app (locSuperRing A (covA.elems i))
          (ULift.up ψ) :=
      congrArg ULift.up (liftLocHom_comp (cov.elems i') (covA.elems i) φ hai).symm
    have hηi := congrArg (fun m => m.app (locSuperRing A (covA.elems i)) (ULift.up ψ)) (hη i')
    exact h1.trans ((congrArg (η₁.app _) hfac).trans (hηi.trans ((congrArg (η₂.app _) hfac.symm).trans h2.symm)))
  · -- Gluing
    intro s hs
    have hglue_obj : ∀ (A : SuperCRing) (φ : CRingHom B (ROp A)),
        ∃ x : F.obj A, ∀ (i : Fin cov.n) (a : A.even.Carrier)
          (ha : (ROpQuot A).toFun a = φ.toFun (cov.elems i)),
          F.map (locSuperRingHom A a) x =
            (s i).app (locSuperRing A a) (ULift.up (liftLocHom (cov.elems i) a φ ha)) := by
      intro A φ
      rcases liftCover_exists cov A φ with ⟨covA, hn, ha⟩
      let t : ∀ i : Fin covA.n, F.obj (locSuperRing A (covA.elems i)) := fun i =>
        let i' : Fin cov.n := ⟨i.1, hn ▸ i.2⟩
        (s i').app (locSuperRing A (covA.elems i))
          (ULift.up (liftLocHom (cov.elems i') (covA.elems i) φ (ha i' i.2)))
      have ht : ∀ i j : Fin covA.n,
          F.map (locSuperRingMulHom A (covA.elems i) (covA.elems j)) (t i) =
          F.map (locSuperRingCommHom A (covA.elems i) (covA.elems j))
            (F.map (locSuperRingMulHom A (covA.elems j) (covA.elems i)) (t j)) := by
        intro i j
        let i' : Fin cov.n := ⟨i.1, hn ▸ i.2⟩
        let j' : Fin cov.n := ⟨j.1, hn ▸ j.2⟩
        let a_i := covA.elems i
        let a_j := covA.elems j
        let Aij := locSuperRing A (A.even.mul a_i a_j)
        have hij_lift : (ROpQuot A).toFun (A.even.mul a_i a_j) =
            φ.toFun (B.mul (cov.elems i') (cov.elems j')) := by
          rw [(ROpQuot A).map_mul, φ.map_mul, ha i' i.2, ha j' j.2]
        let ψij : CRingHom (locRing B (B.mul (cov.elems i') (cov.elems j'))) (ROp Aij) :=
          liftLocHom (B.mul (cov.elems i') (cov.elems j')) (A.even.mul a_i a_j) φ hij_lift
        have hL_hom : CRingHom.comp (ROpHom (locSuperRingMulHom A a_i a_j))
            (liftLocHom (cov.elems i') a_i φ (ha i' i.2)) =
          CRingHom.comp ψij (locRingMulHom B (cov.elems i') (cov.elems j')) := by
          apply locRingLift_unique
          rw [cringHom_comp_assoc, liftLocHom_comp, cringHom_comp_assoc]
          have hm : CRingHom.comp (locRingMulHom B (cov.elems i') (cov.elems j')) (locRingHom B (cov.elems i')) =
              locRingHom B (B.mul (cov.elems i') (cov.elems j')) :=
            cringHom_ext fun b => Quot.sound ⟨0, by
              show B.mul B.one (B.mul B.one (B.mul B.one b)) = B.mul B.one (B.mul B.one b)
              rw [B.one_mul]⟩
          rw [hm, liftLocHom_comp, ← cringHom_comp_assoc, ← ROpHom_comp]
          have hsm : SuperCRingHom.comp (locSuperRingMulHom A a_i a_j) (locSuperRingHom A a_i) =
              locSuperRingHom A (A.even.mul a_i a_j) :=
            superHom_ext (cringHom_ext fun b => Quot.sound ⟨0, by
                show A.even.mul A.even.one (A.even.mul A.even.one (A.even.mul A.even.one b)) =
                  A.even.mul A.even.one (A.even.mul A.even.one b)
                rw [A.even.one_mul]⟩)
              fun x => Quot.sound ⟨0, by
                show A.smul A.even.one (A.smul A.even.one (A.smul A.even.one x)) =
                  A.smul A.even.one (A.smul A.even.one x)
                rw [A.smul_one]⟩
          rw [hsm]
        have hR_hom : CRingHom.comp (ROpHom (locSuperRingCommHom A a_i a_j))
            (CRingHom.comp (ROpHom (locSuperRingMulHom A a_j a_i))
              (liftLocHom (cov.elems j') a_j φ (ha j' j.2))) =
          CRingHom.comp ψij
            (CRingHom.comp (locRingCommHom B (cov.elems i') (cov.elems j'))
              (locRingMulHom B (cov.elems j') (cov.elems i'))) := by
          apply locRingLift_unique
          rw [cringHom_comp_assoc, cringHom_comp_assoc, liftLocHom_comp,
            cringHom_comp_assoc, cringHom_comp_assoc]
          have hm : CRingHom.comp (locRingCommHom B (cov.elems i') (cov.elems j'))
              (CRingHom.comp (locRingMulHom B (cov.elems j') (cov.elems i')) (locRingHom B (cov.elems j'))) =
              locRingHom B (B.mul (cov.elems i') (cov.elems j')) :=
            cringHom_ext fun b => Quot.sound ⟨0, by
              show B.mul B.one (B.mul B.one (B.mul B.one b)) = B.mul B.one (B.mul B.one b)
              rw [B.one_mul]⟩
          rw [hm, liftLocHom_comp, ← cringHom_comp_assoc, ← cringHom_comp_assoc,
            ← ROpHom_comp, ← ROpHom_comp]
          have hsm : SuperCRingHom.comp (locSuperRingCommHom A a_i a_j)
              (SuperCRingHom.comp (locSuperRingMulHom A a_j a_i) (locSuperRingHom A a_j)) =
              locSuperRingHom A (A.even.mul a_i a_j) :=
            superHom_ext (cringHom_ext fun b => Quot.sound ⟨0, by
                show A.even.mul A.even.one (A.even.mul A.even.one (A.even.mul A.even.one b)) =
                  A.even.mul A.even.one (A.even.mul A.even.one b)
                rw [A.even.one_mul]⟩)
              fun x => Quot.sound ⟨0, by
                show A.smul A.even.one (A.smul A.even.one (A.smul A.even.one x)) =
                  A.smul A.even.one (A.smul A.even.one x)
                rw [A.smul_one]⟩
          rw [superHom_comp_assoc, hsm]
        have hL := ((s i').naturality (locSuperRingMulHom A a_i a_j)
            (ULift.up (liftLocHom (cov.elems i') a_i φ (ha i' i.2)))).symm
        have hR1 := ((s j').naturality (locSuperRingMulHom A a_j a_i)
            (ULift.up (liftLocHom (cov.elems j') a_j φ (ha j' j.2)))).symm
        have hR2 := ((s j').naturality (locSuperRingCommHom A a_i a_j)
            (ULift.up (CRingHom.comp (ROpHom (locSuperRingMulHom A a_j a_i))
              (liftLocHom (cov.elems j') a_j φ (ha j' j.2))))).symm
        have hsij := congrArg (fun m => m.app Aij (ULift.up ψij)) (hs i' j')
        have hLHS : F.map (locSuperRingMulHom A a_i a_j) (t i) =
            ((RStar F).map (locRingMulHom B (cov.elems i') (cov.elems j')) (s i')).app Aij (ULift.up ψij) :=
          hL.trans (congrArg ((s i').app Aij) (congrArg ULift.up hL_hom))
        have hRHS : F.map (locSuperRingCommHom A a_i a_j) (F.map (locSuperRingMulHom A a_j a_i) (t j)) =
            ((RStar F).map (locRingCommHom B (cov.elems i') (cov.elems j'))
              ((RStar F).map (locRingMulHom B (cov.elems j') (cov.elems i')) (s j'))).app Aij (ULift.up ψij) := by
          rw [hR1]
          exact hR2.trans (congrArg ((s j').app Aij) (congrArg ULift.up hR_hom))
        exact hLHS.trans (hsij.trans hRHS.symm)
      rcases (hF A covA).2 t ht with ⟨x, hx⟩
      refine ⟨x, fun i a ha_eq => ?_⟩
      let iA : Fin covA.n := ⟨i.1, hn.symm ▸ i.2⟩
      have hsame : (ROpQuot A).toFun (covA.elems iA) = (ROpQuot A).toFun a :=
        (ha i iA.2).trans ha_eq.symm
      rcases locSuperRing_inv_of_ROp_eq A (covA.elems iA) a hsame with ⟨inv_iA, hinv_iA⟩
      let ι : SuperCRingHom (locSuperRing A (covA.elems iA)) (locSuperRing A a) :=
        locSuperRingLift A (locSuperRing A a) (covA.elems iA) (locSuperRingHom A a) inv_iA hinv_iA
      have hι_comp : SuperCRingHom.comp ι (locSuperRingHom A (covA.elems iA)) = locSuperRingHom A a :=
        locSuperRingLift_comp _ _ _ _ _ _
      have h1 : F.map (locSuperRingHom A a) x = F.map ι (t iA) := by
        rw [← hι_comp, F.map_comp, hx iA]
      have h2 := ((s i).naturality ι (ULift.up (liftLocHom (cov.elems i) (covA.elems iA) φ (ha i iA.2)))).symm
      have hhom : CRingHom.comp (ROpHom ι) (liftLocHom (cov.elems i) (covA.elems iA) φ (ha i iA.2)) =
          liftLocHom (cov.elems i) a φ ha_eq := by
        apply locRingLift_unique
        rw [cringHom_comp_assoc, liftLocHom_comp, liftLocHom_comp,
          ← cringHom_comp_assoc, ← ROpHom_comp, hι_comp]
      exact h1.trans (h2.trans (congrArg ((s i).app (locSuperRing A a)) (congrArg ULift.up hhom)))
    let η : (RStar F).obj B := {
      app := fun A y => Classical.choose (hglue_obj A y.down)
      naturality := fun {A₁ A₂} u ⟨φ⟩ => by
        let x₁ := Classical.choose (hglue_obj A₁ φ)
        have hx₁ := Classical.choose_spec (hglue_obj A₁ φ)
        let x₂ := Classical.choose (hglue_obj A₂ (CRingHom.comp (ROpHom u) φ))
        have hx₂ := Classical.choose_spec (hglue_obj A₂ (CRingHom.comp (ROpHom u) φ))
        rcases liftCover_exists cov A₁ φ with ⟨covA₁, hn₁, ha₁⟩
        let covA₂ : ZarCover A₂.even := pushZarCover u.evenHom covA₁
        apply (hF A₂ covA₂).1
        intro i
        let i1 : Fin covA₁.n := ⟨i.1, i.2⟩
        let i' : Fin cov.n := ⟨i.1, hn₁ ▸ i.2⟩
        have ha₂ : (ROpQuot A₂).toFun (covA₂.elems i) =
            (CRingHom.comp (ROpHom u) φ).toFun (cov.elems i') := by
          show (ROpQuot A₂).toFun (u.evenHom.toFun (covA₁.elems i)) = (ROpHom u).toFun (φ.toFun (cov.elems i'))
          rw [← ha₁ i' i.2]; rfl
        have hL : F.map (locSuperRingHom A₂ (covA₂.elems i)) x₂ =
            (s i').app (locSuperRing A₂ (covA₂.elems i))
              (ULift.up (liftLocHom (cov.elems i') (covA₂.elems i) (CRingHom.comp (ROpHom u) φ) ha₂)) :=
          hx₂ i' (covA₂.elems i) ha₂
        let uLoc : SuperCRingHom (locSuperRing A₁ (covA₁.elems i1)) (locSuperRing A₂ (covA₂.elems i)) :=
          locSuperRingLift A₁ (locSuperRing A₂ (covA₂.elems i)) (covA₁.elems i1)
            (SuperCRingHom.comp (locSuperRingHom A₂ (covA₂.elems i)) u)
            (locRingInv A₂.even (covA₂.elems i))
            (locRing_mul_inv A₂.even (covA₂.elems i))
        have huLoc : SuperCRingHom.comp uLoc (locSuperRingHom A₁ (covA₁.elems i1)) =
            SuperCRingHom.comp (locSuperRingHom A₂ (covA₂.elems i)) u :=
          locSuperRingLift_comp _ _ _ _ _ _
        have hR : F.map (locSuperRingHom A₂ (covA₂.elems i)) (F.map u x₁) =
            F.map uLoc (F.map (locSuperRingHom A₁ (covA₁.elems i1)) x₁) := by
          rw [← F.map_comp, ← huLoc, F.map_comp]
        change F.map (locSuperRingHom A₂ (covA₂.elems i)) x₂ =
          F.map (locSuperRingHom A₂ (covA₂.elems i)) (F.map u x₁)
        rw [hL, hR, hx₁ i' (covA₁.elems i1) (ha₁ i' i1.2)]
        have hnat := ((s i').naturality uLoc
            (ULift.up (liftLocHom (cov.elems i') (covA₁.elems i1) φ (ha₁ i' i1.2)))).symm
        refine (Eq.trans ?_ hnat.symm)
        apply congrArg ((s i').app (locSuperRing A₂ (covA₂.elems i)))
        apply congrArg ULift.up
        apply locRingLift_unique
        change CRingHom.comp (liftLocHom (cov.elems i') (covA₂.elems i) (CRingHom.comp (ROpHom u) φ) ha₂) (locRingHom B (cov.elems i')) =
          CRingHom.comp (CRingHom.comp (ROpHom uLoc) (liftLocHom (cov.elems i') (covA₁.elems i1) φ (ha₁ i' i1.2))) (locRingHom B (cov.elems i'))
        rw [liftLocHom_comp, cringHom_comp_assoc, liftLocHom_comp,
          ← cringHom_comp_assoc, ← cringHom_comp_assoc, ← ROpHom_comp, ← ROpHom_comp, huLoc]
    }
    refine ⟨η, fun k => saffNat_ext fun A ⟨ψ⟩ => ?_⟩
    let φ : CRingHom B (ROp A) := CRingHom.comp ψ (locRingHom B (cov.elems k))
    let x := Classical.choose (hglue_obj A φ)
    have hx := Classical.choose_spec (hglue_obj A φ)
    rcases liftCover_exists cov A φ with ⟨covA, hn, ha⟩
    apply (hF A covA).1
    intro i
    let i' : Fin cov.n := ⟨i.1, hn ▸ i.2⟩
    have hL : F.map (locSuperRingHom A (covA.elems i)) x =
        (s i').app (locSuperRing A (covA.elems i))
          (ULift.up (liftLocHom (cov.elems i') (covA.elems i) φ (ha i' i.2))) :=
      hx i' (covA.elems i) (ha i' i.2)
    have hR := ((s k).naturality (locSuperRingHom A (covA.elems i)) (ULift.up ψ)).symm
    let ψ_ik : CRingHom (locRing B (B.mul (cov.elems i') (cov.elems k))) (ROp (locSuperRing A (covA.elems i))) :=
      locRingLift B _ (B.mul (cov.elems i') (cov.elems k))
        (CRingHom.comp (ROpHom (locSuperRingHom A (covA.elems i))) φ)
        ((ROp (locSuperRing A (covA.elems i))).mul
          ((ROpQuot (locSuperRing A (covA.elems i))).toFun (locRingInv A.even (covA.elems i)))
          ((ROpHom (locSuperRingHom A (covA.elems i))).toFun (ψ.toFun (locRingInv B (cov.elems k)))))
        (by
          have hf1 : (CRingHom.comp (ROpHom (locSuperRingHom A (covA.elems i))) φ).toFun (cov.elems i') =
              (ROpQuot (locSuperRing A (covA.elems i))).toFun ((locRingHom A.even (covA.elems i)).toFun (covA.elems i)) := by
            show (ROpHom (locSuperRingHom A (covA.elems i))).toFun (φ.toFun (cov.elems i')) = _
            rw [← ha i' i.2]; rfl
          have hf2 : (CRingHom.comp (ROpHom (locSuperRingHom A (covA.elems i))) φ).toFun (cov.elems k) =
              (ROpHom (locSuperRingHom A (covA.elems i))).toFun (ψ.toFun ((locRingHom B (cov.elems k)).toFun (cov.elems k))) := rfl
          rw [(CRingHom.comp (ROpHom (locSuperRingHom A (covA.elems i))) φ).map_mul, hf1, hf2]
          let R := ROp (locSuperRing A (covA.elems i))
          let p1 : R.Carrier := (ROpQuot (locSuperRing A (covA.elems i))).toFun ((locRingHom A.even (covA.elems i)).toFun (covA.elems i))
          let q1 : R.Carrier := (ROpQuot (locSuperRing A (covA.elems i))).toFun (locRingInv A.even (covA.elems i))
          let p2 : R.Carrier := (ROpHom (locSuperRingHom A (covA.elems i))).toFun (ψ.toFun ((locRingHom B (cov.elems k)).toFun (cov.elems k)))
          let q2 : R.Carrier := (ROpHom (locSuperRingHom A (covA.elems i))).toFun (ψ.toFun (locRingInv B (cov.elems k)))
          have hpq1 : R.mul p1 q1 = R.one :=
            ((ROpQuot (locSuperRing A (covA.elems i))).map_mul ((locRingHom A.even (covA.elems i)).toFun (covA.elems i)) (locRingInv A.even (covA.elems i))).symm.trans
              ((congrArg (ROpQuot (locSuperRing A (covA.elems i))).toFun (locRing_mul_inv A.even (covA.elems i))).trans
                (ROpQuot (locSuperRing A (covA.elems i))).map_one)
          have hpq2 : R.mul p2 q2 = R.one := by
            show R.mul ((ROpHom (locSuperRingHom A (covA.elems i))).toFun (ψ.toFun ((locRingHom B (cov.elems k)).toFun (cov.elems k))))
              ((ROpHom (locSuperRingHom A (covA.elems i))).toFun (ψ.toFun (locRingInv B (cov.elems k)))) = R.one
            rw [← (ROpHom (locSuperRingHom A (covA.elems i))).map_mul, ← ψ.map_mul, locRing_mul_inv,
              ψ.map_one, (ROpHom (locSuperRingHom A (covA.elems i))).map_one]
          change R.mul (R.mul p1 p2) (R.mul q1 q2) = R.one
          rw [R.mul_assoc p1 p2, ← R.mul_assoc p2 q1 q2, R.mul_comm p2 q1,
            R.mul_assoc q1 p2 q2, hpq2, cring_mul_one, hpq1])
    have h1 : liftLocHom (cov.elems i') (covA.elems i) φ (ha i' i.2) =
        CRingHom.comp ψ_ik (locRingMulHom B (cov.elems i') (cov.elems k)) := by
      apply locRingLift_unique
      rw [liftLocHom_comp, cringHom_comp_assoc]
      have hm : CRingHom.comp (locRingMulHom B (cov.elems i') (cov.elems k)) (locRingHom B (cov.elems i')) =
          locRingHom B (B.mul (cov.elems i') (cov.elems k)) :=
        cringHom_ext fun b => Quot.sound ⟨0, by
          show B.mul B.one (B.mul B.one (B.mul B.one b)) = B.mul B.one (B.mul B.one b)
          rw [B.one_mul]⟩
      rw [hm, locRingLift_comp]
    have h2 : CRingHom.comp (ROpHom (locSuperRingHom A (covA.elems i))) ψ =
        CRingHom.comp ψ_ik
          (CRingHom.comp (locRingCommHom B (cov.elems i') (cov.elems k))
            (locRingMulHom B (cov.elems k) (cov.elems i'))) := by
      apply locRingLift_unique
      rw [cringHom_comp_assoc, cringHom_comp_assoc, cringHom_comp_assoc]
      have hm : CRingHom.comp (locRingCommHom B (cov.elems i') (cov.elems k))
          (CRingHom.comp (locRingMulHom B (cov.elems k) (cov.elems i')) (locRingHom B (cov.elems k))) =
          locRingHom B (B.mul (cov.elems i') (cov.elems k)) :=
        cringHom_ext fun b => Quot.sound ⟨0, by
          show B.mul B.one (B.mul B.one (B.mul B.one b)) = B.mul B.one (B.mul B.one b)
          rw [B.one_mul]⟩
      rw [hm, locRingLift_comp]
    have hsik := congrArg (fun m => m.app (locSuperRing A (covA.elems i)) (ULift.up ψ_ik)) (hs i' k)
    change F.map (locSuperRingHom A (covA.elems i)) x = F.map (locSuperRingHom A (covA.elems i)) ((s k).app A (ULift.up ψ))
    rw [hL, hR]
    exact (congrArg ((s i').app _) (congrArg ULift.up h1)).trans (hsik.trans (congrArg ((s k).app _) (congrArg ULift.up h2.symm)))

/-! ## Section 5: Part 5 — Main Negative Answer (`R^*(𝔸¹_k)` is Not a Superscheme) -/

private theorem locRel_refl (B : CRing) (f : B.Carrier) (p : B.Carrier × Nat) : locRel B f p p :=
  ⟨0, rfl⟩

private theorem locRel_symm (B : CRing) (f : B.Carrier) {p q : B.Carrier × Nat}
    (h : locRel B f p q) : locRel B f q p :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.symm⟩

private theorem locRel_trans (B : CRing) (f : B.Carrier) {p q r : B.Carrier × Nat}
    (hpq : locRel B f p q) (hqr : locRel B f q r) : locRel B f p r := by
  rcases hpq with ⟨k1, hk1⟩
  rcases hqr with ⟨k2, hk2⟩
  refine ⟨k1 + k2 + q.2, ?_⟩
  have hL : B.mul (cringPow B f (k1 + k2 + q.2)) (B.mul (cringPow B f r.2) p.1) =
      B.mul (cringPow B f k2) (B.mul (cringPow B f r.2)
        (B.mul (cringPow B f k1) (B.mul (cringPow B f q.2) p.1))) := by
    rw [cringPow_add, cringPow_add]
    have hm : ∀ (a b c d x : B.Carrier),
        B.mul (B.mul (B.mul a b) c) (B.mul d x) = B.mul b (B.mul d (B.mul a (B.mul c x))) := by
      intro a b c d x
      rw [B.mul_comm a b, B.mul_assoc b a c, B.mul_assoc b (B.mul a c),
        ← B.mul_assoc (B.mul a c) d x, B.mul_comm (B.mul a c) d, B.mul_assoc d (B.mul a c) x,
        B.mul_assoc a c x]
    exact hm _ _ _ _ _
  have hM : B.mul (cringPow B f k2) (B.mul (cringPow B f r.2)
        (B.mul (cringPow B f k1) (B.mul (cringPow B f p.2) q.1))) =
      B.mul (cringPow B f k1) (B.mul (cringPow B f p.2)
        (B.mul (cringPow B f k2) (B.mul (cringPow B f r.2) q.1))) := by
    have hm : ∀ (a b c d x : B.Carrier),
        B.mul a (B.mul b (B.mul c (B.mul d x))) = B.mul c (B.mul d (B.mul a (B.mul b x))) := by
      intro a b c d x
      rw [← B.mul_assoc a b, ← B.mul_assoc c d, ← B.mul_assoc (B.mul a b) (B.mul c d) x,
        B.mul_comm (B.mul a b) (B.mul c d), B.mul_assoc (B.mul c d) (B.mul a b) x,
        B.mul_assoc c d, B.mul_assoc a b]
    exact hm _ _ _ _ _
  have hR : B.mul (cringPow B f k1) (B.mul (cringPow B f p.2)
        (B.mul (cringPow B f k2) (B.mul (cringPow B f q.2) r.1))) =
      B.mul (cringPow B f (k1 + k2 + q.2)) (B.mul (cringPow B f p.2) r.1) := by
    rw [cringPow_add, cringPow_add]
    have hm : ∀ (a b c d x : B.Carrier),
        B.mul a (B.mul d (B.mul b (B.mul c x))) = B.mul (B.mul (B.mul a b) c) (B.mul d x) := by
      intro a b c d x
      rw [B.mul_assoc (B.mul a b) c, B.mul_assoc a b, ← B.mul_assoc c d x, B.mul_comm c d,
        B.mul_assoc d c x, ← B.mul_assoc b d, B.mul_comm b d, B.mul_assoc d b]
    exact hm _ _ _ _ _
  rw [hL, hk1, hM, hk2, hR]

private theorem locRel_of_quot_eq (B : CRing) (f : B.Carrier) {p q : B.Carrier × Nat}
    (h : Quot.mk (locRel B f) p = Quot.mk (locRel B f) q) : locRel B f p q := by
  have hP : Quot.lift (fun x => locRel B f p x) (fun x y hxy =>
      propext ⟨fun hpx => locRel_trans B f hpx hxy,
        fun hpy => locRel_trans B f hpy (locRel_symm B f hxy)⟩) (Quot.mk (locRel B f) p) :=
    locRel_refl B f p
  rw [h] at hP
  exact hP

private def finMax : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (finMax n (fun i => f i.castSucc)) (f (Fin.last n))

private theorem finMax_ge : ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n), f i ≤ finMax n f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    cases Nat.decLt i.1 n with
    | isTrue hlt =>
      have heq : i = (⟨i.1, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [heq]
      exact Nat.le_trans (finMax_ge n (fun j => f j.castSucc) ⟨i.1, hlt⟩) (Nat.le_max_left _ _)
    | isFalse hlt =>
      have heq : i = Fin.last n := Fin.ext (by dsimp only [Fin.last]; omega)
      rw [heq]
      exact Nat.le_max_right _ _

/-- If `x` lies in the ideal generated by `f_0, ..., f_{n-1}`, then some power `x^K` lies in
the ideal generated by `f_0^N, ..., f_{n-1}^N`. -/
private theorem ideal_pow_cover (B : CRing) :
    ∀ (n : Nat) (f : Fin n → B.Carrier) (N : Nat) (x : B.Carrier),
      (∃ c : Fin n → B.Carrier, cringFinSum B (fun i => B.mul (c i) (f i)) = x) →
      ∃ (K : Nat) (d : Fin n → B.Carrier),
        cringFinSum B (fun i => B.mul (d i) (cringPow B (f i) N)) = cringPow B x K
  | 0, _, _, x, ⟨_, hx⟩ => by
    refine ⟨1, Fin.elim0, ?_⟩
    have hx0 : x = B.zero := hx.symm
    rw [hx0]
    show B.zero = B.mul B.one B.zero
    rw [B.one_mul]
  | n + 1, f, N, x, ⟨c, hx⟩ => by
    let s := cringFinSum B (fun i : Fin n => B.mul (c i.castSucc) (f i.castSucc))
    let fl := f (Fin.last n)
    let cl := c (Fin.last n)
    have hxs : B.add s (B.mul cl fl) = x := hx
    rcases ideal_pow_cover B n (fun i => f i.castSucc) N s ⟨fun i => c i.castSucc, rfl⟩ with ⟨K0, d0, hd0⟩
    refine ⟨K0 + N, ?_⟩
    have hcomb := combPow_pow_add B s (B.mul cl fl) (K0 + N)
    rw [hxs] at hcomb
    have hmem : ∀ {w}, CombPow B s (B.mul cl fl) (K0 + N) w →
        ∃ d : Fin (n + 1) → B.Carrier,
          cringFinSum B (fun i => B.mul (d i) (cringPow B (f i) N)) = w := by
      intro w hw
      induction hw with
      | zero =>
        refine ⟨fun _ => B.zero, cringFinSum_zero B _ fun _ => cring_zero_mul B _⟩
      | term p q hpq a =>
        cases Nat.decLe K0 p with
        | isTrue hKp =>
          let coeff := B.mul a (B.mul (cringPow B s (p - K0)) (cringPow B (B.mul cl fl) q))
          let d : Fin (n + 1) → B.Carrier := fun i =>
            match Nat.decLt i.1 n with
            | isTrue hlt => B.mul coeff (d0 ⟨i.1, hlt⟩)
            | isFalse _ => B.zero
          refine ⟨d, ?_⟩
          have hlast : d (Fin.last n) = B.zero := by
            dsimp only [d]
            cases Nat.decLt (Fin.last n).1 n with
            | isTrue hlt => dsimp only [Fin.last] at hlt; omega
            | isFalse _ => rfl
          have hinit : cringFinSum B (fun i : Fin n => B.mul (d i.castSucc) (cringPow B (f i.castSucc) N)) =
              B.mul coeff (cringPow B s K0) := by
            rw [← hd0, cringFinSum_mul_left]
            refine cringFinSum_congr B fun i => ?_
            dsimp only [d]
            cases Nat.decLt i.castSucc.1 n with
            | isTrue hlt =>
              dsimp only
              have hi : (⟨i.castSucc.1, hlt⟩ : Fin n) = i := Fin.ext rfl
              rw [hi, B.mul_assoc]
            | isFalse hlt => exact absurd i.2 hlt
          change B.add (cringFinSum B (fun i : Fin n => B.mul (d i.castSucc) (cringPow B (f i.castSucc) N)))
              (B.mul (d (Fin.last n)) (cringPow B (f (Fin.last n)) N)) = _
          rw [hinit, hlast, cring_zero_mul, cring_add_zero]
          have hp_eq : p = (p - K0) + K0 := by omega
          have hpow : cringPow B s p = B.mul (cringPow B s (p - K0)) (cringPow B s K0) :=
            (congrArg (cringPow B s) hp_eq).trans (cringPow_add B s _ _)
          dsimp only [coeff]
          rw [hpow, B.mul_assoc a, B.mul_assoc (cringPow B s (p - K0)),
            B.mul_comm (cringPow B (B.mul cl fl) q) (cringPow B s K0),
            ← B.mul_assoc (cringPow B s (p - K0)) (cringPow B s K0)]
        | isFalse hKp =>
          have hNq : N ≤ q := by omega
          let coeff := B.mul a (B.mul (cringPow B s p)
            (B.mul (cringPow B cl q) (cringPow B fl (q - N))))
          let d : Fin (n + 1) → B.Carrier := fun i =>
            match Nat.decLt i.1 n with
            | isTrue _ => B.zero
            | isFalse _ => coeff
          refine ⟨d, ?_⟩
          have hinit : cringFinSum B (fun i : Fin n => B.mul (d i.castSucc) (cringPow B (f i.castSucc) N)) = B.zero := by
            refine cringFinSum_zero B _ fun i => ?_
            dsimp only [d]
            cases Nat.decLt i.castSucc.1 n with
            | isTrue _ => exact cring_zero_mul B _
            | isFalse hlt => exact absurd i.2 hlt
          have hlast : d (Fin.last n) = coeff := by
            dsimp only [d]
            cases Nat.decLt (Fin.last n).1 n with
            | isTrue hlt => dsimp only [Fin.last] at hlt; omega
            | isFalse _ => rfl
          change B.add (cringFinSum B (fun i : Fin n => B.mul (d i.castSucc) (cringPow B (f i.castSucc) N)))
              (B.mul (d (Fin.last n)) (cringPow B fl N)) = _
          rw [hinit, hlast, B.zero_add]
          have hq_eq : q = (q - N) + N := by omega
          dsimp only [coeff]
          rw [B.mul_assoc a, B.mul_assoc (cringPow B s p), B.mul_assoc (cringPow B cl q),
            ← cringPow_add, ← hq_eq, ← cringPow_mul]
      | add _ _ ihx ihy =>
        rcases ihx with ⟨dx, hdx⟩
        rcases ihy with ⟨dy, hdy⟩
        refine ⟨fun i => B.add (dx i) (dy i), ?_⟩
        have h1 : cringFinSum B (fun i => B.mul (B.add (dx i) (dy i)) (cringPow B (f i) N)) =
            cringFinSum B (fun i => B.add (B.mul (dx i) (cringPow B (f i) N))
              (B.mul (dy i) (cringPow B (f i) N))) :=
          cringFinSum_congr B fun i => cring_add_mul B _ _ _
        rw [h1, cringFinSum_add, hdx, hdy]
    exact hmem hcomb

/-- Every affine scheme `Spec(R)` is a Zariski sheaf. -/
private theorem specAff_isZarSheaf (R : CRing) : IsZarSheaf (specAff R) := by
  intro B cov
  constructor
  · -- Separation
    intro ⟨φ⟩ ⟨ψ⟩ h
    apply congrArg ULift.up
    refine cringHom_ext fun r => ?_
    have hloc : ∀ i : Fin cov.n, ∃ k : Nat,
        B.mul (cringPow B (cov.elems i) k) (φ.toFun r) =
        B.mul (cringPow B (cov.elems i) k) (ψ.toFun r) := by
      intro i
      have hi := congrArg (fun m => m.down.toFun r) (h i)
      rcases locRel_of_quot_eq B (cov.elems i) hi with ⟨k, hk⟩
      dsimp only [cringPow] at hk
      rw [B.one_mul, B.one_mul] at hk
      exact ⟨k, hk⟩
    let ks : Fin cov.n → Nat := fun i => Classical.choose (hloc i)
    have hks : ∀ i, B.mul (cringPow B (cov.elems i) (ks i)) (φ.toFun r) =
        B.mul (cringPow B (cov.elems i) (ks i)) (ψ.toFun r) :=
      fun i => Classical.choose_spec (hloc i)
    let N := finMax cov.n ks
    have hN : ∀ i, B.mul (cringPow B (cov.elems i) N) (φ.toFun r) =
        B.mul (cringPow B (cov.elems i) N) (ψ.toFun r) := by
      intro i
      have hle : ks i ≤ N := finMax_ge cov.n ks i
      have heq : N = (N - ks i) + ks i := by omega
      rw [heq, cringPow_add, B.mul_assoc, hks i, ← B.mul_assoc]
    rcases ideal_pow_cover B cov.n cov.elems N B.one ⟨cov.coeffs, cov.gen_one⟩ with ⟨K, d, hd⟩
    rw [cringPow_one] at hd
    calc
      φ.toFun r = B.mul B.one (φ.toFun r) := (B.one_mul _).symm
      _ = B.mul (cringFinSum B (fun i => B.mul (d i) (cringPow B (cov.elems i) N))) (φ.toFun r) := by rw [hd]
      _ = cringFinSum B (fun i => B.mul (d i) (B.mul (cringPow B (cov.elems i) N) (φ.toFun r))) := by
          rw [cringFinSum_mul_right]; exact cringFinSum_congr B fun i => B.mul_assoc _ _ _
      _ = cringFinSum B (fun i => B.mul (d i) (B.mul (cringPow B (cov.elems i) N) (ψ.toFun r))) :=
          cringFinSum_congr B fun i => congrArg (B.mul (d i)) (hN i)
      _ = B.mul (cringFinSum B (fun i => B.mul (d i) (cringPow B (cov.elems i) N))) (ψ.toFun r) := by
          rw [cringFinSum_mul_right]; exact cringFinSum_congr B fun i => (B.mul_assoc _ _ _).symm
      _ = ψ.toFun r := by rw [hd, B.one_mul]
  · -- Gluing
    intro s hs
    have hsep_elem : ∀ (a b : B.Carrier),
        (∀ i : Fin cov.n, (locRingHom B (cov.elems i)).toFun a = (locRingHom B (cov.elems i)).toFun b) →
        a = b := by
      intro a b hab
      have hloc : ∀ i : Fin cov.n, ∃ k : Nat,
          B.mul (cringPow B (cov.elems i) k) a = B.mul (cringPow B (cov.elems i) k) b := by
        intro i
        rcases locRel_of_quot_eq B (cov.elems i) (hab i) with ⟨k, hk⟩
        dsimp only [cringPow] at hk
        rw [B.one_mul, B.one_mul] at hk
        exact ⟨k, hk⟩
      let ks : Fin cov.n → Nat := fun i => Classical.choose (hloc i)
      have hks : ∀ i, B.mul (cringPow B (cov.elems i) (ks i)) a =
          B.mul (cringPow B (cov.elems i) (ks i)) b :=
        fun i => Classical.choose_spec (hloc i)
      let N := finMax cov.n ks
      have hN : ∀ i, B.mul (cringPow B (cov.elems i) N) a =
          B.mul (cringPow B (cov.elems i) N) b := by
        intro i
        have hle : ks i ≤ N := finMax_ge cov.n ks i
        have heq : N = (N - ks i) + ks i := by omega
        rw [heq, cringPow_add, B.mul_assoc, hks i, ← B.mul_assoc]
      rcases ideal_pow_cover B cov.n cov.elems N B.one ⟨cov.coeffs, cov.gen_one⟩ with ⟨K, d, hd⟩
      rw [cringPow_one] at hd
      calc
        a = B.mul B.one a := (B.one_mul _).symm
        _ = B.mul (cringFinSum B (fun i => B.mul (d i) (cringPow B (cov.elems i) N))) a := by rw [hd]
        _ = cringFinSum B (fun i => B.mul (d i) (B.mul (cringPow B (cov.elems i) N) a)) := by
            rw [cringFinSum_mul_right]; exact cringFinSum_congr B fun i => B.mul_assoc _ _ _
        _ = cringFinSum B (fun i => B.mul (d i) (B.mul (cringPow B (cov.elems i) N) b)) :=
            cringFinSum_congr B fun i => congrArg (B.mul (d i)) (hN i)
        _ = B.mul (cringFinSum B (fun i => B.mul (d i) (cringPow B (cov.elems i) N))) b := by
            rw [cringFinSum_mul_right]; exact cringFinSum_congr B fun i => (B.mul_assoc _ _ _).symm
        _ = b := by rw [hd, B.one_mul]
    have hglue_elem : ∀ r : R.Carrier, ∃ x : B.Carrier,
        ∀ i : Fin cov.n, (locRingHom B (cov.elems i)).toFun x = (s i).down.toFun r := by
      intro r
      let rep : Fin cov.n → B.Carrier × Nat := fun i => Classical.choose (Quot.exists_rep ((s i).down.toFun r))
      have hrep : ∀ i, Quot.mk (locRel B (cov.elems i)) (rep i) = (s i).down.toFun r :=
        fun i => Classical.choose_spec (Quot.exists_rep ((s i).down.toFun r))
      let M := finMax cov.n (fun i => (rep i).2)
      let b : Fin cov.n → B.Carrier := fun i =>
        B.mul (cringPow B (cov.elems i) (M - (rep i).2)) (rep i).1
      have hb : ∀ i, Quot.mk (locRel B (cov.elems i)) (b i, M) = (s i).down.toFun r := by
        intro i
        rw [← hrep i]
        refine Quot.sound ⟨0, ?_⟩
        have hle : (rep i).2 ≤ M := finMax_ge cov.n (fun j => (rep j).2) i
        have heq : M = (rep i).2 + (M - (rep i).2) := by omega
        show B.mul B.one (B.mul (cringPow B (cov.elems i) (rep i).2)
            (B.mul (cringPow B (cov.elems i) (M - (rep i).2)) (rep i).1)) =
          B.mul B.one (B.mul (cringPow B (cov.elems i) M) (rep i).1)
        rw [← B.mul_assoc (cringPow B (cov.elems i) (rep i).2), ← cringPow_add, ← heq]
      have hcompat : ∀ i j : Fin cov.n, ∃ k : Nat,
          B.mul (cringPow B (B.mul (cov.elems i) (cov.elems j)) k)
            (B.mul (cringPow B (cov.elems j) M) (b i)) =
          B.mul (cringPow B (B.mul (cov.elems i) (cov.elems j)) k)
            (B.mul (cringPow B (cov.elems i) M) (b j)) := by
        intro i j
        have hij := congrArg (fun m => m.down.toFun r) (hs i j)
        change (locRingMulHom B (cov.elems i) (cov.elems j)).toFun ((s i).down.toFun r) =
          (locRingCommHom B (cov.elems i) (cov.elems j)).toFun
            ((locRingMulHom B (cov.elems j) (cov.elems i)).toFun ((s j).down.toFun r)) at hij
        rw [← hb i, ← hb j] at hij
        rcases locRel_of_quot_eq B (B.mul (cov.elems i) (cov.elems j)) hij with ⟨k, hk⟩
        refine ⟨k + M, ?_⟩
        dsimp only at hk
        rw [cringPow_add, B.mul_assoc (cringPow B (B.mul (cov.elems i) (cov.elems j)) k),
          B.mul_assoc (cringPow B (B.mul (cov.elems i) (cov.elems j)) k)]
        exact hk
      let Kmat : Fin cov.n → Fin cov.n → Nat := fun i j => Classical.choose (hcompat i j)
      have hKmat : ∀ i j,
          B.mul (cringPow B (B.mul (cov.elems i) (cov.elems j)) (Kmat i j))
            (B.mul (cringPow B (cov.elems j) M) (b i)) =
          B.mul (cringPow B (B.mul (cov.elems i) (cov.elems j)) (Kmat i j))
            (B.mul (cringPow B (cov.elems i) M) (b j)) :=
        fun i j => Classical.choose_spec (hcompat i j)
      let K := finMax cov.n (fun i => finMax cov.n (fun j => Kmat i j))
      let N := M + K
      let b' : Fin cov.n → B.Carrier := fun i => B.mul (cringPow B (cov.elems i) K) (b i)
      have hb' : ∀ i, Quot.mk (locRel B (cov.elems i)) (b' i, N) = (s i).down.toFun r := by
        intro i
        rw [← hb i]
        refine Quot.sound ⟨0, ?_⟩
        show B.mul B.one (B.mul (cringPow B (cov.elems i) M) (B.mul (cringPow B (cov.elems i) K) (b i))) =
          B.mul B.one (B.mul (cringPow B (cov.elems i) (M + K)) (b i))
        rw [← B.mul_assoc (cringPow B (cov.elems i) M), ← cringPow_add]
      have hcross : ∀ i j : Fin cov.n,
          B.mul (cringPow B (cov.elems j) N) (b' i) = B.mul (cringPow B (cov.elems i) N) (b' j) := by
        intro i j
        have hle : Kmat i j ≤ K :=
          Nat.le_trans (finMax_ge cov.n (fun l => Kmat i l) j)
            (finMax_ge cov.n (fun l => finMax cov.n (fun t => Kmat l t)) i)
        have hKeq : K = (K - Kmat i j) + Kmat i j := by omega
        have hmul := congrArg (B.mul (cringPow B (B.mul (cov.elems i) (cov.elems j)) (K - Kmat i j))) (hKmat i j)
        rw [← B.mul_assoc (cringPow B (B.mul (cov.elems i) (cov.elems j)) (K - Kmat i j)),
          ← B.mul_assoc (cringPow B (B.mul (cov.elems i) (cov.elems j)) (K - Kmat i j)),
          ← cringPow_add, ← hKeq, cringPow_mul] at hmul
        have hrew : ∀ (u v w z : B.Carrier),
            B.mul (B.mul u v) (B.mul w z) = B.mul (B.mul w v) (B.mul u z) := by
          intro u v w z
          rw [B.mul_assoc u v, ← B.mul_assoc v w z, B.mul_comm v w, B.mul_assoc w v z,
            ← B.mul_assoc u w, B.mul_comm u w, B.mul_assoc w u,
            ← B.mul_assoc u v z, B.mul_comm u v, B.mul_assoc v u z, ← B.mul_assoc w v]
        have hL : B.mul (cringPow B (cov.elems j) N) (b' i) =
            B.mul (B.mul (cringPow B (cov.elems i) K) (cringPow B (cov.elems j) K))
              (B.mul (cringPow B (cov.elems j) M) (b i)) := by
          dsimp only [b', N]
          rw [cringPow_add, hrew]
        have hR : B.mul (cringPow B (cov.elems i) N) (b' j) =
            B.mul (B.mul (cringPow B (cov.elems i) K) (cringPow B (cov.elems j) K))
              (B.mul (cringPow B (cov.elems i) M) (b j)) := by
          dsimp only [b', N]
          rw [cringPow_add, hrew, B.mul_comm (cringPow B (cov.elems j) K) (cringPow B (cov.elems i) K)]
        rw [hL, hR]
        exact hmul
      rcases ideal_pow_cover B cov.n cov.elems N B.one ⟨cov.coeffs, cov.gen_one⟩ with ⟨_, d, hd⟩
      rw [cringPow_one] at hd
      let x : B.Carrier := cringFinSum B (fun j => B.mul (d j) (b' j))
      refine ⟨x, fun i => ?_⟩
      rw [← hb' i]
      refine Quot.sound ⟨0, ?_⟩
      show B.mul B.one (B.mul (cringPow B (cov.elems i) N) x) = B.mul B.one (B.mul B.one (b' i))
      rw [B.one_mul, B.one_mul, B.one_mul]
      calc
        B.mul (cringPow B (cov.elems i) N) x
            = cringFinSum B (fun j => B.mul (d j) (B.mul (cringPow B (cov.elems i) N) (b' j))) := by
              rw [cringFinSum_mul_left]
              refine cringFinSum_congr B fun j => ?_
              rw [← B.mul_assoc, B.mul_comm (cringPow B (cov.elems i) N) (d j), B.mul_assoc]
        _ = cringFinSum B (fun j => B.mul (d j) (B.mul (cringPow B (cov.elems j) N) (b' i))) :=
              cringFinSum_congr B fun j => congrArg (B.mul (d j)) (hcross i j).symm
        _ = B.mul (cringFinSum B (fun j => B.mul (d j) (cringPow B (cov.elems j) N))) (b' i) := by
              rw [cringFinSum_mul_right]
              exact cringFinSum_congr B fun j => (B.mul_assoc _ _ _).symm
        _ = b' i := by rw [hd, B.one_mul]
    let φ : CRingHom R B := {
      toFun := fun r => Classical.choose (hglue_elem r)
      map_one := hsep_elem _ _ fun i => by
        rw [Classical.choose_spec (hglue_elem R.one) i, (s i).down.map_one, (locRingHom B (cov.elems i)).map_one]
      map_add := fun r1 r2 => hsep_elem _ _ fun i => by
        rw [Classical.choose_spec (hglue_elem (R.add r1 r2)) i, (s i).down.map_add,
          (locRingHom B (cov.elems i)).map_add,
          Classical.choose_spec (hglue_elem r1) i, Classical.choose_spec (hglue_elem r2) i]
      map_mul := fun r1 r2 => hsep_elem _ _ fun i => by
        rw [Classical.choose_spec (hglue_elem (R.mul r1 r2)) i, (s i).down.map_mul,
          (locRingHom B (cov.elems i)).map_mul,
          Classical.choose_spec (hglue_elem r1) i, Classical.choose_spec (hglue_elem r2) i]
    }
    refine ⟨ULift.up φ, fun i => congrArg ULift.up (cringHom_ext fun r =>
      Classical.choose_spec (hglue_elem r) i)⟩

/-! ### Polynomial Evaluation Homomorphism `polyRing k → C` -/

private theorem cringFinSum_pad (C : CRing) (f : Nat → C.Carrier) (m d : Nat)
    (hvan : ∀ n, m ≤ n → f n = C.zero) :
    cringFinSum C (fun i : Fin (m + d) => f i.1) = cringFinSum C (fun i : Fin m => f i.1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show C.add (cringFinSum C (fun i : Fin (m + d) => f i.1)) (f (m + d)) = _
    rw [ih, hvan (m + d) (by omega), cring_add_zero]

private theorem cringFinSum_tri_swap (C : CRing) (m : Nat) (f : Nat → Nat → C.Carrier) :
    cringFinSum C (fun i : Fin (m + 1) => cringFinSum C (fun j : Fin (i.1 + 1) => f j.1 (i.1 - j.1))) =
    cringFinSum C (fun j : Fin (m + 1) => cringFinSum C (fun t : Fin (m - j.1 + 1) => f j.1 t.1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show C.add (cringFinSum C (fun i : Fin (m + 1) => cringFinSum C (fun j : Fin (i.1 + 1) => f j.1 (i.1 - j.1))))
        (cringFinSum C (fun j : Fin (m + 2) => f j.1 (m + 1 - j.1))) =
      C.add (cringFinSum C (fun j : Fin (m + 1) => cringFinSum C (fun t : Fin (m + 1 - j.1 + 1) => f j.1 t.1)))
        (cringFinSum C (fun t : Fin (m + 1 - (m + 1) + 1) => f (m + 1) t.1))
    rw [ih]
    have hsplit : cringFinSum C (fun j : Fin (m + 1) => cringFinSum C (fun t : Fin (m + 1 - j.1 + 1) => f j.1 t.1)) =
        C.add (cringFinSum C (fun j : Fin (m + 1) => cringFinSum C (fun t : Fin (m - j.1 + 1) => f j.1 t.1)))
          (cringFinSum C (fun j : Fin (m + 1) => f j.1 (m + 1 - j.1))) := by
      rw [← cringFinSum_add]
      refine cringFinSum_congr C fun j => ?_
      have heq : m + 1 - j.1 = m - j.1 + 1 := by omega
      rw [heq]; rfl
    have htail : cringFinSum C (fun j : Fin (m + 2) => f j.1 (m + 1 - j.1)) =
        C.add (cringFinSum C (fun j : Fin (m + 1) => f j.1 (m + 1 - j.1))) (f (m + 1) 0) := by
      show C.add (cringFinSum C (fun j : Fin (m + 1) => f j.1 (m + 1 - j.1))) (f (m + 1) (m + 1 - (m + 1))) = _
      have hsub : m + 1 - (m + 1) = 0 := by omega
      rw [hsub]
    have hlast : cringFinSum C (fun t : Fin (m + 1 - (m + 1) + 1) => f (m + 1) t.1) = f (m + 1) 0 := by
      have hsub : m + 1 - (m + 1) = 0 := by omega
      rw [hsub]; exact C.zero_add _
    rw [hsplit, htail, hlast, C.add_assoc]

/-- Evaluation homomorphism `k[x] → C` induced by `ι : k → C` and `t ∈ C`. -/
private def polyEvalHom (k C : CRing) (ι : CRingHom k C) (t : C.Carrier) :
    CRingHom (polyRing k) C where
  toFun := Quot.lift
    (fun p => cringFinSum C (fun i : Fin p.bound => C.mul (ι.toFun (p.coeff i.1)) (cringPow C t i.1)))
    fun p q hpq => by
      let M := max p.bound q.bound
      have hp : cringFinSum C (fun i : Fin M => C.mul (ι.toFun (p.coeff i.1)) (cringPow C t i.1)) =
          cringFinSum C (fun i : Fin p.bound => C.mul (ι.toFun (p.coeff i.1)) (cringPow C t i.1)) := by
        have hM : M = p.bound + (M - p.bound) := by omega
        rw [hM]
        exact cringFinSum_pad C (fun n => C.mul (ι.toFun (p.coeff n)) (cringPow C t n)) p.bound (M - p.bound) fun n hn => by
          rw [p.vanish n hn, cringHom_map_zero, cring_zero_mul]
      have hq : cringFinSum C (fun i : Fin M => C.mul (ι.toFun (q.coeff i.1)) (cringPow C t i.1)) =
          cringFinSum C (fun i : Fin q.bound => C.mul (ι.toFun (q.coeff i.1)) (cringPow C t i.1)) := by
        have hM : M = q.bound + (M - q.bound) := by omega
        rw [hM]
        exact cringFinSum_pad C (fun n => C.mul (ι.toFun (q.coeff n)) (cringPow C t n)) q.bound (M - q.bound) fun n hn => by
          rw [q.vanish n hn, cringHom_map_zero, cring_zero_mul]
      rw [← hp, ← hq]
      exact cringFinSum_congr C fun i => by rw [hpq i.1]
  map_one := by
    show C.add C.zero (C.mul (ι.toFun k.one) C.one) = C.one
    rw [C.zero_add, ι.map_one, C.one_mul]
  map_add x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    let M := max p.bound q.bound
    have hp : cringFinSum C (fun i : Fin M => C.mul (ι.toFun (p.coeff i.1)) (cringPow C t i.1)) =
        cringFinSum C (fun i : Fin p.bound => C.mul (ι.toFun (p.coeff i.1)) (cringPow C t i.1)) := by
      have hM : M = p.bound + (M - p.bound) := by omega
      rw [hM]
      exact cringFinSum_pad C (fun n => C.mul (ι.toFun (p.coeff n)) (cringPow C t n)) p.bound (M - p.bound) fun n hn => by
        rw [p.vanish n hn, cringHom_map_zero, cring_zero_mul]
    have hq : cringFinSum C (fun i : Fin M => C.mul (ι.toFun (q.coeff i.1)) (cringPow C t i.1)) =
        cringFinSum C (fun i : Fin q.bound => C.mul (ι.toFun (q.coeff i.1)) (cringPow C t i.1)) := by
      have hM : M = q.bound + (M - q.bound) := by omega
      rw [hM]
      exact cringFinSum_pad C (fun n => C.mul (ι.toFun (q.coeff n)) (cringPow C t n)) q.bound (M - q.bound) fun n hn => by
        rw [q.vanish n hn, cringHom_map_zero, cring_zero_mul]
    show cringFinSum C (fun i : Fin M => C.mul (ι.toFun (k.add (p.coeff i.1) (q.coeff i.1))) (cringPow C t i.1)) =
      C.add (cringFinSum C (fun i : Fin p.bound => C.mul (ι.toFun (p.coeff i.1)) (cringPow C t i.1)))
        (cringFinSum C (fun i : Fin q.bound => C.mul (ι.toFun (q.coeff i.1)) (cringPow C t i.1)))
    rw [← hp, ← hq, ← cringFinSum_add]
    exact cringFinSum_congr C fun i => by rw [ι.map_add, cring_add_mul]
  map_mul x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    show cringFinSum C (fun n : Fin (p.bound + q.bound) =>
        C.mul (ι.toFun (polyMulCoeff k p.coeff q.coeff n.1)) (cringPow C t n.1)) =
      C.mul (cringFinSum C (fun i : Fin p.bound => C.mul (ι.toFun (p.coeff i.1)) (cringPow C t i.1)))
        (cringFinSum C (fun j : Fin q.bound => C.mul (ι.toFun (q.coeff j.1)) (cringPow C t j.1)))
    cases Nat.decEq (p.bound + q.bound) 0 with
    | isTrue h0 =>
      have hp0 : p.bound = 0 := by omega
      rw [h0, hp0]
      exact (cring_zero_mul C _).symm
    | isFalse h0 =>
      let M := p.bound + q.bound - 1
      have hM : p.bound + q.bound = M + 1 := by omega
      rw [hM]
      have hLHS : cringFinSum C (fun n : Fin (M + 1) =>
          C.mul (ι.toFun (polyMulCoeff k p.coeff q.coeff n.1)) (cringPow C t n.1)) =
        cringFinSum C (fun n : Fin (M + 1) =>
          cringFinSum C (fun j : Fin (n.1 + 1) =>
            C.mul (C.mul (ι.toFun (p.coeff j.1)) (cringPow C t j.1))
              (C.mul (ι.toFun (q.coeff (n.1 - j.1))) (cringPow C t (n.1 - j.1))))) := by
        refine cringFinSum_congr C fun n => ?_
        dsimp only [polyMulCoeff]
        rw [cringHom_map_finSum, cringFinSum_mul_right]
        refine cringFinSum_congr C fun j => ?_
        have hne : n.1 = j.1 + (n.1 - j.1) := by omega
        have hpow : cringPow C t n.1 = C.mul (cringPow C t j.1) (cringPow C t (n.1 - j.1)) :=
          (congrArg (cringPow C t) hne).trans (cringPow_add C t _ _)
        rw [ι.map_mul, hpow]
        have hm : ∀ (a b c d : C.Carrier),
            C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
          intro a b c d
          rw [C.mul_assoc a b, ← C.mul_assoc b c d, C.mul_comm b c, C.mul_assoc c b d, ← C.mul_assoc a c]
        exact hm _ _ _ _
      rw [hLHS, cringFinSum_tri_swap C M
        (fun a b => C.mul (C.mul (ι.toFun (p.coeff a)) (cringPow C t a))
          (C.mul (ι.toFun (q.coeff b)) (cringPow C t b)))]
      have hRHS : C.mul (cringFinSum C (fun i : Fin p.bound => C.mul (ι.toFun (p.coeff i.1)) (cringPow C t i.1)))
          (cringFinSum C (fun j : Fin q.bound => C.mul (ι.toFun (q.coeff j.1)) (cringPow C t j.1))) =
        cringFinSum C (fun j : Fin (M + 1) =>
          cringFinSum C (fun s : Fin (M - j.1 + 1) =>
            C.mul (C.mul (ι.toFun (p.coeff j.1)) (cringPow C t j.1))
              (C.mul (ι.toFun (q.coeff s.1)) (cringPow C t s.1)))) := by
        have hpad_p : cringFinSum C (fun j : Fin (M + 1) =>
            C.mul (C.mul (ι.toFun (p.coeff j.1)) (cringPow C t j.1))
              (cringFinSum C (fun s : Fin q.bound => C.mul (ι.toFun (q.coeff s.1)) (cringPow C t s.1)))) =
          cringFinSum C (fun j : Fin p.bound =>
            C.mul (C.mul (ι.toFun (p.coeff j.1)) (cringPow C t j.1))
              (cringFinSum C (fun s : Fin q.bound => C.mul (ι.toFun (q.coeff s.1)) (cringPow C t s.1)))) := by
          have heq : M + 1 = p.bound + q.bound := hM.symm
          rw [heq]
          exact cringFinSum_pad C (fun n => C.mul (C.mul (ι.toFun (p.coeff n)) (cringPow C t n))
              (cringFinSum C (fun s : Fin q.bound => C.mul (ι.toFun (q.coeff s.1)) (cringPow C t s.1)))) p.bound q.bound fun n hn => by
            rw [p.vanish n hn, cringHom_map_zero, cring_zero_mul, cring_zero_mul]
        rw [cringFinSum_mul_right, ← hpad_p]
        refine cringFinSum_congr C fun j => ?_
        rw [cringFinSum_mul_left]
        cases Nat.decLt j.1 p.bound with
        | isTrue hj =>
          have hge : q.bound ≤ M - j.1 + 1 := by omega
          have heq : M - j.1 + 1 = q.bound + ((M - j.1 + 1) - q.bound) := by omega
          rw [heq]
          exact (cringFinSum_pad C (fun n => C.mul (C.mul (ι.toFun (p.coeff j.1)) (cringPow C t j.1))
              (C.mul (ι.toFun (q.coeff n)) (cringPow C t n))) q.bound ((M - j.1 + 1) - q.bound) fun n hn => by
            rw [q.vanish n hn, cringHom_map_zero, cring_zero_mul, cring_mul_zero]).symm
        | isFalse hj =>
          have h0p : C.mul (ι.toFun (p.coeff j.1)) (cringPow C t j.1) = C.zero := by
            rw [p.vanish j.1 (by omega), cringHom_map_zero, cring_zero_mul]
          rw [cringFinSum_zero C _ (fun _ => by rw [h0p, cring_zero_mul]),
            cringFinSum_zero C _ (fun _ => by rw [h0p, cring_zero_mul])]
      exact hRHS.symm

/-- Indeterminate `x ∈ k[x]`. -/
private def polyX (k : CRing) : (polyRing k).Carrier :=
  Quot.mk (polyRel k) ⟨fun n => match n with | 1 => k.one | _ => k.zero, 2, fun n hn => by
    cases n with
    | zero => omega
    | succ n => cases n with | zero => omega | succ _ => rfl⟩

private theorem polyEvalHom_X (k C : CRing) (ι : CRingHom k C) (t : C.Carrier) :
    (polyEvalHom k C ι t).toFun (polyX k) = t := by
  show C.add (C.add C.zero (C.mul (ι.toFun k.zero) C.one))
      (C.mul (ι.toFun k.one) (C.mul C.one t)) = t
  rw [cringHom_map_zero, cring_zero_mul, C.zero_add, C.zero_add, ι.map_one, C.one_mul, C.one_mul]

/-- The exterior superalgebra `Λ_k(θ₁, θ₂)` over any commutative ring `k`. -/
private def ext2Super (k : CRing) : SuperCRing where
  even := dualNumCRing k
  Odd := k.Carrier × k.Carrier
  oddZero := (k.zero, k.zero)
  oddAdd x y := (k.add x.1 y.1, k.add x.2 y.2)
  oddNeg x := (k.neg x.1, k.neg x.2)
  odd_add_assoc _ _ _ := Prod.ext (k.add_assoc _ _ _) (k.add_assoc _ _ _)
  odd_zero_add _ := Prod.ext (k.zero_add _) (k.zero_add _)
  odd_add_comm _ _ := Prod.ext (k.add_comm _ _) (k.add_comm _ _)
  odd_neg_add _ := Prod.ext (k.neg_add _) (k.neg_add _)
  smul a x := (k.mul a.1 x.1, k.mul a.1 x.2)
  smul_one _ := Prod.ext (k.one_mul _) (k.one_mul _)
  smul_mul _ _ _ := Prod.ext (k.mul_assoc _ _ _) (k.mul_assoc _ _ _)
  smul_add _ _ _ := Prod.ext (k.mul_add _ _ _) (k.mul_add _ _ _)
  add_smul _ _ _ := Prod.ext (cring_add_mul k _ _ _) (cring_add_mul k _ _ _)
  mulOO x y := (k.zero, k.add (k.mul x.1 y.2) (k.neg (k.mul x.2 y.1)))
  mulOO_self x := Prod.ext rfl (by
    show k.add (k.mul x.1 x.2) (k.neg (k.mul x.2 x.1)) = k.zero
    rw [k.mul_comm x.2 x.1, cring_add_neg])
  mulOO_antisymm x y := Prod.ext (cring_neg_zero k).symm (by
    show k.add (k.mul x.1 y.2) (k.neg (k.mul x.2 y.1)) =
      k.neg (k.add (k.mul y.1 x.2) (k.neg (k.mul y.2 x.1)))
    rw [cring_neg_add, cring_neg_neg, k.mul_comm y.2 x.1, k.mul_comm y.1 x.2, k.add_comm])
  mulOO_add_left x y z := Prod.ext (k.zero_add k.zero).symm (by
    show k.add (k.mul (k.add x.1 y.1) z.2) (k.neg (k.mul (k.add x.2 y.2) z.1)) =
      k.add (k.add (k.mul x.1 z.2) (k.neg (k.mul x.2 z.1)))
        (k.add (k.mul y.1 z.2) (k.neg (k.mul y.2 z.1)))
    rw [cring_add_mul, cring_add_mul, cring_neg_add, k.add_assoc, k.add_assoc,
      ← k.add_assoc (k.mul y.1 z.2), k.add_comm (k.mul y.1 z.2) (k.neg (k.mul x.2 z.1)),
      k.add_assoc (k.neg (k.mul x.2 z.1))])
  mulOO_smul_left a x y := Prod.ext (cring_mul_zero k a.1).symm (by
    show k.add (k.mul (k.mul a.1 x.1) y.2) (k.neg (k.mul (k.mul a.1 x.2) y.1)) =
      k.add (k.mul a.1 (k.add (k.mul x.1 y.2) (k.neg (k.mul x.2 y.1)))) (k.mul a.2 k.zero)
    rw [cring_mul_zero, cring_add_zero, k.mul_add, cring_mul_neg, k.mul_assoc, k.mul_assoc])
  mulOO_assoc x y z := Prod.ext
    (by show k.mul k.zero z.1 = k.mul k.zero x.1; rw [cring_zero_mul, cring_zero_mul])
    (by show k.mul k.zero z.2 = k.mul k.zero x.2; rw [cring_zero_mul, cring_zero_mul])

/-- Inclusion `k → dualNumCRing k`, `a ↦ (a, 0)`. -/
private def dualNumIncl (k : CRing) : CRingHom k (dualNumCRing k) where
  toFun a := (a, k.zero)
  map_one := rfl
  map_add _ _ := Prod.ext rfl (k.zero_add k.zero).symm
  map_mul a b := Prod.ext rfl (by
    show k.zero = k.add (k.mul a k.zero) (k.mul k.zero b)
    rw [cring_mul_zero, cring_zero_mul, k.zero_add])

/-- Projection `dualNumCRing k → k`, `(a, b) ↦ a`. -/
private def dualNumProj (k : CRing) : CRingHom (dualNumCRing k) k where
  toFun p := p.1
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Canonical monomorphism `i^op(k[ε]/(ε²)) ↪ Λ_k(θ₁, θ₂)`. -/
private def dualToExt2 (k : CRing) : SuperCRingHom (iOp (dualNumCRing k)) (ext2Super k) where
  evenHom := CRingHom.id (dualNumCRing k)
  oddFun _ := (k.zero, k.zero)
  map_oddAdd _ _ := Prod.ext (k.zero_add k.zero).symm (k.zero_add k.zero).symm
  map_smul a _ := Prod.ext (cring_mul_zero k a.1).symm (cring_mul_zero k a.1).symm
  map_mulOO _ _ := Prod.ext rfl (by
    show k.zero = k.add (k.mul k.zero k.zero) (k.neg (k.mul k.zero k.zero))
    rw [cring_mul_zero, cring_neg_zero, k.zero_add])

/-- Part 5: For every field `k`, `R^*(𝔸¹_k)` is NOT a superscheme. -/
private theorem part5_not_superscheme (k : CRing) (hk : IsFieldRing k) :
    ¬ IsSuperScheme (RPull (specAff (polyRing k))) := by
  intro ⟨_, hcov⟩
  let Y := RPull (specAff (polyRing k))
  let A := iOp (dualNumCRing k)
  let B := ext2Super k
  let ι : SuperCRingHom A B := dualToExt2 k
  let π : SuperCRingHom A (iOp k) := iOpHom (dualNumProj k)
  let baseA : CRingHom k (ROp A) := CRingHom.comp (ROpQuot A) (dualNumIncl k)
  let p0 : Y.obj A := ULift.up (polyEvalHom k (ROp A) baseA ((ROpQuot A).toFun (k.zero, k.zero)))
  let p1 : Y.obj A := ULift.up (polyEvalHom k (ROp A) baseA ((ROpQuot A).toFun (k.zero, k.one)))
  -- Step 1: `p0 ≠ p1`
  have hp01 : p0 ≠ p1 := by
    intro heq
    have hX := congrArg (fun m => (ROp_iOp_inv (dualNumCRing k)).toFun (m.down.toFun (polyX k))) heq
    rw [polyEvalHom_X, polyEvalHom_X] at hX
    have h2 := congrArg Prod.snd hX
    exact hk.zero_ne_one h2
  -- Step 2: `Y.map π p0 = Y.map π p1` (call this `x0`)
  let x0 : Y.obj (iOp k) := Y.map π p0
  have hp1_res : Y.map π p1 = x0 := by
    apply congrArg ULift.up
    have heq_base : CRingHom.comp (ROpHom π) baseA = ROpQuot (iOp k) :=
      cringHom_ext fun _ => rfl
    refine cringHom_ext fun q => Quot.inductionOn q fun P => ?_
    change (ROpHom π).toFun (cringFinSum (ROp A) (fun i : Fin P.bound =>
        (ROp A).mul (baseA.toFun (P.coeff i.1))
          (cringPow (ROp A) ((ROpQuot A).toFun (k.zero, k.one)) i.1))) =
      (ROpHom π).toFun (cringFinSum (ROp A) (fun i : Fin P.bound =>
        (ROp A).mul (baseA.toFun (P.coeff i.1))
          (cringPow (ROp A) ((ROpQuot A).toFun (k.zero, k.zero)) i.1)))
    rw [cringHom_map_finSum, cringHom_map_finSum]
    refine cringFinSum_congr (ROp (iOp k)) fun i => ?_
    rw [(ROpHom π).map_mul, (ROpHom π).map_mul, cringHom_map_pow, cringHom_map_pow]
    rfl
  -- Step 3: `Y.map ι p0 = Y.map ι p1` because `(0, 1) = θ₁ · θ₂ ∈ B₁ · B₁`
  have h01_B : (ROpHom ι).toFun ((ROpQuot A).toFun (k.zero, k.one)) =
      (ROpHom ι).toFun ((ROpQuot A).toFun (k.zero, k.zero)) := by
    refine Quot.sound ?_
    show InOddSq B ((dualNumCRing k).add (k.zero, k.one) ((dualNumCRing k).neg (k.zero, k.zero)))
    have hprod : B.mulOO (k.one, k.zero) (k.zero, k.one) = (k.zero, k.one) :=
      Prod.ext rfl (by
        show k.add (k.mul k.one k.one) (k.neg (k.mul k.zero k.zero)) = k.one
        rw [k.one_mul, cring_mul_zero, cring_neg_zero, cring_add_zero])
    have heq : (dualNumCRing k).add (k.zero, k.one) ((dualNumCRing k).neg (k.zero, k.zero)) =
        (k.zero, k.one) :=
      Prod.ext (by show k.add k.zero (k.neg k.zero) = k.zero; rw [cring_neg_zero, k.zero_add])
        (by show k.add k.one (k.neg k.zero) = k.one; rw [cring_neg_zero, cring_add_zero])
    rw [heq, ← hprod]
    exact InOddSq.prod (A := B) (k.one, k.zero) (k.zero, k.one)
  have hι_eq : Y.map ι p0 = Y.map ι p1 := by
    apply congrArg ULift.up
    refine cringHom_ext fun q => Quot.inductionOn q fun P => ?_
    change (ROpHom ι).toFun (cringFinSum (ROp A) (fun i : Fin P.bound =>
        (ROp A).mul (baseA.toFun (P.coeff i.1))
          (cringPow (ROp A) ((ROpQuot A).toFun (k.zero, k.zero)) i.1))) =
      (ROpHom ι).toFun (cringFinSum (ROp A) (fun i : Fin P.bound =>
        (ROp A).mul (baseA.toFun (P.coeff i.1))
          (cringPow (ROp A) ((ROpQuot A).toFun (k.zero, k.one)) i.1)))
    rw [cringHom_map_finSum, cringHom_map_finSum]
    refine cringFinSum_congr (ROp B) fun i => ?_
    rw [(ROpHom ι).map_mul, (ROpHom ι).map_mul, cringHom_map_pow, cringHom_map_pow, h01_B]
  -- Step 4: Open affine neighborhood `Spec(S) ↪ Y` containing `x0`
  rcases hcov k hk x0 with ⟨S, incl, ⟨hinj, hopen⟩, u0, hu0⟩
  -- Helper: any `p : Y.obj A` with `Y.map π p = x0` lifts into `Spec(S)(A)`
  have hlift : ∀ p : Y.obj A, Y.map π p = x0 → ∃ v : (specSAff S).obj A, incl.app A v = p := by
    intro p hp
    rcases hopen A p with ⟨I, hI⟩
    have hπ_in : ∃ u : (specSAff S).obj (iOp k), incl.app (iOp k) u = Y.map π p :=
      ⟨u0, hu0.trans hp.symm⟩
    rcases (hI (iOp k) π).1 hπ_in with ⟨n, a, c, haI, hsum⟩
    let s : (dualNumCRing k).Carrier := cringFinSum (dualNumCRing k) (fun i => (dualNumCRing k).mul (c i, k.zero) (a i))
    have hs1 : s.1 = k.one := by
      change (dualNumProj k).toFun s = k.one
      dsimp only [s]
      rw [cringHom_map_finSum]
      exact hsum
    let sInv : (dualNumCRing k).Carrier := (k.one, k.neg s.2)
    have hsInv : (dualNumCRing k).mul sInv s = (dualNumCRing k).one := by
      refine Prod.ext ?_ ?_
      · show k.mul k.one s.1 = k.one
        rw [k.one_mul, hs1]
      · show k.add (k.mul k.one s.2) (k.mul (k.neg s.2) s.1) = k.zero
        rw [k.one_mul, hs1, cring_mul_one, cring_add_neg]
    have hid_in : ∃ v : (specSAff S).obj A, incl.app A v = Y.map (SuperCRingHom.id A) p := by
      refine (hI A (SuperCRingHom.id A)).2 ⟨n, a, fun i => (dualNumCRing k).mul sInv (c i, k.zero), haI, ?_⟩
      have h1 : cringFinSum (dualNumCRing k) (fun i => (dualNumCRing k).mul
          ((dualNumCRing k).mul sInv (c i, k.zero)) (a i)) = (dualNumCRing k).mul sInv s := by
        rw [cringFinSum_mul_left]
        exact cringFinSum_congr (dualNumCRing k) fun i => (dualNumCRing k).mul_assoc sInv (c i, k.zero) (a i)
      exact h1.trans hsInv
    rcases hid_in with ⟨v, hv⟩
    exact ⟨v, hv.trans (Y.map_id A p)⟩
  rcases hlift p0 rfl with ⟨v0, hv0⟩
  rcases hlift p1 hp1_res with ⟨v1, hv1⟩
  -- Step 5: `v0` and `v1` map to the same element under `ι : A ↪ B`, contradicting injectivity
  have hB_eq : incl.app B ((specSAff S).map ι v0) = incl.app B ((specSAff S).map ι v1) := by
    rw [incl.naturality ι v0, incl.naturality ι v1, hv0, hv1, hι_eq]
  have hv_map : (specSAff S).map ι v0 = (specSAff S).map ι v1 := hinj B _ _ hB_eq
  have hv_eq : v0 = v1 := by
    cases v0 with | up f0 =>
    cases v1 with | up f1 =>
    apply congrArg ULift.up
    have hcomp : SuperCRingHom.comp ι f0 = SuperCRingHom.comp ι f1 := congrArg ULift.down hv_map
    have hev : f0.evenHom = f1.evenHom := by
      have h1 := congrArg SuperCRingHom.evenHom hcomp
      exact (cringHom_id_comp f0.evenHom).symm.trans (h1.trans (cringHom_id_comp f1.evenHom))
    exact superHom_ext hev fun _ => rfl
  exact hp01 (hv0.symm.trans ((congrArg (incl.app A) hv_eq).trans hv1))

/-! ## Section 6: Part 6 — Concrete Characterization of `R_*` -/

/-- Parity involution `σ_A(a₀, a₁) = (a₀, -a₁)` on any supercommutative ring `A`. -/
private def parityInv (A : SuperCRing) : SuperCRingHom A A where
  evenHom := CRingHom.id A.even
  oddFun x := A.oddNeg x
  map_oddAdd x y := by
    apply super_odd_add_left_cancel A (x := A.oddAdd x y)
    rw [super_odd_add_neg, A.odd_add_assoc, ← A.odd_add_assoc y (A.oddNeg x),
      A.odd_add_comm y (A.oddNeg x), A.odd_add_assoc (A.oddNeg x) y,
      super_odd_add_neg, super_odd_add_zero, super_odd_add_neg]
  map_smul a x := (super_smul_oddNeg A a x).symm
  map_mulOO x y := by
    show A.mulOO x y = A.mulOO (A.oddNeg x) (A.oddNeg y)
    rw [super_mulOO_neg_left, super_mulOO_neg_right, cring_neg_neg]

/-- Part 6a: When `2` is invertible in `B`, `R_*(𝔸^{0|1})(B)` is a singleton. -/
private theorem part6_odd_singleton (B : CRing)
    (h2 : ∃ inv2 : B.Carrier, B.mul (B.add B.one B.one) inv2 = B.one) :
    ∃ η₀ : (RStar affineLineOdd).obj B, ∀ η : (RStar affineLineOdd).obj B, η = η₀ := by
  let η₀ : (RStar affineLineOdd).obj B := {
    app := fun A _ => ULift.up A.oddZero
    naturality := fun f _ => congrArg ULift.up (superHom_map_oddZero f).symm
  }
  refine ⟨η₀, fun η => saffNat_ext fun A ⟨φ⟩ => ?_⟩
  apply congrArg ULift.up
  let v : A.Odd := (η.app A (ULift.up φ)).down
  have hROp : ROpHom (parityInv A) = CRingHom.id (ROp A) :=
    cringHom_ext fun q => Quot.inductionOn q fun _ => rfl
  have hnat := congrArg ULift.down (η.naturality (parityInv A) (ULift.up φ))
  have hfix : (RPull (specAff B)).map (parityInv A) (ULift.up φ) = ULift.up φ :=
    congrArg ULift.up (by rw [hROp]; exact cringHom_id_comp φ)
  rw [hfix] at hnat
  -- `v = -v`, hence `2 • v = 0`
  have hvneg : A.oddNeg v = v := hnat.symm
  have h2v : A.smul (A.even.add A.even.one A.even.one) v = A.oddZero := by
    rw [A.add_smul, A.smul_one]
    have hneg : A.oddAdd (A.oddNeg v) v = A.oddZero := A.odd_neg_add v
    rw [hvneg] at hneg
    exact hneg
  -- Lift `inv2` from `ROp A` to `A.even` so `2` is invertible in `A.even`
  rcases h2 with ⟨inv2, hinv2⟩
  rcases Quot.exists_rep (φ.toFun inv2) with ⟨u, hu⟩
  have hprod : (ROpQuot A).toFun (A.even.mul (A.even.add A.even.one A.even.one) u) = (ROp A).one := by
    have hφ2 := congrArg φ.toFun hinv2
    rw [φ.map_mul, φ.map_add, φ.map_one, ← hu] at hφ2
    exact hφ2
  have hrel : oddSqRel A A.even.one (A.even.mul (A.even.add A.even.one A.even.one) u) :=
    oddSqRel_of_quot_eq hprod.symm
  rcases unit_of_one_sub_nilpotent A.even (A.even.mul (A.even.add A.even.one A.even.one) u)
      (inOddSq_nilpotent hrel) with ⟨w, hw⟩
  calc
    v = A.smul A.even.one v := (A.smul_one v).symm
    _ = A.smul (A.even.mul (A.even.mul (A.even.add A.even.one A.even.one) u) w) v := by rw [hw]
    _ = A.smul (A.even.mul w u) (A.smul (A.even.add A.even.one A.even.one) v) := by
        rw [← A.smul_mul, A.even.mul_comm (A.even.mul _ u) w, ← A.even.mul_assoc,
          A.even.mul_comm (A.even.mul w _), A.even.mul_assoc w u,
          ← A.even.mul_assoc u w, A.even.mul_comm u w, A.even.mul_assoc w u]
    _ = A.oddZero := by rw [h2v, super_smul_oddZero]

/-- Constant-polynomial inclusion `k → k[x]`. -/
private def polyConstHom (k : CRing) : CRingHom k (polyRing k) where
  toFun c := Quot.mk (polyRel k) ⟨fun n => match n with | 0 => c | _ + 1 => k.zero, 1, fun n hn => by
    cases n with | zero => omega | succ _ => rfl⟩
  map_one := rfl
  map_add a b := Quot.sound fun n => by
    cases n with | zero => rfl | succ _ => exact (k.zero_add k.zero).symm
  map_mul a b := Quot.sound fun n => by
    cases n with
    | zero => exact (k.zero_add (k.mul a b)).symm
    | succ n =>
      show k.zero = cringFinSum k (fun i : Fin (n + 2) =>
        k.mul (match i.1 with | 0 => a | _ + 1 => k.zero)
          (match n + 1 - i.1 with | 0 => b | _ + 1 => k.zero))
      refine (cringFinSum_zero k _ fun i => ?_).symm
      cases hi : i.1 with
      | zero =>
        have hsub : n + 1 - 0 = n + 1 := by omega
        rw [hsub]; exact cring_mul_zero k a
      | succ _ => exact cring_zero_mul k _

/-- Extract the `n`-th coefficient of a polynomial in `polyRing k`. -/
private def polyCoeff (k : CRing) (n : Nat) : (polyRing k).Carrier → k.Carrier :=
  Quot.lift (fun p => p.coeff n) fun _ _ h => h n

private theorem polyCoeff_add (k : CRing) (n : Nat) (x y : (polyRing k).Carrier) :
    polyCoeff k n ((polyRing k).add x y) = k.add (polyCoeff k n x) (polyCoeff k n y) :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private theorem polyCoeff_finSum (k : CRing) (n : Nat) {m : Nat} (f : Fin m → (polyRing k).Carrier) :
    polyCoeff k n (cringFinSum (polyRing k) f) = cringFinSum k (fun i => polyCoeff k n (f i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show polyCoeff k n ((polyRing k).add (cringFinSum (polyRing k) (fun i => f i.castSucc)) (f (Fin.last m))) =
      k.add (cringFinSum k (fun i => polyCoeff k n (f i.castSucc))) (polyCoeff k n (f (Fin.last m)))
    rw [polyCoeff_add, ih]

private theorem polyCoeff_mul_const (k : CRing) (n : Nat) (c : k.Carrier) (x : (polyRing k).Carrier) :
    polyCoeff k n ((polyRing k).mul ((polyConstHom k).toFun c) x) = k.mul c (polyCoeff k n x) := by
  refine Quot.inductionOn x fun p => ?_
  show cringFinSum k (fun i : Fin (n + 1) =>
      k.mul (match i.1 with | 0 => c | _ + 1 => k.zero) (p.coeff (n - i.1))) = k.mul c (p.coeff n)
  have hfirst : ∀ {m : Nat} (f : Fin (m + 1) → k.Carrier),
      cringFinSum k f = k.add (f 0) (cringFinSum k (fun i : Fin m => f i.succ)) := by
    intro m; induction m with
    | zero => intro f; show k.add k.zero (f 0) = k.add (f 0) k.zero; rw [k.add_comm]
    | succ m ih =>
      intro f
      show k.add (cringFinSum k (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) =
        k.add (f 0) (k.add (cringFinSum k (fun i : Fin m => f i.castSucc.succ)) (f (Fin.last (m + 1))))
      rw [ih (fun i => f i.castSucc), k.add_assoc]; rfl
  rw [hfirst]
  show k.add (k.mul c (p.coeff (n - 0)))
      (cringFinSum k (fun i : Fin n => k.mul k.zero (p.coeff (n - (i.1 + 1))))) = k.mul c (p.coeff n)
  rw [cringFinSum_zero k _ (fun _ => cring_zero_mul k _), Nat.sub_zero, cring_add_zero]

private theorem polyCoeff_pow_X (k : CRing) (n m : Nat) :
    polyCoeff k n (cringPow (polyRing k) (polyX k) m) = if n = m then k.one else k.zero := by
  induction m generalizing n with
  | zero =>
    show (match n with | 0 => k.one | _ + 1 => k.zero) = if n = 0 then k.one else k.zero
    cases n with | zero => rfl | succ _ => rfl
  | succ m ih =>
    have hmul : cringPow (polyRing k) (polyX k) (m + 1) =
        (polyRing k).mul (polyX k) (cringPow (polyRing k) (polyX k) m) :=
      (polyRing k).mul_comm _ _
    rw [hmul]
    refine Quot.inductionOn (cringPow (polyRing k) (polyX k) m) (fun p hp => ?_) ih
    show cringFinSum k (fun i : Fin (n + 1) =>
        k.mul (match i.1 with | 1 => k.one | _ => k.zero) (p.coeff (n - i.1))) =
      if n = m + 1 then k.one else k.zero
    cases n with
    | zero =>
      show k.add k.zero (k.mul k.zero (p.coeff 0)) = k.zero
      rw [cring_zero_mul, k.zero_add]
    | succ n =>
      have hfirst : ∀ {d : Nat} (f : Fin (d + 1) → k.Carrier),
          cringFinSum k f = k.add (f 0) (cringFinSum k (fun i : Fin d => f i.succ)) := by
        intro d; induction d with
        | zero => intro f; show k.add k.zero (f 0) = k.add (f 0) k.zero; rw [k.add_comm]
        | succ d ihd =>
          intro f
          show k.add (cringFinSum k (fun i : Fin (d + 1) => f i.castSucc)) (f (Fin.last (d + 1))) =
            k.add (f 0) (k.add (cringFinSum k (fun i : Fin d => f i.castSucc.succ)) (f (Fin.last (d + 1))))
          rw [ihd (fun i => f i.castSucc), k.add_assoc]; rfl
      rw [hfirst, hfirst]
      show k.add (k.mul k.zero (p.coeff (n + 1 - 0)))
          (k.add (k.mul k.one (p.coeff (n + 1 - 1)))
            (cringFinSum k (fun i : Fin n => k.mul k.zero (p.coeff (n + 1 - (i.1 + 2)))))) =
        if n + 1 = m + 1 then k.one else k.zero
      rw [cring_zero_mul, k.zero_add, k.one_mul,
        cringFinSum_zero k _ (fun _ => cring_zero_mul k _), cring_add_zero]
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      have hpn : p.coeff n = if n = m then k.one else k.zero := hp n
      rw [hpn]
      cases Nat.decEq n m with
      | isTrue h =>
        subst h
        simp only [ite_true]
      | isFalse h =>
        have h' : n + 1 ≠ m + 1 := by omega
        simp only [h, h', ite_false]

/-- Part 6b: Every section of `R_*(𝔸^{1|0})` on `ℤ[x]` evaluates to a constant integer polynomial on `i^op(ℤ[x])`. -/
private theorem part6_int_poly_const (η : (RStar affineLineEven).obj (polyRing intCRing)) :
    ∃ c : Int,
      (η.app (iOp (polyRing intCRing)) (ULift.up (ROpQuot (iOp (polyRing intCRing))))).down =
        Quot.mk (polyRel intCRing) ⟨fun n => match n with | 0 => c | _ + 1 => intCRing.zero, 1, fun n hn => by
          cases n with | zero => omega | succ _ => rfl⟩ := by
  let R := polyRing intCRing
  let E := ext2Super R
  let p : R.Carrier := (η.app (iOp R) (ULift.up (ROpQuot (iOp R)))).down
  rcases Quot.exists_rep p with ⟨P, hP⟩
  refine ⟨P.coeff 0, ?_⟩
  change p = _
  rw [← hP]
  -- Define `f0, f1 : i^op(R) → ext2Super R` sending `x ↦ (x, 0)` vs `x ↦ (x, 1)`
  let f0 : SuperCRingHom (iOp R) E := (adj_iOp_LOp R E).invFun (dualNumIncl R)
  let baseE : CRingHom intCRing (dualNumCRing R) := CRingHom.comp (dualNumIncl R) (polyConstHom intCRing)
  let f1 : SuperCRingHom (iOp R) E := (adj_iOp_LOp R E).invFun (polyEvalHom intCRing (dualNumCRing R) baseE (polyX intCRing, R.one))
  -- Show `ROpHom f0 ∘ ROpQuot (iOp R) = ROpHom f1 ∘ ROpQuot (iOp R)`
  have hROp_eq : CRingHom.comp (ROpHom f0) (ROpQuot (iOp R)) =
      CRingHom.comp (ROpHom f1) (ROpQuot (iOp R)) := by
    have hX : (ROpQuot E).toFun (polyX intCRing, R.zero) = (ROpQuot E).toFun (polyX intCRing, R.one) := by
      refine Quot.sound ?_
      show InOddSq E ((dualNumCRing R).add (polyX intCRing, R.zero) ((dualNumCRing R).neg (polyX intCRing, R.one)))
      have hprod : E.mulOO (R.one, R.zero) (R.zero, R.neg R.one) = (R.zero, R.neg R.one) :=
        Prod.ext rfl (by
          show R.add (R.mul R.one (R.neg R.one)) (R.neg (R.mul R.zero R.zero)) = R.neg R.one
          rw [R.one_mul, cring_mul_zero, cring_neg_zero, cring_add_zero])
      have heq : (dualNumCRing R).add (polyX intCRing, R.zero) ((dualNumCRing R).neg (polyX intCRing, R.one)) =
          (R.zero, R.neg R.one) :=
        Prod.ext (by show R.add (polyX intCRing) (R.neg (polyX intCRing)) = R.zero; exact cring_add_neg R _)
          (by show R.add R.zero (R.neg R.one) = R.neg R.one; exact R.zero_add _)
      rw [heq, ← hprod]
      exact InOddSq.prod (A := E) (R.one, R.zero) (R.zero, R.neg R.one)
    -- Both sides agree with `polyEvalHom intCRing (ROp E) ... ((ROpQuot E).toFun (polyX, 0))`
    have h0_eval : CRingHom.comp (ROpQuot E) f0.evenHom =
        polyEvalHom intCRing (ROp E) (CRingHom.comp (ROpQuot E) baseE) ((ROpQuot E).toFun (polyX intCRing, R.zero)) := by
      refine cringHom_ext fun q => Quot.inductionOn q fun Q => ?_
      have hQ : (Quot.mk (polyRel intCRing) Q : R.Carrier) =
          cringFinSum R (fun i : Fin Q.bound =>
            R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1)) := by
        rcases Quot.exists_rep (cringFinSum R (fun i : Fin Q.bound =>
            R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1))) with ⟨S, hS⟩
        rw [← hS]
        refine Quot.sound fun n => ?_
        change Q.coeff n = polyCoeff intCRing n (Quot.mk (polyRel intCRing) S)
        rw [hS]
        rw [polyCoeff_finSum]
        have hterm : ∀ i : Fin Q.bound,
            polyCoeff intCRing n (R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1)) =
            if n = i.1 then Q.coeff i.1 else intCRing.zero := by
          intro i
          rw [polyCoeff_mul_const, polyCoeff_pow_X]
          cases Nat.decEq n i.1 with
          | isTrue h => simp only [h, ite_true]; exact cring_mul_one intCRing _
          | isFalse h => simp only [h, ite_false]; exact cring_mul_zero intCRing _
        rw [cringFinSum_congr intCRing hterm]
        have hdelta : ∀ (m : Nat) (g : Nat → intCRing.Carrier),
            cringFinSum intCRing (fun i : Fin m => if n = i.1 then g i.1 else intCRing.zero) =
            if n < m then g n else intCRing.zero := by
          intro m g
          induction m with
          | zero => rfl
          | succ m ihm =>
            show intCRing.add (cringFinSum intCRing (fun i : Fin m => if n = i.1 then g i.1 else intCRing.zero))
                (if n = m then g m else intCRing.zero) = if n < m + 1 then g n else intCRing.zero
            rw [ihm]
            cases Nat.decLt n m with
            | isTrue hlt =>
              have hne : n ≠ m := by omega
              have hlt' : n < m + 1 := by omega
              rw [if_pos hlt, if_neg hne, if_pos hlt']
              exact cring_add_zero intCRing _
            | isFalse hlt =>
              cases Nat.decEq n m with
              | isTrue heq =>
                have hlt' : n < m + 1 := by omega
                rw [if_neg hlt, if_pos heq, if_pos hlt', heq]
                exact intCRing.zero_add _
              | isFalse hne =>
                have hlt' : ¬ n < m + 1 := by omega
                rw [if_neg hlt, if_neg hne, if_neg hlt']
                rfl
        rw [hdelta Q.bound Q.coeff]
        cases Nat.decLt n Q.bound with
        | isTrue hlt => simp only [hlt, ite_true]
        | isFalse hlt => simp only [hlt, ite_false]; exact Q.vanish n (by omega)
      change (ROpQuot E).toFun ((dualNumIncl R).toFun (Quot.mk (polyRel intCRing) Q)) =
        (polyEvalHom intCRing (ROp E) (CRingHom.comp (ROpQuot E) baseE) ((ROpQuot E).toFun (polyX intCRing, R.zero))).toFun (Quot.mk (polyRel intCRing) Q)
      rw [hQ]
      have hmap : (CRingHom.comp (ROpQuot E) (dualNumIncl R)).toFun
          (cringFinSum R (fun i : Fin Q.bound =>
            R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1))) =
        cringFinSum (ROp E) (fun i : Fin Q.bound =>
          (CRingHom.comp (ROpQuot E) (dualNumIncl R)).toFun
            (R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1))) :=
        cringHom_map_finSum (CRingHom.comp (ROpQuot E) (dualNumIncl R)) _
      have hmapR : (polyEvalHom intCRing (ROp E) (CRingHom.comp (ROpQuot E) baseE) ((ROpQuot E).toFun (polyX intCRing, R.zero))).toFun
          (cringFinSum R (fun i : Fin Q.bound =>
            R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1))) =
        cringFinSum (ROp E) (fun i : Fin Q.bound =>
          (polyEvalHom intCRing (ROp E) (CRingHom.comp (ROpQuot E) baseE) ((ROpQuot E).toFun (polyX intCRing, R.zero))).toFun
            (R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1))) :=
        cringHom_map_finSum (polyEvalHom intCRing (ROp E) (CRingHom.comp (ROpQuot E) baseE) ((ROpQuot E).toFun (polyX intCRing, R.zero))) _
      refine hmap.trans ((cringFinSum_congr (ROp E) fun i => ?_).trans hmapR.symm)
      let ψ0 := polyEvalHom intCRing (ROp E) (CRingHom.comp (ROpQuot E) baseE) ((ROpQuot E).toFun (polyX intCRing, R.zero))
      change (ROpQuot E).toFun ((dualNumIncl R).toFun (R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1))) =
        ψ0.toFun (R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1))
      have hL1 := (CRingHom.comp (ROpQuot E) (dualNumIncl R)).map_mul
        ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1)
      have hL2 := cringHom_map_pow (CRingHom.comp (ROpQuot E) (dualNumIncl R)) (polyX intCRing) i.1
      change (CRingHom.comp (ROpQuot E) (dualNumIncl R)).toFun
          (R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1)) =
        ψ0.toFun (R.mul ((polyConstHom intCRing).toFun (Q.coeff i.1)) (cringPow R (polyX intCRing) i.1))
      rw [hL1, hL2, ψ0.map_mul, cringHom_map_pow ψ0]
      have hX0 : ψ0.toFun (polyX intCRing) = (ROpQuot E).toFun ((dualNumIncl R).toFun (polyX intCRing)) :=
        polyEvalHom_X intCRing (ROp E) (CRingHom.comp (ROpQuot E) baseE) ((ROpQuot E).toFun (polyX intCRing, R.zero))
      have hc0 : ψ0.toFun ((polyConstHom intCRing).toFun (Q.coeff i.1)) =
          (ROpQuot E).toFun ((dualNumIncl R).toFun ((polyConstHom intCRing).toFun (Q.coeff i.1))) := by
        show (ROp E).add (ROp E).zero ((ROp E).mul ((ROpQuot E).toFun (baseE.toFun (Q.coeff i.1))) (ROp E).one) = _
        rw [(ROp E).zero_add, cring_mul_one]; rfl
      rw [hX0, hc0]; rfl
    have h1_eval : CRingHom.comp (ROpQuot E) f1.evenHom =
        polyEvalHom intCRing (ROp E) (CRingHom.comp (ROpQuot E) baseE) ((ROpQuot E).toFun (polyX intCRing, R.one)) := by
      refine cringHom_ext fun q => Quot.inductionOn q fun Q => ?_
      have hmap : (ROpQuot E).toFun (cringFinSum E.even (fun i : Fin Q.bound =>
          E.even.mul (baseE.toFun (Q.coeff i.1)) (cringPow E.even (polyX intCRing, R.one) i.1))) =
        cringFinSum (ROp E) (fun i : Fin Q.bound =>
          (ROpQuot E).toFun (E.even.mul (baseE.toFun (Q.coeff i.1)) (cringPow E.even (polyX intCRing, R.one) i.1))) :=
        cringHom_map_finSum (ROpQuot E) _
      refine hmap.trans (cringFinSum_congr (ROp E) fun i => ?_)
      exact ((ROpQuot E).map_mul (baseE.toFun (Q.coeff i.1)) (cringPow E.even (polyX intCRing, R.one) i.1)).trans
        (congrArg ((ROp E).mul ((ROpQuot E).toFun (baseE.toFun (Q.coeff i.1))))
          (cringHom_map_pow (ROpQuot E) (polyX intCRing, R.one) i.1))
    rw [ROpHom_quot f0, ROpHom_quot f1, h0_eval, h1_eval, hX]
  -- Naturality of `η` along `f0` and `f1` gives `f0(p) = f1(p)`
  have hnat0 := congrArg ULift.down (η.naturality f0 (ULift.up (ROpQuot (iOp R))))
  have hnat1 := congrArg ULift.down (η.naturality f1 (ULift.up (ROpQuot (iOp R))))
  have hfeq : f0.evenHom.toFun p = f1.evenHom.toFun p := by
    have hmid : (η.app E ((RPull (specAff R)).map f0 (ULift.up (ROpQuot (iOp R))))).down =
        (η.app E ((RPull (specAff R)).map f1 (ULift.up (ROpQuot (iOp R))))).down :=
      congrArg (fun m => (η.app E (ULift.up m)).down) hROp_eq
    exact hnat0.symm.trans (hmid.trans hnat1)
  -- Compute `(polyX, 1)^n` in `dualNumCRing R`
  have hpow_dual : ∀ n : Nat,
      cringPow (dualNumCRing R) (polyX intCRing, R.one) n =
        (cringPow R (polyX intCRing) n,
          match n with
          | 0 => R.zero
          | m + 1 => R.mul ((polyConstHom intCRing).toFun (Int.ofNat (m + 1))) (cringPow R (polyX intCRing) m)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show (dualNumCRing R).mul (cringPow (dualNumCRing R) (polyX intCRing, R.one) n) (polyX intCRing, R.one) = _
      rw [ih]
      refine Prod.ext rfl ?_
      cases n with
      | zero =>
        show R.add (R.mul R.one R.one) (R.mul R.zero (polyX intCRing)) =
          R.mul ((polyConstHom intCRing).toFun intCRing.one) R.one
        rw [R.one_mul, cring_zero_mul, cring_add_zero, cring_mul_one]; rfl
      | succ m =>
        show R.add (R.mul (cringPow R (polyX intCRing) (m + 1)) R.one)
            (R.mul (R.mul ((polyConstHom intCRing).toFun (Int.ofNat (m + 1))) (cringPow R (polyX intCRing) m))
              (polyX intCRing)) =
          R.mul ((polyConstHom intCRing).toFun (Int.ofNat (m + 2))) (cringPow R (polyX intCRing) (m + 1))
        rw [cring_mul_one, R.mul_assoc]
        have hstep : (polyConstHom intCRing).toFun (Int.ofNat (m + 2)) =
            R.add R.one ((polyConstHom intCRing).toFun (Int.ofNat (m + 1))) := by
          have h1 : (Int.ofNat (m + 2) : intCRing.Carrier) = intCRing.add intCRing.one (Int.ofNat (m + 1)) :=
            congrArg Int.ofNat (by omega : m + 2 = 1 + (m + 1))
          exact (congrArg (polyConstHom intCRing).toFun h1).trans
            (((polyConstHom intCRing).map_add intCRing.one (Int.ofNat (m + 1))).trans
              (congrArg (fun u => R.add u _) (polyConstHom intCRing).map_one))
        rw [hstep, cring_add_mul, R.one_mul]
        rfl
  -- Compare second coordinates of `f0(p) = (p, 0)` and `f1(p)`
  have hsnd_p : (f1.evenHom.toFun p).2 = R.zero := by
    rw [← hfeq]; rfl
  have hsnd : (f1.evenHom.toFun (Quot.mk (polyRel intCRing) P)).2 = R.zero := by
    rw [hP]; exact hsnd_p
  -- Extract `(m + 1) * P.coeff (m + 1) = 0` for all `m`
  have hvanish : ∀ m : Nat, P.coeff (m + 1) = intCRing.zero := by
    intro m
    have hcoeff := congrArg (polyCoeff intCRing m) hsnd
    change polyCoeff intCRing m (cringFinSum (dualNumCRing R) (fun i : Fin P.bound =>
        (dualNumCRing R).mul (baseE.toFun (P.coeff i.1))
          (cringPow (dualNumCRing R) (polyX intCRing, R.one) i.1))).2 = intCRing.zero at hcoeff
    have hsnd_sum : ∀ {d : Nat} (g : Fin d → (dualNumCRing R).Carrier),
        (cringFinSum (dualNumCRing R) g).2 = cringFinSum R (fun i => (g i).2) := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ihd =>
        intro g
        show R.add (cringFinSum (dualNumCRing R) (fun i => g i.castSucc)).2 (g (Fin.last d)).2 = _
        rw [ihd]; rfl
    rw [hsnd_sum, polyCoeff_finSum] at hcoeff
    have hterm : ∀ i : Fin P.bound,
        polyCoeff intCRing m ((dualNumCRing R).mul (baseE.toFun (P.coeff i.1))
          (cringPow (dualNumCRing R) (polyX intCRing, R.one) i.1)).2 =
        if m + 1 = i.1 then intCRing.mul (P.coeff i.1) (Int.ofNat (m + 1)) else intCRing.zero := by
      intro i
      rw [hpow_dual i.1]
      cases hi : i.1 with
      | zero =>
        have hne : m + 1 ≠ 0 := by omega
        simp only [hne, ite_false]
        show polyCoeff intCRing m (R.add (R.mul ((polyConstHom intCRing).toFun (P.coeff 0)) R.zero) (R.mul R.zero R.one)) = intCRing.zero
        rw [cring_mul_zero, cring_zero_mul, R.zero_add]; rfl
      | succ k =>
        show polyCoeff intCRing m (R.add
            (R.mul ((polyConstHom intCRing).toFun (P.coeff (k + 1)))
              (R.mul ((polyConstHom intCRing).toFun (Int.ofNat (k + 1))) (cringPow R (polyX intCRing) k)))
            (R.mul R.zero (cringPow R (polyX intCRing) (k + 1)))) = _
        rw [cring_zero_mul, cring_add_zero]
        dsimp only [R]
        rw [polyCoeff_mul_const intCRing m (P.coeff (k + 1)),
          polyCoeff_mul_const intCRing m (Int.ofNat (k + 1)), polyCoeff_pow_X]
        cases Nat.decEq m k with
        | isTrue hmk =>
          subst hmk
          simp only [ite_true]
          exact congrArg (intCRing.mul (P.coeff (m + 1))) (cring_mul_one intCRing (Int.ofNat (m + 1)))
        | isFalse hmk =>
          have hne : m + 1 ≠ k + 1 := by omega
          simp only [hmk, hne, ite_false]
          exact (congrArg (intCRing.mul (P.coeff (k + 1))) (cring_mul_zero intCRing (Int.ofNat (k + 1)))).trans
            (cring_mul_zero intCRing (P.coeff (k + 1)))
    rw [cringFinSum_congr intCRing hterm] at hcoeff
    have hdelta : ∀ (d : Nat) (g : Nat → intCRing.Carrier),
        cringFinSum intCRing (fun i : Fin d => if m + 1 = i.1 then g i.1 else intCRing.zero) =
        if m + 1 < d then g (m + 1) else intCRing.zero := by
      intro d g
      induction d with
      | zero => rfl
      | succ d ihd =>
        show intCRing.add (cringFinSum intCRing (fun i : Fin d => if m + 1 = i.1 then g i.1 else intCRing.zero))
            (if m + 1 = d then g d else intCRing.zero) = if m + 1 < d + 1 then g (m + 1) else intCRing.zero
        rw [ihd]
        cases Nat.decLt (m + 1) d with
        | isTrue hlt =>
          have hne : m + 1 ≠ d := by omega
          have hlt' : m + 1 < d + 1 := by omega
          simp only [hlt, hne, hlt', ite_true, ite_false]
          exact Int.add_zero _
        | isFalse hlt =>
          cases Nat.decEq (m + 1) d with
          | isTrue heq =>
            have hlt' : m + 1 < d + 1 := by omega
            rw [if_neg hlt, if_pos heq, if_pos hlt', heq]
            exact intCRing.zero_add _
          | isFalse hne =>
            have hlt' : ¬ m + 1 < d + 1 := by omega
            simp only [hlt, hne, hlt', ite_false]
            rfl
    rw [hdelta P.bound (fun n => intCRing.mul (P.coeff n) (Int.ofNat (m + 1)))] at hcoeff
    cases Nat.decLt (m + 1) P.bound with
    | isTrue hlt =>
      simp only [hlt, ite_true] at hcoeff
      have hpos : Int.ofNat (m + 1) ≠ Int.ofNat 0 := fun h => Nat.succ_ne_zero m (Int.ofNat.inj h)
      exact (Int.mul_eq_zero.mp (hcoeff : Int.mul (P.coeff (m + 1)) (Int.ofNat (m + 1)) = 0)).resolve_right hpos
    | isFalse hlt =>
      exact P.vanish (m + 1) (by omega)
  refine Quot.sound (r := polyRel intCRing) fun n => ?_
  cases n with
  | zero => rfl
  | succ m => exact hvanish m

/-- Every element of `A₁ · A₁` has square divisible by `2` in `A₀`. -/
private theorem inOddSq_sq_mod2 {A : SuperCRing} {δ : A.even.Carrier} (h : InOddSq A δ) :
    ∃ c : A.even.Carrier, A.even.mul δ δ = A.even.mul (A.even.add A.even.one A.even.one) c := by
  induction h with
  | zero => exact ⟨A.even.zero, by rw [cring_mul_zero, cring_mul_zero]⟩
  | prod x y =>
    refine ⟨A.even.zero, ?_⟩
    rw [cring_mul_zero, ← super_mulOO_smul_right, A.mulOO_assoc x y y, A.mulOO_self,
      super_zero_smul, super_mulOO_zero_right]
  | @add u v _ _ ihu ihv =>
    rcases ihu with ⟨cu, hcu⟩
    rcases ihv with ⟨cv, hcv⟩
    refine ⟨A.even.add (A.even.add cu cv) (A.even.mul u v), ?_⟩
    have h4 : ∀ a b c d : A.even.Carrier,
        A.even.add (A.even.add a b) (A.even.add c d) =
        A.even.add (A.even.add a d) (A.even.add b c) := by
      intro a b c d
      rw [A.even.add_assoc, A.even.add_comm c d, ← A.even.add_assoc b d c,
        A.even.add_comm b d, A.even.add_assoc d b c, ← A.even.add_assoc a d]
    rw [cring_add_mul, A.even.mul_add, A.even.mul_add, hcu, hcv,
      A.even.mul_comm v u, A.even.mul_add, A.even.mul_add,
      cring_add_mul A.even A.even.one A.even.one (A.even.mul u v), A.even.one_mul]
    exact h4 _ _ _ _

/-- Frobenius-square map `R^op(A) → A₀ / 2A₀`, `[a] ↦ [a²]`. -/
private def frobSqMap (A : SuperCRing) : (ROp A).Carrier → Quot (mod2Rel A) :=
  Quot.lift (fun a => Quot.mk (mod2Rel A) (A.even.mul a a)) fun a₁ a₂ ha => by
    let δ := A.even.add a₁ (A.even.neg a₂)
    rcases inOddSq_sq_mod2 ha with ⟨c, hc⟩
    refine Quot.sound ⟨A.even.add (A.even.mul a₂ δ) c, ?_⟩
    have ha1 : a₁ = A.even.add a₂ δ := by
      dsimp only [δ]
      rw [A.even.add_comm a₁, ← A.even.add_assoc, cring_add_neg, A.even.zero_add]
    have hsq_gen : ∀ x y : A.even.Carrier,
        A.even.mul (A.even.add x y) (A.even.add x y) =
        A.even.add (A.even.mul x x)
          (A.even.add (A.even.mul (A.even.add A.even.one A.even.one) (A.even.mul x y)) (A.even.mul y y)) := by
      intro x y
      rw [cring_add_mul, A.even.mul_add, A.even.mul_add, A.even.mul_comm y x,
        cring_add_mul A.even A.even.one A.even.one, A.even.one_mul,
        A.even.add_assoc, ← A.even.add_assoc (A.even.mul x y) (A.even.mul x y)]
    have hsq : A.even.mul a₁ a₁ =
        A.even.add (A.even.mul a₂ a₂)
          (A.even.add (A.even.mul (A.even.add A.even.one A.even.one) (A.even.mul a₂ δ)) (A.even.mul δ δ)) :=
      (congrArg (fun z => A.even.mul z z) ha1).trans (hsq_gen a₂ δ)
    rw [hsq, hc, ← A.even.mul_add, A.even.add_comm (A.even.mul a₂ a₂), A.even.add_assoc,
      cring_add_neg, cring_add_zero]

/-- The 8-element superring `𝔽₂[y, θ₁, θ₂] / (y² - θ₁θ₂, yθ₁, yθ₂)` with even part `𝔽₂[y]/(y³)`. -/
private def f2TruncCube : CRing where
  Carrier := Bool × Bool × Bool
  zero := (false, false, false)
  one := (true, false, false)
  add x y := (Bool.xor x.1 y.1, Bool.xor x.2.1 y.2.1, Bool.xor x.2.2 y.2.2)
  neg x := x
  mul x y := (Bool.and x.1 y.1,
    Bool.xor (Bool.and x.1 y.2.1) (Bool.and x.2.1 y.1),
    Bool.xor (Bool.xor (Bool.and x.1 y.2.2) (Bool.and x.2.1 y.2.1)) (Bool.and x.2.2 y.1))
  add_assoc a b c := by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a2 <;> cases b2 <;> cases c2 <;> rfl
    · cases a3 <;> cases b3 <;> cases c3 <;> rfl
  zero_add a := by
    rcases a with ⟨a1, a2, a3⟩
    cases a1 <;> cases a2 <;> cases a3 <;> rfl
  add_comm a b := by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases a1 <;> cases b1 <;> rfl
    · cases a2 <;> cases b2 <;> rfl
    · cases a3 <;> cases b3 <;> rfl
  neg_add a := by
    rcases a with ⟨a1, a2, a3⟩
    cases a1 <;> cases a2 <;> cases a3 <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        cases c1 <;> cases c2 <;> cases c3 <;> rfl
  one_mul a := by
    rcases a with ⟨a1, a2, a3⟩
    cases a1 <;> cases a2 <;> cases a3 <;> rfl
  mul_comm a b := by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases a1 <;> cases b1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
    · cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  mul_add a b c := by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        cases c1 <;> cases c2 <;> cases c3 <;> rfl

private def f2RootSuper : SuperCRing where
  even := f2TruncCube
  Odd := Bool × Bool
  oddZero := (false, false)
  oddAdd x y := (Bool.xor x.1 y.1, Bool.xor x.2 y.2)
  oddNeg x := x
  odd_add_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    refine Prod.ext ?_ ?_
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a2 <;> cases b2 <;> cases c2 <;> rfl
  odd_zero_add a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  odd_add_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    refine Prod.ext ?_ ?_
    · cases a1 <;> cases b1 <;> rfl
    · cases a2 <;> cases b2 <;> rfl
  odd_neg_add a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  smul a x := (Bool.and a.1 x.1, Bool.and a.1 x.2)
  smul_one x := by rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  smul_mul a b x := by
    rcases a with ⟨a1, _, _⟩; rcases b with ⟨b1, _, _⟩; rcases x with ⟨x1, x2⟩
    refine Prod.ext ?_ ?_
    · cases a1 <;> cases b1 <;> cases x1 <;> rfl
    · cases a1 <;> cases b1 <;> cases x2 <;> rfl
  smul_add a x y := by
    rcases a with ⟨a1, _, _⟩; rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    refine Prod.ext ?_ ?_
    · cases a1 <;> cases x1 <;> cases y1 <;> rfl
    · cases a1 <;> cases x2 <;> cases y2 <;> rfl
  add_smul a b x := by
    rcases a with ⟨a1, _, _⟩; rcases b with ⟨b1, _, _⟩; rcases x with ⟨x1, x2⟩
    refine Prod.ext ?_ ?_
    · cases a1 <;> cases b1 <;> cases x1 <;> rfl
    · cases a1 <;> cases b1 <;> cases x2 <;> rfl
  mulOO x y := (false, false, Bool.xor (Bool.and x.1 y.2) (Bool.and x.2 y.1))
  mulOO_self x := by rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  mulOO_antisymm x y := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  mulOO_add_left x y z := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  mulOO_smul_left a x y := by
    rcases a with ⟨a1, a2, a3⟩; rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases a1 <;> cases a2 <;> cases a3 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  mulOO_assoc _ _ _ := rfl

/-- Part 6c: Over `𝔽₂`, `R_*(𝔸^{1|0}_2)(𝔽₂[x]/(x²))` admits a nontrivial Frobenius-square section
whose purely even evaluation on `i^op(𝔽₂[x]/(x²))` vanishes. -/
private theorem part6_f2_frob :
    ∃ η₀ η₁ : (RStar affineLineEvenMod2).obj (dualNumCRing f2CRing),
      η₀ ≠ η₁ ∧
      (η₀.app (iOp (dualNumCRing f2CRing)) (ULift.up (ROpQuot (iOp (dualNumCRing f2CRing))))).down =
        Quot.mk (mod2Rel (iOp (dualNumCRing f2CRing))) (dualNumCRing f2CRing).zero ∧
      (η₁.app (iOp (dualNumCRing f2CRing)) (ULift.up (ROpQuot (iOp (dualNumCRing f2CRing))))).down =
        Quot.mk (mod2Rel (iOp (dualNumCRing f2CRing))) (dualNumCRing f2CRing).zero := by
  let D2 := dualNumCRing f2CRing
  let η₀ : (RStar affineLineEvenMod2).obj D2 := {
    app := fun A _ => ULift.up (Quot.mk (mod2Rel A) A.even.zero)
    naturality := fun f _ => congrArg ULift.up (congrArg (Quot.mk (mod2Rel _)) (cringHom_map_zero f.evenHom).symm)
  }
  let η₁ : (RStar affineLineEvenMod2).obj D2 := {
    app := fun A y => ULift.up (frobSqMap A (y.down.toFun (false, true)))
    naturality := fun {A B} f ⟨φ⟩ => by
      apply congrArg ULift.up
      rcases Quot.exists_rep (φ.toFun (false, true)) with ⟨a, ha⟩
      change frobSqMap B ((ROpHom f).toFun (φ.toFun (false, true))) =
        (affineLineEvenMod2.map f (ULift.up (frobSqMap A (φ.toFun (false, true))))).down
      rw [← ha]
      exact congrArg (Quot.mk (mod2Rel B)) (f.evenHom.map_mul a a).symm
  }
  refine ⟨η₀, η₁, ?_, rfl, rfl⟩
  intro heq
  let φ_test : CRingHom D2 (ROp f2RootSuper) := {
    toFun := fun p => Quot.mk (oddSqRel f2RootSuper) (p.1, p.2, false)
    map_one := rfl
    map_add := fun p q => by
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; rfl
    map_mul := fun p q => by
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      refine Quot.sound ?_
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2
      all_goals
        first
        | exact InOddSq.zero
        | exact InOddSq.prod (A := f2RootSuper) (true, false) (false, true)
  }
  have hval := congrArg (fun η => (η.app f2RootSuper (ULift.up φ_test)).down) heq
  -- In `f2RootSuper`, `2 = 0`, so `mod2Rel f2RootSuper x y ↔ x = y`
  have hmod2_eq : ∀ x y : f2TruncCube.Carrier, mod2Rel f2RootSuper x y → x = y := by
    intro x y ⟨c, hc⟩
    have h0 : f2TruncCube.mul (f2TruncCube.add f2TruncCube.one f2TruncCube.one) c = f2TruncCube.zero := by
      rcases c with ⟨c1, c2, c3⟩; cases c1 <;> cases c2 <;> cases c3 <;> rfl
    change f2TruncCube.add x (f2TruncCube.neg y) =
      f2TruncCube.mul (f2TruncCube.add f2TruncCube.one f2TruncCube.one) c at hc
    rw [h0] at hc
    exact cring_sub_eq_zero f2TruncCube hc
  have hlift_eq := congrArg (Quot.lift (fun x : f2TruncCube.Carrier => x) hmod2_eq) hval
  have hcontra : (false, false, false) = (false, false, true) := hlift_eq
  exact Bool.noConfusion (congrArg (fun p : Bool × Bool × Bool => p.2.2) hcontra)

end MO390095Proof

theorem OMA.solution : type_of% @OMA.S_mo_390095.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun B A => ⟨MO390095Proof.adj_iOp_LOp B A⟩
  · exact fun A B => ⟨MO390095Proof.adj_ROp_iOp A B⟩
  · exact fun B C => ⟨MO390095Proof.ff_iOp B C⟩
  · exact fun F G => ⟨MO390095Proof.adj_LShriek_LPull F G⟩
  · exact fun G F => ⟨MO390095Proof.adj_LPull_IPull G F⟩
  · exact fun F G => ⟨MO390095Proof.adj_IPull_RPull F G⟩
  · exact fun G F => ⟨MO390095Proof.adj_RPull_RStar G F⟩
  · exact fun G => ⟨MO390095Proof.iso_IPull_LPull G⟩
  · exact fun G => ⟨MO390095Proof.iso_IPull_RPull G⟩
  · exact fun A => ⟨MO390095Proof.iso_LShriek_specSAff A⟩
  · exact fun B => ⟨MO390095Proof.iso_LPull_specAff B⟩
  · exact fun A => ⟨MO390095Proof.iso_IPull_specSAff A⟩
  · exact MO390095Proof.RPull_isSZarSheaf
  · exact MO390095Proof.RStar_isZarSheaf
  · intro k hk
    exact ⟨MO390095Proof.specAff_isZarSheaf (OMA.S_mo_390095.polyRing k),
      MO390095Proof.RPull_isSZarSheaf _ (MO390095Proof.specAff_isZarSheaf (OMA.S_mo_390095.polyRing k)),
      MO390095Proof.part5_not_superscheme k hk⟩
  · exact MO390095Proof.part6_odd_singleton
  · exact MO390095Proof.part6_int_poly_const
  · exact MO390095Proof.part6_f2_frob
