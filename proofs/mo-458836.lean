import OMAStatements.S_mo_458836

namespace OMA.P_mo_458836
open OMA.S_mo_458836

/-! ### Section 1: Basic field laws for `FieldCharZero` -/

private lemma f_add_zero (F : FieldCharZero) (a : F.α) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma f_neg_add (F : FieldCharZero) (a : F.α) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private lemma f_add_left_cancel (F : FieldCharZero) {a b c : F.α}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, f_neg_add, F.zero_add, F.zero_add] at h1
  exact h1

private lemma f_add_right_cancel (F : FieldCharZero) {a b c : F.α}
    (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact f_add_left_cancel F h

private lemma f_neg_unique (F : FieldCharZero) {a b : F.α}
    (h : F.add a b = F.zero) : b = F.neg a :=
  f_add_left_cancel F (h.trans (F.add_neg a).symm)

private lemma f_neg_zero (F : FieldCharZero) : F.neg F.zero = F.zero :=
  (f_neg_unique F (F.zero_add F.zero)).symm

private lemma f_neg_neg (F : FieldCharZero) (a : F.α) : F.neg (F.neg a) = a :=
  (f_neg_unique F (f_neg_add F a)).symm

private lemma f_neg_add_distrib (F : FieldCharZero) (a b : F.α) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm; apply f_neg_unique F
  calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by
          rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc (F.neg a), ← F.add_assoc]
    _ = F.zero := by rw [F.add_neg, F.add_neg, F.zero_add]

private lemma f_mul_one (F : FieldCharZero) (a : F.α) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma f_right_distrib (F : FieldCharZero) (a b c : F.α) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma f_mul_zero (F : FieldCharZero) (a : F.α) : F.mul a F.zero = F.zero := by
  have h := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h
  exact (f_add_left_cancel F (by rw [f_add_zero]; exact h)).symm

private lemma f_zero_mul (F : FieldCharZero) (a : F.α) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private lemma f_mul_neg (F : FieldCharZero) (a b : F.α) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_unique F
  rw [← F.left_distrib, F.add_neg, f_mul_zero]

private lemma f_neg_mul (F : FieldCharZero) (a b : F.α) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private lemma f_mul_eq_zero (F : FieldCharZero) {a b : F.α}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases hb : b = F.zero
  · exact Or.inr hb
  · left
    have h1 := congrArg (fun t => F.mul t (F.inv b)) h
    rw [F.mul_assoc, F.mul_inv b hb, f_mul_one, f_zero_mul] at h1
    exact h1

private lemma f_mul_ne_zero (F : FieldCharZero) {a b : F.α}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := fun h =>
  (f_mul_eq_zero F h).elim ha hb

private lemma f_sub_self (F : FieldCharZero) (a : F.α) : F.sub a a = F.zero := F.add_neg a

private lemma f_sub_eq_zero (F : FieldCharZero) {a b : F.α}
    (h : F.sub a b = F.zero) : a = b := by
  have h1 := congrArg (fun t => F.add t b) h
  unfold FieldCharZero.sub at h1
  rw [F.add_assoc, f_neg_add, f_add_zero, F.zero_add] at h1
  exact h1

private lemma f_ofNat_zero (F : FieldCharZero) : F.ofNat 0 = F.zero := rfl
private lemma f_ofNat_succ (F : FieldCharZero) (n : Nat) :
    F.ofNat (n + 1) = F.add (F.ofNat n) F.one := rfl

private lemma f_ofNat_add (F : FieldCharZero) (a b : Nat) :
    F.ofNat (a + b) = F.add (F.ofNat a) (F.ofNat b) := by
  induction b with
  | zero => simp [f_ofNat_zero, f_add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, f_ofNat_succ, ih, f_ofNat_succ, F.add_assoc]

private lemma f_ofNat_ne_zero (F : FieldCharZero) {n : Nat} (hn : n ≠ 0) :
    F.ofNat n ≠ F.zero := F.char_zero n hn

private lemma f_finSum_congr (F : FieldCharZero) {k : Nat} {f g : Nat → F.α}
    (h : ∀ i < k, f i = g i) : F.finSum k f = F.finSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show F.add (F.finSum k f) (f k) = F.add (F.finSum k g) (g k)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma f_finSum_zero (F : FieldCharZero) (k : Nat) {f : Nat → F.α}
    (h : ∀ i < k, f i = F.zero) : F.finSum k f = F.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show F.add (F.finSum k f) (f k) = F.zero
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), F.zero_add]

private lemma f_finSum_add (F : FieldCharZero) (k : Nat) (f g : Nat → F.α) :
    F.finSum k (fun i => F.add (f i) (g i)) = F.add (F.finSum k f) (F.finSum k g) := by
  induction k with
  | zero => symm; exact F.zero_add F.zero
  | succ k ih =>
    show F.add (F.finSum k (fun i => F.add (f i) (g i))) (F.add (f k) (g k)) =
         F.add (F.add (F.finSum k f) (f k)) (F.add (F.finSum k g) (g k))
    rw [ih, F.add_assoc, ← F.add_assoc (F.finSum k g), F.add_comm (F.finSum k g) (f k),
        F.add_assoc (f k), ← F.add_assoc]

private lemma f_finSum_neg (F : FieldCharZero) (k : Nat) (f : Nat → F.α) :
    F.finSum k (fun i => F.neg (f i)) = F.neg (F.finSum k f) := by
  induction k with
  | zero => exact (f_neg_zero F).symm
  | succ k ih =>
    show F.add (F.finSum k (fun i => F.neg (f i))) (F.neg (f k)) = F.neg (F.add (F.finSum k f) (f k))
    rw [ih, f_neg_add_distrib]

private lemma f_finSum_mul_left (F : FieldCharZero) (k : Nat) (c : F.α) (f : Nat → F.α) :
    F.finSum k (fun i => F.mul c (f i)) = F.mul c (F.finSum k f) := by
  induction k with
  | zero => exact (f_mul_zero F c).symm
  | succ k ih =>
    show F.add (F.finSum k (fun i => F.mul c (f i))) (F.mul c (f k)) =
         F.mul c (F.add (F.finSum k f) (f k))
    rw [ih, F.left_distrib]

private lemma f_finSum_mul_right (F : FieldCharZero) (k : Nat) (c : F.α) (f : Nat → F.α) :
    F.finSum k (fun i => F.mul (f i) c) = F.mul (F.finSum k f) c := by
  rw [f_finSum_congr F (fun i _ => F.mul_comm (f i) c), f_finSum_mul_left, F.mul_comm]

private lemma f_finSum_single (F : FieldCharZero) (k : Nat) (f : Nat → F.α) (j : Nat)
    (hj : j < k) (hf : ∀ i < k, i ≠ j → f i = F.zero) : F.finSum k f = f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    show F.add (F.finSum k f) (f k) = f j
    by_cases hjk : j = k
    · subst hjk
      rw [f_finSum_zero F j (fun i hi => hf i (by omega) (by omega)), F.zero_add]
    · rw [ih (by omega) (fun i hi hne => hf i (Nat.lt_succ_of_lt hi) hne),
          hf k (Nat.lt_succ_self k) (Ne.symm hjk), f_add_zero]

private lemma f_finSum_succ_shift (F : FieldCharZero) (k : Nat) (f : Nat → F.α) :
    F.finSum (k + 1) f = F.add (f 0) (F.finSum k (fun i => f (i + 1))) := by
  induction k with
  | zero => show F.add F.zero (f 0) = F.add (f 0) F.zero; rw [F.zero_add, f_add_zero]
  | succ k ih =>
    show F.add (F.finSum (k + 1) f) (f (k + 1)) =
         F.add (f 0) (F.add (F.finSum k (fun i => f (i + 1))) (f (k + 1)))
    rw [ih, F.add_assoc]

private lemma f_finSum_rev (F : FieldCharZero) (k : Nat) (f : Nat → F.α) :
    F.finSum k (fun i => f (k - 1 - i)) = F.finSum k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hshift : F.finSum (k + 1) (fun i => f (k + 1 - 1 - i)) = F.finSum (k + 1) (fun i => f (k - i)) :=
      f_finSum_congr F (fun i _ => congrArg f (by omega))
    rw [hshift, f_finSum_succ_shift F k (fun i => f (k - i))]
    have h0 : k - 0 = k := Nat.sub_zero k
    have h1 : F.finSum k (fun i => f (k - (i + 1))) = F.finSum k f :=
      (f_finSum_congr F (fun i _ => congrArg f (by omega))).trans ih
    show F.add (f (k - 0)) (F.finSum k (fun i => f (k - (i + 1)))) = F.add (F.finSum k f) (f k)
    rw [h0, h1, F.add_comm]

private lemma f_finSum_triangle (F : FieldCharZero) (n : Nat) (g : Nat → Nat → F.α) :
    F.finSum (n + 1) (fun i => F.finSum (i + 1) (fun j => g j (i - j))) =
    F.finSum (n + 1) (fun j => F.finSum (n - j + 1) (fun k => g j k)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show F.add (F.finSum (n + 1) (fun i => F.finSum (i + 1) (fun j => g j (i - j))))
               (F.finSum (n + 2) (fun j => g j (n + 1 - j))) =
         F.add (F.finSum (n + 1) (fun j => F.finSum (n + 1 - j + 1) (fun k => g j k)))
               (F.finSum (n + 1 - (n + 1) + 1) (fun k => g (n + 1) k))
    rw [ih]
    have hsplit : F.finSum (n + 2) (fun j => g j (n + 1 - j)) =
        F.add (F.finSum (n + 1) (fun j => g j (n + 1 - j))) (g (n + 1) 0) := by
      show F.add (F.finSum (n + 1) _) (g (n + 1) (n + 1 - (n + 1))) = _
      rw [Nat.sub_self]
    rw [hsplit, ← F.add_assoc, ← f_finSum_add]
    have hlast : F.finSum (n + 1 - (n + 1) + 1) (fun k => g (n + 1) k) = g (n + 1) 0 := by
      rw [Nat.sub_self]; exact F.zero_add _
    rw [hlast]
    congr 1
    apply f_finSum_congr F
    intro j hj
    have hsub : n + 1 - j = (n - j) + 1 := by omega
    rw [hsub]
    rfl

/-! ### Section 2: Commutative ring & derivation laws for `Poly F` -/

private lemma poly_ext {F : FieldCharZero} {p q : Poly F}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; congr; funext n; exact h n

private lemma p_add_comm {F : FieldCharZero} (p q : Poly F) :
    Poly.add p q = Poly.add q p :=
  poly_ext fun _ => F.add_comm _ _

private lemma p_add_assoc {F : FieldCharZero} (p q r : Poly F) :
    Poly.add (Poly.add p q) r = Poly.add p (Poly.add q r) :=
  poly_ext fun _ => F.add_assoc _ _ _

private lemma p_zero_add {F : FieldCharZero} (p : Poly F) :
    Poly.add (Poly.zero F) p = p :=
  poly_ext fun _ => F.zero_add _

private lemma p_add_zero {F : FieldCharZero} (p : Poly F) :
    Poly.add p (Poly.zero F) = p :=
  poly_ext fun _ => f_add_zero F _

private lemma p_add_neg {F : FieldCharZero} (p : Poly F) :
    Poly.add p (Poly.neg p) = Poly.zero F :=
  poly_ext fun _ => F.add_neg _

private lemma p_neg_add {F : FieldCharZero} (p : Poly F) :
    Poly.add (Poly.neg p) p = Poly.zero F :=
  poly_ext fun _ => f_neg_add F _

private lemma p_neg_neg {F : FieldCharZero} (p : Poly F) :
    Poly.neg (Poly.neg p) = p :=
  poly_ext fun _ => f_neg_neg F _

private lemma p_neg_zero {F : FieldCharZero} :
    Poly.neg (Poly.zero F) = Poly.zero F :=
  poly_ext fun _ => f_neg_zero F

private lemma p_neg_add_distrib {F : FieldCharZero} (p q : Poly F) :
    Poly.neg (Poly.add p q) = Poly.add (Poly.neg p) (Poly.neg q) :=
  poly_ext fun _ => f_neg_add_distrib F _ _

private lemma p_sub_self {F : FieldCharZero} (p : Poly F) :
    Poly.sub p p = Poly.zero F := p_add_neg p

private lemma p_mul_comm {F : FieldCharZero} (p q : Poly F) :
    Poly.mul p q = Poly.mul q p := by
  apply poly_ext; intro n
  show F.finSum (n + 1) (fun i => F.mul (p.coeff i) (q.coeff (n - i))) =
       F.finSum (n + 1) (fun i => F.mul (q.coeff i) (p.coeff (n - i)))
  rw [← f_finSum_rev F (n + 1) (fun i => F.mul (p.coeff i) (q.coeff (n - i)))]
  apply f_finSum_congr F; intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, F.mul_comm]

private lemma p_mul_assoc {F : FieldCharZero} (p q r : Poly F) :
    Poly.mul (Poly.mul p q) r = Poly.mul p (Poly.mul q r) := by
  apply poly_ext; intro n
  show F.finSum (n + 1) (fun i => F.mul (F.finSum (i + 1) (fun j => F.mul (p.coeff j) (q.coeff (i - j)))) (r.coeff (n - i))) =
       F.finSum (n + 1) (fun j => F.mul (p.coeff j) (F.finSum (n - j + 1) (fun k => F.mul (q.coeff k) (r.coeff (n - j - k)))))
  have hL : F.finSum (n + 1) (fun i => F.mul (F.finSum (i + 1) (fun j => F.mul (p.coeff j) (q.coeff (i - j)))) (r.coeff (n - i))) =
      F.finSum (n + 1) (fun i => F.finSum (i + 1) (fun j => F.mul (p.coeff j) (F.mul (q.coeff (i - j)) (r.coeff (n - i))))) := by
    apply f_finSum_congr F; intro i _
    rw [← f_finSum_mul_right]
    apply f_finSum_congr F; intro j _; exact F.mul_assoc _ _ _
  rw [hL]
  have hT := f_finSum_triangle F n (fun j k => F.mul (p.coeff j) (F.mul (q.coeff k) (r.coeff (n - (j + k)))))
  have hL2 : F.finSum (n + 1) (fun i => F.finSum (i + 1) (fun j => F.mul (p.coeff j) (F.mul (q.coeff (i - j)) (r.coeff (n - i))))) =
      F.finSum (n + 1) (fun i => F.finSum (i + 1) (fun j => F.mul (p.coeff j) (F.mul (q.coeff (i - j)) (r.coeff (n - (j + (i - j))))))) := by
    apply f_finSum_congr F; intro i _
    apply f_finSum_congr F; intro j hj
    have : j + (i - j) = i := by omega
    rw [this]
  rw [hL2, hT]
  apply f_finSum_congr F; intro j _
  rw [← f_finSum_mul_left]
  apply f_finSum_congr F; intro k _
  have : n - (j + k) = n - j - k := by omega
  rw [this]

private lemma p_const_mul {F : FieldCharZero} (c : F.α) (p : Poly F) :
    (Poly.mul (Poly.const F c) p).coeff n = F.mul c (p.coeff n) := by
  show F.finSum (n + 1) (fun i => F.mul ((Poly.const F c).coeff i) (p.coeff (n - i))) = F.mul c (p.coeff n)
  rw [f_finSum_single F (n + 1) _ 0 (Nat.zero_lt_succ n)]
  · simp [Poly.const]
  · intro i _ hi
    cases i with
    | zero => exact absurd rfl hi
    | succ _ => exact f_zero_mul F _

private lemma p_const_one_mul {F : FieldCharZero} (p : Poly F) :
    Poly.mul (Poly.const F F.one) p = p :=
  poly_ext fun _ => by rw [p_const_mul, F.one_mul]

private lemma p_one_mul {F : FieldCharZero} (p : Poly F) :
    Poly.mul (Poly.one F) p = p :=
  poly_ext fun n => by rw [Poly.one, p_const_mul, F.one_mul]

private lemma p_mul_one {F : FieldCharZero} (p : Poly F) :
    Poly.mul p (Poly.one F) = p := by
  rw [p_mul_comm, p_one_mul]

private lemma p_zero_mul {F : FieldCharZero} (p : Poly F) :
    Poly.mul (Poly.zero F) p = Poly.zero F :=
  poly_ext fun n => f_finSum_zero F (n + 1) (fun _ _ => f_zero_mul F _)

private lemma p_mul_zero {F : FieldCharZero} (p : Poly F) :
    Poly.mul p (Poly.zero F) = Poly.zero F := by
  rw [p_mul_comm, p_zero_mul]

private lemma p_left_distrib {F : FieldCharZero} (p q r : Poly F) :
    Poly.mul p (Poly.add q r) = Poly.add (Poly.mul p q) (Poly.mul p r) := by
  apply poly_ext; intro n
  show F.finSum (n + 1) (fun i => F.mul (p.coeff i) (F.add (q.coeff (n - i)) (r.coeff (n - i)))) =
       F.add (F.finSum (n + 1) (fun i => F.mul (p.coeff i) (q.coeff (n - i))))
             (F.finSum (n + 1) (fun i => F.mul (p.coeff i) (r.coeff (n - i))))
  rw [← f_finSum_add]
  apply f_finSum_congr F; intro i _; exact F.left_distrib _ _ _

private lemma p_right_distrib {F : FieldCharZero} (p q r : Poly F) :
    Poly.mul (Poly.add p q) r = Poly.add (Poly.mul p r) (Poly.mul q r) := by
  rw [p_mul_comm, p_left_distrib, p_mul_comm r p, p_mul_comm r q]

private lemma p_mul_neg {F : FieldCharZero} (p q : Poly F) :
    Poly.mul p (Poly.neg q) = Poly.neg (Poly.mul p q) := by
  apply poly_ext; intro n
  show F.finSum (n + 1) (fun i => F.mul (p.coeff i) (F.neg (q.coeff (n - i)))) =
       F.neg (F.finSum (n + 1) (fun i => F.mul (p.coeff i) (q.coeff (n - i))))
  rw [← f_finSum_neg]
  apply f_finSum_congr F; intro i _; exact f_mul_neg F _ _

private lemma p_neg_mul {F : FieldCharZero} (p q : Poly F) :
    Poly.mul (Poly.neg p) q = Poly.neg (Poly.mul p q) := by
  rw [p_mul_comm, p_mul_neg, p_mul_comm]

private lemma p_sub_mul {F : FieldCharZero} (p q r : Poly F) :
    Poly.mul (Poly.sub p q) r = Poly.sub (Poly.mul p r) (Poly.mul q r) := by
  unfold Poly.sub; rw [p_right_distrib, p_neg_mul]

private lemma p_mul_sub {F : FieldCharZero} (p q r : Poly F) :
    Poly.mul p (Poly.sub q r) = Poly.sub (Poly.mul p q) (Poly.mul p r) := by
  unfold Poly.sub; rw [p_left_distrib, p_mul_neg]

private lemma p_const_add {F : FieldCharZero} (a b : F.α) :
    Poly.add (Poly.const F a) (Poly.const F b) = Poly.const F (F.add a b) := by
  apply poly_ext; intro n; cases n with
  | zero => rfl
  | succ _ => exact F.zero_add F.zero

private lemma p_const_mul_const {F : FieldCharZero} (a b : F.α) :
    Poly.mul (Poly.const F a) (Poly.const F b) = Poly.const F (F.mul a b) := by
  apply poly_ext; intro n; rw [p_const_mul]; cases n with
  | zero => rfl
  | succ _ => exact f_mul_zero F a

private lemma p_const_zero {F : FieldCharZero} : Poly.const F F.zero = Poly.zero F := by
  apply poly_ext; intro n; cases n <;> rfl

private lemma p_const_neg {F : FieldCharZero} (a : F.α) :
    Poly.neg (Poly.const F a) = Poly.const F (F.neg a) := by
  apply poly_ext; intro n; cases n with
  | zero => rfl
  | succ _ => exact f_neg_zero F

private lemma p_mul_eq_zero {F : FieldCharZero} {p q : Poly F}
    (h : Poly.mul p q = Poly.zero F) : p = Poly.zero F ∨ q = Poly.zero F := by
  by_cases hp : p = Poly.zero F
  · exact Or.inl hp
  · by_cases hq : q = Poly.zero F
    · exact Or.inr hq
    · exfalso
      let x : RatF F := ⟨Poly.zero F, p, hp⟩
      let y : RatF F := ⟨Poly.zero F, q, hq⟩
      exact (RatF.add x y).den_ne h

private lemma p_mul_left_cancel {F : FieldCharZero} {p q r : Poly F}
    (hp : p ≠ Poly.zero F) (h : Poly.mul p q = Poly.mul p r) : q = r := by
  have h1 : Poly.mul p (Poly.sub q r) = Poly.zero F := by
    rw [p_mul_sub, h, p_sub_self]
  have h2 : Poly.sub q r = Poly.zero F := (p_mul_eq_zero h1).resolve_left hp
  have h3 := congrArg (fun t => Poly.add t r) h2
  unfold Poly.sub at h3
  rw [p_add_assoc, p_neg_add, p_add_zero, p_zero_add] at h3
  exact h3

private lemma p_mul_right_cancel {F : FieldCharZero} {p q r : Poly F}
    (hr : r ≠ Poly.zero F) (h : Poly.mul p r = Poly.mul q r) : p = q := by
  rw [p_mul_comm p r, p_mul_comm q r] at h
  exact p_mul_left_cancel hr h

/-! ### Section 3: Derivation laws for `Poly.deriv` -/

private lemma p_deriv_const {F : FieldCharZero} (c : F.α) :
    Poly.deriv (Poly.const F c) = Poly.zero F :=
  poly_ext fun _ => f_mul_zero F _

private lemma p_deriv_zero {F : FieldCharZero} :
    Poly.deriv (Poly.zero F) = Poly.zero F :=
  poly_ext fun _ => f_mul_zero F _

private lemma p_deriv_varS {F : FieldCharZero} :
    Poly.deriv (Poly.varS F) = Poly.one F := by
  apply poly_ext; intro n; cases n with
  | zero => show F.mul (F.add F.zero F.one) F.one = F.one; rw [F.zero_add, F.one_mul]
  | succ _ => exact f_mul_zero F _

private lemma p_deriv_add {F : FieldCharZero} (p q : Poly F) :
    Poly.deriv (Poly.add p q) = Poly.add (Poly.deriv p) (Poly.deriv q) :=
  poly_ext fun _ => F.left_distrib _ _ _

private lemma p_deriv_neg {F : FieldCharZero} (p : Poly F) :
    Poly.deriv (Poly.neg p) = Poly.neg (Poly.deriv p) :=
  poly_ext fun _ => f_mul_neg F _ _

private lemma p_deriv_sub {F : FieldCharZero} (p q : Poly F) :
    Poly.deriv (Poly.sub p q) = Poly.sub (Poly.deriv p) (Poly.deriv q) := by
  unfold Poly.sub; rw [p_deriv_add, p_deriv_neg]

private lemma p_deriv_mul {F : FieldCharZero} (p q : Poly F) :
    Poly.deriv (Poly.mul p q) =
      Poly.add (Poly.mul (Poly.deriv p) q) (Poly.mul p (Poly.deriv q)) := by
  apply poly_ext; intro n
  show F.mul (F.ofNat (n + 1)) (F.finSum (n + 2) (fun i => F.mul (p.coeff i) (q.coeff (n + 1 - i)))) =
       F.add (F.finSum (n + 1) (fun i => F.mul (F.mul (F.ofNat (i + 1)) (p.coeff (i + 1))) (q.coeff (n - i))))
             (F.finSum (n + 1) (fun i => F.mul (p.coeff i) (F.mul (F.ofNat (n - i + 1)) (q.coeff (n - i + 1)))))
  rw [← f_finSum_mul_left]
  have hsplit : F.finSum (n + 2) (fun i => F.mul (F.ofNat (n + 1)) (F.mul (p.coeff i) (q.coeff (n + 1 - i)))) =
      F.add (F.finSum (n + 2) (fun i => F.mul (F.ofNat i) (F.mul (p.coeff i) (q.coeff (n + 1 - i)))))
            (F.finSum (n + 2) (fun i => F.mul (F.ofNat (n + 1 - i)) (F.mul (p.coeff i) (q.coeff (n + 1 - i))))) := by
    rw [← f_finSum_add]
    apply f_finSum_congr F; intro i hi
    have hnat : n + 1 = i + (n + 1 - i) := by omega
    rw [hnat, f_ofNat_add, f_right_distrib]
    congr 1 <;> rw [← hnat]
  rw [hsplit]
  congr 1
  · rw [f_finSum_succ_shift]
    have h0 : F.mul (F.ofNat 0) (F.mul (p.coeff 0) (q.coeff (n + 1 - 0))) = F.zero := f_zero_mul F _
    rw [h0, F.zero_add]
    apply f_finSum_congr F; intro i _
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub, F.mul_assoc]
  · show F.add (F.finSum (n + 1) (fun i => F.mul (F.ofNat (n + 1 - i)) (F.mul (p.coeff i) (q.coeff (n + 1 - i)))))
               (F.mul (F.ofNat (n + 1 - (n + 1))) (F.mul (p.coeff (n + 1)) (q.coeff (n + 1 - (n + 1))))) = _
    rw [Nat.sub_self, f_ofNat_zero, f_zero_mul, f_add_zero]
    apply f_finSum_congr F; intro i hi
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub, ← F.mul_assoc, F.mul_comm (F.ofNat (n - i + 1)) (p.coeff i), F.mul_assoc]

/-! ### Section 4: `RatF` equivalence and differential ring laws -/

private lemma r_refl {F : FieldCharZero} (x : RatF F) : RatF.Eq x x := rfl

private lemma r_symm {F : FieldCharZero} {x y : RatF F} (h : RatF.Eq x y) : RatF.Eq y x := h.symm

private lemma r_trans {F : FieldCharZero} {x y z : RatF F}
    (h1 : RatF.Eq x y) (h2 : RatF.Eq y z) : RatF.Eq x z := by
  apply p_mul_right_cancel y.den_ne
  calc Poly.mul (Poly.mul x.num z.den) y.den
      = Poly.mul (Poly.mul x.num y.den) z.den := by rw [p_mul_assoc, p_mul_comm z.den y.den, ← p_mul_assoc]
    _ = Poly.mul (Poly.mul y.num x.den) z.den := by rw [h1]
    _ = Poly.mul (Poly.mul y.num z.den) x.den := by rw [p_mul_assoc, p_mul_comm x.den z.den, ← p_mul_assoc]
    _ = Poly.mul (Poly.mul z.num y.den) x.den := by rw [h2]
    _ = Poly.mul (Poly.mul z.num x.den) y.den := by rw [p_mul_assoc, p_mul_comm y.den x.den, ← p_mul_assoc]

private lemma r_add_congr {F : FieldCharZero} {x1 x2 y1 y2 : RatF F}
    (hx : RatF.Eq x1 x2) (hy : RatF.Eq y1 y2) :
    RatF.Eq (RatF.add x1 y1) (RatF.add x2 y2) := by
  unfold RatF.Eq RatF.add; dsimp only
  rw [p_right_distrib, p_right_distrib]
  congr 1
  · calc Poly.mul (Poly.mul x1.num y1.den) (Poly.mul x2.den y2.den)
        = Poly.mul (Poly.mul x1.num x2.den) (Poly.mul y1.den y2.den) := by
            rw [p_mul_assoc, ← p_mul_assoc y1.den, p_mul_comm y1.den x2.den, p_mul_assoc x2.den, ← p_mul_assoc]
      _ = Poly.mul (Poly.mul x2.num x1.den) (Poly.mul y1.den y2.den) := by rw [hx]
      _ = Poly.mul (Poly.mul x2.num y2.den) (Poly.mul x1.den y1.den) := by
            rw [p_mul_assoc, p_mul_comm y1.den y2.den, ← p_mul_assoc x1.den, p_mul_comm x1.den y2.den, p_mul_assoc y2.den, ← p_mul_assoc]
  · calc Poly.mul (Poly.mul y1.num x1.den) (Poly.mul x2.den y2.den)
        = Poly.mul (Poly.mul y1.num y2.den) (Poly.mul x1.den x2.den) := by
            rw [p_mul_assoc, p_mul_comm x2.den y2.den, ← p_mul_assoc x1.den, p_mul_comm x1.den y2.den, p_mul_assoc y2.den, ← p_mul_assoc]
      _ = Poly.mul (Poly.mul y2.num y1.den) (Poly.mul x1.den x2.den) := by rw [hy]
      _ = Poly.mul (Poly.mul y2.num x2.den) (Poly.mul x1.den y1.den) := by
            rw [p_mul_assoc, p_mul_comm x1.den x2.den, ← p_mul_assoc y1.den, p_mul_comm y1.den x2.den, p_mul_assoc x2.den, ← p_mul_assoc,
                p_mul_comm y1.den x1.den]

private lemma r_neg_congr {F : FieldCharZero} {x y : RatF F}
    (h : RatF.Eq x y) : RatF.Eq (RatF.neg x) (RatF.neg y) := by
  unfold RatF.Eq RatF.neg; dsimp only; rw [p_neg_mul, p_neg_mul, h]

private lemma r_sub_congr {F : FieldCharZero} {x1 x2 y1 y2 : RatF F}
    (hx : RatF.Eq x1 x2) (hy : RatF.Eq y1 y2) :
    RatF.Eq (RatF.sub x1 y1) (RatF.sub x2 y2) :=
  r_add_congr hx (r_neg_congr hy)

private lemma r_mul_congr {F : FieldCharZero} {x1 x2 y1 y2 : RatF F}
    (hx : RatF.Eq x1 x2) (hy : RatF.Eq y1 y2) :
    RatF.Eq (RatF.mul x1 y1) (RatF.mul x2 y2) := by
  unfold RatF.Eq RatF.mul; dsimp only
  calc Poly.mul (Poly.mul x1.num y1.num) (Poly.mul x2.den y2.den)
      = Poly.mul (Poly.mul x1.num x2.den) (Poly.mul y1.num y2.den) := by
          rw [p_mul_assoc, ← p_mul_assoc y1.num, p_mul_comm y1.num x2.den, p_mul_assoc x2.den, ← p_mul_assoc]
    _ = Poly.mul (Poly.mul x2.num x1.den) (Poly.mul y2.num y1.den) := by rw [hx, hy]
    _ = Poly.mul (Poly.mul x2.num y2.num) (Poly.mul x1.den y1.den) := by
          rw [p_mul_assoc, ← p_mul_assoc x1.den, p_mul_comm x1.den y2.num, p_mul_assoc y2.num, ← p_mul_assoc]

private lemma r_add_comm {F : FieldCharZero} (x y : RatF F) :
    RatF.Eq (RatF.add x y) (RatF.add y x) := by
  unfold RatF.Eq RatF.add; dsimp only; rw [p_add_comm, p_mul_comm y.den x.den]

private lemma r_add_assoc {F : FieldCharZero} (x y z : RatF F) :
    RatF.Eq (RatF.add (RatF.add x y) z) (RatF.add x (RatF.add y z)) := by
  unfold RatF.Eq RatF.add; dsimp only
  have hden : Poly.mul x.den (Poly.mul y.den z.den) = Poly.mul (Poly.mul x.den y.den) z.den :=
    (p_mul_assoc _ _ _).symm
  rw [hden]
  apply congrArg (fun t => Poly.mul t (Poly.mul (Poly.mul x.den y.den) z.den))
  rw [p_right_distrib, p_right_distrib, p_add_assoc]
  congr 1
  · rw [p_mul_assoc]
  · congr 1
    · rw [p_mul_assoc, p_mul_comm x.den z.den, ← p_mul_assoc]
    · rw [p_mul_assoc, p_mul_comm y.den x.den]

private lemma r_zero_add {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.add (RatF.zero F) x) x := by
  unfold RatF.Eq RatF.add RatF.zero RatF.ofPoly; dsimp only
  rw [p_zero_mul, p_zero_add, p_mul_one, p_one_mul]

private lemma r_add_zero {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.add x (RatF.zero F)) x :=
  r_trans (r_add_comm x _) (r_zero_add x)

private lemma r_add_neg {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.add x (RatF.neg x)) (RatF.zero F) := by
  unfold RatF.Eq RatF.add RatF.neg RatF.zero RatF.ofPoly; dsimp only
  rw [p_neg_mul, p_add_neg, p_zero_mul, p_zero_mul]

private lemma r_mul_comm {F : FieldCharZero} (x y : RatF F) :
    RatF.Eq (RatF.mul x y) (RatF.mul y x) := by
  unfold RatF.Eq RatF.mul; dsimp only; rw [p_mul_comm x.num y.num, p_mul_comm y.den x.den]

private lemma r_mul_assoc {F : FieldCharZero} (x y z : RatF F) :
    RatF.Eq (RatF.mul (RatF.mul x y) z) (RatF.mul x (RatF.mul y z)) := by
  unfold RatF.Eq RatF.mul; dsimp only; congr 1; exact p_mul_assoc _ _ _; exact (p_mul_assoc _ _ _).symm

private lemma r_one_mul {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.mul (RatF.one F) x) x := by
  unfold RatF.Eq RatF.mul RatF.one RatF.ofPoly; dsimp only; rw [p_one_mul, p_one_mul]

private lemma r_mul_one {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.mul x (RatF.one F)) x :=
  r_trans (r_mul_comm x _) (r_one_mul x)

private lemma r_zero_mul {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.mul (RatF.zero F) x) (RatF.zero F) := by
  unfold RatF.Eq RatF.mul RatF.zero RatF.ofPoly; dsimp only; rw [p_zero_mul, p_zero_mul, p_zero_mul]

private lemma r_mul_zero {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.mul x (RatF.zero F)) (RatF.zero F) :=
  r_trans (r_mul_comm x _) (r_zero_mul x)

private lemma r_mul_neg {F : FieldCharZero} (x y : RatF F) :
    RatF.Eq (RatF.mul x (RatF.neg y)) (RatF.neg (RatF.mul x y)) := by
  unfold RatF.Eq RatF.mul RatF.neg; dsimp only; rw [p_mul_neg]

private lemma r_neg_mul {F : FieldCharZero} (x y : RatF F) :
    RatF.Eq (RatF.mul (RatF.neg x) y) (RatF.neg (RatF.mul x y)) := by
  unfold RatF.Eq RatF.mul RatF.neg; dsimp only; rw [p_neg_mul]

private lemma r_neg_neg {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.neg (RatF.neg x)) x := by
  unfold RatF.Eq RatF.neg; dsimp only; rw [p_neg_neg]

private lemma r_left_distrib {F : FieldCharZero} (x y z : RatF F) :
    RatF.Eq (RatF.mul x (RatF.add y z)) (RatF.add (RatF.mul x y) (RatF.mul x z)) := by
  unfold RatF.Eq RatF.mul RatF.add; dsimp only
  rw [p_left_distrib, p_right_distrib, p_right_distrib]
  congr 1
  · rw [← p_mul_assoc x.num y.num z.den, p_mul_assoc (Poly.mul x.num y.num) z.den,
        p_mul_comm (Poly.mul x.den y.den) (Poly.mul x.den z.den),
        ← p_mul_assoc z.den (Poly.mul x.den z.den) (Poly.mul x.den y.den),
        p_mul_comm z.den (Poly.mul x.den z.den), p_mul_assoc (Poly.mul x.den z.den) z.den (Poly.mul x.den y.den),
        ← p_mul_assoc (Poly.mul x.num y.num) (Poly.mul x.den z.den),
        p_mul_comm z.den (Poly.mul x.den y.den), p_mul_assoc x.den y.den z.den]
  · rw [← p_mul_assoc x.num z.num y.den, p_mul_assoc (Poly.mul x.num z.num) y.den,
        ← p_mul_assoc y.den (Poly.mul x.den y.den) (Poly.mul x.den z.den),
        p_mul_comm y.den (Poly.mul x.den y.den), p_mul_assoc (Poly.mul x.den y.den) y.den (Poly.mul x.den z.den),
        ← p_mul_assoc (Poly.mul x.num z.num) (Poly.mul x.den y.den),
        p_mul_comm y.den (Poly.mul x.den z.den), p_mul_assoc x.den z.den y.den, p_mul_comm z.den y.den]

private lemma r_right_distrib {F : FieldCharZero} (x y z : RatF F) :
    RatF.Eq (RatF.mul (RatF.add x y) z) (RatF.add (RatF.mul x z) (RatF.mul y z)) :=
  r_trans (r_mul_comm _ _) (r_trans (r_left_distrib _ _ _) (r_add_congr (r_mul_comm _ _) (r_mul_comm _ _)))

private lemma r_ofPoly_add {F : FieldCharZero} (p q : Poly F) :
    RatF.Eq (RatF.add (RatF.ofPoly p) (RatF.ofPoly q)) (RatF.ofPoly (Poly.add p q)) := by
  unfold RatF.Eq RatF.add RatF.ofPoly; dsimp only
  rw [p_mul_one, p_mul_one, p_mul_one, p_mul_one, p_mul_one]

private lemma r_ofPoly_neg {F : FieldCharZero} (p : Poly F) :
    RatF.Eq (RatF.neg (RatF.ofPoly p)) (RatF.ofPoly (Poly.neg p)) := rfl

private lemma r_ofPoly_sub {F : FieldCharZero} (p q : Poly F) :
    RatF.Eq (RatF.sub (RatF.ofPoly p) (RatF.ofPoly q)) (RatF.ofPoly (Poly.sub p q)) :=
  r_ofPoly_add p (Poly.neg q)

private lemma r_ofPoly_mul {F : FieldCharZero} (p q : Poly F) :
    RatF.Eq (RatF.mul (RatF.ofPoly p) (RatF.ofPoly q)) (RatF.ofPoly (Poly.mul p q)) := by
  unfold RatF.Eq RatF.mul RatF.ofPoly; dsimp only; rw [p_mul_one, p_mul_one, p_mul_one]

private lemma r_ofPoly_deriv {F : FieldCharZero} (p : Poly F) :
    RatF.Eq (RatF.deriv (RatF.ofPoly p)) (RatF.ofPoly (Poly.deriv p)) := by
  unfold RatF.Eq RatF.deriv RatF.ofPoly; dsimp only
  have hd1 : Poly.deriv (Poly.one F) = Poly.zero F := p_deriv_const F.one
  rw [hd1, p_mul_zero, p_mul_one, p_mul_one, p_mul_one]
  unfold Poly.sub; rw [p_neg_zero, p_add_zero, p_mul_one]

private lemma r_ofPoly_eq_iff {F : FieldCharZero} (p q : Poly F) :
    RatF.Eq (RatF.ofPoly p) (RatF.ofPoly q) ↔ p = q := by
  unfold RatF.Eq RatF.ofPoly; dsimp only; rw [p_mul_one, p_mul_one]

private lemma r_deriv_congr {F : FieldCharZero} {x y : RatF F}
    (h : RatF.Eq x y) : RatF.Eq (RatF.deriv x) (RatF.deriv y) := by
  unfold RatF.Eq RatF.deriv; dsimp only
  unfold RatF.Eq at h
  have hd : Poly.deriv (Poly.mul x.num y.den) = Poly.deriv (Poly.mul y.num x.den) := congrArg Poly.deriv h
  rw [p_deriv_mul, p_deriv_mul] at hd
  let a := x.num; let a' := Poly.deriv x.num; let b := x.den; let b' := Poly.deriv x.den
  let c := y.num; let c' := Poly.deriv y.num; let d := y.den; let d' := Poly.deriv y.den
  -- (a' b - a b') d^2 = (a' d + a d') b d - (a d)(b' d + b d')
  have hL : Poly.mul (Poly.sub (Poly.mul a' b) (Poly.mul a b')) (Poly.mul d d) =
            Poly.sub (Poly.mul (Poly.add (Poly.mul a' d) (Poly.mul a d')) (Poly.mul b d))
                     (Poly.mul (Poly.mul a d) (Poly.add (Poly.mul b' d) (Poly.mul b d'))) := by
    rw [p_sub_mul, p_right_distrib, p_left_distrib]
    have t1 : Poly.mul (Poly.mul a' d) (Poly.mul b d) = Poly.mul (Poly.mul a' b) (Poly.mul d d) := by
      rw [p_mul_assoc, ← p_mul_assoc d b d, p_mul_comm d b, p_mul_assoc b d d, ← p_mul_assoc]
    have t2 : Poly.mul (Poly.mul a d') (Poly.mul b d) = Poly.mul (Poly.mul a d) (Poly.mul b d') := by
      rw [p_mul_assoc, ← p_mul_assoc d' b d, p_mul_comm d' b, p_mul_assoc b d' d,
          p_mul_comm d' d, ← p_mul_assoc b d d', p_mul_comm b d, p_mul_assoc d b d', ← p_mul_assoc]
    have t3 : Poly.mul (Poly.mul a d) (Poly.mul b' d) = Poly.mul (Poly.mul a b') (Poly.mul d d) := by
      rw [p_mul_assoc, ← p_mul_assoc d b' d, p_mul_comm d b', p_mul_assoc b' d d, ← p_mul_assoc]
    rw [t1, t2, t3]
    unfold Poly.sub
    rw [p_neg_add_distrib, p_add_assoc, ← p_add_assoc (Poly.mul (Poly.mul a d) (Poly.mul b d')),
        p_add_comm (Poly.mul (Poly.mul a d) (Poly.mul b d')), p_add_assoc (Poly.neg (Poly.mul (Poly.mul a b') (Poly.mul d d))),
        p_add_neg, p_add_zero]
  have hR : Poly.mul (Poly.sub (Poly.mul c' d) (Poly.mul c d')) (Poly.mul b b) =
            Poly.sub (Poly.mul (Poly.add (Poly.mul c' b) (Poly.mul c b')) (Poly.mul b d))
                     (Poly.mul (Poly.mul c b) (Poly.add (Poly.mul b' d) (Poly.mul b d'))) := by
    rw [p_sub_mul, p_right_distrib, p_left_distrib]
    have t1 : Poly.mul (Poly.mul c' b) (Poly.mul b d) = Poly.mul (Poly.mul c' d) (Poly.mul b b) := by
      rw [p_mul_assoc, ← p_mul_assoc b b d, p_mul_comm (Poly.mul b b) d, ← p_mul_assoc]
    have t2 : Poly.mul (Poly.mul c b') (Poly.mul b d) = Poly.mul (Poly.mul c b) (Poly.mul b' d) := by
      rw [p_mul_assoc, ← p_mul_assoc b' b d, p_mul_comm b' b, p_mul_assoc b b' d, ← p_mul_assoc]
    have t3 : Poly.mul (Poly.mul c b) (Poly.mul b d') = Poly.mul (Poly.mul c d') (Poly.mul b b) := by
      rw [p_mul_assoc, ← p_mul_assoc b b d', p_mul_comm (Poly.mul b b) d', ← p_mul_assoc]
    rw [t1, t2, t3]
    unfold Poly.sub
    rw [p_neg_add_distrib, p_add_assoc, p_add_comm (Poly.neg (Poly.mul (Poly.mul c b) (Poly.mul b' d))),
        ← p_add_assoc (Poly.mul (Poly.mul c b) (Poly.mul b' d)),
        p_add_comm (Poly.mul (Poly.mul c b) (Poly.mul b' d)) (Poly.neg (Poly.mul (Poly.mul c d') (Poly.mul b b))),
        p_add_assoc (Poly.neg (Poly.mul (Poly.mul c d') (Poly.mul b b))),
        p_add_neg, p_add_zero]
  rw [hL, hR, hd, h]

private lemma r_deriv_neg {F : FieldCharZero} (x : RatF F) :
    RatF.Eq (RatF.deriv (RatF.neg x)) (RatF.neg (RatF.deriv x)) := by
  unfold RatF.Eq RatF.deriv RatF.neg; dsimp only
  rw [p_deriv_neg, p_neg_mul, p_neg_mul]
  unfold Poly.sub; rw [p_neg_add_distrib]

private lemma r_deriv_add {F : FieldCharZero} (x y : RatF F) :
    RatF.Eq (RatF.deriv (RatF.add x y)) (RatF.add (RatF.deriv x) (RatF.deriv y)) := by
  unfold RatF.Eq RatF.deriv RatF.add; dsimp only
  rw [p_deriv_add, p_deriv_mul, p_deriv_mul, p_deriv_mul]
  -- Both sides have the same denominator (x.den * y.den)^2 up to rearrangement
  have hden : Poly.mul (Poly.mul x.den x.den) (Poly.mul y.den y.den) =
      Poly.mul (Poly.mul x.den y.den) (Poly.mul x.den y.den) := by
    calc Poly.mul (Poly.mul x.den x.den) (Poly.mul y.den y.den)
        = Poly.mul x.den (Poly.mul (Poly.mul x.den y.den) y.den) := by rw [p_mul_assoc, ← p_mul_assoc x.den y.den y.den]
      _ = Poly.mul x.den (Poly.mul y.den (Poly.mul x.den y.den)) := by rw [p_mul_comm (Poly.mul x.den y.den) y.den]
      _ = Poly.mul (Poly.mul x.den y.den) (Poly.mul x.den y.den) := by rw [← p_mul_assoc]
  rw [hden]; congr 1
  -- Now prove the numerator identity:
  -- ((x' y_d + x y_d') + (y' x_d + y x_d')) (x_d y_d) - (x y_d + y x_d) (x_d' y_d + x_d y_d')
  -- = (x' x_d - x x_d') y_d^2 + (y' y_d - y y_d') x_d^2
  -- Expand and cancel x y_d y_d' x_d and y x_d x_d' y_d!
  let a := x.num; let a' := Poly.deriv x.num; let b := x.den; let b' := Poly.deriv x.den
  let c := y.num; let c' := Poly.deriv y.num; let d := y.den; let d' := Poly.deriv y.den
  have h1 : Poly.sub (Poly.mul (Poly.add (Poly.add (Poly.mul a' d) (Poly.mul a d'))
                                         (Poly.add (Poly.mul c' b) (Poly.mul c b'))) (Poly.mul b d))
                     (Poly.mul (Poly.add (Poly.mul a d) (Poly.mul c b))
                               (Poly.add (Poly.mul b' d) (Poly.mul b d'))) =
            Poly.add (Poly.mul (Poly.sub (Poly.mul a' b) (Poly.mul a b')) (Poly.mul d d))
                     (Poly.mul (Poly.sub (Poly.mul c' d) (Poly.mul c d')) (Poly.mul b b)) := by
    apply poly_ext; intro n
    -- Wait: polynomial identity! Let's prove it using Poly ring laws directly
    have hL : Poly.mul (Poly.add (Poly.add (Poly.mul a' d) (Poly.mul a d'))
                                 (Poly.add (Poly.mul c' b) (Poly.mul c b'))) (Poly.mul b d) =
              Poly.add (Poly.add (Poly.mul (Poly.mul a' b) (Poly.mul d d))
                                 (Poly.mul (Poly.mul a d) (Poly.mul b d')))
                       (Poly.add (Poly.mul (Poly.mul c' d) (Poly.mul b b))
                                 (Poly.mul (Poly.mul c b) (Poly.mul b' d))) := by
      rw [p_right_distrib, p_right_distrib, p_right_distrib]
      congr 1
      · congr 1
        · rw [p_mul_assoc, ← p_mul_assoc d b d, p_mul_comm d b, p_mul_assoc b d d, ← p_mul_assoc]
        · rw [p_mul_assoc, ← p_mul_assoc d' b d, p_mul_comm d' b, p_mul_assoc b d' d, p_mul_comm d' d,
              ← p_mul_assoc b d d', p_mul_comm b d, p_mul_assoc d b d', ← p_mul_assoc]
      · congr 1
        · rw [p_mul_assoc, ← p_mul_assoc b b d, p_mul_comm (Poly.mul b b) d, ← p_mul_assoc]
        · rw [p_mul_assoc, ← p_mul_assoc b' b d, p_mul_comm b' b, p_mul_assoc b b' d, ← p_mul_assoc]
    have hR : Poly.mul (Poly.add (Poly.mul a d) (Poly.mul c b))
                       (Poly.add (Poly.mul b' d) (Poly.mul b d')) =
              Poly.add (Poly.add (Poly.mul (Poly.mul a b') (Poly.mul d d))
                                 (Poly.mul (Poly.mul a d) (Poly.mul b d')))
                       (Poly.add (Poly.mul (Poly.mul c b) (Poly.mul b' d))
                                 (Poly.mul (Poly.mul c d') (Poly.mul b b))) := by
      rw [p_right_distrib, p_left_distrib, p_left_distrib]
      congr 1
      · congr 1
        rw [p_mul_assoc, ← p_mul_assoc d b' d, p_mul_comm d b', p_mul_assoc b' d d, ← p_mul_assoc]
      · congr 1
        rw [p_mul_assoc, ← p_mul_assoc b b d', p_mul_comm (Poly.mul b b) d', ← p_mul_assoc]
    -- Now substitute hL and hR:
    have hsub : ∀ p1 p2 p3 p4 q1 q4 : Poly F,
        Poly.sub (Poly.add (Poly.add p1 p2) (Poly.add p3 p4))
                 (Poly.add (Poly.add q1 p2) (Poly.add p4 q4)) =
        Poly.add (Poly.sub p1 q1) (Poly.sub p3 q4) := by
      intro p1 p2 p3 p4 q1 q4
      unfold Poly.sub
      rw [p_neg_add_distrib, p_neg_add_distrib, p_neg_add_distrib]
      have hc : ∀ u v w : Poly F, Poly.add (Poly.add u v) (Poly.add w (Poly.neg v)) = Poly.add u w := by
        intro u v w
        rw [p_add_assoc, p_add_comm v, p_add_assoc, p_neg_add, p_add_zero]
      calc Poly.add (Poly.add (Poly.add p1 p2) (Poly.add p3 p4))
                    (Poly.add (Poly.add (Poly.neg q1) (Poly.neg p2)) (Poly.add (Poly.neg p4) (Poly.neg q4)))
          = Poly.add (Poly.add (Poly.add p1 p2) (Poly.add (Poly.neg q1) (Poly.neg p2)))
                     (Poly.add (Poly.add p3 p4) (Poly.add (Poly.neg q4) (Poly.neg p4))) := by
              rw [p_add_assoc, ← p_add_assoc (Poly.add p3 p4), p_add_comm (Poly.add p3 p4),
                  p_add_assoc (Poly.add (Poly.neg q1) (Poly.neg p2)), ← p_add_assoc,
                  p_add_comm (Poly.neg p4) (Poly.neg q4)]
        _ = Poly.add (Poly.add p1 (Poly.neg q1)) (Poly.add p3 (Poly.neg q4)) := by rw [hc, hc]
    have heq : Poly.sub (Poly.mul (Poly.add (Poly.add (Poly.mul a' d) (Poly.mul a d'))
                                            (Poly.add (Poly.mul c' b) (Poly.mul c b'))) (Poly.mul b d))
                        (Poly.mul (Poly.add (Poly.mul a d) (Poly.mul c b))
                                  (Poly.add (Poly.mul b' d) (Poly.mul b d'))) =
               Poly.add (Poly.mul (Poly.sub (Poly.mul a' b) (Poly.mul a b')) (Poly.mul d d))
                        (Poly.mul (Poly.sub (Poly.mul c' d) (Poly.mul c d')) (Poly.mul b b)) := by
      rw [hL, hR, hsub, p_sub_mul, p_sub_mul]
    exact congrArg (fun t => t.coeff n) heq
  exact h1

private lemma r_deriv_mul {F : FieldCharZero} (x y : RatF F) :
    RatF.Eq (RatF.deriv (RatF.mul x y))
            (RatF.add (RatF.mul (RatF.deriv x) y) (RatF.mul x (RatF.deriv y))) := by
  unfold RatF.Eq RatF.deriv RatF.mul RatF.add; dsimp only
  rw [p_deriv_mul, p_deriv_mul]
  let a := x.num; let a' := Poly.deriv x.num; let b := x.den; let b' := Poly.deriv x.den
  let c := y.num; let c' := Poly.deriv y.num; let d := y.den; let d' := Poly.deriv y.den
  -- RHS denominator is ((b*b)*d) * (b*(d*d)) = b^3 * d^3; LHS denominator is (b*d)^2 = b^2 * d^2
  -- Multiply LHS num by (b*d) to match RHS num!
  have hden : Poly.mul (Poly.mul (Poly.mul b b) d) (Poly.mul b (Poly.mul d d)) =
      Poly.mul (Poly.mul b d) (Poly.mul (Poly.mul b d) (Poly.mul b d)) := by
    calc Poly.mul (Poly.mul (Poly.mul b b) d) (Poly.mul b (Poly.mul d d))
        = Poly.mul (Poly.mul b (Poly.mul b d)) (Poly.mul (Poly.mul b d) d) := by
            rw [p_mul_assoc b b d, ← p_mul_assoc b d d]
      _ = Poly.mul (Poly.mul b d) (Poly.mul (Poly.mul b d) (Poly.mul b d)) := by
            rw [p_mul_comm b (Poly.mul b d), p_mul_assoc (Poly.mul b d) b,
                p_mul_comm (Poly.mul b d) d, ← p_mul_assoc b d (Poly.mul b d)]
  rw [hden, ← p_mul_assoc]
  apply congrArg (fun t => Poly.mul t (Poly.mul (Poly.mul b d) (Poly.mul b d)))
  -- Need: ((a' c + a c') (b d) - (a c) (b' d + b d')) * (b d)
  --     = ((a' b - a b') c) (b d^2) + (a (c' d - c d')) (b^2 d)
  -- Factor out (b d) on RHS too!
  have hR1 : Poly.mul (Poly.mul (Poly.sub (Poly.mul a' b) (Poly.mul a b')) c) (Poly.mul b (Poly.mul d d)) =
      Poly.mul (Poly.sub (Poly.mul (Poly.mul a' c) (Poly.mul b d)) (Poly.mul (Poly.mul a c) (Poly.mul b' d))) (Poly.mul b d) := by
    rw [p_sub_mul, p_sub_mul, p_sub_mul]
    congr 1
    · calc Poly.mul (Poly.mul (Poly.mul a' b) c) (Poly.mul b (Poly.mul d d))
          = Poly.mul (Poly.mul (Poly.mul a' c) b) (Poly.mul (Poly.mul b d) d) := by
              rw [p_mul_assoc a' b c, p_mul_comm b c, ← p_mul_assoc a' c b, ← p_mul_assoc b d d]
        _ = Poly.mul (Poly.mul (Poly.mul a' c) (Poly.mul b d)) (Poly.mul b d) := by
              rw [p_mul_assoc (Poly.mul a' c) b, p_mul_comm b (Poly.mul (Poly.mul b d) d),
                  p_mul_assoc (Poly.mul b d) d b, p_mul_comm d b, ← p_mul_assoc (Poly.mul a' c)]
    · calc Poly.mul (Poly.mul (Poly.mul a b') c) (Poly.mul b (Poly.mul d d))
          = Poly.mul (Poly.mul (Poly.mul a c) b') (Poly.mul (Poly.mul b d) d) := by
              rw [p_mul_assoc a b' c, p_mul_comm b' c, ← p_mul_assoc a c b', ← p_mul_assoc b d d]
        _ = Poly.mul (Poly.mul (Poly.mul a c) (Poly.mul b' d)) (Poly.mul b d) := by
              rw [p_mul_assoc (Poly.mul a c) b', ← p_mul_assoc b' (Poly.mul b d) d,
                  p_mul_comm b' (Poly.mul b d), p_mul_assoc (Poly.mul b d) b' d,
                  p_mul_comm (Poly.mul b d) (Poly.mul b' d), ← p_mul_assoc (Poly.mul a c)]
  have hR2 : Poly.mul (Poly.mul a (Poly.sub (Poly.mul c' d) (Poly.mul c d'))) (Poly.mul (Poly.mul b b) d) =
      Poly.mul (Poly.sub (Poly.mul (Poly.mul a c') (Poly.mul b d)) (Poly.mul (Poly.mul a c) (Poly.mul b d'))) (Poly.mul b d) := by
    rw [p_mul_sub, p_sub_mul, p_sub_mul]
    congr 1
    · calc Poly.mul (Poly.mul a (Poly.mul c' d)) (Poly.mul (Poly.mul b b) d)
          = Poly.mul (Poly.mul (Poly.mul a c') d) (Poly.mul b (Poly.mul b d)) := by
              rw [← p_mul_assoc a c' d, p_mul_assoc b b d]
        _ = Poly.mul (Poly.mul (Poly.mul a c') (Poly.mul b d)) (Poly.mul b d) := by
              rw [p_mul_assoc (Poly.mul a c') d, ← p_mul_assoc d b (Poly.mul b d),
                  p_mul_comm d b, ← p_mul_assoc (Poly.mul a c')]
    · calc Poly.mul (Poly.mul a (Poly.mul c d')) (Poly.mul (Poly.mul b b) d)
          = Poly.mul (Poly.mul (Poly.mul a c) d') (Poly.mul b (Poly.mul b d)) := by
              rw [← p_mul_assoc a c d', p_mul_assoc b b d]
        _ = Poly.mul (Poly.mul (Poly.mul a c) (Poly.mul b d')) (Poly.mul b d) := by
              rw [p_mul_assoc (Poly.mul a c) d', ← p_mul_assoc d' b (Poly.mul b d),
                  p_mul_comm d' b, ← p_mul_assoc (Poly.mul a c)]
  rw [hR1, hR2, ← p_right_distrib]
  congr 1
  rw [p_right_distrib, p_left_distrib]
  unfold Poly.sub
  rw [p_neg_add_distrib, p_add_assoc, ← p_add_assoc (Poly.mul (Poly.mul a c') (Poly.mul b d)),
      p_add_comm (Poly.mul (Poly.mul a c') (Poly.mul b d)), p_add_assoc, ← p_add_assoc]

/-! ### Section 5: Part (1) — Jacobian elliptic relations and ODEs in `EllAlg F m` -/

private lemma poly_halfA'_double (F : FieldCharZero) (m : F.α) :
    let P := polyOneSubS2 F
    let Q := polyOneSubMS2 F m
    let halfA' := Poly.neg (Poly.mul (Poly.varS F) (Poly.sub (Poly.const F (F.add F.one m))
      (Poly.mul (Poly.const F (F.add m m)) (Poly.mul (Poly.varS F) (Poly.varS F)))))
    Poly.add halfA' halfA' = Poly.deriv (Poly.mul P Q) := by
  intro P Q halfA'
  have hdP : Poly.deriv P = Poly.neg (Poly.mul (Poly.const F (F.add F.one F.one)) (Poly.varS F)) := by
    unfold P polyOneSubS2
    have hd1 : Poly.deriv (Poly.one F) = Poly.zero F := p_deriv_const F.one
    rw [p_deriv_sub, hd1, p_deriv_mul, p_deriv_varS, p_one_mul, p_mul_one]
    unfold Poly.sub; rw [p_zero_add, ← p_const_add, p_right_distrib, p_const_one_mul]
  have hdQ : Poly.deriv Q = Poly.neg (Poly.mul (Poly.const F (F.add m m)) (Poly.varS F)) := by
    unfold Q polyOneSubMS2
    have hd1 : Poly.deriv (Poly.one F) = Poly.zero F := p_deriv_const F.one
    rw [p_deriv_sub, hd1, p_deriv_mul, p_deriv_const, p_zero_mul, p_zero_add,
        p_deriv_mul, p_deriv_varS, p_one_mul, p_mul_one]
    unfold Poly.sub; rw [p_zero_add, p_left_distrib, ← p_const_add, p_right_distrib]
  rw [p_deriv_mul, hdP, hdQ]
  have hhalf : halfA' = Poly.neg (Poly.add (Poly.mul (Poly.varS F) Q) (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) P))) := by
    unfold halfA' P Q polyOneSubS2 polyOneSubMS2
    congr 1
    rw [p_mul_sub, p_mul_sub, p_mul_sub, p_mul_one, p_mul_sub]
    rw [← p_const_add, p_left_distrib, p_mul_comm (Poly.varS F) (Poly.const F F.one), p_const_one_mul]
    rw [p_mul_comm (Poly.varS F) (Poly.const F m)]
    rw [← p_const_add, p_right_distrib, p_left_distrib]
    unfold Poly.sub
    rw [p_neg_add_distrib]
    have hm1 : Poly.mul (Poly.varS F) (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))) =
               Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.mul (Poly.varS F) (Poly.varS F))) := by
      rw [← p_mul_assoc, p_mul_comm (Poly.varS F) (Poly.const F m), p_mul_assoc]
    rw [hm1]
    have hsw : ∀ a b c : Poly F, Poly.add (Poly.add a b) (Poly.add c c) = Poly.add (Poly.add a c) (Poly.add b c) := by
      intro a b c; rw [p_add_assoc, ← p_add_assoc b, p_add_comm b c, p_add_assoc c, ← p_add_assoc, p_add_comm b c]
    rw [hsw]
  rw [hhalf, ← p_neg_add_distrib, p_neg_mul, p_mul_neg, ← p_neg_add_distrib]
  congr 1
  rw [← p_const_add, p_right_distrib, p_const_one_mul, p_right_distrib]
  rw [← p_const_add, p_right_distrib, p_left_distrib]
  have h1 : Poly.mul P (Poly.mul (Poly.const F m) (Poly.varS F)) =
            Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) P) := by
    rw [p_mul_comm P, p_mul_assoc]
  rw [h1]
  rw [p_add_assoc, ← p_add_assoc (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) P)),
      p_add_comm (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) P)) (Poly.mul (Poly.varS F) Q),
      p_add_assoc (Poly.mul (Poly.varS F) Q), ← p_add_assoc]

private lemma ell_part1 (F : FieldCharZero) (m : F.α) :
    EllAlg.Eq (EllAlg.add (EllAlg.mul (EllAlg.sn F m) (EllAlg.sn F m))
                          (EllAlg.mul (EllAlg.cn F m) (EllAlg.cn F m))) (EllAlg.one F m) ∧
    EllAlg.Eq (EllAlg.add (EllAlg.mul (EllAlg.const F m m) (EllAlg.mul (EllAlg.sn F m) (EllAlg.sn F m)))
                          (EllAlg.mul (EllAlg.dn F m) (EllAlg.dn F m))) (EllAlg.one F m) ∧
    EllAlg.Eq (EllAlg.deriv (EllAlg.sn F m)) (EllAlg.mul (EllAlg.cn F m) (EllAlg.dn F m)) ∧
    EllAlg.Eq (EllAlg.deriv (EllAlg.cn F m)) (EllAlg.neg (EllAlg.mul (EllAlg.sn F m) (EllAlg.dn F m))) ∧
    EllAlg.Eq (EllAlg.deriv (EllAlg.dn F m))
              (EllAlg.neg (EllAlg.mul (EllAlg.const F m m) (EllAlg.mul (EllAlg.sn F m) (EllAlg.cn F m)))) := by
  have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
  have h0_eq : ∀ x : RatF F, x.num = Poly.zero F → RatF.Eq x (RatF.zero F) := by
    intro x hx; unfold RatF.Eq RatF.zero RatF.ofPoly; dsimp only; rw [hx, p_zero_mul, p_zero_mul]
  have h1_s2 : RatF.Eq (RatF.add (RatF.mul (RatF.varS F) (RatF.varS F)) (RatF.ofPoly (polyOneSubS2 F))) (RatF.one F) := by
    refine r_trans (r_add_congr (r_ofPoly_mul _ _) (r_refl _)) (r_trans (r_ofPoly_add _ _) ?_)
    unfold RatF.one; rw [r_ofPoly_eq_iff]; unfold polyOneSubS2 Poly.sub
    rw [p_add_comm, p_add_assoc, p_neg_add, p_add_zero]
  have h1_ms2 : RatF.Eq (RatF.add (RatF.mul (RatF.const F m) (RatF.mul (RatF.varS F) (RatF.varS F)))
                                  (RatF.ofPoly (polyOneSubMS2 F m))) (RatF.one F) := by
    refine r_trans (r_add_congr (r_trans (r_mul_congr (r_refl _) (r_ofPoly_mul _ _)) (r_ofPoly_mul _ _)) (r_refl _))
                   (r_trans (r_ofPoly_add _ _) ?_)
    unfold RatF.one; rw [r_ofPoly_eq_iff]; unfold polyOneSubMS2 Poly.sub
    rw [p_add_comm, p_add_assoc, p_neg_add, p_add_zero]
  -- Simplify helper: zero-chain in RatF
  have hzadd : ∀ x y : RatF F, RatF.Eq x (RatF.zero F) → RatF.Eq y (RatF.zero F) →
      RatF.Eq (RatF.add x y) (RatF.zero F) := fun x y hx hy =>
    r_trans (r_add_congr hx hy) (r_zero_add _)
  have hzmulL : ∀ x y : RatF F, RatF.Eq x (RatF.zero F) → RatF.Eq (RatF.mul x y) (RatF.zero F) :=
    fun x y hx => r_trans (r_mul_congr hx (r_refl y)) (r_zero_mul y)
  have hzmulR : ∀ x y : RatF F, RatF.Eq y (RatF.zero F) → RatF.Eq (RatF.mul x y) (RatF.zero F) :=
    fun x y hy => r_trans (r_mul_congr (r_refl x) hy) (r_mul_zero x)
  have hzneg : ∀ x : RatF F, RatF.Eq x (RatF.zero F) → RatF.Eq (RatF.neg x) (RatF.zero F) := by
    intro x hx; exact r_trans (r_neg_congr hx) (by unfold RatF.Eq RatF.neg RatF.zero RatF.ofPoly; dsimp only; rw [p_neg_zero])
  have hzsub : ∀ x y : RatF F, RatF.Eq x (RatF.zero F) → RatF.Eq y (RatF.zero F) →
      RatF.Eq (RatF.sub x y) (RatF.zero F) := fun x y hx hy => hzadd _ _ hx (hzneg _ hy)
  have hzderiv : RatF.Eq (RatF.deriv (RatF.zero F)) (RatF.zero F) := by
    exact r_trans (r_ofPoly_deriv _) (by unfold RatF.zero; rw [r_ofPoly_eq_iff]; exact p_deriv_zero)
  have h1deriv : RatF.Eq (RatF.deriv (RatF.one F)) (RatF.zero F) := by
    exact r_trans (r_ofPoly_deriv _) (by unfold RatF.zero; rw [r_ofPoly_eq_iff, Poly.one]; exact p_deriv_const F.one)
  have hsderiv : RatF.Eq (RatF.deriv (RatF.varS F)) (RatF.one F) := by
    exact r_trans (r_ofPoly_deriv _) (by unfold RatF.one; rw [r_ofPoly_eq_iff]; exact p_deriv_varS)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- sn^2 + cn^2 = 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine r_trans (r_add_congr ?_ ?_) h1_s2
      · exact r_trans (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))
            (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _)
      · refine r_trans (r_add_congr (r_trans (r_add_congr (hzmulL _ _ hz0) (r_trans (r_mul_congr (r_refl _) (r_one_mul _)) (r_mul_one _))) (r_zero_add _))
            (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact hzadd _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))
                      (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))
    · exact hzadd _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))
                      (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0))))
    · exact hzadd _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))
                      (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)))
  · -- m * sn^2 + dn^2 = 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine r_trans (r_add_congr ?_ ?_) h1_ms2
      · refine r_trans (r_add_congr (r_trans (r_add_congr (r_mul_congr (r_refl _) ?_) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))
            (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _)
        exact r_trans (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))
            (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _)
      · refine r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0)))
            (r_trans (r_add_congr (r_trans (r_mul_congr (r_refl _) (r_one_mul _)) (r_mul_one _)) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))) (r_zero_add _)
    · exact hzadd _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))) (hzmulL _ _ hz0))
                                 (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))
                      (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0))))
    · exact hzadd _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))) (hzmulL _ _ hz0))
                                 (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))
                      (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))
    · exact hzadd _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (hzmulL _ _ hz0))
                                 (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))
                      (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ hz0)))
  · -- D(sn) = cn * dn
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact r_trans (hzadd _ _ (hzmulL _ _ hzderiv) (hzmulL _ _ hz0))
                    (r_symm (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ (hzmulR _ _ hz0)))
                                       (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))))
    · exact r_trans (hzsub _ _ (hzmulL _ _ hzderiv) (hzmulR _ _ (hzmulR _ _ hz0)))
                    (r_symm (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ hz0))
                                       (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))))
    · exact r_trans (hzsub _ _ (hzmulL _ _ hzderiv) (hzmulR _ _ hz0))
                    (r_symm (hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
                                       (hzmulR _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)))))
    · refine r_trans hsderiv (r_symm ?_)
      exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_trans (r_add_congr (r_one_mul _) (hzmulL _ _ hz0)) (r_add_zero _))) (r_zero_add _)
  · -- D(cn) = -(sn * dn)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact r_trans (hzadd _ _ (hzmulL _ _ hzderiv) (hzmulL _ _ hz0))
                    (r_symm (hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0)))
                                                 (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0))))))
    · exact r_trans (hzsub _ _ (hzmulL _ _ hzderiv) (hzmulR _ _ (hzmulR _ _ hz0)))
                    (r_symm (hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0))
                                                 (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))))
    · refine r_trans (r_trans (r_sub_congr (hzmulL _ _ h1deriv) (r_mul_one _)) (r_zero_add _)) (r_symm (r_neg_congr ?_))
      exact r_trans (r_add_congr (r_trans (r_add_congr (r_mul_one _) (hzmulL _ _ hz0)) (r_add_zero _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans hzderiv
                    (r_symm (hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0))
                                                 (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))))
  · -- D(dn) = -(m * sn * cn)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact r_trans (hzadd _ _ (hzmulL _ _ hzderiv) (hzmulL _ _ hz0))
                    (r_symm (hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0))) (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0))))) (hzmulR _ _ (hzmulL _ _ hz0)))
                                                 (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0))))))
    · refine r_trans (r_trans (r_sub_congr (hzmulL _ _ h1deriv) (r_mul_congr (r_refl _) (r_mul_one _))) (r_zero_add _)) (r_symm (r_neg_congr ?_))
      refine r_trans (r_add_congr (r_trans (r_add_congr (r_mul_congr (r_refl _) ?_) (hzmulL _ _ hz0)) (r_add_zero _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
      exact r_trans (r_add_congr (r_trans (r_add_congr (r_mul_one _) (hzmulL _ _ hz0)) (r_add_zero _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (hzsub _ _ (hzmulL _ _ hzderiv) (hzmulR _ _ hz0))
                    (r_symm (hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))) (hzmulL _ _ hz0))
                                                 (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))))
    · exact r_trans hzderiv
                    (r_symm (hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (hzmulL _ _ hz0))
                                                 (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))))

/-! ### Section 6: Polynomial degree, Euclidean division, GCD, irreducibility, and valuations -/

private lemma p_exists_deg {F : FieldCharZero} (p : Poly F) (hp : p ≠ Poly.zero F) :
    ∃ d, p.coeff d ≠ F.zero ∧ ∀ n > d, p.coeff n = F.zero := by
  obtain ⟨N, hN⟩ := p.support
  suffices ∀ k, (∀ n ≥ k, p.coeff n = F.zero) → ∃ d, p.coeff d ≠ F.zero ∧ ∀ n > d, p.coeff n = F.zero from this N hN
  intro k
  induction k with
  | zero =>
    intro h0; exfalso; apply hp; exact poly_ext (fun n => h0 n (Nat.zero_le n))
  | succ k ih =>
    intro hk
    by_cases hck : p.coeff k = F.zero
    · exact ih (fun n hn => if hnk : n = k then hnk ▸ hck else hk n (by omega))
    · exact ⟨k, hck, fun n hn => hk n hn⟩

private noncomputable def polyDeg {F : FieldCharZero} (p : Poly F) : Nat :=
  @dite Nat (p = Poly.zero F) (Classical.propDecidable _) (fun _ => 0) (fun h => Classical.choose (p_exists_deg p h))

private lemma p_deg_zero {F : FieldCharZero} : polyDeg (Poly.zero F) = 0 :=
  by unfold polyDeg; exact dif_pos rfl

private lemma p_coeff_deg_ne_zero {F : FieldCharZero} {p : Poly F} (hp : p ≠ Poly.zero F) :
    p.coeff (polyDeg p) ≠ F.zero := by
  unfold polyDeg; rw [dif_neg hp]; exact (Classical.choose_spec (p_exists_deg p hp)).1

private lemma p_coeff_gt_deg {F : FieldCharZero} (p : Poly F) {n : Nat} (hn : n > polyDeg p) :
    p.coeff n = F.zero := by
  by_cases hp : p = Poly.zero F
  · subst hp; rfl
  · unfold polyDeg at hn; rw [dif_neg hp] at hn
    exact (Classical.choose_spec (p_exists_deg p hp)).2 n hn

private lemma p_deg_eq_of_spec {F : FieldCharZero} {p : Poly F} {d : Nat}
    (hd : p.coeff d ≠ F.zero) (hgt : ∀ n > d, p.coeff n = F.zero) : polyDeg p = d := by
  have hp : p ≠ Poly.zero F := fun h => hd (by rw [h]; rfl)
  have h1 : ¬ polyDeg p > d := fun h => p_coeff_deg_ne_zero hp (hgt _ h)
  have h2 : ¬ d > polyDeg p := fun h => hd (p_coeff_gt_deg p h)
  omega

private lemma p_deg_le_of_gt {F : FieldCharZero} (p : Poly F) (d : Nat)
    (hgt : ∀ n > d, p.coeff n = F.zero) : polyDeg p ≤ d := by
  by_cases hp : p = Poly.zero F
  · rw [hp, p_deg_zero]; exact Nat.zero_le d
  · by_contra h; exact p_coeff_deg_ne_zero hp (hgt _ (by omega))

private lemma p_deg_const {F : FieldCharZero} (c : F.α) : polyDeg (Poly.const F c) = 0 :=
  Nat.eq_zero_of_le_zero (p_deg_le_of_gt _ 0 (fun n hn => by cases n with | zero => omega | succ _ => rfl))

private lemma p_eq_const_of_deg_zero {F : FieldCharZero} (p : Poly F) (h : polyDeg p = 0) :
    p = Poly.const F (p.coeff 0) := by
  apply poly_ext; intro n
  cases n with
  | zero => rfl
  | succ k => exact p_coeff_gt_deg p (by omega)

private lemma p_deg_add_le {F : FieldCharZero} (p q : Poly F) :
    polyDeg (Poly.add p q) ≤ max (polyDeg p) (polyDeg q) := by
  apply p_deg_le_of_gt; intro n hn
  show F.add (p.coeff n) (q.coeff n) = F.zero
  rw [p_coeff_gt_deg p (by omega), p_coeff_gt_deg q (by omega), F.zero_add]

private lemma p_deg_neg {F : FieldCharZero} (p : Poly F) : polyDeg (Poly.neg p) = polyDeg p := by
  by_cases hp : p = Poly.zero F
  · rw [hp, p_neg_zero]
  · apply p_deg_eq_of_spec
    · intro h
      have h1 : F.neg (F.neg (p.coeff (polyDeg p))) = F.neg F.zero := congrArg F.neg h
      rw [f_neg_neg, f_neg_zero] at h1
      exact p_coeff_deg_ne_zero hp h1
    · intro n hn; show F.neg (p.coeff n) = F.zero; rw [p_coeff_gt_deg p hn, f_neg_zero]

private lemma p_deg_sub_le {F : FieldCharZero} (p q : Poly F) :
    polyDeg (Poly.sub p q) ≤ max (polyDeg p) (polyDeg q) := by
  unfold Poly.sub; rw [← p_deg_neg q]; exact p_deg_add_le p (Poly.neg q)

private lemma p_mul_coeff_deg {F : FieldCharZero} (p q : Poly F) :
    (Poly.mul p q).coeff (polyDeg p + polyDeg q) = F.mul (p.coeff (polyDeg p)) (q.coeff (polyDeg q)) := by
  have hs := f_finSum_single F (polyDeg p + polyDeg q + 1)
    (fun i => F.mul (p.coeff i) (q.coeff (polyDeg p + polyDeg q - i))) (polyDeg p) (by omega)
    (fun i hi hne => by
      by_cases hlt : i < polyDeg p
      · rw [p_coeff_gt_deg q (by omega), f_mul_zero]
      · rw [p_coeff_gt_deg p (by omega), f_zero_mul])
  simpa [Poly.mul, Nat.add_sub_cancel_left] using hs

private lemma p_deg_mul {F : FieldCharZero} {p q : Poly F}
    (hp : p ≠ Poly.zero F) (hq : q ≠ Poly.zero F) :
    polyDeg (Poly.mul p q) = polyDeg p + polyDeg q := by
  apply p_deg_eq_of_spec
  · rw [p_mul_coeff_deg]; exact f_mul_ne_zero F (p_coeff_deg_ne_zero hp) (p_coeff_deg_ne_zero hq)
  · intro n hn
    apply f_finSum_zero F (n + 1); intro i _
    by_cases hlt : i ≤ polyDeg p
    · rw [p_coeff_gt_deg q (by omega), f_mul_zero]
    · rw [p_coeff_gt_deg p (by omega), f_zero_mul]

private lemma p_deg_mul_le {F : FieldCharZero} (p q : Poly F) :
    polyDeg (Poly.mul p q) ≤ polyDeg p + polyDeg q := by
  by_cases hp : p = Poly.zero F
  · rw [hp, p_zero_mul, p_deg_zero]; exact Nat.zero_le _
  · by_cases hq : q = Poly.zero F
    · rw [hq, p_mul_zero, p_deg_zero]; exact Nat.zero_le _
    · rw [p_deg_mul hp hq]; exact Nat.le_refl _

private lemma p_deg_deriv_le {F : FieldCharZero} (p : Poly F) :
    polyDeg (Poly.deriv p) ≤ polyDeg p - 1 := by
  apply p_deg_le_of_gt; intro n hn
  show F.mul (F.ofNat (n + 1)) (p.coeff (n + 1)) = F.zero
  rw [p_coeff_gt_deg p (by omega), f_mul_zero]

private lemma p_deriv_ne_zero_of_deg_pos {F : FieldCharZero} {p : Poly F} (h : 1 ≤ polyDeg p) :
    Poly.deriv p ≠ Poly.zero F := by
  intro hz
  have hp : p ≠ Poly.zero F := fun h0 => by rw [h0, p_deg_zero] at h; omega
  have hc : (Poly.deriv p).coeff (polyDeg p - 1) = F.zero := by rw [hz]; rfl
  have hsub : polyDeg p - 1 + 1 = polyDeg p := by omega
  change F.mul (F.ofNat (polyDeg p - 1 + 1)) (p.coeff (polyDeg p - 1 + 1)) = F.zero at hc
  rw [hsub] at hc
  exact f_mul_ne_zero F (f_ofNat_ne_zero F (by omega)) (p_coeff_deg_ne_zero hp) hc

private def PolyDvd {F : FieldCharZero} (d p : Poly F) : Prop :=
  ∃ u, p = Poly.mul d u

private lemma dvd_refl {F : FieldCharZero} (p : Poly F) : PolyDvd p p :=
  ⟨Poly.one F, (p_mul_one p).symm⟩

private lemma dvd_zero {F : FieldCharZero} (p : Poly F) : PolyDvd p (Poly.zero F) :=
  ⟨Poly.zero F, (p_mul_zero p).symm⟩

private lemma dvd_trans {F : FieldCharZero} {a b c : Poly F}
    (h1 : PolyDvd a b) (h2 : PolyDvd b c) : PolyDvd a c := by
  obtain ⟨u, rfl⟩ := h1; obtain ⟨v, rfl⟩ := h2; exact ⟨Poly.mul u v, p_mul_assoc a u v⟩

private lemma dvd_mul_right {F : FieldCharZero} {d p : Poly F} (q : Poly F)
    (h : PolyDvd d p) : PolyDvd d (Poly.mul p q) := by
  obtain ⟨u, rfl⟩ := h; exact ⟨Poly.mul u q, p_mul_assoc d u q⟩

private lemma dvd_mul_left {F : FieldCharZero} {d p : Poly F} (q : Poly F)
    (h : PolyDvd d p) : PolyDvd d (Poly.mul q p) := by
  rw [p_mul_comm]; exact dvd_mul_right q h

private lemma dvd_add {F : FieldCharZero} {d p q : Poly F}
    (hp : PolyDvd d p) (hq : PolyDvd d q) : PolyDvd d (Poly.add p q) := by
  obtain ⟨u, rfl⟩ := hp; obtain ⟨v, rfl⟩ := hq
  exact ⟨Poly.add u v, (p_left_distrib d u v).symm⟩

private lemma dvd_neg {F : FieldCharZero} {d p : Poly F}
    (hp : PolyDvd d p) : PolyDvd d (Poly.neg p) := by
  obtain ⟨u, rfl⟩ := hp; exact ⟨Poly.neg u, (p_mul_neg d u).symm⟩

private lemma dvd_sub {F : FieldCharZero} {d p q : Poly F}
    (hp : PolyDvd d p) (hq : PolyDvd d q) : PolyDvd d (Poly.sub p q) :=
  dvd_add hp (dvd_neg hq)

private lemma dvd_deg_le {F : FieldCharZero} {d p : Poly F}
    (hp : p ≠ Poly.zero F) (h : PolyDvd d p) : polyDeg d ≤ polyDeg p := by
  obtain ⟨u, rfl⟩ := h
  have hd : d ≠ Poly.zero F := fun h0 => hp (by rw [h0, p_zero_mul])
  have hu : u ≠ Poly.zero F := fun h0 => hp (by rw [h0, p_mul_zero])
  rw [p_deg_mul hd hu]; omega

private def polyMono (F : FieldCharZero) (c : F.α) (k : Nat) : Poly F :=
  ⟨fun n => if n = k then c else F.zero, ⟨k + 1, fun n hn => if_neg (by omega)⟩⟩

private lemma poly_div_mod {F : FieldCharZero} (p q : Poly F) (hq : q ≠ Poly.zero F) :
    ∃ u r, p = Poly.add (Poly.mul u q) r ∧ (r = Poly.zero F ∨ polyDeg r < polyDeg q) := by
  suffices ∀ n (p : Poly F), polyDeg p ≤ n →
      ∃ u r, p = Poly.add (Poly.mul u q) r ∧ (r = Poly.zero F ∨ polyDeg r < polyDeg q) from
    this (polyDeg p) p (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro p hp
    by_cases hp0 : p = Poly.zero F
    · exact ⟨Poly.zero F, Poly.zero F, by rw [hp0, p_zero_mul, p_zero_add], Or.inl rfl⟩
    · by_cases hq0 : polyDeg q = 0
      · have hpc : p = Poly.const F (p.coeff 0) := p_eq_const_of_deg_zero p (Nat.eq_zero_of_le_zero hp)
        have hqc : q = Poly.const F (q.coeff 0) := p_eq_const_of_deg_zero q hq0
        have hq0ne : q.coeff 0 ≠ F.zero := by
          have := p_coeff_deg_ne_zero hq; rwa [hq0] at this
        refine ⟨Poly.const F (F.mul (p.coeff 0) (F.inv (q.coeff 0))), Poly.zero F, ?_, Or.inl rfl⟩
        rw [p_add_zero]
        have hqc_mul : Poly.mul (Poly.const F (F.mul (p.coeff 0) (F.inv (q.coeff 0)))) q = Poly.const F (p.coeff 0) := by
          calc Poly.mul (Poly.const F (F.mul (p.coeff 0) (F.inv (q.coeff 0)))) q
              = Poly.mul (Poly.const F (F.mul (p.coeff 0) (F.inv (q.coeff 0)))) (Poly.const F (q.coeff 0)) := by rw [← hqc]
            _ = Poly.const F (F.mul (F.mul (p.coeff 0) (F.inv (q.coeff 0))) (q.coeff 0)) := p_const_mul_const _ _
            _ = Poly.const F (p.coeff 0) := by rw [F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ hq0ne, f_mul_one]
        rw [hqc_mul, ← hpc]
      · exact ⟨Poly.zero F, p, by rw [p_zero_mul, p_zero_add], Or.inr (by omega)⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : polyDeg p < polyDeg q
    · exact ⟨Poly.zero F, p, by rw [p_zero_mul, p_zero_add], Or.inr hlt⟩
    · by_cases hp0 : p = Poly.zero F
      · exact ⟨Poly.zero F, Poly.zero F, by rw [hp0, p_zero_mul, p_zero_add], Or.inl rfl⟩
      · let k := polyDeg p - polyDeg q
        let c := F.mul (p.coeff (polyDeg p)) (F.inv (q.coeff (polyDeg q)))
        let t := polyMono F c k
        let p' := Poly.sub p (Poly.mul t q)
        have hdeg_p' : polyDeg p' ≤ n := by
          apply p_deg_le_of_gt; intro m hm
          have htm : (Poly.mul t q).coeff m = if m ≥ k then F.mul c (q.coeff (m - k)) else F.zero := by
            show F.finSum (m + 1) (fun i => F.mul ((polyMono F c k).coeff i) (q.coeff (m - i))) = _
            by_cases hmk : m ≥ k
            · rw [if_pos hmk, f_finSum_single F (m + 1) _ k (by omega)]
              · simp [polyMono]
              · intro i _ hne; simp [polyMono, hne, f_zero_mul]
            · rw [if_neg hmk]
              apply f_finSum_zero F (m + 1); intro i hi
              show F.mul (if i = k then c else F.zero) _ = F.zero; rw [if_neg (by omega), f_zero_mul]
          show F.add (p.coeff m) (F.neg ((Poly.mul t q).coeff m)) = F.zero
          rw [htm]
          by_cases hmp : m = polyDeg p
          · subst hmp
            rw [if_pos (by omega : polyDeg p ≥ k)]
            have hsub : polyDeg p - k = polyDeg q := by omega
            rw [hsub, F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ (p_coeff_deg_ne_zero hq), f_mul_one, F.add_neg]
          · have hgt : m > polyDeg p := by omega
            rw [p_coeff_gt_deg p hgt]
            by_cases hmk : m ≥ k
            · rw [if_pos hmk, p_coeff_gt_deg q (by omega), f_mul_zero, f_neg_zero, F.zero_add]
            · rw [if_neg hmk, f_neg_zero, F.zero_add]
        obtain ⟨u', r, hr_eq, hr_deg⟩ := ih p' hdeg_p'
        refine ⟨Poly.add t u', r, ?_, hr_deg⟩
        rw [p_right_distrib, p_add_assoc, ← hr_eq]
        show p = Poly.add (Poly.mul t q) (Poly.add p (Poly.neg (Poly.mul t q)))
        rw [p_add_comm p, ← p_add_assoc, p_add_neg, p_zero_add]

private lemma poly_bezout {F : FieldCharZero} (p q : Poly F) (h : p ≠ Poly.zero F ∨ q ≠ Poly.zero F) :
    ∃ d u v, d ≠ Poly.zero F ∧ PolyDvd d p ∧ PolyDvd d q ∧
      Poly.add (Poly.mul u p) (Poly.mul v q) = d := by
  suffices ∀ n (p q : Poly F), (p ≠ Poly.zero F ∨ q ≠ Poly.zero F) →
      (q = Poly.zero F ∨ polyDeg q ≤ n) →
      ∃ d u v, d ≠ Poly.zero F ∧ PolyDvd d p ∧ PolyDvd d q ∧
        Poly.add (Poly.mul u p) (Poly.mul v q) = d from
    this (polyDeg q) p q h (Or.inr (Nat.le_refl _))
  intro n
  induction n with
  | zero =>
    intro p q hne hq
    by_cases hq0 : q = Poly.zero F
    · have hp0 : p ≠ Poly.zero F := hne.resolve_right (fun h => h hq0)
      exact ⟨p, Poly.one F, Poly.zero F, hp0, dvd_refl p, hq0 ▸ dvd_zero p,
        by rw [p_one_mul, p_zero_mul, p_add_zero]⟩
    · have hqd : polyDeg q = 0 := Nat.eq_zero_of_le_zero (hq.resolve_left hq0)
      have hqc : q = Poly.const F (q.coeff 0) := p_eq_const_of_deg_zero q hqd
      have hq0ne : q.coeff 0 ≠ F.zero := by have := p_coeff_deg_ne_zero hq0; rwa [hqd] at this
      have hdvd1 : PolyDvd q (Poly.one F) := ⟨Poly.const F (F.inv (q.coeff 0)), by
        conv => rhs; rw [hqc]
        rw [p_const_mul_const]; dsimp only [Poly.const]; rw [F.mul_inv _ hq0ne]; rfl⟩
      exact ⟨q, Poly.zero F, Poly.one F, hq0, dvd_trans hdvd1 ⟨p, (p_one_mul p).symm⟩, dvd_refl q,
        by rw [p_zero_mul, p_one_mul, p_zero_add]⟩
  | succ n ih =>
    intro p q hne hq
    by_cases hq0 : q = Poly.zero F
    · have hp0 : p ≠ Poly.zero F := hne.resolve_right (fun h => h hq0)
      exact ⟨p, Poly.one F, Poly.zero F, hp0, dvd_refl p, hq0 ▸ dvd_zero p,
        by rw [p_one_mul, p_zero_mul, p_add_zero]⟩
    · obtain ⟨w, r, hp_eq, hr_deg⟩ := poly_div_mod p q hq0
      have hr_le : r = Poly.zero F ∨ polyDeg r ≤ n := by
        rcases hr_deg with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (by have := hq.resolve_left hq0; omega)
      obtain ⟨d, u, v, hd0, hdq, hdr, hbez⟩ := ih q r (Or.inl hq0) hr_le
      refine ⟨d, v, Poly.sub u (Poly.mul v w), hd0, ?_, hdq, ?_⟩
      · rw [hp_eq]; exact dvd_add (dvd_mul_left w hdq) hdr
      · rw [hp_eq, p_left_distrib, p_sub_mul, p_mul_assoc v w q]
        unfold Poly.sub
        rw [p_add_comm (Poly.mul v (Poly.mul w q)) (Poly.mul v r),
            p_add_assoc (Poly.mul v r), ← p_add_assoc (Poly.mul v (Poly.mul w q)),
            p_add_comm (Poly.mul v (Poly.mul w q)) (Poly.mul u q),
            p_add_assoc (Poly.mul u q), p_add_neg, p_add_zero, p_add_comm, hbez]

private def Coprime {F : FieldCharZero} (a b : Poly F) : Prop :=
  ∃ u v, Poly.add (Poly.mul u a) (Poly.mul v b) = Poly.one F

private lemma poly_coprime_reduce {F : FieldCharZero} (a b : Poly F)
    (h : a ≠ Poly.zero F ∨ b ≠ Poly.zero F) :
    ∃ g a' b', g ≠ Poly.zero F ∧ a = Poly.mul g a' ∧ b = Poly.mul g b' ∧ Coprime a' b' := by
  obtain ⟨g, u, v, hg0, ⟨a', ha'⟩, ⟨b', hb'⟩, hbez⟩ := poly_bezout a b h
  refine ⟨g, a', b', hg0, ha', hb', u, v, ?_⟩
  apply p_mul_left_cancel hg0
  rw [p_mul_one, p_left_distrib, ← p_mul_assoc, p_mul_comm g u, p_mul_assoc, ← ha',
      ← p_mul_assoc, p_mul_comm g v, p_mul_assoc, ← hb', hbez]

private def IsIrred {F : FieldCharZero} (q : Poly F) : Prop :=
  1 ≤ polyDeg q ∧ ∀ d, PolyDvd d q → polyDeg d = 0 ∨ polyDeg d = polyDeg q

private lemma irred_ne_zero {F : FieldCharZero} {q : Poly F} (hq : IsIrred q) :
    q ≠ Poly.zero F := fun h => by have h1 := hq.1; rw [h, p_deg_zero] at h1; omega

private lemma exists_irred_factor {F : FieldCharZero} (p : Poly F) (hp : 1 ≤ polyDeg p) :
    ∃ q, IsIrred q ∧ PolyDvd q p := by
  suffices ∀ n (p : Poly F), polyDeg p ≤ n → 1 ≤ polyDeg p → ∃ q, IsIrred q ∧ PolyDvd q p from
    this (polyDeg p) p (Nat.le_refl _) hp
  intro n
  induction n with
  | zero => intro p h1 h2; omega
  | succ n ih =>
    intro p hle hpos
    by_cases hirr : IsIrred p
    · exact ⟨p, hirr, dvd_refl p⟩
    · unfold IsIrred at hirr
      have hnot : ¬ ∀ d, PolyDvd d p → polyDeg d = 0 ∨ polyDeg d = polyDeg p :=
        fun h => hirr ⟨hpos, h⟩
      have hex : ∃ d, PolyDvd d p ∧ polyDeg d ≠ 0 ∧ polyDeg d ≠ polyDeg p := by
        by_contra h
        apply hnot; intro d hd
        by_contra hne
        exact h ⟨d, hd, fun h0 => hne (Or.inl h0), fun h1 => hne (Or.inr h1)⟩
      obtain ⟨d, hd_dvd, hd0, hdp⟩ := hex
      have hp0 : p ≠ Poly.zero F := fun h => by rw [h, p_deg_zero] at hpos; omega
      have hd_le : polyDeg d ≤ polyDeg p := dvd_deg_le hp0 hd_dvd
      obtain ⟨q, hq_irr, hq_dvd⟩ := ih d (by omega) (by omega)
      exact ⟨q, hq_irr, dvd_trans hq_dvd hd_dvd⟩

private lemma irred_dvd_mul {F : FieldCharZero} {q a b : Poly F}
    (hq : IsIrred q) (hdvd : PolyDvd q (Poly.mul a b)) : PolyDvd q a ∨ PolyDvd q b := by
  by_cases hqa : PolyDvd q a
  · exact Or.inl hqa
  · right
    obtain ⟨d, u, v, hd0, hdq, hda, hbez⟩ := poly_bezout q a (Or.inl (irred_ne_zero hq))
    have hdegd : polyDeg d = 0 := by
      rcases hq.2 d hdq with h0 | h1
      · exact h0
      · exfalso; apply hqa
        obtain ⟨w, hw⟩ := hdq
        have hw0 : w ≠ Poly.zero F := fun h => irred_ne_zero hq (by rw [hw, h, p_mul_zero])
        have hwd : polyDeg w = 0 := by
          have := p_deg_mul hd0 hw0; rw [← hw, h1] at this; omega
        have hwc : w = Poly.const F (w.coeff 0) := p_eq_const_of_deg_zero w hwd
        have hw0ne : w.coeff 0 ≠ F.zero := by have := p_coeff_deg_ne_zero hw0; rwa [hwd] at this
        have hqd : PolyDvd q d := ⟨Poly.const F (F.inv (w.coeff 0)), by
          rw [hw, p_mul_assoc]; conv => rhs; rw [hwc]
          rw [p_const_mul_const]; dsimp only [Poly.const]; rw [F.mul_inv _ hw0ne]; exact (p_mul_one d).symm⟩
        exact dvd_trans hqd hda
    have hdc : d = Poly.const F (d.coeff 0) := p_eq_const_of_deg_zero d hdegd
    have hd0ne : d.coeff 0 ≠ F.zero := by have := p_coeff_deg_ne_zero hd0; rwa [hdegd] at this
    have h1 : Poly.add (Poly.mul (Poly.mul (Poly.const F (F.inv (d.coeff 0))) u) q)
                       (Poly.mul (Poly.mul (Poly.const F (F.inv (d.coeff 0))) v) a) = Poly.one F := by
      rw [p_mul_assoc, p_mul_assoc, ← p_left_distrib, hbez]; conv => lhs; rw [hdc]
      rw [p_const_mul_const]; dsimp only [Poly.const]; rw [F.mul_comm, F.mul_inv _ hd0ne]; rfl
    have hb : b = Poly.add (Poly.mul (Poly.mul (Poly.mul (Poly.const F (F.inv (d.coeff 0))) u) q) b)
                           (Poly.mul (Poly.mul (Poly.const F (F.inv (d.coeff 0))) v) (Poly.mul a b)) := by
      rw [← p_mul_assoc (Poly.mul _ v) a b, ← p_right_distrib, h1, p_one_mul]
    rw [hb]
    exact dvd_add (dvd_mul_right b (dvd_mul_left _ (dvd_refl q))) (dvd_mul_left _ hdvd)

private def polyPow {F : FieldCharZero} (q : Poly F) : Nat → Poly F
  | 0 => Poly.one F
  | n + 1 => Poly.mul (polyPow q n) q

private lemma p_pow_ne_zero {F : FieldCharZero} {q : Poly F} (hq : q ≠ Poly.zero F) (n : Nat) :
    polyPow q n ≠ Poly.zero F := by
  induction n with
  | zero => exact (RatF.one F).den_ne
  | succ n ih => exact fun h => (p_mul_eq_zero h).elim ih hq

private lemma p_pow_deriv {F : FieldCharZero} (q : Poly F) (n : Nat) :
    Poly.deriv (polyPow q (n + 1)) =
      Poly.mul (Poly.const F (F.ofNat (n + 1))) (Poly.mul (polyPow q n) (Poly.deriv q)) := by
  induction n with
  | zero =>
    show Poly.deriv (Poly.mul (Poly.one F) q) = Poly.mul (Poly.const F (F.add F.zero F.one)) (Poly.mul (Poly.one F) (Poly.deriv q))
    rw [p_one_mul, p_one_mul, F.zero_add]; exact (p_one_mul _).symm
  | succ n ih =>
    show Poly.deriv (Poly.mul (polyPow q (n + 1)) q) = _
    rw [p_deriv_mul, ih]
    have h1 : Poly.mul (Poly.mul (Poly.const F (F.ofNat (n + 1))) (Poly.mul (polyPow q n) (Poly.deriv q))) q =
              Poly.mul (Poly.const F (F.ofNat (n + 1))) (Poly.mul (polyPow q (n + 1)) (Poly.deriv q)) := by
      show _ = Poly.mul _ (Poly.mul (Poly.mul (polyPow q n) q) (Poly.deriv q))
      rw [p_mul_assoc, p_mul_assoc, p_mul_comm (Poly.deriv q) q, ← p_mul_assoc (polyPow q n)]
    rw [h1, f_ofNat_succ F (n + 1), ← p_const_add, p_right_distrib, p_const_one_mul]

private lemma irred_not_dvd_const {F : FieldCharZero} {q : Poly F} (hq : IsIrred q)
    {c : F.α} (hc : c ≠ F.zero) : ¬ PolyDvd q (Poly.const F c) := by
  intro hdvd
  have hc0 : Poly.const F c ≠ Poly.zero F := fun h => hc (congrArg (fun r => r.coeff 0) h)
  have hle := dvd_deg_le hc0 hdvd
  rw [p_deg_const] at hle
  have := hq.1; omega

private lemma irred_not_dvd_deriv {F : FieldCharZero} {q : Poly F} (hq : IsIrred q) :
    ¬ PolyDvd q (Poly.deriv q) := by
  intro hdvd
  have hd0 : Poly.deriv q ≠ Poly.zero F := p_deriv_ne_zero_of_deg_pos hq.1
  have hle := dvd_deg_le hd0 hdvd
  have hlt := p_deg_deriv_le q
  have := hq.1; omega

private lemma irred_valuation {F : FieldCharZero} {q : Poly F} (hq : IsIrred q)
    (p : Poly F) (hp : p ≠ Poly.zero F) :
    ∃ e p', p = Poly.mul (polyPow q e) p' ∧ ¬ PolyDvd q p' := by
  suffices ∀ n (p : Poly F), polyDeg p ≤ n → p ≠ Poly.zero F →
      ∃ e p', p = Poly.mul (polyPow q e) p' ∧ ¬ PolyDvd q p' from
    this (polyDeg p) p (Nat.le_refl _) hp
  intro n
  induction n with
  | zero =>
    intro p hle hp0
    refine ⟨0, p, (p_one_mul p).symm, fun hdvd => ?_⟩
    have := dvd_deg_le hp0 hdvd; have := hq.1; omega
  | succ n ih =>
    intro p hle hp0
    by_cases hdvd : PolyDvd q p
    · obtain ⟨u, rfl⟩ := hdvd
      have hu0 : u ≠ Poly.zero F := fun h => hp0 (by rw [h, p_mul_zero])
      have hdeg := p_deg_mul (irred_ne_zero hq) hu0
      have hq1 := hq.1
      obtain ⟨e, p', hu_eq, hndvd⟩ := ih u (by omega) hu0
      refine ⟨e + 1, p', ?_, hndvd⟩
      show Poly.mul q u = Poly.mul (Poly.mul (polyPow q e) q) p'
      rw [hu_eq, p_mul_comm (polyPow q e) q, p_mul_assoc]
    · exact ⟨0, p, (p_one_mul p).symm, hdvd⟩

private lemma coprime_not_both_dvd {F : FieldCharZero} {q a b : Poly F}
    (hq : IsIrred q) (hcop : Coprime a b) (ha : PolyDvd q a) (hb : PolyDvd q b) : False := by
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : PolyDvd q (Poly.one F) := huv ▸ dvd_add (dvd_mul_left u ha) (dvd_mul_left v hb)
  exact irred_not_dvd_const hq F.zero_ne_one.symm h1

/-! ### Section 7: Squarefreeness of `A(s) = (1 - s^2)(1 - m s^2)` -/

private def polyA (F : FieldCharZero) (m : F.α) : Poly F :=
  Poly.mul (polyOneSubS2 F) (polyOneSubMS2 F m)

private def polyHalfA' (F : FieldCharZero) (m : F.α) : Poly F :=
  Poly.neg (Poly.mul (Poly.varS F) (Poly.sub (Poly.const F (F.add F.one m))
    (Poly.mul (Poly.const F (F.add m m)) (Poly.mul (Poly.varS F) (Poly.varS F)))))

private lemma polyA_bezout_squarefree (F : FieldCharZero) (m : F.α) (hm1 : m ≠ F.one)
    {q : Poly F} (hq : IsIrred q) : ¬ PolyDvd (Poly.mul q q) (polyA F m) := by
  intro hqq
  -- Explicit Bezout identity: U * A + V * A' = const (4 * (1 - m)^2)
  -- Equivalently via B = 4A - sA' and C = 2ms B + (1+m) A':
  -- (1-m)^2 B - (1+m) s C = 4 (1-m)^2!
  -- First, q | A and q | A' (since q^2 | A => A = q^2 * w => A' = 2 q q' w + q^2 w', both div by q)
  obtain ⟨w, hw⟩ := hqq
  have hqA : PolyDvd q (polyA F m) := ⟨Poly.mul q w, by rw [hw, p_mul_assoc]⟩
  have hqA' : PolyDvd q (Poly.deriv (polyA F m)) := by
    rw [hw, p_deriv_mul, p_deriv_mul]
    exact dvd_add (dvd_mul_right w (dvd_add (dvd_mul_left _ (dvd_refl q)) (dvd_mul_right _ (dvd_refl q))))
                  (dvd_mul_right _ (dvd_mul_right q (dvd_refl q)))
  -- Compute B = 4 A - s A' = 4 - 2(1+m) s^2
  let s := Poly.varS F
  let s2 := Poly.mul s s
  let two := F.ofNat 2
  let four := F.ofNat 4
  let oneSubM := F.sub F.one m
  let oneAddM := F.add F.one m
  let A := polyA F m
  let A' := Poly.deriv A
  let B := Poly.sub (Poly.mul (Poly.const F four) A) (Poly.mul s A')
  let C := Poly.add (Poly.mul (Poly.const F (F.mul two m)) (Poly.mul s B)) (Poly.mul (Poly.const F oneAddM) A')
  let rhs := Poly.sub (Poly.mul (Poly.const F (F.mul oneSubM oneSubM)) B)
                      (Poly.mul (Poly.const F oneAddM) (Poly.mul s C))
  have hqB : PolyDvd q B := dvd_sub (dvd_mul_left _ hqA) (dvd_mul_left _ hqA')
  have hqC : PolyDvd q C := dvd_add (dvd_mul_left _ (dvd_mul_left _ hqB)) (dvd_mul_left _ hqA')
  have hqR : PolyDvd q rhs := dvd_sub (dvd_mul_left _ hqB) (dvd_mul_left _ (dvd_mul_left _ hqC))
  -- Now prove rhs = Poly.const F (F.mul four (F.mul oneSubM oneSubM))!
  have hA_exp : A = Poly.add (Poly.sub (Poly.one F) (Poly.mul (Poly.const F oneAddM) s2))
                             (Poly.mul (Poly.const F m) (Poly.mul s2 s2)) := by
    unfold A polyA polyOneSubS2 polyOneSubMS2
    rw [p_sub_mul, p_one_mul, p_mul_sub, p_mul_one]
    unfold Poly.sub
    rw [p_neg_add_distrib, p_neg_neg, ← p_add_assoc, p_add_assoc (Poly.one F)]
    congr 1
    · congr 1
      rw [← p_const_add, p_right_distrib, p_const_one_mul, p_neg_add_distrib, p_add_comm]
    · rw [← p_mul_assoc s2 (Poly.const F m) s2, p_mul_comm s2 (Poly.const F m), p_mul_assoc]
  have h22_add : F.add two two = four := (f_ofNat_add F 2 2).symm
  have h22_mul : F.mul two two = four := by
    change F.mul (F.add (F.add F.zero F.one) F.one) two = four
    rw [F.zero_add, f_right_distrib, F.one_mul]; exact h22_add
  have hA'_exp : A' = Poly.add (Poly.neg (Poly.mul (Poly.const F (F.mul two oneAddM)) s))
                               (Poly.mul (Poly.const F (F.mul four m)) (Poly.mul s s2)) := by
    show Poly.deriv A = _
    have h2h : Poly.add (polyHalfA' F m) (polyHalfA' F m) = Poly.deriv A := poly_halfA'_double F m
    rw [← h2h]
    unfold polyHalfA'
    rw [← p_neg_add_distrib, ← p_left_distrib]
    have htwo : ∀ p : Poly F, Poly.add p p = Poly.mul (Poly.const F two) p := by
      intro p; change _ = Poly.mul (Poly.const F (F.add (F.add F.zero F.one) F.one)) p
      rw [F.zero_add, ← p_const_add, p_right_distrib, p_const_one_mul]
    rw [htwo]
    unfold Poly.sub
    rw [p_left_distrib (Poly.const F two), p_left_distrib s, p_neg_add_distrib]
    congr 1
    · congr 1
      rw [p_const_mul_const, p_mul_comm]
    · rw [p_mul_neg, p_mul_neg, p_neg_neg]
      rw [← p_mul_assoc (Poly.const F two), p_const_mul_const,
          ← p_mul_assoc s (Poly.const F _), p_mul_comm s (Poly.const F _), p_mul_assoc (Poly.const F _)]
      congr 2
      have h2m : F.add m m = F.mul two m := by
        change F.add m m = F.mul (F.add (F.add F.zero F.one) F.one) m
        rw [F.zero_add, f_right_distrib, F.one_mul]
      rw [h2m, ← F.mul_assoc, h22_mul]
  have hB_exp : B = Poly.sub (Poly.const F four) (Poly.mul (Poly.const F (F.mul two oneAddM)) s2) := by
    unfold B
    rw [hA_exp, hA'_exp, p_left_distrib, p_mul_sub, p_mul_one, p_left_distrib, p_mul_neg]
    have h1 : Poly.mul (Poly.const F four) (Poly.mul (Poly.const F m) (Poly.mul s2 s2)) =
              Poly.mul (Poly.const F (F.mul four m)) (Poly.mul s2 s2) := by
      rw [← p_mul_assoc, p_const_mul_const]
    have h2 : Poly.mul s (Poly.mul (Poly.const F (F.mul four m)) (Poly.mul s s2)) =
              Poly.mul (Poly.const F (F.mul four m)) (Poly.mul s2 s2) := by
      rw [← p_mul_assoc, p_mul_comm s (Poly.const F _), p_mul_assoc, ← p_mul_assoc s s s2]
    have h3 : Poly.mul s (Poly.mul (Poly.const F (F.mul two oneAddM)) s) =
              Poly.mul (Poly.const F (F.mul two oneAddM)) s2 := by
      rw [← p_mul_assoc, p_mul_comm s (Poly.const F _), p_mul_assoc]
    have h4 : Poly.mul (Poly.const F four) (Poly.mul (Poly.const F oneAddM) s2) =
              Poly.add (Poly.mul (Poly.const F (F.mul two oneAddM)) s2)
                       (Poly.mul (Poly.const F (F.mul two oneAddM)) s2) := by
      rw [← p_mul_assoc, p_const_mul_const, ← p_right_distrib, p_const_add]
      congr 2
      rw [← f_right_distrib, h22_add]
    rw [h1, h2, h3, h4]
    unfold Poly.sub
    rw [p_neg_add_distrib, p_neg_add_distrib, p_neg_neg]
    let X := Poly.mul (Poly.const F (F.mul two oneAddM)) s2
    let Y := Poly.mul (Poly.const F (F.mul four m)) (Poly.mul s2 s2)
    calc Poly.add (Poly.add (Poly.add (Poly.const F four) (Poly.add (Poly.neg X) (Poly.neg X))) Y)
                  (Poly.add X (Poly.neg Y))
        = Poly.add (Poly.add (Poly.const F four) (Poly.neg X))
                   (Poly.add (Poly.add (Poly.neg X) X) (Poly.add Y (Poly.neg Y))) := by
            rw [← p_add_assoc (Poly.const F four) (Poly.neg X) (Poly.neg X),
                p_add_assoc (Poly.add (Poly.const F four) (Poly.neg X)),
                p_add_assoc (Poly.add (Poly.const F four) (Poly.neg X)),
                p_add_assoc (Poly.neg X) Y, ← p_add_assoc Y X (Poly.neg Y),
                p_add_comm Y X, p_add_assoc X Y (Poly.neg Y), ← p_add_assoc (Poly.neg X) X]
      _ = Poly.add (Poly.const F four) (Poly.neg X) := by
            rw [p_neg_add, p_add_neg, p_zero_add, p_add_zero]
  have hC_exp : C = Poly.neg (Poly.mul (Poly.const F (F.mul two (F.mul oneSubM oneSubM))) s) := by
    unfold C
    rw [hB_exp, hA'_exp, p_mul_sub, p_mul_sub, p_left_distrib, p_mul_neg]
    -- 2m s (4 - 2(1+m) s^2) + (1+m) (-2(1+m) s + 4m s^3)
    have ht1 : Poly.mul (Poly.const F (F.mul two m)) (Poly.mul s (Poly.const F four)) =
               Poly.mul (Poly.const F (F.mul (F.mul two m) four)) s := by
      rw [p_mul_comm s (Poly.const F four), ← p_mul_assoc, p_const_mul_const]
    have ht2 : Poly.mul (Poly.const F (F.mul two m)) (Poly.mul s (Poly.mul (Poly.const F (F.mul two oneAddM)) s2)) =
               Poly.mul (Poly.const F (F.mul oneAddM (F.mul four m))) (Poly.mul s s2) := by
      rw [← p_mul_assoc s (Poly.const F _), p_mul_comm s (Poly.const F _), p_mul_assoc (Poly.const F _),
          ← p_mul_assoc, p_const_mul_const]
      congr 2
      have h22 : F.mul two two = four := h22_mul
      calc F.mul (F.mul two m) (F.mul two oneAddM)
          = F.mul oneAddM (F.mul (F.mul two two) m) := by
              rw [F.mul_comm two oneAddM, ← F.mul_assoc, F.mul_comm (F.mul two m) oneAddM,
                  F.mul_assoc, F.mul_assoc two m two, F.mul_comm m two, ← F.mul_assoc two two m]
        _ = F.mul oneAddM (F.mul four m) := by rw [h22]
    have ht3 : Poly.mul (Poly.const F oneAddM) (Poly.mul (Poly.const F (F.mul two oneAddM)) s) =
               Poly.mul (Poly.const F (F.mul oneAddM (F.mul two oneAddM))) s := by
      rw [← p_mul_assoc, p_const_mul_const]
    have ht4 : Poly.mul (Poly.const F oneAddM) (Poly.mul (Poly.const F (F.mul four m)) (Poly.mul s s2)) =
               Poly.mul (Poly.const F (F.mul oneAddM (F.mul four m))) (Poly.mul s s2) := by
      rw [← p_mul_assoc, p_const_mul_const]
    rw [ht1, ht2, ht3, ht4]
    unfold Poly.sub
    let Z := Poly.mul (Poly.const F (F.mul oneAddM (F.mul four m))) (Poly.mul s s2)
    have hcancel : ∀ U V : Poly F,
        Poly.add (Poly.add U (Poly.neg Z)) (Poly.add (Poly.neg V) Z) = Poly.add U (Poly.neg V) := by
      intro U V
      rw [p_add_assoc U, ← p_add_assoc (Poly.neg Z), p_add_comm (Poly.neg Z) (Poly.neg V),
          p_add_assoc (Poly.neg V), p_neg_add, p_add_zero]
    rw [hcancel, ← p_neg_mul, p_const_neg, ← p_right_distrib, p_const_add, ← p_neg_mul, p_const_neg]
    congr 2
    -- Need: (2*m)*4 + -(oneAddM * (2 * oneAddM)) = -(2 * (oneSubM * oneSubM))
    have h4 : four = F.mul two two := h22_mul.symm
    have h2x : ∀ a : F.α, F.mul two a = F.add a a := by
      intro a; change F.mul (F.add (F.add F.zero F.one) F.one) a = F.add a a
      rw [F.zero_add, f_right_distrib, F.one_mul]
    -- Factor out `two`: 2 * (2m*2 - (1+m)^2) = -2 * (1-m)^2
    have hkey : F.add (F.mul (F.mul two m) four) (F.neg (F.mul oneAddM (F.mul two oneAddM))) =
                F.mul two (F.add (F.mul four m) (F.neg (F.mul oneAddM oneAddM))) := by
      rw [F.left_distrib two (F.mul four m), f_mul_neg, F.mul_assoc two m four, F.mul_comm m four,
          F.mul_comm oneAddM (F.mul two oneAddM), F.mul_assoc two oneAddM oneAddM]
    rw [hkey, ← f_mul_neg F two]
    congr 1
    -- Need: 4m - (1+m)^2 = -(1-m)^2, i.e., (1+m)^2 - (1-m)^2 = 4m!
    apply f_neg_unique F
    -- We want -(1-m)^2 = 4m + -(1+m)^2, i.e. (1-m)^2 + (4m + -(1+m)^2) = 0
    have hsq1 : F.mul oneAddM oneAddM = F.add (F.add F.one (F.mul two m)) (F.mul m m) := by
      unfold oneAddM
      rw [F.left_distrib, f_right_distrib, f_right_distrib, F.one_mul, F.one_mul, f_mul_one, h2x, F.add_assoc, ← F.add_assoc m m, ← F.add_assoc F.one]
    have hsq2 : F.mul oneSubM oneSubM = F.add (F.add F.one (F.neg (F.mul two m))) (F.mul m m) := by
      unfold oneSubM FieldCharZero.sub
      rw [F.left_distrib, f_right_distrib, f_right_distrib, F.one_mul, F.one_mul, f_mul_one, f_neg_mul, f_mul_neg,
          f_neg_neg, h2x, f_neg_add_distrib, F.add_assoc, ← F.add_assoc (F.neg m) (F.neg m), ← F.add_assoc F.one]
    rw [hsq1, hsq2, f_neg_add_distrib, f_neg_add_distrib, h4, F.mul_assoc two two m, h2x (F.mul two m)]
    let t := F.mul two m; let mm := F.mul m m
    rw [F.add_assoc F.one (F.neg t), F.add_assoc F.one,
        F.add_comm (F.neg t) mm, F.add_assoc mm (F.neg t),
        ← F.add_assoc (F.neg t) (F.add t t), ← F.add_assoc (F.neg t) t t,
        f_neg_add, F.zero_add,
        ← F.add_assoc t (F.add (F.neg F.one) (F.neg t)),
        F.add_comm (F.neg F.one) (F.neg t), ← F.add_assoc t (F.neg t),
        F.add_neg, F.zero_add,
        F.add_comm (F.neg F.one) (F.neg mm), ← F.add_assoc mm (F.neg mm),
        F.add_neg, F.zero_add, F.add_neg]
  have hrhs_exp : rhs = Poly.const F (F.mul four (F.mul oneSubM oneSubM)) := by
    unfold rhs
    rw [hB_exp, hC_exp, p_mul_sub, p_const_mul_const, p_mul_neg, p_mul_neg]
    unfold Poly.sub; rw [p_neg_neg]
    have h1 : Poly.mul (Poly.const F (F.mul oneSubM oneSubM)) (Poly.mul (Poly.const F (F.mul two oneAddM)) s2) =
              Poly.mul (Poly.const F oneAddM) (Poly.mul s (Poly.mul (Poly.const F (F.mul two (F.mul oneSubM oneSubM))) s)) := by
      rw [← p_mul_assoc, p_const_mul_const, ← p_mul_assoc s (Poly.const F _),
          p_mul_comm s (Poly.const F _), p_mul_assoc (Poly.const F _), ← p_mul_assoc (Poly.const F oneAddM), p_const_mul_const]
      congr 2
      rw [F.mul_comm two oneAddM, ← F.mul_assoc, F.mul_comm _ oneAddM, F.mul_assoc, F.mul_comm _ two]
    rw [h1, p_add_assoc, p_neg_add, p_add_zero, F.mul_comm _ four]
  rw [hrhs_exp] at hqR
  have h1m_ne : oneSubM ≠ F.zero := fun h => hm1 (f_sub_eq_zero F h).symm
  have hc_ne : F.mul four (F.mul oneSubM oneSubM) ≠ F.zero :=
    f_mul_ne_zero F (f_ofNat_ne_zero F (by omega)) (f_mul_ne_zero F h1m_ne h1m_ne)
  exact irred_not_dvd_const hq hc_ne hqR

/-! ### Section 8: `GoodRat` invariant & logarithmic derivative terms -/

private def GoodRat {F : FieldCharZero} (A : Poly F) (x : RatF F) : Prop :=
  (x.num = Poly.zero F ∨ polyDeg x.num ≤ polyDeg x.den + 1) ∧
  (∀ q, IsIrred q →
    (PolyDvd q A → ∃ (u v : Poly F) (hv : v ≠ Poly.zero F), RatF.Eq x ⟨u, v, hv⟩ ∧ ¬ PolyDvd q v) ∧
    (¬ PolyDvd q A → ∃ (u v : Poly F) (hv : v ≠ Poly.zero F), RatF.Eq x ⟨u, v, hv⟩ ∧ ¬ PolyDvd (Poly.mul q q) v))

private lemma goodRat_of_eq {F : FieldCharZero} {A : Poly F} {x y : RatF F}
    (hxy : RatF.Eq x y) (hx : GoodRat A x) : GoodRat A y := by
  refine ⟨?_, ?_⟩
  · by_cases hy0 : y.num = Poly.zero F
    · exact Or.inl hy0
    · right
      have hx0 : x.num ≠ Poly.zero F := fun h => by
        unfold RatF.Eq at hxy; rw [h, p_zero_mul] at hxy
        exact (p_mul_eq_zero hxy.symm).elim hy0 x.den_ne
      have hdeg := hx.1.resolve_left hx0
      have h1 : polyDeg (Poly.mul x.num y.den) = polyDeg (Poly.mul y.num x.den) := congrArg polyDeg hxy
      rw [p_deg_mul hx0 y.den_ne, p_deg_mul hy0 x.den_ne] at h1
      omega
  · intro q hq
    refine ⟨fun hqA => ?_, fun hnqA => ?_⟩
    · obtain ⟨u, v, hv, heq, hnd⟩ := (hx.2 q hq).1 hqA
      exact ⟨u, v, hv, r_trans (r_symm hxy) heq, hnd⟩
    · obtain ⟨u, v, hv, heq, hnd⟩ := (hx.2 q hq).2 hnqA
      exact ⟨u, v, hv, r_trans (r_symm hxy) heq, hnd⟩

private lemma goodRat_zero {F : FieldCharZero} (A : Poly F) : GoodRat A (RatF.zero F) := by
  refine ⟨Or.inl rfl, fun q hq => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · exact ⟨Poly.zero F, Poly.one F, (RatF.one F).den_ne, r_refl _, irred_not_dvd_const hq F.zero_ne_one.symm⟩
  · refine ⟨Poly.zero F, Poly.one F, (RatF.one F).den_ne, r_refl _, fun h => ?_⟩
    exact irred_not_dvd_const hq F.zero_ne_one.symm (dvd_trans ⟨q, rfl⟩ h)

private lemma goodRat_const_mul {F : FieldCharZero} {A : Poly F} (c : F.α) {x : RatF F}
    (hx : GoodRat A x) : GoodRat A (RatF.mul (RatF.const F c) x) := by
  refine ⟨?_, fun q hq => ⟨fun hqA => ?_, fun hnqA => ?_⟩⟩
  · by_cases h0 : (RatF.mul (RatF.const F c) x).num = Poly.zero F
    · exact Or.inl h0
    · right
      have hx0 : x.num ≠ Poly.zero F := fun h => h0 (by unfold RatF.mul; dsimp only; rw [h, p_mul_zero])
      have hdeg := hx.1.resolve_left hx0
      show polyDeg (Poly.mul (Poly.const F c) x.num) ≤ polyDeg (Poly.mul (Poly.one F) x.den) + 1
      rw [p_one_mul]
      have hle := p_deg_mul_le (Poly.const F c) x.num
      rw [p_deg_const] at hle; omega
  · obtain ⟨u, v, hv, heq, hnd⟩ := (hx.2 q hq).1 hqA
    refine ⟨Poly.mul (Poly.const F c) u, v, hv, ?_, hnd⟩
    exact r_trans (r_mul_congr (r_refl _) heq) (by unfold RatF.Eq RatF.mul RatF.const RatF.ofPoly; dsimp only; rw [p_one_mul])
  · obtain ⟨u, v, hv, heq, hnd⟩ := (hx.2 q hq).2 hnqA
    refine ⟨Poly.mul (Poly.const F c) u, v, hv, ?_, hnd⟩
    exact r_trans (r_mul_congr (r_refl _) heq) (by unfold RatF.Eq RatF.mul RatF.const RatF.ofPoly; dsimp only; rw [p_one_mul])

private lemma goodRat_add {F : FieldCharZero} {A : Poly F} {x y : RatF F}
    (hx : GoodRat A x) (hy : GoodRat A y) : GoodRat A (RatF.add x y) := by
  refine ⟨?_, fun q hq => ⟨fun hqA => ?_, fun hnqA => ?_⟩⟩
  · by_cases h0 : (RatF.add x y).num = Poly.zero F
    · exact Or.inl h0
    · right
      show polyDeg (Poly.add (Poly.mul x.num y.den) (Poly.mul y.num x.den)) ≤
           polyDeg (Poly.mul x.den y.den) + 1
      rw [p_deg_mul x.den_ne y.den_ne]
      have h1 : polyDeg (Poly.mul x.num y.den) ≤ polyDeg x.den + polyDeg y.den + 1 := by
        rcases hx.1 with hx0 | hxd
        · rw [hx0, p_zero_mul, p_deg_zero]; omega
        · have := p_deg_mul_le x.num y.den; omega
      have h2 : polyDeg (Poly.mul y.num x.den) ≤ polyDeg x.den + polyDeg y.den + 1 := by
        rcases hy.1 with hy0 | hyd
        · rw [hy0, p_zero_mul, p_deg_zero]; omega
        · have := p_deg_mul_le y.num x.den; omega
      have := p_deg_add_le (Poly.mul x.num y.den) (Poly.mul y.num x.den); omega
  · obtain ⟨u1, v1, hv1, heq1, hnd1⟩ := (hx.2 q hq).1 hqA
    obtain ⟨u2, v2, hv2, heq2, hnd2⟩ := (hy.2 q hq).1 hqA
    refine ⟨(RatF.add ⟨u1, v1, hv1⟩ ⟨u2, v2, hv2⟩).num, Poly.mul v1 v2,
            (RatF.add ⟨u1, v1, hv1⟩ ⟨u2, v2, hv2⟩).den_ne, r_add_congr heq1 heq2, ?_⟩
    intro hdvd; exact (irred_dvd_mul hq hdvd).elim hnd1 hnd2
  · obtain ⟨u1, v1, hv1, heq1, hnd1⟩ := (hx.2 q hq).2 hnqA
    obtain ⟨u2, v2, hv2, heq2, hnd2⟩ := (hy.2 q hq).2 hnqA
    by_cases hqv1 : PolyDvd q v1
    · by_cases hqv2 : PolyDvd q v2
      · obtain ⟨w1, rfl⟩ := hqv1
        obtain ⟨w2, rfl⟩ := hqv2
        have hw1 : w1 ≠ Poly.zero F := fun h => hv1 (by rw [h, p_mul_zero])
        have hw2 : w2 ≠ Poly.zero F := fun h => hv2 (by rw [h, p_mul_zero])
        have hndw1 : ¬ PolyDvd q w1 := fun ⟨z, hz⟩ => hnd1 ⟨z, by rw [hz, p_mul_assoc]⟩
        have hndw2 : ¬ PolyDvd q w2 := fun ⟨z, hz⟩ => hnd2 ⟨z, by rw [hz, p_mul_assoc]⟩
        have hden_ne : Poly.mul q (Poly.mul w1 w2) ≠ Poly.zero F :=
          fun h => (p_mul_eq_zero h).elim (irred_ne_zero hq) (fun h2 => (p_mul_eq_zero h2).elim hw1 hw2)
        refine ⟨Poly.add (Poly.mul u1 w2) (Poly.mul u2 w1), Poly.mul q (Poly.mul w1 w2), hden_ne, ?_, ?_⟩
        · refine r_trans (r_add_congr heq1 heq2) ?_
          unfold RatF.Eq RatF.add; dsimp only
          rw [p_right_distrib, p_right_distrib]
          congr 1
          · rw [p_mul_comm q w2, ← p_mul_assoc u1 w2 q, p_mul_assoc (Poly.mul u1 w2) q]
            congr 1
            rw [← p_mul_assoc q w1 w2, p_mul_comm q (Poly.mul (Poly.mul q w1) w2),
                p_mul_assoc (Poly.mul q w1) w2 q, p_mul_comm w2 q]
          · have hq1 : Poly.mul u2 (Poly.mul q w1) = Poly.mul (Poly.mul u2 w1) q := by
              rw [p_mul_comm q w1, ← p_mul_assoc]
            rw [hq1, p_mul_assoc (Poly.mul u2 w1) q]
            congr 1
            rw [← p_mul_assoc q w1 w2, p_mul_comm q (Poly.mul (Poly.mul q w1) w2),
                p_mul_assoc (Poly.mul q w1) w2 q, p_mul_comm w2 q]
        · intro ⟨z, hz⟩
          have hz' : Poly.mul w1 w2 = Poly.mul q z := p_mul_left_cancel (irred_ne_zero hq) (by rw [hz, p_mul_assoc])
          exact (irred_dvd_mul hq ⟨z, hz'⟩).elim hndw1 hndw2
      · refine ⟨(RatF.add ⟨u1, v1, hv1⟩ ⟨u2, v2, hv2⟩).num, Poly.mul v1 v2,
                (RatF.add ⟨u1, v1, hv1⟩ ⟨u2, v2, hv2⟩).den_ne, r_add_congr heq1 heq2, ?_⟩
        intro ⟨z, hz⟩
        obtain ⟨w1, rfl⟩ := hqv1
        have hz' : Poly.mul w1 v2 = Poly.mul q z :=
          p_mul_left_cancel (irred_ne_zero hq) (by rw [← p_mul_assoc q w1 v2, hz, p_mul_assoc])
        have hndw1 : ¬ PolyDvd q w1 := fun ⟨t, ht⟩ => hnd1 ⟨t, by rw [ht, p_mul_assoc]⟩
        exact (irred_dvd_mul hq ⟨z, hz'⟩).elim hndw1 hqv2
    · refine ⟨(RatF.add ⟨u1, v1, hv1⟩ ⟨u2, v2, hv2⟩).num, Poly.mul v1 v2,
              (RatF.add ⟨u1, v1, hv1⟩ ⟨u2, v2, hv2⟩).den_ne, r_add_congr heq1 heq2, ?_⟩
      intro ⟨z, hz⟩
      have hq_v1v2 : PolyDvd q (Poly.mul v1 v2) := ⟨Poly.mul q z, by rw [hz, p_mul_assoc]⟩
      have hqv2 : PolyDvd q v2 := (irred_dvd_mul hq hq_v1v2).resolve_left hqv1
      obtain ⟨w2, rfl⟩ := hqv2
      have hz' : Poly.mul v1 w2 = Poly.mul q z :=
        p_mul_left_cancel (irred_ne_zero hq) (by rw [← p_mul_assoc q v1 w2, p_mul_comm q v1, p_mul_assoc v1 q w2, hz, p_mul_assoc])
      have hndw2 : ¬ PolyDvd q w2 := fun ⟨t, ht⟩ => hnd2 ⟨t, by rw [ht, p_mul_assoc]⟩
      exact (irred_dvd_mul hq ⟨z, hz'⟩).elim hqv1 hndw2

private lemma polyA_deg (F : FieldCharZero) (m : F.α) (hm0 : m ≠ F.zero) :
    polyDeg (polyA F m) = 4 ∧ (polyA F m).coeff 4 = m := by
  have hP : polyDeg (polyOneSubS2 F) = 2 ∧ (polyOneSubS2 F).coeff 2 = F.neg F.one := by
    have hs2 : ∀ n, (Poly.mul (Poly.varS F) (Poly.varS F)).coeff n = match n with | 2 => F.one | _ => F.zero := by
      intro n; cases n with
      | zero => exact f_finSum_zero F 1 (fun i hi => by cases i with | zero => exact f_zero_mul F _ | succ _ => omega)
      | succ k => cases k with
        | zero => exact f_finSum_zero F 2 (fun i hi => by
            by_cases h1 : i = 1
            · subst h1; exact f_mul_zero F _
            · have : (Poly.varS F).coeff i = F.zero := by cases i with | zero => rfl | succ j => cases j with | zero => omega | succ _ => rfl
              rw [this, f_zero_mul])
        | succ k => cases k with
          | zero =>
            show F.finSum 3 _ = F.one; rw [f_finSum_single F 3 _ 1 (by omega)]
            · exact F.one_mul F.one
            · intro i hi hne
              have : (Poly.varS F).coeff i = F.zero := by cases i with | zero => rfl | succ j => cases j with | zero => omega | succ _ => rfl
              rw [this, f_zero_mul]
          | succ m' => exact f_finSum_zero F (m' + 4) (fun i hi => by
              by_cases h1 : i = 1
              · subst h1; have : m' + 3 - 1 = m' + 2 := by omega
                show F.mul _ ((Poly.varS F).coeff (m' + 3 - 1)) = F.zero; rw [this]; exact f_mul_zero F _
              · have : (Poly.varS F).coeff i = F.zero := by cases i with | zero => rfl | succ j => cases j with | zero => omega | succ _ => rfl
                rw [this, f_zero_mul])
    have hc2 : (polyOneSubS2 F).coeff 2 = F.neg F.one := by
      show F.add F.zero (F.neg ((Poly.mul (Poly.varS F) (Poly.varS F)).coeff 2)) = F.neg F.one
      rw [hs2 2]; exact F.zero_add _
    have hgt : ∀ n > 2, (polyOneSubS2 F).coeff n = F.zero := by
      intro n hn
      show F.add ((Poly.one F).coeff n) (F.neg ((Poly.mul (Poly.varS F) (Poly.varS F)).coeff n)) = F.zero
      have h1 : (Poly.one F).coeff n = F.zero := by cases n with | zero => omega | succ _ => rfl
      have h2 : (Poly.mul (Poly.varS F) (Poly.varS F)).coeff n = F.zero := by
        rw [hs2 n]; cases n with | zero => omega | succ k => cases k with | zero => omega | succ j => cases j with | zero => omega | succ _ => rfl
      rw [h1, h2, f_neg_zero, F.zero_add]
    have hne : F.neg F.one ≠ F.zero := fun h => F.zero_ne_one (by have := congrArg F.neg h; rw [f_neg_neg, f_neg_zero] at this; exact this.symm)
    exact ⟨p_deg_eq_of_spec (hc2 ▸ hne) hgt, hc2⟩
  have hQ : polyDeg (polyOneSubMS2 F m) = 2 ∧ (polyOneSubMS2 F m).coeff 2 = F.neg m := by
    have hs2 : ∀ n, (Poly.mul (Poly.varS F) (Poly.varS F)).coeff n = match n with | 2 => F.one | _ => F.zero := by
      intro n; cases n with
      | zero => exact f_finSum_zero F 1 (fun i hi => by cases i with | zero => exact f_zero_mul F _ | succ _ => omega)
      | succ k => cases k with
        | zero => exact f_finSum_zero F 2 (fun i hi => by
            by_cases h1 : i = 1
            · subst h1; exact f_mul_zero F _
            · have : (Poly.varS F).coeff i = F.zero := by cases i with | zero => rfl | succ j => cases j with | zero => omega | succ _ => rfl
              rw [this, f_zero_mul])
        | succ k => cases k with
          | zero =>
            show F.finSum 3 _ = F.one; rw [f_finSum_single F 3 _ 1 (by omega)]
            · exact F.one_mul F.one
            · intro i hi hne
              have : (Poly.varS F).coeff i = F.zero := by cases i with | zero => rfl | succ j => cases j with | zero => omega | succ _ => rfl
              rw [this, f_zero_mul]
          | succ m' => exact f_finSum_zero F (m' + 4) (fun i hi => by
              by_cases h1 : i = 1
              · subst h1; have : m' + 3 - 1 = m' + 2 := by omega
                show F.mul _ ((Poly.varS F).coeff (m' + 3 - 1)) = F.zero; rw [this]; exact f_mul_zero F _
              · have : (Poly.varS F).coeff i = F.zero := by cases i with | zero => rfl | succ j => cases j with | zero => omega | succ _ => rfl
                rw [this, f_zero_mul])
    have hc2 : (polyOneSubMS2 F m).coeff 2 = F.neg m := by
      show F.add F.zero (F.neg ((Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))).coeff 2)) = F.neg m
      rw [p_const_mul, hs2 2]; change F.add F.zero (F.neg (F.mul m F.one)) = F.neg m; rw [f_mul_one, F.zero_add]
    have hgt : ∀ n > 2, (polyOneSubMS2 F m).coeff n = F.zero := by
      intro n hn
      show F.add ((Poly.one F).coeff n) (F.neg ((Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))).coeff n)) = F.zero
      have h1 : (Poly.one F).coeff n = F.zero := by cases n with | zero => omega | succ _ => rfl
      have h2 : (Poly.mul (Poly.varS F) (Poly.varS F)).coeff n = F.zero := by
        rw [hs2 n]; cases n with | zero => omega | succ k => cases k with | zero => omega | succ j => cases j with | zero => omega | succ _ => rfl
      rw [h1, p_const_mul, h2, f_mul_zero, f_neg_zero, F.zero_add]
    have hne : F.neg m ≠ F.zero := fun h => hm0 (by have := congrArg F.neg h; rw [f_neg_neg, f_neg_zero] at this; exact this)
    exact ⟨p_deg_eq_of_spec (hc2 ▸ hne) hgt, hc2⟩
  have hP0 : polyOneSubS2 F ≠ Poly.zero F := fun h => by rw [h, p_deg_zero] at hP; omega
  have hQ0 : polyOneSubMS2 F m ≠ Poly.zero F := fun h => by rw [h, p_deg_zero] at hQ; omega
  have hd : polyDeg (polyA F m) = 4 := by
    unfold polyA; rw [p_deg_mul hP0 hQ0, hP.1, hQ.1]
  have hc : (polyA F m).coeff 4 = m := by
    have := p_mul_coeff_deg (polyOneSubS2 F) (polyOneSubMS2 F m)
    rw [hP.1, hQ.1, hP.2, hQ.2, f_neg_mul, f_mul_neg, f_neg_neg, F.one_mul] at this
    exact this
  exact ⟨hd, hc⟩

private lemma polyHalfA'_deg (F : FieldCharZero) (m : F.α) (hm0 : m ≠ F.zero) :
    polyDeg (polyHalfA' F m) = 3 ∧ (polyHalfA' F m).coeff 3 = F.mul (F.ofNat 2) m := by
  have hA := polyA_deg F m hm0
  have h2 : Poly.add (polyHalfA' F m) (polyHalfA' F m) = Poly.deriv (polyA F m) := poly_halfA'_double F m
  have h2c : ∀ n, (Poly.deriv (polyA F m)).coeff n = F.mul (F.ofNat 2) ((polyHalfA' F m).coeff n) := by
    intro n; rw [← h2]
    show F.add _ _ = F.mul (F.add (F.add F.zero F.one) F.one) _
    rw [F.zero_add, f_right_distrib, F.one_mul]
  have hc3 : (polyHalfA' F m).coeff 3 = F.mul (F.ofNat 2) m := by
    have h1 := h2c 3
    have hA'3 : (Poly.deriv (polyA F m)).coeff 3 = F.mul (F.ofNat 4) m := by
      show F.mul (F.ofNat 4) ((polyA F m).coeff 4) = _; rw [hA.2]
    rw [hA'3] at h1
    have h4 : F.ofNat 4 = F.mul (F.ofNat 2) (F.ofNat 2) := by
      change F.add (F.add (F.add (F.add F.zero F.one) F.one) F.one) F.one =
             F.mul (F.add (F.add F.zero F.one) F.one) (F.add (F.add F.zero F.one) F.one)
      rw [F.zero_add, F.left_distrib, f_mul_one, F.add_assoc]
    rw [h4, F.mul_assoc] at h1
    have h2ne : F.ofNat 2 ≠ F.zero := f_ofNat_ne_zero F (by omega)
    have hinv : F.mul (F.inv (F.ofNat 2)) (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) m)) =
                F.mul (F.inv (F.ofNat 2)) (F.mul (F.ofNat 2) ((polyHalfA' F m).coeff 3)) :=
      congrArg (F.mul (F.inv (F.ofNat 2))) h1
    rw [← F.mul_assoc (F.inv (F.ofNat 2)) (F.ofNat 2), ← F.mul_assoc (F.inv (F.ofNat 2)) (F.ofNat 2),
        F.mul_comm (F.inv (F.ofNat 2)) (F.ofNat 2), F.mul_inv _ h2ne, F.one_mul, F.one_mul] at hinv
    exact hinv.symm
  have hgt : ∀ n > 3, (polyHalfA' F m).coeff n = F.zero := by
    intro n hn
    have h1 := h2c n
    have hA'n : (Poly.deriv (polyA F m)).coeff n = F.zero := by
      show F.mul (F.ofNat (n + 1)) ((polyA F m).coeff (n + 1)) = F.zero
      rw [p_coeff_gt_deg (polyA F m) (by rw [hA.1]; omega), f_mul_zero]
    rw [hA'n] at h1
    exact (f_mul_eq_zero F h1.symm).resolve_left (f_ofNat_ne_zero F (by omega))
  have hc3ne : F.mul (F.ofNat 2) m ≠ F.zero := f_mul_ne_zero F (f_ofNat_ne_zero F (by omega)) hm0
  exact ⟨p_deg_eq_of_spec (hc3 ▸ hc3ne) hgt, hc3⟩

private lemma goodRat_log_term (F : FieldCharZero) (m : F.α) (hm0 : m ≠ F.zero) (hm1 : m ≠ F.one)
    (a b : Poly F) (hN : Poly.sub (Poly.mul a a) (Poly.mul (Poly.mul b b) (polyA F m)) ≠ Poly.zero F) :
    let A := polyA F m
    let halfA' := polyHalfA' F m
    let N := Poly.sub (Poly.mul a a) (Poly.mul (Poly.mul b b) A)
    let M := Poly.sub (Poly.mul a (Poly.add (Poly.mul (Poly.deriv b) A) (Poly.mul b halfA')))
                      (Poly.mul b (Poly.mul (Poly.deriv a) A))
    GoodRat A ⟨M, N, hN⟩ := by
  intro A halfA' N M
  -- First reduce (a, b) to coprime (a', b') with a = g a', b = g b'
  have hab : a ≠ Poly.zero F ∨ b ≠ Poly.zero F := by
    by_contra h
    have ha : a = Poly.zero F := by by_contra h1; exact h (Or.inl h1)
    have hb : b = Poly.zero F := by by_contra h2; exact h (Or.inr h2)
    apply hN; rw [ha, hb, p_zero_mul, p_zero_mul, p_sub_self]
  obtain ⟨g, a', b', hg0, ha_eq, hb_eq, hcop⟩ := poly_coprime_reduce a b hab
  let N' := Poly.sub (Poly.mul a' a') (Poly.mul (Poly.mul b' b') A)
  let M' := Poly.sub (Poly.mul a' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')))
                     (Poly.mul b' (Poly.mul (Poly.deriv a') A))
  have hN_scale : N = Poly.mul (Poly.mul g g) N' := by
    unfold N N'; rw [ha_eq, hb_eq, p_mul_sub]
    congr 1
    · rw [p_mul_assoc g a', ← p_mul_assoc a' g a', p_mul_comm a' g, p_mul_assoc g a' a', ← p_mul_assoc]
    · rw [p_mul_assoc g b', ← p_mul_assoc b' g b', p_mul_comm b' g, p_mul_assoc g b' b',
          ← p_mul_assoc g g, p_mul_assoc (Poly.mul g g)]
  have hN'0 : N' ≠ Poly.zero F := fun h => hN (by change N = Poly.zero F; rw [hN_scale, h, p_mul_zero])
  have hM_scale : M = Poly.mul (Poly.mul g g) M' := by
    unfold M M'; rw [ha_eq, hb_eq, p_deriv_mul, p_deriv_mul]
    let g' := Poly.deriv g
    -- M = (g a')(((g' b' + g b'') A) + g b' halfA') - (g b')((g' a' + g a'') A)
    --   = g^2 (a'(b'' A + b' halfA') - b' a'' A) + g g' A (a' b' - b' a') = g^2 M'
    have h1 : Poly.mul (Poly.mul g a') (Poly.add (Poly.mul (Poly.add (Poly.mul g' b') (Poly.mul g (Poly.deriv b'))) A)
                                                 (Poly.mul (Poly.mul g b') halfA')) =
              Poly.add (Poly.mul (Poly.mul g g') (Poly.mul (Poly.mul a' b') A))
                       (Poly.mul (Poly.mul g g) (Poly.mul a' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')))) := by
      rw [p_right_distrib, p_left_distrib, p_left_distrib, p_left_distrib, p_add_assoc]
      congr 1
      · rw [p_mul_assoc g a', ← p_mul_assoc a' (Poly.mul g' b') A, ← p_mul_assoc a' g' b',
            p_mul_comm a' g', p_mul_assoc g' a' b', p_mul_assoc g' (Poly.mul a' b') A, ← p_mul_assoc g g']
      · rw [p_left_distrib]
        congr 1
        · rw [p_mul_assoc g a', ← p_mul_assoc a' (Poly.mul g (Poly.deriv b')) A,
              ← p_mul_assoc a' g, p_mul_comm a' g, p_mul_assoc g a',
              p_mul_assoc g (Poly.mul a' (Poly.deriv b')) A, ← p_mul_assoc g g, p_mul_assoc a']
        · rw [p_mul_assoc g a', ← p_mul_assoc a' (Poly.mul g b') halfA',
              ← p_mul_assoc a' g, p_mul_comm a' g, p_mul_assoc g a',
              p_mul_assoc g (Poly.mul a' b') halfA', ← p_mul_assoc g g, p_mul_assoc a']
    have h2 : Poly.mul (Poly.mul g b') (Poly.mul (Poly.add (Poly.mul g' a') (Poly.mul g (Poly.deriv a'))) A) =
              Poly.add (Poly.mul (Poly.mul g g') (Poly.mul (Poly.mul a' b') A))
                       (Poly.mul (Poly.mul g g) (Poly.mul b' (Poly.mul (Poly.deriv a') A))) := by
      rw [p_right_distrib, p_left_distrib]
      congr 1
      · rw [p_mul_assoc g b', ← p_mul_assoc b' (Poly.mul g' a') A, ← p_mul_assoc b' g' a',
            p_mul_comm b' g', p_mul_assoc g' b' a', p_mul_comm b' a', p_mul_assoc g' (Poly.mul a' b') A, ← p_mul_assoc g g']
      · rw [p_mul_assoc g b', ← p_mul_assoc b' (Poly.mul g (Poly.deriv a')) A,
            ← p_mul_assoc b' g, p_mul_comm b' g, p_mul_assoc g b',
            p_mul_assoc g (Poly.mul b' (Poly.deriv a')) A, ← p_mul_assoc g g, p_mul_assoc b']
    rw [h1, h2]
    rw [p_mul_sub]
    unfold Poly.sub
    rw [p_neg_add_distrib]
    let X := Poly.mul (Poly.mul g g') (Poly.mul (Poly.mul a' b') A)
    let Y := Poly.mul (Poly.mul g g) (Poly.mul a' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')))
    let Z := Poly.mul (Poly.mul g g) (Poly.mul b' (Poly.mul (Poly.deriv a') A))
    rw [p_add_assoc X Y, ← p_add_assoc Y (Poly.neg X), p_add_comm Y (Poly.neg X),
        ← p_add_assoc X (Poly.add (Poly.neg X) Y), ← p_add_assoc X (Poly.neg X) Y, p_add_neg, p_zero_add]
  have heq_red : RatF.Eq ⟨M', N', hN'0⟩ ⟨M, N, hN⟩ := by
    unfold RatF.Eq; dsimp only; rw [hM_scale, hN_scale, p_mul_comm (Poly.mul g g) N', ← p_mul_assoc M' N', p_mul_comm (Poly.mul M' N') (Poly.mul g g), ← p_mul_assoc (Poly.mul g g) M' N']
  apply goodRat_of_eq heq_red
  -- Now prove GoodRat A ⟨M', N', hN'0⟩ using Coprime a' b'!
  -- Miracle identity: 2 * b' * M' = 2 * a'' * N' - a' * (deriv N')
  let two := Poly.const F (F.ofNat 2)
  have htwo_add : ∀ p : Poly F, Poly.add p p = Poly.mul two p := by
    intro p; change _ = Poly.mul (Poly.const F (F.add (F.add F.zero F.one) F.one)) p
    rw [F.zero_add, ← p_const_add, p_right_distrib, p_const_one_mul]
  have hmiracle : Poly.mul two (Poly.mul b' M') =
      Poly.sub (Poly.mul two (Poly.mul (Poly.deriv a') N')) (Poly.mul a' (Poly.deriv N')) := by
    have hdN' : Poly.deriv N' =
        Poly.sub (Poly.mul two (Poly.mul a' (Poly.deriv a')))
                 (Poly.mul two (Poly.mul b' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')))) := by
      unfold N'
      rw [p_deriv_sub, p_deriv_mul, p_mul_comm (Poly.deriv a') a', htwo_add,
          p_deriv_mul, p_deriv_mul, p_mul_comm (Poly.deriv b') b', htwo_add]
      congr 1
      have hA' : Poly.deriv A = Poly.mul two halfA' := by
        rw [← htwo_add]; exact (poly_halfA'_double F m).symm
      rw [hA', p_mul_assoc two, p_mul_assoc b' (Poly.deriv b') A,
          ← p_mul_assoc (Poly.mul b' b') two halfA', p_mul_comm (Poly.mul b' b') two,
          p_mul_assoc two (Poly.mul b' b') halfA', p_mul_assoc b' b' halfA',
          ← p_left_distrib two, ← p_left_distrib b']
    rw [hdN']
    unfold N' M'
    rw [p_mul_sub, p_mul_sub, p_mul_sub, p_mul_sub, p_mul_sub]
    unfold Poly.sub
    rw [p_neg_add_distrib, p_neg_neg]
    -- Cleaner direct calc for hc1, hc2, hc3:
    have hc1 : Poly.mul two (Poly.mul (Poly.deriv a') (Poly.mul a' a')) =
               Poly.mul a' (Poly.mul two (Poly.mul a' (Poly.deriv a'))) := by
      calc Poly.mul two (Poly.mul (Poly.deriv a') (Poly.mul a' a'))
          = Poly.mul two (Poly.mul a' (Poly.mul a' (Poly.deriv a'))) := by
              rw [p_mul_comm (Poly.deriv a') (Poly.mul a' a'), p_mul_assoc]
        _ = Poly.mul a' (Poly.mul two (Poly.mul a' (Poly.deriv a'))) := by
              rw [← p_mul_assoc, p_mul_comm two a', p_mul_assoc]
    have hc2 : Poly.mul a' (Poly.mul two (Poly.mul b' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')))) =
               Poly.mul two (Poly.mul b' (Poly.mul a' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')))) := by
      rw [← p_mul_assoc a' two, p_mul_comm a' two, p_mul_assoc two a',
          ← p_mul_assoc a' b', p_mul_comm a' b', p_mul_assoc b' a']
    have hc3 : Poly.mul two (Poly.mul (Poly.deriv a') (Poly.mul (Poly.mul b' b') A)) =
               Poly.mul two (Poly.mul b' (Poly.mul b' (Poly.mul (Poly.deriv a') A))) := by
      congr 1
      rw [p_mul_assoc b' b' A, ← p_mul_assoc (Poly.deriv a') b', p_mul_comm (Poly.deriv a') b',
          p_mul_assoc b' (Poly.deriv a'), ← p_mul_assoc (Poly.deriv a') b' A,
          p_mul_comm (Poly.deriv a') b', p_mul_assoc b' (Poly.deriv a') A]
    rw [hc1, hc2, hc3]
    let P1 := Poly.mul a' (Poly.mul two (Poly.mul a' (Poly.deriv a')))
    let P2 := Poly.mul two (Poly.mul b' (Poly.mul b' (Poly.mul (Poly.deriv a') A)))
    let P3 := Poly.mul two (Poly.mul b' (Poly.mul a' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA'))))
    calc Poly.add P3 (Poly.neg P2)
        = Poly.add (Poly.add P1 (Poly.neg P1)) (Poly.add (Poly.neg P2) P3) := by
            rw [p_add_neg, p_zero_add, p_add_comm]
      _ = Poly.add (Poly.add P1 (Poly.neg P2)) (Poly.add (Poly.neg P1) P3) := by
            rw [p_add_assoc, ← p_add_assoc (Poly.neg P1), p_add_comm (Poly.neg P1) (Poly.neg P2),
                p_add_assoc (Poly.neg P2), ← p_add_assoc]
  -- Now prove the 2 parts of GoodRat A ⟨M', N', hN'0⟩
  have hAdeg := polyA_deg F m hm0
  have hhdeg := polyHalfA'_deg F m hm0
  refine ⟨?_, fun q hq => ⟨fun hqA => ?_, fun hnqA => ?_⟩⟩
  · -- Degree bound: M' = 0 ∨ deg M' ≤ deg N' + 1
    dsimp only
    by_cases hM'0 : M' = Poly.zero F
    · exact Or.inl hM'0
    · right
      by_cases hb'0 : b' = Poly.zero F
      · exfalso; apply hM'0; unfold M'; rw [hb'0, p_deriv_zero, p_zero_mul, p_zero_mul, p_zero_add, p_mul_zero, p_zero_mul, p_sub_self]
      · by_cases hbig : polyDeg a' > polyDeg b' + 2
        · have ha'0 : a' ≠ Poly.zero F := fun h => by rw [h, p_deg_zero] at hbig; omega
          have hA0 : A ≠ Poly.zero F := fun h => by have hdA : polyDeg A = 4 := hAdeg.1; rw [h, p_deg_zero] at hdA; omega
          have hdN' : polyDeg N' = 2 * polyDeg a' := by
            have h1 : polyDeg (Poly.mul a' a') = 2 * polyDeg a' := by rw [p_deg_mul ha'0 ha'0]; omega
            have h2 : polyDeg (Poly.mul (Poly.mul b' b') A) = 2 * polyDeg b' + 4 := by
              rw [p_deg_mul (fun h => (p_mul_eq_zero h).elim hb'0 hb'0) hA0, p_deg_mul hb'0 hb'0, hAdeg.1]; omega
            apply p_deg_eq_of_spec
            · show F.add ((Poly.mul a' a').coeff (2 * polyDeg a'))
                         (F.neg ((Poly.mul (Poly.mul b' b') A).coeff (2 * polyDeg a'))) ≠ F.zero
              rw [p_coeff_gt_deg (Poly.mul (Poly.mul b' b') A) (by omega), f_neg_zero, f_add_zero]
              rw [← h1]; exact p_coeff_deg_ne_zero (fun h => (p_mul_eq_zero h).elim ha'0 ha'0)
            · intro n hn
              show F.add ((Poly.mul a' a').coeff n) (F.neg ((Poly.mul (Poly.mul b' b') A).coeff n)) = F.zero
              rw [p_coeff_gt_deg (Poly.mul a' a') (by omega),
                  p_coeff_gt_deg (Poly.mul (Poly.mul b' b') A) (by omega), f_neg_zero, F.zero_add]
          have h1 := p_deg_mul_le a' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA'))
          have h1a := p_deg_add_le (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')
          have h1b := p_deg_mul_le (Poly.deriv b') A
          have h1c := p_deg_deriv_le b'
          have h1d := p_deg_mul_le b' halfA'
          have h2 := p_deg_mul_le b' (Poly.mul (Poly.deriv a') A)
          have h2a := p_deg_mul_le (Poly.deriv a') A
          have h2b := p_deg_deriv_le a'
          have h3 := p_deg_sub_le (Poly.mul a' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')))
                                  (Poly.mul b' (Poly.mul (Poly.deriv a') A))
          have hdA : polyDeg A = 4 := hAdeg.1
          have hdh : polyDeg halfA' = 3 := hhdeg.1
          have hM'deg : polyDeg M' ≤ max (polyDeg (Poly.mul a' (Poly.add (Poly.mul (Poly.deriv b') A) (Poly.mul b' halfA')))) (polyDeg (Poly.mul b' (Poly.mul (Poly.deriv a') A))) := h3
          omega
        · -- polyDeg a' ≤ polyDeg b' + 2: use hmiracle!
          by_cases ha'0 : a' = Poly.zero F
          · exfalso; apply hM'0; unfold M'; rw [ha'0, p_deriv_zero, p_zero_mul, p_zero_mul, p_mul_zero, p_sub_self]
          · have htwo0 : two ≠ Poly.zero F := fun h => f_ofNat_ne_zero F (n := 2) (by omega) (congrArg (fun r => r.coeff 0) h)
            have hL : polyDeg (Poly.mul two (Poly.mul b' M')) = polyDeg b' + polyDeg M' := by
              rw [p_deg_mul htwo0 (fun h => (p_mul_eq_zero h).elim hb'0 hM'0), p_deg_mul hb'0 hM'0, p_deg_const, Nat.zero_add]
            have hR1 := p_deg_mul_le two (Poly.mul (Poly.deriv a') N')
            have hR1a := p_deg_mul_le (Poly.deriv a') N'
            have hR1b := p_deg_deriv_le a'
            have hR2 := p_deg_mul_le a' (Poly.deriv N')
            have hR2a := p_deg_deriv_le N'
            have hR := p_deg_sub_le (Poly.mul two (Poly.mul (Poly.deriv a') N')) (Poly.mul a' (Poly.deriv N'))
            rw [p_deg_const] at hR1
            have hN'pos : 1 ≤ polyDeg N' ∨ 1 ≤ polyDeg a' := by
              by_contra h
              have hN'z : polyDeg N' = 0 := by omega
              have ha'z : polyDeg a' = 0 := by omega
              have hdN'0 : Poly.deriv N' = Poly.zero F := by rw [p_eq_const_of_deg_zero N' hN'z]; exact p_deriv_const _
              have hda'0 : Poly.deriv a' = Poly.zero F := by rw [p_eq_const_of_deg_zero a' ha'z]; exact p_deriv_const _
              rw [hdN'0, hda'0, p_zero_mul, p_mul_zero, p_mul_zero, p_sub_self] at hmiracle
              exact (p_mul_eq_zero hmiracle).elim htwo0 (fun h2 => (p_mul_eq_zero h2).elim hb'0 hM'0)
            rw [← hmiracle] at hR
            rcases hN'pos with hN1 | ha1
            · by_cases ha0 : polyDeg a' = 0
              · have hda'0 : Poly.deriv a' = Poly.zero F := by rw [p_eq_const_of_deg_zero a' ha0]; exact p_deriv_const _
                rw [hda'0, p_zero_mul, p_mul_zero] at hmiracle
                have hR' := p_deg_sub_le (Poly.zero F) (Poly.mul a' (Poly.deriv N'))
                rw [← hmiracle, p_deg_zero] at hR'; omega
              · omega
            · by_cases hN0 : polyDeg N' = 0
              · have hdN'0 : Poly.deriv N' = Poly.zero F := by rw [p_eq_const_of_deg_zero N' hN0]; exact p_deriv_const _
                rw [hdN'0, p_mul_zero] at hmiracle
                have hR' := p_deg_sub_le (Poly.mul two (Poly.mul (Poly.deriv a') N')) (Poly.zero F)
                rw [← hmiracle, p_deg_zero] at hR'; omega
              · omega
  · -- Pole bound at q | A: no pole at all!
    obtain ⟨e, N0, hN0_eq, hndN0⟩ := irred_valuation hq N' hN'0
    cases e with
    | zero =>
      rw [polyPow, p_one_mul] at hN0_eq
      exact ⟨M', N', hN'0, r_refl _, hN0_eq ▸ hndN0⟩
    | succ e' =>
      have hqN' : PolyDvd q N' := ⟨Poly.mul (polyPow q e') N0, by rw [hN0_eq, polyPow, p_mul_comm (polyPow q e') q, p_mul_assoc]⟩
      have hqa' : PolyDvd q a' := by
        have h1 : PolyDvd q (Poly.mul a' a') := by
          have : Poly.mul a' a' = Poly.add N' (Poly.mul (Poly.mul b' b') A) := by
            unfold N' Poly.sub; rw [p_add_assoc, p_neg_add, p_add_zero]
          rw [this]; exact dvd_add hqN' (dvd_mul_left _ hqA)
        exact (irred_dvd_mul hq h1).elim id id
      have hnqb' : ¬ PolyDvd q b' := fun hqb' => coprime_not_both_dvd hq hcop hqa' hqb'
      -- Show e' = 0 (since q^2 ∤ A)
      have he'0 : e' = 0 := by
        cases e' with
        | zero => rfl
        | succ e'' =>
          exfalso
          have hqqN' : PolyDvd (Poly.mul q q) N' := ⟨Poly.mul (polyPow q e'') N0, by
            rw [hN0_eq, polyPow, polyPow, p_mul_assoc (polyPow q e'') q q,
                p_mul_comm (polyPow q e'') (Poly.mul q q), p_mul_assoc]⟩
          have hqqa' : PolyDvd (Poly.mul q q) (Poly.mul a' a') := by
            obtain ⟨u, rfl⟩ := hqa'; exact ⟨Poly.mul u u, by rw [p_mul_assoc, ← p_mul_assoc u q u, p_mul_comm u q, p_mul_assoc q u u, ← p_mul_assoc]⟩
          have hqqbA : PolyDvd (Poly.mul q q) (Poly.mul (Poly.mul b' b') A) := by
            have : Poly.mul (Poly.mul b' b') A = Poly.sub (Poly.mul a' a') N' := by
              unfold N' Poly.sub; rw [p_neg_add_distrib, p_neg_neg, p_add_comm (Poly.neg (Poly.mul a' a')), ← p_add_assoc, p_add_comm (Poly.mul a' a'), p_add_assoc, p_add_neg, p_add_zero]
            rw [this]; exact dvd_sub hqqa' hqqN'
          obtain ⟨z, hz⟩ := hqqbA
          obtain ⟨A0, hA0⟩ := hqA
          have hz1 : Poly.mul (Poly.mul b' b') A0 = Poly.mul q z :=
            p_mul_left_cancel (irred_ne_zero hq) (by
              rw [← p_mul_assoc q, p_mul_comm q (Poly.mul b' b'), p_mul_assoc (Poly.mul b' b') q A0, ← hA0, hz, p_mul_assoc])
          have hqA0 : PolyDvd q A0 :=
            (irred_dvd_mul hq ⟨z, hz1⟩).resolve_left (fun h => (irred_dvd_mul hq h).elim hnqb' hnqb')
          obtain ⟨A1, rfl⟩ := hqA0
          exact polyA_bezout_squarefree F m hm1 hq ⟨A1, by change A = _; rw [hA0, ← p_mul_assoc]⟩
      subst he'0
      rw [polyPow, polyPow, p_one_mul] at hN0_eq
      have hN0_ne : N0 ≠ Poly.zero F := fun h => hN'0 (by rw [hN0_eq, h, p_mul_zero])
      have hqM' : PolyDvd q M' :=
        dvd_sub (dvd_mul_right _ hqa') (dvd_mul_left _ (dvd_mul_left _ hqA))
      obtain ⟨M0, hM0_eq⟩ := hqM'
      refine ⟨M0, N0, hN0_ne, ?_, hndN0⟩
      unfold RatF.Eq; dsimp only; rw [hM0_eq, hN0_eq, p_mul_assoc, ← p_mul_assoc q M0 N0, p_mul_comm q M0, p_mul_assoc M0 q N0, ← p_mul_assoc]
  · -- Pole bound at q ∤ A: at most a simple pole!
    obtain ⟨e, N0, hN0_eq, hndN0⟩ := irred_valuation hq N' hN'0
    cases e with
    | zero =>
      rw [polyPow, p_one_mul] at hN0_eq
      exact ⟨M', N', hN'0, r_refl _, fun h => hndN0 (hN0_eq ▸ dvd_trans ⟨q, rfl⟩ h)⟩
    | succ e' =>
      cases e' with
      | zero =>
        rw [polyPow, polyPow, p_one_mul] at hN0_eq
        refine ⟨M', N', hN'0, r_refl _, fun ⟨z, hz⟩ => ?_⟩
        have : N0 = Poly.mul q z := p_mul_left_cancel (irred_ne_zero hq) (by rw [← hN0_eq, hz, p_mul_assoc])
        exact hndN0 ⟨z, this⟩
      | succ e'' =>
        -- e = e'' + 2 ≥ 2: q^(e''+1) | N' and q^(e''+1) | deriv N', hence q^(e''+1) | 2 * b' * M'
        have hqN' : PolyDvd q N' := ⟨Poly.mul (polyPow q (e'' + 1)) N0, by
          rw [hN0_eq, polyPow, p_mul_comm (polyPow q (e'' + 1)) q, p_mul_assoc]⟩
        have hnqb' : ¬ PolyDvd q b' := by
          intro hqb'
          have h1 : PolyDvd q (Poly.mul a' a') := by
            have : Poly.mul a' a' = Poly.add N' (Poly.mul (Poly.mul b' b') A) := by
              unfold N' Poly.sub; rw [p_add_assoc, p_neg_add, p_add_zero]
            rw [this]; exact dvd_add hqN' (dvd_mul_right A (dvd_mul_right b' hqb'))
          exact coprime_not_both_dvd hq hcop ((irred_dvd_mul hq h1).elim id id) hqb'
        have hpow_N' : PolyDvd (polyPow q (e'' + 1)) N' := ⟨Poly.mul q N0, by
          rw [hN0_eq, polyPow, p_mul_assoc]⟩
        have hpow_dN' : PolyDvd (polyPow q (e'' + 1)) (Poly.deriv N') := by
          rw [hN0_eq, p_deriv_mul, p_pow_deriv]
          exact dvd_add (dvd_mul_right N0 (dvd_mul_left _ (dvd_mul_right _ (dvd_refl _))))
                        (dvd_mul_right _ ⟨q, rfl⟩)
        have hpow_2bM : PolyDvd (polyPow q (e'' + 1)) (Poly.mul two (Poly.mul b' M')) := by
          rw [hmiracle]
          exact dvd_sub (dvd_mul_left _ (dvd_mul_left _ hpow_N')) (dvd_mul_left _ hpow_dN')
        -- Cancel `two * b'` since q ∤ two and q ∤ b'
        have hpow_M' : PolyDvd (polyPow q (e'' + 1)) M' := by
          suffices ∀ k (x : Poly F), PolyDvd (polyPow q k) (Poly.mul (Poly.mul two b') x) →
              PolyDvd (polyPow q k) x from
            this (e'' + 1) M' (by rwa [p_mul_assoc])
          intro k
          induction k with
          | zero => intro x _; exact ⟨x, (p_one_mul x).symm⟩
          | succ k ih =>
            intro x ⟨z, hz⟩
            have hqx : PolyDvd q x := by
              have hq_prod : PolyDvd q (Poly.mul (Poly.mul two b') x) :=
                ⟨Poly.mul (polyPow q k) z, by rw [hz, polyPow, p_mul_comm (polyPow q k) q, p_mul_assoc]⟩
              exact (irred_dvd_mul hq hq_prod).resolve_left (fun h =>
                (irred_dvd_mul hq h).elim (irred_not_dvd_const hq (f_ofNat_ne_zero F (by omega))) hnqb')
            obtain ⟨x', rfl⟩ := hqx
            have hz' : Poly.mul (Poly.mul two b') x' = Poly.mul (polyPow q k) z :=
              p_mul_left_cancel (irred_ne_zero hq) (by
                rw [← p_mul_assoc q, p_mul_comm q (Poly.mul two b'), p_mul_assoc (Poly.mul two b') q x',
                    hz, polyPow, p_mul_comm (polyPow q k) q, p_mul_assoc])
            obtain ⟨w, hw⟩ := ih x' ⟨z, hz'⟩
            exact ⟨w, by rw [hw, polyPow, p_mul_comm (polyPow q k) q, p_mul_assoc]⟩
        obtain ⟨M0, hM0_eq⟩ := hpow_M'
        have hN0_ne : N0 ≠ Poly.zero F := fun h => hN'0 (by rw [hN0_eq, h, p_mul_zero])
        have hqN0_ne : Poly.mul q N0 ≠ Poly.zero F := fun h => (p_mul_eq_zero h).elim (irred_ne_zero hq) hN0_ne
        refine ⟨M0, Poly.mul q N0, hqN0_ne, ?_, fun ⟨z, hz⟩ => ?_⟩
        · unfold RatF.Eq; dsimp only
          rw [hM0_eq, hN0_eq, p_mul_assoc (polyPow q (e'' + 1)) M0,
              p_mul_comm (polyPow q (e'' + 1)) (Poly.mul M0 (Poly.mul q N0)),
              p_mul_assoc M0 (Poly.mul q N0), p_mul_comm (Poly.mul q N0) (polyPow q (e'' + 1)),
              ← p_mul_assoc (polyPow q (e'' + 1)) q N0]; rfl
        · have : N0 = Poly.mul q z := p_mul_left_cancel (irred_ne_zero hq) (by rw [hz, p_mul_assoc])
          exact hndN0 ⟨z, this⟩

/-! ### Section 9: `EllAlg` algebraic structure, involution `tau`, and reduction of `(deriv g * inv).f0` -/

private structure CRingEq where
  α : Type
  eqv : α → α → Prop
  refl : ∀ x, eqv x x
  symm : ∀ {x y}, eqv x y → eqv y x
  trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_congr : ∀ {x1 x2 y1 y2}, eqv x1 x2 → eqv y1 y2 → eqv (add x1 y1) (add x2 y2)
  neg_congr : ∀ {x y}, eqv x y → eqv (neg x) (neg y)
  mul_congr : ∀ {x1 x2 y1 y2}, eqv x1 x2 → eqv y1 y2 → eqv (mul x1 y1) (mul x2 y2)
  add_comm : ∀ x y, eqv (add x y) (add y x)
  add_assoc : ∀ x y z, eqv (add (add x y) z) (add x (add y z))
  zero_add : ∀ x, eqv (add zero x) x
  add_neg : ∀ x, eqv (add x (neg x)) zero
  mul_comm : ∀ x y, eqv (mul x y) (mul y x)
  mul_assoc : ∀ x y z, eqv (mul (mul x y) z) (mul x (mul y z))
  one_mul : ∀ x, eqv (mul one x) x
  left_distrib : ∀ x y z, eqv (mul x (add y z)) (add (mul x y) (mul x z))

private lemma CRingEq.right_distrib (R : CRingEq) (x y z : R.α) :
    R.eqv (R.mul (R.add x y) z) (R.add (R.mul x z) (R.mul y z)) :=
  R.trans (R.mul_comm _ _) (R.trans (R.left_distrib _ _ _) (R.add_congr (R.mul_comm _ _) (R.mul_comm _ _)))

private lemma CRingEq.add_swap (R : CRingEq) (a b c d : R.α) :
    R.eqv (R.add (R.add a b) (R.add c d)) (R.add (R.add a c) (R.add b d)) :=
  R.trans (R.add_assoc a b _)
    (R.trans (R.add_congr (R.refl a)
      (R.trans (R.symm (R.add_assoc b c d))
        (R.trans (R.add_congr (R.add_comm b c) (R.refl d)) (R.add_assoc c b d))))
      (R.symm (R.add_assoc a c _)))

private def ratCRing (F : FieldCharZero) : CRingEq where
  α := RatF F
  eqv := RatF.Eq
  refl := r_refl
  symm := r_symm
  trans := r_trans
  zero := RatF.zero F
  one := RatF.one F
  add := RatF.add
  neg := RatF.neg
  mul := RatF.mul
  add_congr := r_add_congr
  neg_congr := r_neg_congr
  mul_congr := r_mul_congr
  add_comm := r_add_comm
  add_assoc := r_add_assoc
  zero_add := r_zero_add
  add_neg := r_add_neg
  mul_comm := r_mul_comm
  mul_assoc := r_mul_assoc
  one_mul := r_one_mul
  left_distrib := r_left_distrib

private def quadCRing (R : CRingEq) (a : R.α) : CRingEq where
  α := R.α × R.α
  eqv x y := R.eqv x.1 y.1 ∧ R.eqv x.2 y.2
  refl x := ⟨R.refl x.1, R.refl x.2⟩
  symm h := ⟨R.symm h.1, R.symm h.2⟩
  trans h1 h2 := ⟨R.trans h1.1 h2.1, R.trans h1.2 h2.2⟩
  zero := (R.zero, R.zero)
  one := (R.one, R.zero)
  add x y := (R.add x.1 y.1, R.add x.2 y.2)
  neg x := (R.neg x.1, R.neg x.2)
  mul x y := (R.add (R.mul x.1 y.1) (R.mul a (R.mul x.2 y.2)),
              R.add (R.mul x.1 y.2) (R.mul x.2 y.1))
  add_congr hx hy := ⟨R.add_congr hx.1 hy.1, R.add_congr hx.2 hy.2⟩
  neg_congr hx := ⟨R.neg_congr hx.1, R.neg_congr hx.2⟩
  mul_congr hx hy :=
    ⟨R.add_congr (R.mul_congr hx.1 hy.1) (R.mul_congr (R.refl a) (R.mul_congr hx.2 hy.2)),
     R.add_congr (R.mul_congr hx.1 hy.2) (R.mul_congr hx.2 hy.1)⟩
  add_comm x y := ⟨R.add_comm _ _, R.add_comm _ _⟩
  add_assoc x y z := ⟨R.add_assoc _ _ _, R.add_assoc _ _ _⟩
  zero_add x := ⟨R.zero_add _, R.zero_add _⟩
  add_neg x := ⟨R.add_neg _, R.add_neg _⟩
  mul_comm x y :=
    ⟨R.add_congr (R.mul_comm _ _) (R.mul_congr (R.refl a) (R.mul_comm _ _)),
     R.trans (R.add_comm _ _) (R.add_congr (R.mul_comm _ _) (R.mul_comm _ _))⟩
  mul_assoc x y z := by
    constructor
    · -- (x1 y1 + a x2 y2) z1 + a (x1 y2 + x2 y1) z2 = x1 (y1 z1 + a y2 z2) + a x2 (y1 z2 + y2 z1)
      refine R.trans (R.add_congr (R.right_distrib _ _ _)
        (R.trans (R.mul_congr (R.refl a) (R.right_distrib _ _ _)) (R.left_distrib _ _ _)))
        (R.trans (R.add_swap _ _ _ _) (R.trans ?_ (R.symm (R.add_congr (R.left_distrib _ _ _)
          (R.trans (R.mul_congr (R.refl a) (R.left_distrib _ _ _)) (R.left_distrib _ _ _))))))
      refine R.add_congr (R.add_congr (R.mul_assoc _ _ _) ?_) (R.trans (R.add_comm _ _) (R.add_congr ?_ ?_))
      · exact R.trans (R.mul_congr (R.refl a) (R.mul_assoc _ _ _))
          (R.trans (R.symm (R.mul_assoc _ _ _))
            (R.trans (R.mul_congr (R.mul_comm a x.1) (R.refl _)) (R.mul_assoc _ _ _)))
      · exact R.mul_congr (R.refl a) (R.mul_assoc _ _ _)
      · exact R.trans (R.mul_assoc a _ _) (R.mul_congr (R.refl a) (R.mul_assoc _ _ _))
    · -- (x1 y1 + a x2 y2) z2 + (x1 y2 + x2 y1) z1 = x1 (y1 z2 + y2 z1) + x2 (y1 z1 + a y2 z2)
      refine R.trans (R.add_congr (R.right_distrib _ _ _) (R.right_distrib _ _ _))
        (R.trans (R.add_swap _ _ _ _) (R.trans ?_ (R.symm (R.add_congr (R.left_distrib _ _ _) (R.left_distrib _ _ _)))))
      refine R.add_congr (R.add_congr (R.mul_assoc _ _ _) (R.mul_assoc _ _ _))
        (R.trans (R.add_comm _ _) (R.add_congr (R.mul_assoc _ _ _) ?_))
      exact R.trans (R.mul_assoc a _ _)
        (R.trans (R.mul_congr (R.refl a) (R.mul_assoc _ _ _))
          (R.trans (R.symm (R.mul_assoc a x.2 _))
            (R.trans (R.mul_congr (R.mul_comm a x.2) (R.refl _)) (R.mul_assoc x.2 a _))))
  one_mul x := by
    have h0mul : ∀ u, R.eqv (R.mul R.zero u) R.zero := fun u => by
      have h1 := R.right_distrib R.zero R.zero u
      have h2 := R.trans (R.symm (R.mul_congr (R.zero_add R.zero) (R.refl u))) h1
      have h3 := R.add_congr h2 (R.refl (R.neg (R.mul R.zero u)))
      exact R.symm (R.trans (R.symm (R.add_neg _)) (R.trans h3
        (R.trans (R.add_assoc _ _ _) (R.trans (R.add_congr (R.refl _) (R.add_neg _))
          (R.trans (R.add_comm _ R.zero) (R.zero_add _))))))
    have hmul0 : ∀ u, R.eqv (R.mul u R.zero) R.zero := fun u => R.trans (R.mul_comm _ _) (h0mul u)
    constructor
    · exact R.trans (R.add_congr (R.one_mul _) (R.trans (R.mul_congr (R.refl a) (h0mul _)) (hmul0 _)))
        (R.trans (R.add_comm _ R.zero) (R.zero_add _))
    · exact R.trans (R.add_congr (R.one_mul _) (h0mul _))
        (R.trans (R.add_comm _ R.zero) (R.zero_add _))
  left_distrib x y z :=
    ⟨R.trans (R.add_congr (R.left_distrib _ _ _)
      (R.trans (R.mul_congr (R.refl a) (R.left_distrib _ _ _)) (R.left_distrib _ _ _)))
      (R.add_swap _ _ _ _),
     R.trans (R.add_congr (R.left_distrib _ _ _) (R.left_distrib _ _ _)) (R.add_swap _ _ _ _)⟩

private def ellQuadCRing (F : FieldCharZero) (m : F.α) : CRingEq :=
  quadCRing (quadCRing (ratCRing F) (RatF.ofPoly (polyOneSubS2 F)))
            (RatF.ofPoly (polyOneSubMS2 F m), RatF.zero F)

private def ellToQ {F : FieldCharZero} {m : F.α} (x : EllAlg F m) : (ellQuadCRing F m).α :=
  ((x.f0, x.f1), (x.f2, x.f3))

private lemma ell_eq_iff_q {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) :
    EllAlg.Eq x y ↔ (ellQuadCRing F m).eqv (ellToQ x) (ellToQ y) := by
  unfold EllAlg.Eq ellToQ ellQuadCRing quadCRing ratCRing; dsimp only; exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩⟩

private lemma ell_add_toQ {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) :
    (ellQuadCRing F m).eqv (ellToQ (EllAlg.add x y)) ((ellQuadCRing F m).add (ellToQ x) (ellToQ y)) :=
  ⟨⟨r_refl _, r_refl _⟩, ⟨r_refl _, r_refl _⟩⟩

private lemma ell_mul_toQ {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) :
    (ellQuadCRing F m).eqv (ellToQ (EllAlg.mul x y)) ((ellQuadCRing F m).mul (ellToQ x) (ellToQ y)) := by
  unfold ellToQ EllAlg.mul ellQuadCRing quadCRing ratCRing; dsimp only
  let P := RatF.ofPoly (polyOneSubS2 F)
  let Q := RatF.ofPoly (polyOneSubMS2 F m)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- f0
    refine r_add_congr (r_refl _) (r_symm (r_trans
      (r_add_congr (r_refl _) (r_trans (r_mul_congr (r_refl _) (r_zero_mul _)) (r_mul_zero _)))
      (r_trans (r_add_zero _) (r_trans (r_left_distrib Q _ _) (r_add_congr (r_refl _)
        (r_trans (r_symm (r_mul_assoc Q P _)) (r_mul_congr (r_mul_comm Q P) (r_refl _))))))))
  · -- f1
    refine r_add_congr (r_refl _) (r_symm (r_trans (r_add_congr (r_refl _) (r_zero_mul _)) (r_add_zero _)))
  · -- f2
    refine r_symm (r_trans (r_add_assoc _ _ _) ?_)
    refine r_trans (r_add_congr (r_refl _)
      (r_trans (r_symm (r_add_assoc _ _ _))
        (r_trans (r_add_congr (r_add_comm _ _) (r_refl _)) (r_add_assoc _ _ _)))) ?_
    exact r_trans (r_symm (r_add_assoc _ _ _)) (r_add_congr (r_refl _) (r_symm (r_left_distrib P _ _)))
  · -- f3
    exact (ratCRing F).trans ((ratCRing F).add_swap _ _ _ _) (r_add_congr (r_refl _) (r_add_comm _ _))

private lemma ell_refl {F : FieldCharZero} {m : F.α} (x : EllAlg F m) : EllAlg.Eq x x :=
  ⟨r_refl _, r_refl _, r_refl _, r_refl _⟩

private lemma ell_symm {F : FieldCharZero} {m : F.α} {x y : EllAlg F m} (h : EllAlg.Eq x y) :
    EllAlg.Eq y x := ⟨r_symm h.1, r_symm h.2.1, r_symm h.2.2.1, r_symm h.2.2.2⟩

private lemma ell_trans {F : FieldCharZero} {m : F.α} {x y z : EllAlg F m}
    (h1 : EllAlg.Eq x y) (h2 : EllAlg.Eq y z) : EllAlg.Eq x z :=
  ⟨r_trans h1.1 h2.1, r_trans h1.2.1 h2.2.1, r_trans h1.2.2.1 h2.2.2.1, r_trans h1.2.2.2 h2.2.2.2⟩

private lemma ell_add_congr {F : FieldCharZero} {m : F.α} {x1 x2 y1 y2 : EllAlg F m}
    (hx : EllAlg.Eq x1 x2) (hy : EllAlg.Eq y1 y2) :
    EllAlg.Eq (EllAlg.add x1 y1) (EllAlg.add x2 y2) :=
  ⟨r_add_congr hx.1 hy.1, r_add_congr hx.2.1 hy.2.1, r_add_congr hx.2.2.1 hy.2.2.1, r_add_congr hx.2.2.2 hy.2.2.2⟩

private lemma ell_mul_congr {F : FieldCharZero} {m : F.α} {x1 x2 y1 y2 : EllAlg F m}
    (hx : EllAlg.Eq x1 x2) (hy : EllAlg.Eq y1 y2) :
    EllAlg.Eq (EllAlg.mul x1 y1) (EllAlg.mul x2 y2) := by
  rw [ell_eq_iff_q] at hx hy ⊢
  exact (ellQuadCRing F m).trans (ell_mul_toQ _ _)
    ((ellQuadCRing F m).trans ((ellQuadCRing F m).mul_congr hx hy) ((ellQuadCRing F m).symm (ell_mul_toQ _ _)))

private lemma ell_deriv_congr {F : FieldCharZero} {m : F.α} {x y : EllAlg F m}
    (h : EllAlg.Eq x y) : EllAlg.Eq (EllAlg.deriv x) (EllAlg.deriv y) := by
  unfold EllAlg.deriv; dsimp only
  exact ⟨r_add_congr (r_mul_congr (r_deriv_congr h.2.2.2) (r_refl _)) (r_mul_congr h.2.2.2 (r_refl _)),
         r_sub_congr (r_mul_congr (r_deriv_congr h.2.2.1) (r_refl _)) (r_mul_congr (r_refl _) (r_mul_congr (r_refl _) h.2.2.1)),
         r_sub_congr (r_mul_congr (r_deriv_congr h.2.1) (r_refl _)) (r_mul_congr (r_refl _) h.2.1),
         r_deriv_congr h.1⟩

private lemma ell_mul_comm {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) :
    EllAlg.Eq (EllAlg.mul x y) (EllAlg.mul y x) := by
  rw [ell_eq_iff_q]
  exact (ellQuadCRing F m).trans (ell_mul_toQ _ _)
    ((ellQuadCRing F m).trans ((ellQuadCRing F m).mul_comm _ _) ((ellQuadCRing F m).symm (ell_mul_toQ _ _)))

private lemma ell_mul_assoc {F : FieldCharZero} {m : F.α} (x y z : EllAlg F m) :
    EllAlg.Eq (EllAlg.mul (EllAlg.mul x y) z) (EllAlg.mul x (EllAlg.mul y z)) := by
  rw [ell_eq_iff_q]
  let R := ellQuadCRing F m
  exact R.trans (ell_mul_toQ _ _)
    (R.trans (R.mul_congr (ell_mul_toQ _ _) (R.refl _))
      (R.trans (R.mul_assoc _ _ _)
        (R.trans (R.mul_congr (R.refl _) (R.symm (ell_mul_toQ _ _))) (R.symm (ell_mul_toQ _ _)))))

private lemma ell_one_mul {F : FieldCharZero} {m : F.α} (x : EllAlg F m) :
    EllAlg.Eq (EllAlg.mul (EllAlg.one F m) x) x := by
  rw [ell_eq_iff_q]
  exact (ellQuadCRing F m).trans (ell_mul_toQ _ _) ((ellQuadCRing F m).one_mul _)

private lemma ell_mul_one {F : FieldCharZero} {m : F.α} (x : EllAlg F m) :
    EllAlg.Eq (EllAlg.mul x (EllAlg.one F m)) x :=
  ell_trans (ell_mul_comm _ _) (ell_one_mul x)

private lemma ell_left_distrib {F : FieldCharZero} {m : F.α} (x y z : EllAlg F m) :
    EllAlg.Eq (EllAlg.mul x (EllAlg.add y z)) (EllAlg.add (EllAlg.mul x y) (EllAlg.mul x z)) := by
  rw [ell_eq_iff_q]
  let R := ellQuadCRing F m
  exact R.trans (ell_mul_toQ _ _)
    (R.trans (R.mul_congr (R.refl _) (ell_add_toQ _ _))
      (R.trans (R.left_distrib _ _ _)
        (R.trans (R.add_congr (R.symm (ell_mul_toQ _ _)) (R.symm (ell_mul_toQ _ _)))
          (R.symm (ell_add_toQ _ _)))))

private lemma ell_right_distrib {F : FieldCharZero} {m : F.α} (x y z : EllAlg F m) :
    EllAlg.Eq (EllAlg.mul (EllAlg.add x y) z) (EllAlg.add (EllAlg.mul x z) (EllAlg.mul y z)) :=
  ell_trans (ell_mul_comm _ _) (ell_trans (ell_left_distrib _ _ _) (ell_add_congr (ell_mul_comm _ _) (ell_mul_comm _ _)))

private lemma ell_add_assoc {F : FieldCharZero} {m : F.α} (x y z : EllAlg F m) :
    EllAlg.Eq (EllAlg.add (EllAlg.add x y) z) (EllAlg.add x (EllAlg.add y z)) :=
  ⟨r_add_assoc _ _ _, r_add_assoc _ _ _, r_add_assoc _ _ _, r_add_assoc _ _ _⟩

private lemma ell_add_comm {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) :
    EllAlg.Eq (EllAlg.add x y) (EllAlg.add y x) :=
  ⟨r_add_comm _ _, r_add_comm _ _, r_add_comm _ _, r_add_comm _ _⟩

private lemma r_neg_add_distrib {F : FieldCharZero} (a b : RatF F) :
    RatF.Eq (RatF.neg (RatF.add a b)) (RatF.add (RatF.neg a) (RatF.neg b)) := by
  unfold RatF.Eq RatF.neg RatF.add; dsimp only; rw [p_neg_add_distrib, p_neg_mul, p_neg_mul]

private lemma ell_deriv_add {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) :
    EllAlg.Eq (EllAlg.deriv (EllAlg.add x y)) (EllAlg.add (EllAlg.deriv x) (EllAlg.deriv y)) := by
  unfold EllAlg.deriv EllAlg.add; dsimp only
  refine ⟨?_, ?_, ?_, r_deriv_add _ _⟩
  · exact r_trans (r_add_congr (r_trans (r_mul_congr (r_deriv_add _ _) (r_refl _)) (r_right_distrib _ _ _)) (r_right_distrib _ _ _))
      ((ratCRing F).add_swap _ _ _ _)
  · refine r_trans (r_sub_congr (r_trans (r_mul_congr (r_deriv_add _ _) (r_refl _)) (r_right_distrib _ _ _))
      (r_trans (r_mul_congr (r_refl _) (r_left_distrib _ _ _)) (r_left_distrib _ _ _))) ?_
    unfold RatF.sub
    exact r_trans (r_add_congr (r_refl _) (r_neg_add_distrib _ _))
      ((ratCRing F).add_swap _ _ _ _)
  · refine r_trans (r_sub_congr (r_trans (r_mul_congr (r_deriv_add _ _) (r_refl _)) (r_right_distrib _ _ _))
      (r_left_distrib _ _ _)) ?_
    unfold RatF.sub
    exact r_trans (r_add_congr (r_refl _) (r_neg_add_distrib _ _))
      ((ratCRing F).add_swap _ _ _ _)

private def ellCD (F : FieldCharZero) (m : F.α) : EllAlg F m :=
  ⟨RatF.zero F, RatF.zero F, RatF.zero F, RatF.one F⟩

private def ellScalar {F : FieldCharZero} {m : F.α} (r : RatF F) : EllAlg F m :=
  ⟨r, RatF.zero F, RatF.zero F, RatF.zero F⟩

private lemma ell_deriv_mul_scalar {F : FieldCharZero} {m : F.α} (r : RatF F) (x : EllAlg F m) :
    EllAlg.Eq (EllAlg.deriv (EllAlg.mul (ellScalar r) x))
              (EllAlg.add (EllAlg.mul (EllAlg.deriv (ellScalar r)) x)
                          (EllAlg.mul (ellScalar r) (EllAlg.deriv x))) := by
  have hsc : ∀ (u : RatF F) (y : EllAlg F m),
      EllAlg.Eq (EllAlg.mul (ellScalar u) y) ⟨RatF.mul u y.f0, RatF.mul u y.f1, RatF.mul u y.f2, RatF.mul u y.f3⟩ := by
    intro u y
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    unfold EllAlg.mul ellScalar; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact r_trans (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))
        (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulL _ _ hz0)) (r_add_zero _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulL _ _ hz0)) (r_add_zero _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulL _ _ hz0)) (r_add_zero _))
        (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))) (r_add_zero _)
  have hdsc : EllAlg.Eq (EllAlg.deriv (ellScalar (m := m) r)) ⟨RatF.zero F, RatF.zero F, RatF.zero F, RatF.deriv r⟩ := by
    unfold EllAlg.deriv ellScalar; dsimp only
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzd : RatF.Eq (RatF.deriv (RatF.zero F)) (RatF.zero F) :=
      r_trans (r_ofPoly_deriv _) (by unfold RatF.zero; rw [r_ofPoly_eq_iff]; exact p_deriv_zero)
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzneg : ∀ a : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.neg a) (RatF.zero F) :=
      fun a ha => r_trans (r_neg_congr ha) (by unfold RatF.Eq RatF.neg RatF.zero RatF.ofPoly; dsimp only; rw [p_neg_zero])
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    exact ⟨hzadd _ _ (hzmulL _ _ hzd) (hzmulL _ _ hz0),
           hzadd _ _ (hzmulL _ _ hzd) (hzneg _ (hzmulR _ _ (hzmulR _ _ hz0))),
           hzadd _ _ (hzmulL _ _ hzd) (hzneg _ (hzmulR _ _ hz0)),
           r_refl _⟩
  refine ell_trans (ell_deriv_congr (hsc r x)) ?_
  refine ell_trans ?_ (ell_symm (ell_add_congr (ell_mul_congr hdsc (ell_refl x)) (hsc r (EllAlg.deriv x))))
  unfold EllAlg.deriv EllAlg.mul EllAlg.add; dsimp only
  let s := RatF.varS F; let P := RatF.ofPoly (polyOneSubS2 F); let Q := RatF.ofPoly (polyOneSubMS2 F m)
  let A := RatF.mul P Q
  let halfA' := RatF.neg (RatF.mul s (RatF.ofPoly (Poly.sub (Poly.const F (F.add F.one m))
    (Poly.mul (Poly.const F (F.add m m)) (Poly.mul (Poly.varS F) (Poly.varS F))))))
  have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
  have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
      RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
  have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
    fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
  have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
    fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- f0: (r x3)' A + r x3 halfA' = A (r' x3) + r (x3' A + x3 halfA')
    have hR1 : RatF.Eq (RatF.add (RatF.add (RatF.mul (RatF.zero F) x.f0) (RatF.mul P (RatF.mul (RatF.zero F) x.f1)))
                        (RatF.add (RatF.mul Q (RatF.mul (RatF.zero F) x.f2)) (RatF.mul A (RatF.mul (RatF.deriv r) x.f3))))
                       (RatF.mul A (RatF.mul (RatF.deriv r) x.f3)) :=
      r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0)))
        (r_trans (r_add_congr (hzmulR _ _ (hzmulL _ _ hz0)) (r_refl _)) (r_zero_add _))) (r_zero_add _)
    refine r_trans (r_add_congr (r_trans (r_mul_congr (r_deriv_mul r x.f3) (r_refl A)) (r_right_distrib _ _ _)) (r_refl _)) ?_
    refine r_trans (r_add_assoc _ _ _) (r_symm (r_trans (r_add_congr hR1 (r_left_distrib _ _ _)) ?_))
    exact r_add_congr (r_mul_comm _ _) (r_add_congr (r_symm (r_mul_assoc _ _ _)) (r_symm (r_mul_assoc _ _ _)))
  · -- f1: (r x2)' Q - m s (r x2) = Q (r' x2) + r (x2' Q - m s x2)
    have hR1 : RatF.Eq (RatF.add (RatF.add (RatF.mul (RatF.zero F) x.f1) (RatF.mul (RatF.zero F) x.f0))
                        (RatF.mul Q (RatF.add (RatF.mul (RatF.zero F) x.f3) (RatF.mul (RatF.deriv r) x.f2))))
                       (RatF.mul Q (RatF.mul (RatF.deriv r) x.f2)) :=
      r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_mul_congr (r_refl Q) (r_trans (r_add_congr (hzmulL _ _ hz0) (r_refl _)) (r_zero_add _)))) (r_zero_add _)
    unfold RatF.sub
    refine r_trans (r_add_congr (r_trans (r_mul_congr (r_deriv_mul r x.f2) (r_refl Q)) (r_right_distrib _ _ _)) (r_refl _)) ?_
    refine r_trans (r_add_assoc _ _ _) (r_symm (r_trans (r_add_congr hR1 (r_left_distrib _ _ _)) ?_))
    refine r_add_congr (r_mul_comm _ _) (r_add_congr (r_symm (r_mul_assoc _ _ _)) ?_)
    refine r_trans (r_mul_neg _ _) (r_neg_congr ?_)
    exact r_trans (r_symm (r_mul_assoc _ _ _))
      (r_trans (r_mul_congr (r_mul_comm r (RatF.const F m)) (r_refl _))
        (r_trans (r_mul_assoc _ _ _) (r_mul_congr (r_refl _)
          (r_trans (r_symm (r_mul_assoc _ _ _)) (r_trans (r_mul_congr (r_mul_comm r s) (r_refl _)) (r_mul_assoc _ _ _))))))
  · -- f2: (r x1)' P - s (r x1) = P (r' x1) + r (x1' P - s x1)
    have hR1 : RatF.Eq (RatF.add (RatF.add (RatF.mul (RatF.zero F) x.f2) (RatF.mul (RatF.zero F) x.f0))
                        (RatF.mul P (RatF.add (RatF.mul (RatF.zero F) x.f3) (RatF.mul (RatF.deriv r) x.f1))))
                       (RatF.mul P (RatF.mul (RatF.deriv r) x.f1)) :=
      r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_mul_congr (r_refl P) (r_trans (r_add_congr (hzmulL _ _ hz0) (r_refl _)) (r_zero_add _)))) (r_zero_add _)
    unfold RatF.sub
    refine r_trans (r_add_congr (r_trans (r_mul_congr (r_deriv_mul r x.f1) (r_refl P)) (r_right_distrib _ _ _)) (r_refl _)) ?_
    refine r_trans (r_add_assoc _ _ _) (r_symm (r_trans (r_add_congr hR1 (r_left_distrib _ _ _)) ?_))
    refine r_add_congr (r_mul_comm _ _) (r_add_congr (r_symm (r_mul_assoc _ _ _)) ?_)
    exact r_trans (r_mul_neg _ _) (r_neg_congr (r_trans (r_symm (r_mul_assoc _ _ _))
      (r_trans (r_mul_congr (r_mul_comm r s) (r_refl _)) (r_mul_assoc _ _ _))))
  · -- f3: (r x0)' = r' x0 + r x0'
    have hR1 : RatF.Eq (RatF.add (RatF.add (RatF.mul (RatF.zero F) x.f3) (RatF.mul (RatF.deriv r) x.f0))
                        (RatF.add (RatF.mul (RatF.zero F) x.f2) (RatF.mul (RatF.zero F) x.f1)))
                       (RatF.mul (RatF.deriv r) x.f0) :=
      r_trans (r_add_congr (r_trans (r_add_congr (hzmulL _ _ hz0) (r_refl _)) (r_zero_add _))
        (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))) (r_add_zero _)
    exact r_trans (r_deriv_mul r x.f0) (r_symm (r_add_congr hR1 (r_refl _)))

private lemma ell_deriv_mul_cn {F : FieldCharZero} {m : F.α} (y : EllAlg F m) :
    EllAlg.Eq (EllAlg.deriv (EllAlg.mul (EllAlg.cn F m) y))
              (EllAlg.add (EllAlg.mul (EllAlg.deriv (EllAlg.cn F m)) y)
                          (EllAlg.mul (EllAlg.cn F m) (EllAlg.deriv y))) := by
  let s := RatF.varS F; let P := RatF.ofPoly (polyOneSubS2 F); let Q := RatF.ofPoly (polyOneSubMS2 F m)
  let A := RatF.mul P Q
  let halfA' := RatF.neg (RatF.mul s (RatF.ofPoly (Poly.sub (Poly.const F (F.add F.one m))
    (Poly.mul (Poly.const F (F.add m m)) (Poly.mul (Poly.varS F) (Poly.varS F))))))
  have hcn_mul : ∀ z : EllAlg F m,
      EllAlg.Eq (EllAlg.mul (EllAlg.cn F m) z) ⟨RatF.mul P z.f1, z.f0, RatF.mul P z.f3, z.f2⟩ := by
    intro z
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    unfold EllAlg.mul EllAlg.cn; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact r_trans (r_add_congr (r_trans (r_add_congr (hzmulL _ _ hz0) (r_mul_congr (r_refl _) (r_one_mul _))) (r_zero_add _))
        (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (r_trans (r_add_congr (hzmulL _ _ hz0) (r_one_mul _)) (r_zero_add _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_mul_congr (r_refl _) (r_trans (r_add_congr (r_one_mul _) (hzmulL _ _ hz0)) (r_add_zero _)))) (r_zero_add _)
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_trans (r_add_congr (r_one_mul _) (hzmulL _ _ hz0)) (r_add_zero _))) (r_zero_add _)
  have hdcn : EllAlg.Eq (EllAlg.deriv (EllAlg.cn F m)) ⟨RatF.zero F, RatF.zero F, RatF.neg s, RatF.zero F⟩ := by
    have h1 := (ell_part1 F m).2.2.2.1
    refine ell_trans h1 ?_
    unfold EllAlg.neg EllAlg.mul EllAlg.sn EllAlg.dn; dsimp only
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzneg : ∀ a : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.neg a) (RatF.zero F) :=
      fun a ha => r_trans (r_neg_congr ha) (by unfold RatF.Eq RatF.neg RatF.zero RatF.ofPoly; dsimp only; rw [p_neg_zero])
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    exact ⟨hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0))) (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))),
           hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))),
           r_neg_congr (r_trans (r_add_congr (r_trans (r_add_congr (r_mul_one _) (hzmulL _ _ hz0)) (r_add_zero _))
             (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)),
           hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))⟩
  have hsd_mul : EllAlg.Eq (EllAlg.mul ⟨RatF.zero F, RatF.zero F, RatF.neg s, RatF.zero F⟩ y)
      ⟨RatF.mul Q (RatF.mul (RatF.neg s) y.f2), RatF.mul Q (RatF.mul (RatF.neg s) y.f3),
       RatF.mul (RatF.neg s) y.f0, RatF.mul (RatF.neg s) y.f1⟩ := by
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    unfold EllAlg.mul; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0)))
        (r_trans (r_add_congr (r_refl _) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))) (r_zero_add _)
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_mul_congr (r_refl Q) (r_trans (r_add_congr (r_refl _) (hzmulL _ _ hz0)) (r_add_zero _)))) (r_zero_add _)
    · exact r_trans (r_add_congr (r_trans (r_add_congr (hzmulL _ _ hz0) (r_refl _)) (r_zero_add _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_trans (r_add_congr (hzmulL _ _ hz0) (r_refl _)) (r_zero_add _))) (r_zero_add _)
  refine ell_trans (ell_deriv_congr (hcn_mul y)) ?_
  refine ell_trans ?_ (ell_symm (ell_add_congr (ell_trans (ell_mul_congr hdcn (ell_refl y)) hsd_mul) (hcn_mul (EllAlg.deriv y))))
  unfold EllAlg.deriv EllAlg.add; dsimp only
  -- Need 4 RatF identities!
  have hdP : RatF.Eq (RatF.deriv P) (RatF.neg (RatF.add s s)) := by
    refine r_trans (r_ofPoly_deriv _) (r_trans ?_ (r_symm (r_trans (r_neg_congr (r_ofPoly_add _ _)) (r_ofPoly_neg _))))
    rw [r_ofPoly_eq_iff]; unfold polyOneSubS2
    rw [p_deriv_sub, Poly.one, p_deriv_const, p_deriv_mul, p_deriv_varS, p_one_mul, p_mul_one]
    unfold Poly.sub; rw [p_zero_add]
  have hhalf_eq : RatF.Eq halfA' (RatF.add (RatF.neg (RatF.mul Q s)) (RatF.neg (RatF.mul P (RatF.mul (RatF.const F m) s)))) := by
    have hpoly : polyHalfA' F m =
        Poly.add (Poly.neg (Poly.mul (polyOneSubMS2 F m) (Poly.varS F)))
                 (Poly.neg (Poly.mul (polyOneSubS2 F) (Poly.mul (Poly.const F m) (Poly.varS F)))) := by
      unfold polyHalfA' polyOneSubS2 polyOneSubMS2
      rw [← p_neg_add_distrib]; congr 1
      rw [p_mul_sub, p_sub_mul, p_sub_mul, p_one_mul, p_one_mul,
          ← p_const_add, p_left_distrib, p_mul_comm (Poly.varS F) (Poly.const F F.one), p_const_one_mul,
          p_mul_comm (Poly.varS F) (Poly.const F m), ← p_const_add, p_right_distrib, p_left_distrib]
      unfold Poly.sub
      rw [p_neg_add_distrib]
      have h1 : Poly.mul (Poly.varS F) (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))) =
                Poly.mul (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))) (Poly.varS F) := by
        rw [p_mul_comm (Poly.varS F)]
      have h2 : Poly.mul (Poly.mul (Poly.varS F) (Poly.varS F)) (Poly.mul (Poly.const F m) (Poly.varS F)) =
                Poly.mul (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))) (Poly.varS F) := by
        rw [← p_mul_assoc, p_mul_comm (Poly.mul (Poly.varS F) (Poly.varS F)) (Poly.const F m)]
      rw [h1, h2]
      have hsw : ∀ a b c : Poly F, Poly.add (Poly.add a b) (Poly.add c c) = Poly.add (Poly.add a c) (Poly.add b c) := by
        intro a b c; rw [p_add_assoc, ← p_add_assoc b, p_add_comm b c, p_add_assoc c, ← p_add_assoc, p_add_comm b c]
      rw [hsw]
    have hL : RatF.Eq halfA' (RatF.ofPoly (polyHalfA' F m)) :=
      r_trans (r_neg_congr (r_ofPoly_mul _ _)) (r_ofPoly_neg _)
    refine r_trans hL (r_trans (by rw [hpoly]; exact r_refl _) (r_symm ?_))
    exact r_trans (r_add_congr (r_trans (r_neg_congr (r_ofPoly_mul _ _)) (r_ofPoly_neg _))
      (r_trans (r_neg_congr (r_trans (r_mul_congr (r_refl _) (r_ofPoly_mul _ _)) (r_ofPoly_mul _ _))) (r_ofPoly_neg _)))
      (r_ofPoly_add _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- f0: y2' A + y2 halfA' = Q (-s y2) + P (y2' Q - m s y2)
    unfold RatF.sub
    refine r_symm (r_trans (r_add_congr (r_refl _) (r_left_distrib P _ _)) ?_)
    refine r_trans (r_add_comm _ _) (r_trans (r_add_assoc _ _ _) ?_)
    refine r_add_congr (r_trans (r_symm (r_mul_assoc _ _ _)) (r_trans (r_mul_congr (r_mul_comm P _) (r_refl Q)) (r_mul_assoc _ _ _))) ?_
    refine r_trans (r_add_comm _ _) (r_symm (r_trans (r_mul_congr (r_refl y.f2) hhalf_eq) (r_trans (r_left_distrib _ _ _) ?_)))
    refine r_add_congr ?_ ?_
    · exact r_trans (r_mul_neg _ _) (r_symm (r_trans (r_mul_congr (r_refl Q) (r_neg_mul _ _))
        (r_trans (r_mul_neg _ _) (r_neg_congr (r_trans (r_symm (r_mul_assoc Q s y.f2)) (r_mul_comm _ y.f2))))))
    · exact r_trans (r_mul_neg _ _) (r_symm (r_trans (r_mul_neg P _) (r_neg_congr
        (r_trans (r_mul_congr (r_refl P) (r_symm (r_mul_assoc (RatF.const F m) s y.f2)))
          (r_trans (r_symm (r_mul_assoc P _ y.f2)) (r_mul_comm _ y.f2))))))
  · -- f1: (P y3)' Q - m s (P y3) = Q (-s y3) + (y3' A + y3 halfA')
    unfold RatF.sub
    refine r_trans (r_add_congr (r_trans (r_mul_congr (r_deriv_mul P y.f3) (r_refl Q)) (r_right_distrib _ _ _)) (r_refl _)) ?_
    refine r_trans (r_add_congr (r_add_comm _ _) (r_refl _)) (r_trans (r_add_assoc _ _ _) ?_)
    refine r_symm (r_trans (r_add_comm _ _) (r_trans (r_add_assoc _ _ _) (r_symm ?_)))
    refine r_add_congr (r_trans (r_mul_congr (r_mul_comm P _) (r_refl Q)) (r_mul_assoc _ P Q)) ?_
    -- Show (P' y3) Q + -(m s (P y3)) = y3 halfA' + Q (-s y3)
    have hP' : RatF.Eq (RatF.mul (RatF.mul (RatF.deriv P) y.f3) Q)
                       (RatF.add (RatF.neg (RatF.mul Q (RatF.mul s y.f3))) (RatF.neg (RatF.mul Q (RatF.mul s y.f3)))) := by
      refine r_trans (r_mul_congr (r_mul_congr hdP (r_refl _)) (r_refl _)) ?_
      refine r_trans (r_mul_congr (r_neg_mul _ _) (r_refl _)) (r_trans (r_neg_mul _ _) ?_)
      refine r_trans (r_neg_congr (r_trans (r_mul_congr (r_right_distrib s s y.f3) (r_refl Q)) (r_right_distrib _ _ _))) ?_
      have hnegadd : ∀ a b : RatF F, RatF.Eq (RatF.neg (RatF.add a b)) (RatF.add (RatF.neg a) (RatF.neg b)) := by
        intro a b; unfold RatF.Eq RatF.neg RatF.add; dsimp only; rw [p_neg_add_distrib, p_neg_mul, p_neg_mul]
      exact r_trans (hnegadd _ _) (r_add_congr (r_neg_congr (r_mul_comm _ Q)) (r_neg_congr (r_mul_comm _ Q)))
    refine r_trans (r_add_congr hP' (r_refl _)) (r_trans (r_add_assoc _ _ _) ?_)
    refine r_symm (r_trans (r_add_congr (r_trans (r_mul_congr (r_refl y.f3) hhalf_eq) (r_left_distrib _ _ _)) (r_refl _)) ?_)
    refine r_trans (r_add_assoc _ _ _) (r_add_congr ?_ (r_trans (r_add_comm _ _) (r_add_congr ?_ ?_)))
    · exact r_trans (r_mul_neg _ _) (r_neg_congr (r_trans (r_mul_comm y.f3 _) (r_mul_assoc Q s y.f3)))
    · exact r_trans (r_mul_congr (r_refl Q) (r_neg_mul s y.f3)) (r_mul_neg _ _)
    · refine r_trans (r_mul_neg _ _) (r_neg_congr ?_)
      refine r_trans (r_mul_comm y.f3 _) (r_trans (r_mul_assoc P (RatF.mul (RatF.const F m) s) y.f3) ?_)
      refine r_trans (r_mul_comm P _) (r_trans (r_mul_assoc (RatF.mul (RatF.const F m) s) y.f3 P) ?_)
      refine r_trans (r_mul_assoc (RatF.const F m) s (RatF.mul y.f3 P)) ?_
      exact r_mul_congr (r_refl _) (r_mul_congr (r_refl s) (r_mul_comm y.f3 P))
  · -- f2: y0' P - s y0 = (-s y0) + P y0'
    unfold RatF.sub
    exact r_trans (r_add_comm _ _) (r_add_congr (r_symm (r_neg_mul s y.f0)) (r_mul_comm _ P))
  · -- f3: (P y1)' = (-s y1) + (y1' P - s y1)
    unfold RatF.sub
    refine r_trans (r_deriv_mul P y.f1) (r_trans (r_add_congr (r_mul_congr hdP (r_refl _)) (r_refl _)) ?_)
    refine r_trans (r_add_congr (r_trans (r_neg_mul _ _) (r_trans (r_neg_congr (r_right_distrib s s y.f1))
      (r_neg_add_distrib _ _))) (r_refl _)) ?_
    refine r_trans (r_add_assoc _ _ _) (r_add_congr (r_symm (r_neg_mul s y.f1)) (r_trans (r_add_comm _ _) (r_add_congr (r_mul_comm P _) (r_refl _))))

private lemma ell_deriv_mul_dn {F : FieldCharZero} {m : F.α} (y : EllAlg F m) :
    EllAlg.Eq (EllAlg.deriv (EllAlg.mul (EllAlg.dn F m) y))
              (EllAlg.add (EllAlg.mul (EllAlg.deriv (EllAlg.dn F m)) y)
                          (EllAlg.mul (EllAlg.dn F m) (EllAlg.deriv y))) := by
  let s := RatF.varS F; let P := RatF.ofPoly (polyOneSubS2 F); let Q := RatF.ofPoly (polyOneSubMS2 F m)
  let A := RatF.mul P Q
  let halfA' := RatF.neg (RatF.mul s (RatF.ofPoly (Poly.sub (Poly.const F (F.add F.one m))
    (Poly.mul (Poly.const F (F.add m m)) (Poly.mul (Poly.varS F) (Poly.varS F))))))
  have hdn_mul : ∀ z : EllAlg F m,
      EllAlg.Eq (EllAlg.mul (EllAlg.dn F m) z) ⟨RatF.mul Q z.f2, RatF.mul Q z.f3, z.f0, z.f1⟩ := by
    intro z
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    unfold EllAlg.mul EllAlg.dn; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0)))
        (r_trans (r_add_congr (r_mul_congr (r_refl Q) (r_one_mul _)) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))) (r_zero_add _)
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_mul_congr (r_refl Q) (r_trans (r_add_congr (r_one_mul _) (hzmulL _ _ hz0)) (r_add_zero _)))) (r_zero_add _)
    · exact r_trans (r_add_congr (r_trans (r_add_congr (hzmulL _ _ hz0) (r_one_mul _)) (r_zero_add _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_trans (r_add_congr (hzmulL _ _ hz0) (r_one_mul _)) (r_zero_add _))) (r_zero_add _)
  have hddn : EllAlg.Eq (EllAlg.deriv (EllAlg.dn F m)) ⟨RatF.zero F, RatF.neg (RatF.mul (RatF.const F m) s), RatF.zero F, RatF.zero F⟩ := by
    have h1 := (ell_part1 F m).2.2.2.2
    refine ell_trans h1 ?_
    unfold EllAlg.neg EllAlg.mul EllAlg.const EllAlg.sn EllAlg.cn; dsimp only
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzneg : ∀ a : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.neg a) (RatF.zero F) :=
      fun a ha => r_trans (r_neg_congr ha) (by unfold RatF.Eq RatF.neg RatF.zero RatF.ofPoly; dsimp only; rw [p_neg_zero])
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    exact ⟨hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0))) (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0))))) (hzmulR _ _ (hzmulL _ _ hz0))) (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))),
           r_neg_congr (r_trans (r_add_congr (r_trans (r_add_congr (r_mul_congr (r_refl _) (r_trans (r_add_congr (r_trans (r_add_congr (r_mul_one _) (hzmulL _ _ hz0)) (r_add_zero _)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _))) (hzmulL _ _ hz0)) (r_add_zero _)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)),
           hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))))) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))),
           hzneg _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ (hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))⟩
  let ms := RatF.mul (RatF.const F m) s
  have hms_mul : EllAlg.Eq (EllAlg.mul ⟨RatF.zero F, RatF.neg ms, RatF.zero F, RatF.zero F⟩ y)
      ⟨RatF.mul P (RatF.mul (RatF.neg ms) y.f1), RatF.mul (RatF.neg ms) y.f0,
       RatF.mul P (RatF.mul (RatF.neg ms) y.f3), RatF.mul (RatF.neg ms) y.f2⟩ := by
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    unfold EllAlg.mul; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact r_trans (r_add_congr (r_trans (r_add_congr (hzmulL _ _ hz0) (r_refl _)) (r_zero_add _))
        (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (r_trans (r_add_congr (hzmulL _ _ hz0) (r_refl _)) (r_zero_add _))
        (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _)
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_mul_congr (r_refl P) (r_trans (r_add_congr (r_refl _) (hzmulL _ _ hz0)) (r_add_zero _)))) (r_zero_add _)
    · exact r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))
        (r_trans (r_add_congr (r_refl _) (hzmulL _ _ hz0)) (r_add_zero _))) (r_zero_add _)
  refine ell_trans (ell_deriv_congr (hdn_mul y)) ?_
  refine ell_trans ?_ (ell_symm (ell_add_congr (ell_trans (ell_mul_congr hddn (ell_refl y)) hms_mul) (hdn_mul (EllAlg.deriv y))))
  unfold EllAlg.deriv EllAlg.add; dsimp only
  have hdQ : RatF.Eq (RatF.deriv Q) (RatF.neg (RatF.add ms ms)) := by
    refine r_trans (r_ofPoly_deriv _) (r_trans ?_ (r_symm (r_trans (r_neg_congr (r_trans (r_add_congr (r_ofPoly_mul _ _) (r_ofPoly_mul _ _)) (r_ofPoly_add _ _))) (r_ofPoly_neg _))))
    rw [r_ofPoly_eq_iff]; unfold polyOneSubMS2
    rw [p_deriv_sub, Poly.one, p_deriv_const, p_deriv_mul, p_deriv_const, p_zero_mul, p_zero_add,
        p_deriv_mul, p_deriv_varS, p_one_mul, p_mul_one, p_left_distrib]
    unfold Poly.sub; rw [p_zero_add]
  have hhalf_eq : RatF.Eq halfA' (RatF.add (RatF.neg (RatF.mul Q s)) (RatF.neg (RatF.mul P ms))) := by
    have hpoly : polyHalfA' F m =
        Poly.add (Poly.neg (Poly.mul (polyOneSubMS2 F m) (Poly.varS F)))
                 (Poly.neg (Poly.mul (polyOneSubS2 F) (Poly.mul (Poly.const F m) (Poly.varS F)))) := by
      unfold polyHalfA' polyOneSubS2 polyOneSubMS2
      rw [← p_neg_add_distrib]; congr 1
      rw [p_mul_sub, p_sub_mul, p_sub_mul, p_one_mul, p_one_mul,
          ← p_const_add, p_left_distrib, p_mul_comm (Poly.varS F) (Poly.const F F.one), p_const_one_mul,
          p_mul_comm (Poly.varS F) (Poly.const F m), ← p_const_add, p_right_distrib, p_left_distrib]
      unfold Poly.sub
      rw [p_neg_add_distrib]
      have h1 : Poly.mul (Poly.varS F) (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))) =
                Poly.mul (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))) (Poly.varS F) := by
        rw [p_mul_comm (Poly.varS F)]
      have h2 : Poly.mul (Poly.mul (Poly.varS F) (Poly.varS F)) (Poly.mul (Poly.const F m) (Poly.varS F)) =
                Poly.mul (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F))) (Poly.varS F) := by
        rw [← p_mul_assoc, p_mul_comm (Poly.mul (Poly.varS F) (Poly.varS F)) (Poly.const F m)]
      rw [h1, h2]
      have hsw : ∀ a b c : Poly F, Poly.add (Poly.add a b) (Poly.add c c) = Poly.add (Poly.add a c) (Poly.add b c) := by
        intro a b c; rw [p_add_assoc, ← p_add_assoc b, p_add_comm b c, p_add_assoc c, ← p_add_assoc, p_add_comm b c]
      rw [hsw]
    have hL : RatF.Eq halfA' (RatF.ofPoly (polyHalfA' F m)) :=
      r_trans (r_neg_congr (r_ofPoly_mul _ _)) (r_ofPoly_neg _)
    refine r_trans hL (r_trans (by rw [hpoly]; exact r_refl _) (r_symm ?_))
    exact r_trans (r_add_congr (r_trans (r_neg_congr (r_ofPoly_mul _ _)) (r_ofPoly_neg _))
      (r_trans (r_neg_congr (r_trans (r_mul_congr (r_refl _) (r_ofPoly_mul _ _)) (r_ofPoly_mul _ _))) (r_ofPoly_neg _)))
      (r_ofPoly_add _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- f0: y1' A + y1 halfA' = P (-ms y1) + Q (y1' P - s y1)
    unfold RatF.sub
    refine r_symm (r_trans (r_add_congr (r_refl _) (r_left_distrib Q _ _)) ?_)
    refine r_trans (r_add_comm _ _) (r_trans (r_add_assoc _ _ _) ?_)
    refine r_add_congr (r_trans (r_symm (r_mul_assoc Q _ P)) (r_trans (r_mul_congr (r_mul_comm Q _) (r_refl P)) (r_trans (r_mul_assoc _ Q P) (r_mul_congr (r_refl _) (r_mul_comm Q P))))) ?_
    refine r_symm (r_trans (r_mul_congr (r_refl y.f1) hhalf_eq) (r_trans (r_left_distrib _ _ _) ?_))
    refine r_add_congr ?_ ?_
    · exact r_trans (r_mul_neg _ _) (r_symm (r_trans (r_mul_neg Q _) (r_neg_congr
        (r_trans (r_symm (r_mul_assoc Q s y.f1)) (r_mul_comm _ y.f1)))))
    · exact r_trans (r_mul_neg _ _) (r_symm (r_trans (r_mul_congr (r_refl P) (r_neg_mul _ _))
        (r_trans (r_mul_neg P _) (r_neg_congr (r_trans (r_symm (r_mul_assoc P ms y.f1)) (r_mul_comm _ y.f1))))))
  · -- f1: y0' Q - m s y0 = (-ms y0) + Q y0'
    unfold RatF.sub
    exact r_trans (r_add_comm _ _) (r_add_congr (r_symm (r_trans (r_neg_mul ms y.f0) (r_neg_congr (r_mul_assoc _ s y.f0)))) (r_mul_comm _ Q))
  · -- f2: (Q y3)' P - s (Q y3) = P (-ms y3) + (y3' A + y3 halfA')
    unfold RatF.sub
    refine r_trans (r_add_congr (r_trans (r_mul_congr (r_deriv_mul Q y.f3) (r_refl P)) (r_right_distrib _ _ _)) (r_refl _)) ?_
    refine r_trans (r_add_congr (r_add_comm _ _) (r_refl _)) (r_trans (r_add_assoc _ _ _) ?_)
    refine r_symm (r_trans (r_add_comm _ _) (r_trans (r_add_assoc _ _ _) ?_))
    refine r_add_congr (r_trans (r_mul_congr (r_refl _) (r_mul_comm P Q))
      (r_symm (r_trans (r_mul_congr (r_mul_comm Q _) (r_refl P)) (r_mul_assoc _ Q P)))) ?_
    have hQ' : RatF.Eq (RatF.mul (RatF.mul (RatF.deriv Q) y.f3) P)
                       (RatF.add (RatF.neg (RatF.mul P (RatF.mul ms y.f3))) (RatF.neg (RatF.mul P (RatF.mul ms y.f3)))) := by
      refine r_trans (r_mul_congr (r_mul_congr hdQ (r_refl _)) (r_refl _)) ?_
      refine r_trans (r_mul_congr (r_neg_mul _ _) (r_refl _)) (r_trans (r_neg_mul _ _) ?_)
      refine r_trans (r_neg_congr (r_trans (r_mul_congr (r_right_distrib ms ms y.f3) (r_refl P)) (r_right_distrib _ _ _))) ?_
      have hnegadd : ∀ a b : RatF F, RatF.Eq (RatF.neg (RatF.add a b)) (RatF.add (RatF.neg a) (RatF.neg b)) := by
        intro a b; unfold RatF.Eq RatF.neg RatF.add; dsimp only; rw [p_neg_add_distrib, p_neg_mul, p_neg_mul]
      exact r_trans (hnegadd _ _) (r_add_congr (r_neg_congr (r_mul_comm _ P)) (r_neg_congr (r_mul_comm _ P)))
    refine r_symm (r_trans (r_add_congr hQ' (r_refl _)) (r_trans (r_add_assoc _ _ _) ?_))
    refine r_symm (r_trans (r_add_congr (r_trans (r_mul_congr (r_refl y.f3) hhalf_eq) (r_left_distrib _ _ _)) (r_refl _)) ?_)
    refine r_trans (r_add_comm _ _) (r_trans (r_symm (r_add_assoc _ _ _)) (r_trans (r_add_comm _ _) ?_))
    refine r_add_congr ?_ (r_add_congr ?_ ?_)
    · exact r_trans (r_mul_neg _ _) (r_neg_congr (r_trans (r_mul_comm y.f3 _) (r_mul_assoc P ms y.f3)))
    · exact r_trans (r_mul_congr (r_refl P) (r_neg_mul ms y.f3)) (r_mul_neg _ _)
    · exact r_trans (r_mul_neg _ _) (r_neg_congr (r_trans (r_mul_comm y.f3 _)
        (r_trans (r_mul_assoc Q s y.f3) (r_trans (r_mul_comm Q _) (r_trans (r_mul_assoc s y.f3 Q) (r_mul_congr (r_refl s) (r_mul_comm y.f3 Q)))))))
  · -- f3: (Q y2)' = (-ms y2) + (y2' Q - m s y2)
    unfold RatF.sub
    refine r_trans (r_deriv_mul Q y.f2) (r_trans (r_add_congr (r_mul_congr hdQ (r_refl _)) (r_refl _)) ?_)
    refine r_trans (r_add_congr (r_trans (r_neg_mul _ _) (r_trans (r_neg_congr (r_right_distrib ms ms y.f2))
      (r_neg_add_distrib _ _))) (r_refl _)) ?_
    refine r_trans (r_add_assoc _ _ _) (r_add_congr (r_symm (r_neg_mul ms y.f2)) (r_trans (r_add_comm _ _)
      (r_add_congr (r_mul_comm Q _) (r_neg_congr (r_mul_assoc _ s y.f2)))))

private lemma ell_deriv_mul {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) :
    EllAlg.Eq (EllAlg.deriv (EllAlg.mul x y))
              (EllAlg.add (EllAlg.mul (EllAlg.deriv x) y) (EllAlg.mul x (EllAlg.deriv y))) := by
  -- Decompose x = x0 + x1 * cn + x2 * dn + x3 * (cn * dn)
  have hstep : ∀ a b : EllAlg F m,
      (∀ z, EllAlg.Eq (EllAlg.deriv (EllAlg.mul a z)) (EllAlg.add (EllAlg.mul (EllAlg.deriv a) z) (EllAlg.mul a (EllAlg.deriv z)))) →
      (∀ z, EllAlg.Eq (EllAlg.deriv (EllAlg.mul b z)) (EllAlg.add (EllAlg.mul (EllAlg.deriv b) z) (EllAlg.mul b (EllAlg.deriv z)))) →
      ∀ z, EllAlg.Eq (EllAlg.deriv (EllAlg.mul (EllAlg.mul a b) z))
                     (EllAlg.add (EllAlg.mul (EllAlg.deriv (EllAlg.mul a b)) z) (EllAlg.mul (EllAlg.mul a b) (EllAlg.deriv z))) := by
    intro a b ha hb z
    refine ell_trans (ell_deriv_congr (ell_mul_assoc a b z)) ?_
    refine ell_trans (ha (EllAlg.mul b z)) ?_
    refine ell_trans (ell_add_congr (ell_symm (ell_mul_assoc _ _ _)) (ell_trans (ell_mul_congr (ell_refl a) (hb z)) (ell_left_distrib _ _ _))) ?_
    refine ell_trans (ell_symm (ell_add_assoc _ _ _)) ?_
    refine ell_add_congr ?_ (ell_symm (ell_mul_assoc a b (EllAlg.deriv z)))
    exact ell_trans (ell_add_congr (ell_refl _) (ell_symm (ell_mul_assoc a (EllAlg.deriv b) z)))
      (ell_trans (ell_symm (ell_right_distrib _ _ z)) (ell_mul_congr (ell_symm (ha b)) (ell_refl z)))
  have hadd_step : ∀ a b : EllAlg F m,
      (∀ z, EllAlg.Eq (EllAlg.deriv (EllAlg.mul a z)) (EllAlg.add (EllAlg.mul (EllAlg.deriv a) z) (EllAlg.mul a (EllAlg.deriv z)))) →
      (∀ z, EllAlg.Eq (EllAlg.deriv (EllAlg.mul b z)) (EllAlg.add (EllAlg.mul (EllAlg.deriv b) z) (EllAlg.mul b (EllAlg.deriv z)))) →
      ∀ z, EllAlg.Eq (EllAlg.deriv (EllAlg.mul (EllAlg.add a b) z))
                     (EllAlg.add (EllAlg.mul (EllAlg.deriv (EllAlg.add a b)) z) (EllAlg.mul (EllAlg.add a b) (EllAlg.deriv z))) := by
    intro a b ha hb z
    refine ell_trans (ell_deriv_congr (ell_right_distrib a b z)) ?_
    refine ell_trans (ell_deriv_add _ _) (ell_trans (ell_add_congr (ha z) (hb z)) ?_)
    have hsw : ∀ u1 u2 v1 v2 : EllAlg F m,
        EllAlg.Eq (EllAlg.add (EllAlg.add u1 u2) (EllAlg.add v1 v2))
                  (EllAlg.add (EllAlg.add u1 v1) (EllAlg.add u2 v2)) := fun u1 u2 v1 v2 =>
      ⟨(ratCRing F).add_swap _ _ _ _, (ratCRing F).add_swap _ _ _ _,
       (ratCRing F).add_swap _ _ _ _, (ratCRing F).add_swap _ _ _ _⟩
    exact ell_trans (hsw _ _ _ _)
      (ell_add_congr (ell_trans (ell_symm (ell_right_distrib _ _ z)) (ell_mul_congr (ell_symm (ell_deriv_add a b)) (ell_refl z)))
                     (ell_symm (ell_right_distrib a b (EllAlg.deriv z))))
  have hcd : ∀ z, EllAlg.Eq (EllAlg.deriv (EllAlg.mul (EllAlg.mul (EllAlg.cn F m) (EllAlg.dn F m)) z))
      (EllAlg.add (EllAlg.mul (EllAlg.deriv (EllAlg.mul (EllAlg.cn F m) (EllAlg.dn F m))) z)
                  (EllAlg.mul (EllAlg.mul (EllAlg.cn F m) (EllAlg.dn F m)) (EllAlg.deriv z))) :=
    hstep _ _ ell_deriv_mul_cn ell_deriv_mul_dn
  let x' := EllAlg.add (EllAlg.add (ellScalar x.f0) (EllAlg.mul (ellScalar x.f1) (EllAlg.cn F m)))
                       (EllAlg.add (EllAlg.mul (ellScalar x.f2) (EllAlg.dn F m))
                                   (EllAlg.mul (ellScalar x.f3) (EllAlg.mul (EllAlg.cn F m) (EllAlg.dn F m))))
  have hx_eq : EllAlg.Eq x x' := by
    -- Compute x' directly!
    have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
    have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
        RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
    have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
    have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
      fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
    have h1 : EllAlg.Eq (EllAlg.mul (ellScalar x.f1) (EllAlg.cn F m)) ⟨RatF.zero F, x.f1, RatF.zero F, RatF.zero F⟩ := by
      unfold EllAlg.mul ellScalar EllAlg.cn; dsimp only
      exact ⟨hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0))) (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0))),
             r_trans (r_add_congr (r_trans (r_add_congr (r_mul_one _) (hzmulL _ _ hz0)) (r_add_zero _)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _),
             hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))),
             hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))⟩
    have h2 : EllAlg.Eq (EllAlg.mul (ellScalar x.f2) (EllAlg.dn F m)) ⟨RatF.zero F, RatF.zero F, x.f2, RatF.zero F⟩ := by
      unfold EllAlg.mul ellScalar EllAlg.dn; dsimp only
      exact ⟨hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0))) (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0))),
             hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))),
             r_trans (r_add_congr (r_trans (r_add_congr (r_mul_one _) (hzmulL _ _ hz0)) (r_add_zero _)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)))) (r_add_zero _),
             hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))⟩
    have hcd_eq : EllAlg.Eq (EllAlg.mul (EllAlg.cn F m) (EllAlg.dn F m)) (ellCD F m) := by
      unfold EllAlg.mul EllAlg.cn EllAlg.dn ellCD; dsimp only
      exact ⟨hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ (hzmulR _ _ hz0))) (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0))),
             hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulR _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))),
             hzadd _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0))),
             r_trans (r_add_congr (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0)) (r_trans (r_add_congr (r_one_mul _) (hzmulL _ _ hz0)) (r_add_zero _))) (r_zero_add _)⟩
    have h3 : EllAlg.Eq (EllAlg.mul (ellScalar x.f3) (EllAlg.mul (EllAlg.cn F m) (EllAlg.dn F m))) ⟨RatF.zero F, RatF.zero F, RatF.zero F, x.f3⟩ := by
      refine ell_trans (ell_mul_congr (ell_refl _) hcd_eq) ?_
      unfold EllAlg.mul ellScalar ellCD; dsimp only
      exact ⟨hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulR _ _ (hzmulL _ _ hz0))) (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0))),
             hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))),
             hzadd _ _ (hzadd _ _ (hzmulR _ _ hz0) (hzmulL _ _ hz0)) (hzmulR _ _ (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))),
             r_trans (r_add_congr (r_trans (r_add_congr (r_mul_one _) (hzmulL _ _ hz0)) (r_add_zero _)) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))) (r_add_zero _)⟩
    refine ell_symm (ell_trans (ell_add_congr (ell_add_congr (ell_refl _) h1) (ell_add_congr h2 h3)) ?_)
    unfold EllAlg.add ellScalar; dsimp only
    exact ⟨r_trans (r_add_congr (r_add_zero _) (r_zero_add _)) (r_add_zero _),
           r_trans (r_add_congr (r_zero_add _) (r_zero_add _)) (r_add_zero _),
           r_trans (r_add_congr (r_zero_add _) (r_add_zero _)) (r_zero_add _),
           r_trans (r_add_congr (r_zero_add _) (r_zero_add _)) (r_zero_add _)⟩
  have hx' : EllAlg.Eq (EllAlg.deriv (EllAlg.mul x' y))
      (EllAlg.add (EllAlg.mul (EllAlg.deriv x') y) (EllAlg.mul x' (EllAlg.deriv y))) :=
    hadd_step _ _
      (hadd_step _ _ (ell_deriv_mul_scalar x.f0) (hstep _ _ (ell_deriv_mul_scalar x.f1) ell_deriv_mul_cn))
      (hadd_step _ _ (hstep _ _ (ell_deriv_mul_scalar x.f2) ell_deriv_mul_dn) (hstep _ _ (ell_deriv_mul_scalar x.f3) hcd))
      y
  exact ell_trans (ell_deriv_congr (ell_mul_congr hx_eq (ell_refl y)))
    (ell_trans hx' (ell_add_congr (ell_mul_congr (ell_deriv_congr (ell_symm hx_eq)) (ell_refl y))
                                  (ell_mul_congr (ell_symm hx_eq) (ell_refl _))))

private def ellTau {F : FieldCharZero} {m : F.α} (x : EllAlg F m) : EllAlg F m :=
  ⟨x.f0, RatF.neg x.f1, RatF.neg x.f2, x.f3⟩

private lemma ellTau_congr {F : FieldCharZero} {m : F.α} {x y : EllAlg F m}
    (h : EllAlg.Eq x y) : EllAlg.Eq (ellTau x) (ellTau y) :=
  ⟨h.1, r_neg_congr h.2.1, r_neg_congr h.2.2.1, h.2.2.2⟩

private lemma ellTau_mul {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) :
    EllAlg.Eq (ellTau (EllAlg.mul x y)) (EllAlg.mul (ellTau x) (ellTau y)) := by
  unfold ellTau EllAlg.mul; dsimp only
  have hnn : ∀ a b : RatF F, RatF.Eq (RatF.mul (RatF.neg a) (RatF.neg b)) (RatF.mul a b) :=
    fun a b => r_trans (r_neg_mul _ _) (r_trans (r_neg_congr (r_mul_neg a b)) (r_neg_neg _))
  have hnegadd : ∀ a b : RatF F, RatF.Eq (RatF.neg (RatF.add a b)) (RatF.add (RatF.neg a) (RatF.neg b)) := by
    intro a b; unfold RatF.Eq RatF.neg RatF.add; dsimp only; rw [p_neg_add_distrib, p_neg_mul, p_neg_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact r_add_congr (r_add_congr (r_refl _) (r_mul_congr (r_refl _) (r_symm (hnn _ _))))
                      (r_add_congr (r_mul_congr (r_refl _) (r_symm (hnn _ _))) (r_refl _))
  · exact r_trans (hnegadd _ _) (r_add_congr
      (r_trans (hnegadd _ _) (r_add_congr (r_symm (r_mul_neg _ _)) (r_symm (r_neg_mul _ _))))
      (r_trans (r_symm (r_mul_neg _ _)) (r_mul_congr (r_refl _)
        (r_trans (hnegadd _ _) (r_add_congr (r_symm (r_neg_mul _ _)) (r_symm (r_mul_neg _ _)))))))
  · exact r_trans (hnegadd _ _) (r_add_congr
      (r_trans (hnegadd _ _) (r_add_congr (r_symm (r_mul_neg _ _)) (r_symm (r_neg_mul _ _))))
      (r_trans (r_symm (r_mul_neg _ _)) (r_mul_congr (r_refl _)
        (r_trans (hnegadd _ _) (r_add_congr (r_symm (r_neg_mul _ _)) (r_symm (r_mul_neg _ _)))))))
  · exact r_add_congr (r_refl _) (r_add_congr (r_symm (hnn _ _)) (r_symm (hnn _ _)))

private lemma ellTau_deriv {F : FieldCharZero} {m : F.α} (x : EllAlg F m) :
    EllAlg.Eq (ellTau (EllAlg.deriv x)) (EllAlg.deriv (ellTau x)) := by
  unfold ellTau EllAlg.deriv; dsimp only
  have hnegadd : ∀ a b : RatF F, RatF.Eq (RatF.neg (RatF.add a b)) (RatF.add (RatF.neg a) (RatF.neg b)) := by
    intro a b; unfold RatF.Eq RatF.neg RatF.add; dsimp only; rw [p_neg_add_distrib, p_neg_mul, p_neg_mul]
  refine ⟨r_refl _, ?_, ?_, r_refl _⟩
  · unfold RatF.sub
    exact r_trans (hnegadd _ _) (r_add_congr
      (r_symm (r_trans (r_mul_congr (r_deriv_neg _) (r_refl _)) (r_neg_mul _ _)))
      (r_neg_congr (r_symm (r_trans (r_mul_congr (r_refl _) (r_mul_neg _ _)) (r_mul_neg _ _)))))
  · unfold RatF.sub
    exact r_trans (hnegadd _ _) (r_add_congr
      (r_symm (r_trans (r_mul_congr (r_deriv_neg _) (r_refl _)) (r_neg_mul _ _)))
      (r_neg_congr (r_symm (r_mul_neg _ _))))

private lemma ell_log_term_good (F : FieldCharZero) (m : F.α) (hm0 : m ≠ F.zero) (hm1 : m ≠ F.one)
    (g inv : EllAlg F m) (hunit : EllAlg.Eq (EllAlg.mul g inv) (EllAlg.one F m)) :
    GoodRat (polyA F m) (EllAlg.mul (EllAlg.deriv g) inv).f0 := by
  let h := EllAlg.mul g (ellTau g)
  let invh := EllAlg.mul inv (ellTau inv)
  have htau1 : EllAlg.Eq (ellTau (EllAlg.one F m)) (EllAlg.one F m) := by
    unfold ellTau EllAlg.one; dsimp only
    have hzneg : RatF.Eq (RatF.neg (RatF.zero F)) (RatF.zero F) := by
      unfold RatF.Eq RatF.neg RatF.zero RatF.ofPoly; dsimp only; rw [p_neg_zero]
    exact ⟨r_refl _, hzneg, hzneg, r_refl _⟩
  -- 1. h * invh = 1
  have hunit_h : EllAlg.Eq (EllAlg.mul h invh) (EllAlg.one F m) := by
    have hrearr : EllAlg.Eq (EllAlg.mul h invh) (EllAlg.mul (EllAlg.mul g inv) (ellTau (EllAlg.mul g inv))) := by
      refine ell_trans (ell_mul_assoc g (ellTau g) invh) ?_
      refine ell_trans (ell_mul_congr (ell_refl g)
        (ell_trans (ell_symm (ell_mul_assoc (ellTau g) inv (ellTau inv)))
          (ell_trans (ell_mul_congr (ell_mul_comm (ellTau g) inv) (ell_refl _)) (ell_mul_assoc inv (ellTau g) (ellTau inv))))) ?_
      exact ell_trans (ell_symm (ell_mul_assoc g inv _)) (ell_mul_congr (ell_refl _) (ell_symm (ellTau_mul g inv)))
    exact ell_trans hrearr (ell_trans (ell_mul_congr hunit (ell_trans (ellTau_congr hunit) htau1)) (ell_one_mul _))
  -- 2. (deriv h * invh).f0 = 2 * (deriv g * inv).f0
  have hderiv_h : EllAlg.Eq (EllAlg.mul (EllAlg.deriv h) invh)
      (EllAlg.add (EllAlg.mul (EllAlg.deriv g) inv) (ellTau (EllAlg.mul (EllAlg.deriv g) inv))) := by
    refine ell_trans (ell_mul_congr (ell_deriv_mul g (ellTau g)) (ell_refl invh)) ?_
    refine ell_trans (ell_right_distrib _ _ _) (ell_add_congr ?_ ?_)
    · -- ((deriv g) * tau g) * (inv * tau inv) = (deriv g * inv) * tau(g * inv) = deriv g * inv
      have h1 : EllAlg.Eq (EllAlg.mul (EllAlg.mul (EllAlg.deriv g) (ellTau g)) invh)
                          (EllAlg.mul (EllAlg.mul (EllAlg.deriv g) inv) (ellTau (EllAlg.mul g inv))) := by
        refine ell_trans (ell_mul_assoc (EllAlg.deriv g) (ellTau g) invh) ?_
        refine ell_trans (ell_mul_congr (ell_refl _)
          (ell_trans (ell_symm (ell_mul_assoc (ellTau g) inv (ellTau inv)))
            (ell_trans (ell_mul_congr (ell_mul_comm (ellTau g) inv) (ell_refl _)) (ell_mul_assoc inv (ellTau g) (ellTau inv))))) ?_
        exact ell_trans (ell_symm (ell_mul_assoc (EllAlg.deriv g) inv _)) (ell_mul_congr (ell_refl _) (ell_symm (ellTau_mul g inv)))
      exact ell_trans h1 (ell_trans (ell_mul_congr (ell_refl _) (ell_trans (ellTau_congr hunit) htau1)) (ell_mul_one _))
    · -- (g * deriv(tau g)) * (inv * tau inv) = (g * inv) * tau(deriv g * inv) = tau(deriv g * inv)
      have h1 : EllAlg.Eq (EllAlg.mul (EllAlg.mul g (EllAlg.deriv (ellTau g))) invh)
                          (EllAlg.mul (EllAlg.mul g inv) (ellTau (EllAlg.mul (EllAlg.deriv g) inv))) := by
        refine ell_trans (ell_mul_assoc g (EllAlg.deriv (ellTau g)) invh) ?_
        refine ell_trans (ell_mul_congr (ell_refl g)
          (ell_trans (ell_symm (ell_mul_assoc (EllAlg.deriv (ellTau g)) inv (ellTau inv)))
            (ell_trans (ell_mul_congr (ell_mul_comm _ inv) (ell_refl _)) (ell_mul_assoc inv _ (ellTau inv))))) ?_
        refine ell_trans (ell_symm (ell_mul_assoc g inv _)) (ell_mul_congr (ell_refl _) ?_)
        exact ell_trans (ell_mul_congr (ell_symm (ellTau_deriv g)) (ell_refl _)) (ell_symm (ellTau_mul (EllAlg.deriv g) inv))
      exact ell_trans h1 (ell_trans (ell_mul_congr hunit (ell_refl _)) (ell_one_mul _))
  -- 3. h and invh have f1 = 0, f2 = 0!
  have htau_self_12 : ∀ x : EllAlg F m,
      RatF.Eq (EllAlg.mul x (ellTau x)).f1 (RatF.zero F) ∧
      RatF.Eq (EllAlg.mul x (ellTau x)).f2 (RatF.zero F) := by
    intro x
    unfold EllAlg.mul ellTau; dsimp only
    constructor
    · refine r_trans (r_add_congr ?_ ?_) (r_zero_add _)
      · exact r_trans (r_add_congr (r_mul_neg _ _) (r_mul_comm _ _)) (r_trans (r_add_comm _ _) (r_add_neg _))
      · exact r_trans (r_mul_congr (r_refl _) (r_trans (r_add_congr (r_refl _) (r_trans (r_mul_neg _ _) (r_neg_congr (r_mul_comm _ _)))) (r_add_neg _))) (r_mul_zero _)
    · refine r_trans (r_add_congr ?_ ?_) (r_zero_add _)
      · exact r_trans (r_add_congr (r_mul_neg _ _) (r_mul_comm _ _)) (r_trans (r_add_comm _ _) (r_add_neg _))
      · exact r_trans (r_mul_congr (r_refl _) (r_trans (r_add_congr (r_refl _) (r_trans (r_mul_neg _ _) (r_neg_congr (r_mul_comm _ _)))) (r_add_neg _))) (r_mul_zero _)
  have hh12 := htau_self_12 g
  have hih12 := htau_self_12 inv
  let h0 : EllAlg F m := ⟨h.f0, RatF.zero F, RatF.zero F, h.f3⟩
  let ih0 : EllAlg F m := ⟨invh.f0, RatF.zero F, RatF.zero F, invh.f3⟩
  have hh_eq : EllAlg.Eq h h0 := ⟨r_refl _, hh12.1, hh12.2, r_refl _⟩
  have hih_eq : EllAlg.Eq invh ih0 := ⟨r_refl _, hih12.1, hih12.2, r_refl _⟩
  -- 4. Extract algebraic equations on h.f0, h.f3, invh.f0, invh.f3
  let A := polyA F m
  let halfA' := polyHalfA' F m
  let Ar := RatF.ofPoly A
  let halfA'r := RatF.ofPoly halfA'
  have hprod0 : EllAlg.Eq (EllAlg.mul h0 ih0) (EllAlg.one F m) :=
    ell_trans (ell_symm (ell_mul_congr hh_eq hih_eq)) hunit_h
  have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
  have hzadd : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq b (RatF.zero F) →
      RatF.Eq (RatF.add a b) (RatF.zero F) := fun a b ha hb => r_trans (r_add_congr ha hb) (r_zero_add _)
  have hzmulL : ∀ a b : RatF F, RatF.Eq a (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
    fun a b ha => r_trans (r_mul_congr ha (r_refl b)) (r_zero_mul b)
  have hzmulR : ∀ a b : RatF F, RatF.Eq b (RatF.zero F) → RatF.Eq (RatF.mul a b) (RatF.zero F) :=
    fun a b hb => r_trans (r_mul_congr (r_refl a) hb) (r_mul_zero a)
  have heq_f0 : RatF.Eq (RatF.add (RatF.mul h.f0 invh.f0) (RatF.mul Ar (RatF.mul h.f3 invh.f3))) (RatF.one F) := by
    have h1 := hprod0.1
    unfold EllAlg.mul h0 ih0 at h1; dsimp only at h1
    refine r_trans ?_ h1
    exact r_symm (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))
      (r_trans (r_add_congr (hzmulR _ _ (hzmulL _ _ hz0)) (r_mul_congr (r_ofPoly_mul _ _) (r_refl _))) (r_zero_add _)))
  have heq_f3 : RatF.Eq (RatF.add (RatF.mul h.f0 invh.f3) (RatF.mul h.f3 invh.f0)) (RatF.zero F) := by
    have h1 := hprod0.2.2.2
    unfold EllAlg.mul h0 ih0 at h1; dsimp only at h1
    refine r_trans ?_ h1
    exact r_symm (r_trans (r_add_congr (r_refl _) (hzadd _ _ (hzmulL _ _ hz0) (hzmulL _ _ hz0))) (r_add_zero _))
  -- 5. Compute (deriv h0 * ih0).f0 = (h3' A + h3 halfA') * ih0.f0 + A * h0' * ih0.f3
  have hderiv_f0 : RatF.Eq (RatF.add (RatF.mul (RatF.add (RatF.mul (RatF.deriv h.f3) Ar) (RatF.mul h.f3 halfA'r)) invh.f0)
                                     (RatF.mul Ar (RatF.mul (RatF.deriv h.f0) invh.f3)))
                           (RatF.add (EllAlg.mul (EllAlg.deriv g) inv).f0 (EllAlg.mul (EllAlg.deriv g) inv).f0) := by
    have h1 : EllAlg.Eq (EllAlg.mul (EllAlg.deriv h0) ih0)
        (EllAlg.add (EllAlg.mul (EllAlg.deriv g) inv) (ellTau (EllAlg.mul (EllAlg.deriv g) inv))) :=
      ell_trans (ell_symm (ell_mul_congr (ell_deriv_congr hh_eq) hih_eq)) hderiv_h
    have h10 := h1.1
    unfold EllAlg.mul EllAlg.deriv h0 ih0 at h10; dsimp only at h10
    refine r_trans ?_ h10
    refine r_symm (r_add_congr ?_ ?_)
    · refine r_trans (r_add_congr (r_mul_congr (r_add_congr (r_mul_congr (r_refl _) (r_ofPoly_mul _ _))
        (r_mul_congr (r_refl _) (r_trans (r_neg_congr (r_ofPoly_mul _ _)) (r_ofPoly_neg _)))) (r_refl _))
        (hzmulR _ _ (hzmulR _ _ hz0))) (r_add_zero _)
    · exact r_trans (r_add_congr (hzmulR _ _ (hzmulR _ _ hz0)) (r_mul_congr (r_ofPoly_mul _ _) (r_refl _))) (r_zero_add _)
  -- 6. Clear denominators: a = h.f0.num * h.f3.den, b = h.f3.num * h.f0.den, D = h.f0.den * h.f3.den
  let a := Poly.mul h.f0.num h.f3.den
  let b := Poly.mul h.f3.num h.f0.den
  let D := Poly.mul h.f0.den h.f3.den
  have hD0 : D ≠ Poly.zero F := (RatF.add h.f0 h.f3).den_ne
  have ha_eq : RatF.Eq h.f0 ⟨a, D, hD0⟩ := by
    unfold RatF.Eq a D; dsimp only; rw [p_mul_comm h.f0.den h.f3.den, p_mul_assoc]
  have hb_eq : RatF.Eq h.f3 ⟨b, D, hD0⟩ := by
    unfold RatF.Eq b D; dsimp only; rw [p_mul_assoc]
  let N := Poly.sub (Poly.mul a a) (Poly.mul (Poly.mul b b) A)
  let M := Poly.sub (Poly.mul a (Poly.add (Poly.mul (Poly.deriv b) A) (Poly.mul b halfA')))
                    (Poly.mul b (Poly.mul (Poly.deriv a) A))
  -- From heq_f0 and heq_f3, (h.f0^2 - A h.f3^2) * invh.f0 = h.f0 and (h.f0^2 - A h.f3^2) * invh.f3 = -h.f3!
  let Nr := RatF.sub (RatF.mul h.f0 h.f0) (RatF.mul Ar (RatF.mul h.f3 h.f3))
  have hNr_ih0 : RatF.Eq (RatF.mul Nr invh.f0) h.f0 := by
    -- (h0^2 - A h3^2) ih0 = h0 (h0 ih0 + A h3 ih3) - A h3 (h0 ih3 + h3 ih0) = h0 * 1 - A h3 * 0 = h0!
    have hcomb := r_sub_congr (r_mul_congr (r_refl h.f0) heq_f0)
                              (r_mul_congr (r_refl (RatF.mul Ar h.f3)) heq_f3)
    have hR : RatF.Eq (RatF.sub (RatF.mul h.f0 (RatF.one F)) (RatF.mul (RatF.mul Ar h.f3) (RatF.zero F))) h.f0 := by
      unfold RatF.sub
      refine r_trans (r_add_congr (r_mul_one _) (r_trans (r_neg_congr (r_mul_zero _))
        (by unfold RatF.Eq RatF.neg RatF.zero RatF.ofPoly; dsimp only; rw [p_neg_zero]))) (r_add_zero _)
    refine r_trans ?_ (r_trans hcomb hR)
    unfold Nr RatF.sub
    refine r_trans (r_right_distrib _ _ _) (r_symm (r_trans (r_add_congr (r_left_distrib _ _ _)
      (r_trans (r_neg_congr (r_left_distrib _ _ _)) (r_neg_add_distrib _ _))) ?_))
    -- Cancel h0 * (A * (h3 * ih3)) with -((A * h3) * (h0 * ih3))
    have hc : RatF.Eq (RatF.mul h.f0 (RatF.mul Ar (RatF.mul h.f3 invh.f3)))
                      (RatF.mul (RatF.mul Ar h.f3) (RatF.mul h.f0 invh.f3)) :=
      r_trans (r_symm (r_mul_assoc _ _ _)) (r_trans (r_mul_congr (r_mul_comm _ _) (r_refl _))
        (r_trans (r_mul_assoc Ar h.f0 _) (r_trans (r_mul_congr (r_refl Ar)
          (r_trans (r_symm (r_mul_assoc h.f0 h.f3 _)) (r_trans (r_mul_congr (r_mul_comm h.f0 h.f3) (r_refl _)) (r_mul_assoc h.f3 h.f0 _))))
          (r_symm (r_mul_assoc Ar h.f3 _)))))
    refine r_trans (r_add_assoc _ _ _) (r_trans (r_add_congr (r_refl _)
      (r_trans (r_symm (r_add_assoc _ _ _)) (r_trans (r_add_congr (r_trans (r_add_congr hc (r_refl _)) (r_add_neg _)) (r_refl _)) (r_zero_add _)))) ?_)
    exact r_add_congr (r_symm (r_mul_assoc _ _ _)) (r_symm (r_trans (r_neg_mul _ _) (r_neg_congr
      (r_trans (r_mul_assoc Ar _ _) (r_trans (r_mul_congr (r_refl Ar) (r_mul_assoc _ _ _)) (r_symm (r_mul_assoc Ar h.f3 _)))))))
  have hNr_ih3 : RatF.Eq (RatF.mul Nr invh.f3) (RatF.neg h.f3) := by
    -- (h0^2 - A h3^2) ih3 = h0 (h0 ih3 + h3 ih0) - h3 (h0 ih0 + A h3 ih3) = h0 * 0 - h3 * 1 = -h3!
    have hcomb := r_sub_congr (r_mul_congr (r_refl h.f0) heq_f3)
                              (r_mul_congr (r_refl h.f3) heq_f0)
    have hR : RatF.Eq (RatF.sub (RatF.mul h.f0 (RatF.zero F)) (RatF.mul h.f3 (RatF.one F))) (RatF.neg h.f3) := by
      unfold RatF.sub; exact r_trans (r_add_congr (r_mul_zero _) (r_neg_congr (r_mul_one _))) (r_zero_add _)
    refine r_trans ?_ (r_trans hcomb hR)
    unfold Nr RatF.sub
    refine r_trans (r_right_distrib _ _ _) (r_symm (r_trans (r_add_congr (r_left_distrib _ _ _)
      (r_trans (r_neg_congr (r_left_distrib _ _ _)) (r_neg_add_distrib _ _))) ?_))
    have hc : RatF.Eq (RatF.mul h.f0 (RatF.mul h.f3 invh.f0)) (RatF.mul h.f3 (RatF.mul h.f0 invh.f0)) :=
      r_trans (r_symm (r_mul_assoc _ _ _)) (r_trans (r_mul_congr (r_mul_comm h.f0 h.f3) (r_refl _)) (r_mul_assoc _ _ _))
    refine r_trans (r_add_assoc _ _ _) (r_trans (r_add_congr (r_refl _)
      (r_trans (r_symm (r_add_assoc _ _ _)) (r_trans (r_add_congr (r_trans (r_add_congr hc (r_refl _)) (r_add_neg _)) (r_refl _)) (r_zero_add _)))) ?_)
    exact r_add_congr (r_symm (r_mul_assoc _ _ _)) (r_symm (r_trans (r_neg_mul _ _) (r_neg_congr
      (r_trans (r_mul_assoc Ar (RatF.mul h.f3 h.f3) invh.f3)
        (r_trans (r_mul_congr (r_refl Ar) (r_mul_assoc h.f3 h.f3 invh.f3))
          (r_trans (r_symm (r_mul_assoc Ar h.f3 (RatF.mul h.f3 invh.f3)))
            (r_trans (r_mul_congr (r_mul_comm Ar h.f3) (r_refl _))
              (r_mul_assoc h.f3 Ar (RatF.mul h.f3 invh.f3)))))))))
  -- 7. Prove N ≠ 0!
  have hNr_eq : RatF.Eq Nr ⟨N, Poly.mul D D, (RatF.add ⟨a, D, hD0⟩ ⟨b, D, hD0⟩).den_ne⟩ := by
    unfold Nr
    refine r_trans (r_sub_congr (r_mul_congr ha_eq ha_eq) (r_mul_congr (r_refl Ar) (r_mul_congr hb_eq hb_eq))) ?_
    unfold RatF.Eq RatF.sub RatF.add RatF.neg RatF.mul Ar RatF.ofPoly N; dsimp only
    rw [p_one_mul, p_mul_comm A (Poly.mul b b), p_right_distrib, p_neg_mul, p_neg_mul, p_sub_mul, p_mul_assoc (Poly.mul a a), p_mul_assoc (Poly.mul (Poly.mul b b) A)]; rfl
  have hN0 : N ≠ Poly.zero F := by
    intro hNz
    have hNr0 : RatF.Eq Nr (RatF.zero F) :=
      r_trans hNr_eq (by unfold RatF.Eq RatF.zero RatF.ofPoly; dsimp only; rw [hNz, p_zero_mul, p_zero_mul])
    have hh0_0 : RatF.Eq h.f0 (RatF.zero F) := r_trans (r_symm hNr_ih0) (r_trans (r_mul_congr hNr0 (r_refl _)) (r_zero_mul _))
    have hh3_0 : RatF.Eq h.f3 (RatF.zero F) := by
      have h1 : RatF.Eq (RatF.neg h.f3) (RatF.zero F) :=
        r_trans (r_symm hNr_ih3) (r_trans (r_mul_congr hNr0 (r_refl _)) (r_zero_mul _))
      exact r_trans (r_symm (r_neg_neg _)) (r_trans (r_neg_congr h1) (by unfold RatF.Eq RatF.neg RatF.zero RatF.ofPoly; dsimp only; rw [p_neg_zero]))
    have h01 : RatF.Eq (RatF.zero F) (RatF.one F) :=
      r_trans (r_symm (hzadd _ _ (hzmulL _ _ hh0_0) (hzmulR _ _ (hzmulL _ _ hh3_0)))) heq_f0
    unfold RatF.Eq RatF.zero RatF.one RatF.ofPoly at h01; dsimp only at h01
    rw [p_zero_mul, p_one_mul] at h01
    exact F.zero_ne_one (congrArg (fun p => p.coeff 0) h01)
  -- 8. Prove Nr * (2 * (deriv g * inv).f0) = M / D^2, hence 2 * (deriv g * inv).f0 = M / N!
  have hNr_prod : RatF.Eq (RatF.mul Nr (RatF.add (EllAlg.mul (EllAlg.deriv g) inv).f0 (EllAlg.mul (EllAlg.deriv g) inv).f0))
      (RatF.sub (RatF.mul (RatF.add (RatF.mul (RatF.deriv h.f3) Ar) (RatF.mul h.f3 halfA'r)) h.f0)
                (RatF.mul Ar (RatF.mul (RatF.deriv h.f0) h.f3))) := by
    refine r_trans (r_mul_congr (r_refl Nr) (r_symm hderiv_f0)) (r_trans (r_left_distrib Nr _ _) ?_)
    unfold RatF.sub
    refine r_add_congr ?_ ?_
    · exact r_trans (r_symm (r_mul_assoc Nr _ _)) (r_trans (r_mul_congr (r_mul_comm Nr _) (r_refl _))
        (r_trans (r_mul_assoc _ Nr invh.f0) (r_mul_congr (r_refl _) hNr_ih0)))
    · exact r_trans (r_symm (r_mul_assoc Nr Ar _)) (r_trans (r_mul_congr (r_mul_comm Nr Ar) (r_refl _))
        (r_trans (r_mul_assoc Ar Nr _) (r_mul_congr (r_refl Ar)
          (r_trans (r_symm (r_mul_assoc Nr _ _)) (r_trans (r_mul_congr (r_mul_comm Nr _) (r_refl _))
            (r_trans (r_mul_assoc _ Nr invh.f3) (r_trans (r_mul_congr (r_refl _) hNr_ih3) (r_mul_neg _ _))))))))
      |> fun h => r_trans h (r_mul_neg _ _)
  have hRHS_M : RatF.Eq (RatF.sub (RatF.mul (RatF.add (RatF.mul (RatF.deriv h.f3) Ar) (RatF.mul h.f3 halfA'r)) h.f0)
                                  (RatF.mul Ar (RatF.mul (RatF.deriv h.f0) h.f3)))
                        ⟨M, Poly.mul D D, (RatF.add ⟨a, D, hD0⟩ ⟨b, D, hD0⟩).den_ne⟩ := by
    have hDD0 : Poly.mul D D ≠ Poly.zero F := (RatF.add ⟨a, D, hD0⟩ ⟨b, D, hD0⟩).den_ne
    -- Split LHS = ((b/D)' (a/D) - (a/D)' (b/D)) * A + (a b halfA') / D^2
    have hwronsk : RatF.Eq (RatF.sub (RatF.mul (RatF.deriv ⟨b, D, hD0⟩) ⟨a, D, hD0⟩)
                                     (RatF.mul (RatF.deriv ⟨a, D, hD0⟩) ⟨b, D, hD0⟩))
                           ⟨Poly.sub (Poly.mul (Poly.deriv b) a) (Poly.mul (Poly.deriv a) b), Poly.mul D D, hDD0⟩ := by
      unfold RatF.Eq RatF.sub RatF.add RatF.neg RatF.mul RatF.deriv; dsimp only
      -- Both terms on LHS have denominator D^2 * D; numerator is ((b' D - b D') a - (a' D - a D') b) * (D^2 * D)
      -- First show (b' D - b D') a - (a' D - a D') b = (b' a - a' b) D!
      have hnum : Poly.add (Poly.mul (Poly.sub (Poly.mul (Poly.deriv b) D) (Poly.mul b (Poly.deriv D))) a)
                           (Poly.neg (Poly.mul (Poly.sub (Poly.mul (Poly.deriv a) D) (Poly.mul a (Poly.deriv D))) b)) =
                  Poly.mul (Poly.sub (Poly.mul (Poly.deriv b) a) (Poly.mul (Poly.deriv a) b)) D := by
        rw [p_sub_mul, p_sub_mul, p_sub_mul]
        unfold Poly.sub
        rw [p_neg_add_distrib, p_neg_neg]
        have t1 : Poly.mul (Poly.mul (Poly.deriv b) D) a = Poly.mul (Poly.mul (Poly.deriv b) a) D := by
          rw [p_mul_assoc, p_mul_comm D a, ← p_mul_assoc]
        have t2 : Poly.mul (Poly.mul (Poly.deriv a) D) b = Poly.mul (Poly.mul (Poly.deriv a) b) D := by
          rw [p_mul_assoc, p_mul_comm D b, ← p_mul_assoc]
        have t3 : Poly.mul (Poly.mul b (Poly.deriv D)) a = Poly.mul (Poly.mul a (Poly.deriv D)) b := by
          rw [p_mul_assoc, p_mul_comm (Poly.deriv D) a, ← p_mul_assoc, p_mul_comm b a, p_mul_assoc, p_mul_comm b (Poly.deriv D), ← p_mul_assoc]
        rw [t1, t2, t3]
        let U := Poly.mul (Poly.mul (Poly.deriv b) a) D
        let V := Poly.mul (Poly.mul (Poly.deriv a) b) D
        let W := Poly.mul (Poly.mul a (Poly.deriv D)) b
        rw [p_add_assoc U (Poly.neg W), p_add_comm (Poly.neg V) W,
            ← p_add_assoc (Poly.neg W) W (Poly.neg V), p_neg_add, p_zero_add]
      rw [← p_right_distrib, hnum]
      rw [p_mul_assoc (Poly.sub _ _) D, p_mul_assoc (Poly.sub _ _) (Poly.mul D _)]
      congr 1
      rw [p_mul_comm D (Poly.mul (Poly.mul D D) D), p_mul_assoc (Poly.mul (Poly.mul D D) D) D (Poly.mul D D), p_mul_comm D (Poly.mul D D)]
    have hrearr : RatF.Eq (RatF.sub (RatF.mul (RatF.add (RatF.mul (RatF.deriv h.f3) Ar) (RatF.mul h.f3 halfA'r)) h.f0)
                                    (RatF.mul Ar (RatF.mul (RatF.deriv h.f0) h.f3)))
                          (RatF.add (RatF.mul (RatF.sub (RatF.mul (RatF.deriv ⟨b, D, hD0⟩) ⟨a, D, hD0⟩)
                                                        (RatF.mul (RatF.deriv ⟨a, D, hD0⟩) ⟨b, D, hD0⟩)) Ar)
                                    (RatF.mul (RatF.mul ⟨b, D, hD0⟩ halfA'r) ⟨a, D, hD0⟩)) := by
      refine r_trans (r_sub_congr (r_mul_congr (r_add_congr (r_mul_congr (r_deriv_congr hb_eq) (r_refl Ar)) (r_mul_congr hb_eq (r_refl halfA'r))) ha_eq)
                                  (r_mul_congr (r_refl Ar) (r_mul_congr (r_deriv_congr ha_eq) hb_eq))) ?_
      unfold RatF.sub
      refine r_trans (r_add_congr (r_right_distrib _ _ _) (r_refl _)) ?_
      refine r_trans (r_add_assoc _ _ _) (r_trans (r_add_congr (r_refl _) (r_add_comm _ _)) (r_trans (r_symm (r_add_assoc _ _ _)) ?_))
      refine r_add_congr (r_symm (r_trans (r_right_distrib _ _ _) (r_add_congr ?_ ?_))) (r_refl _)
      · exact r_trans (r_mul_assoc _ _ _) (r_trans (r_mul_congr (r_refl _) (r_mul_comm _ Ar)) (r_symm (r_mul_assoc _ Ar _)))
      · exact r_trans (r_neg_mul _ _) (r_neg_congr (r_mul_comm _ Ar))
    refine r_trans hrearr (r_trans (r_add_congr (r_mul_congr hwronsk (r_refl Ar)) (r_refl _)) ?_)
    unfold RatF.Eq RatF.add RatF.mul Ar halfA'r RatF.ofPoly M; dsimp only
    rw [p_mul_one, p_mul_one, ← p_right_distrib, p_mul_assoc]
    congr 1
    rw [p_sub_mul, p_left_distrib]
    unfold Poly.sub
    rw [p_add_assoc, p_add_comm (Poly.neg _), ← p_add_assoc]
    congr 1
    · congr 1
      · rw [p_mul_assoc (Poly.deriv b) a A, p_mul_comm a A, ← p_mul_assoc (Poly.deriv b) A a, p_mul_comm _ a]
      · rw [p_mul_comm (Poly.mul b halfA') a]
    · congr 1
      rw [p_mul_assoc (Poly.deriv a) b A, p_mul_comm b A, ← p_mul_assoc (Poly.deriv a) A b, p_mul_comm _ b]
  -- From hNr_prod, hNr_eq, hRHS_M:
  -- (N / D^2) * (2 * x) = M / D^2  =>  2 * x = M / N  =>  x = (1/2) * (M / N)!
  have h2x_eq : RatF.Eq (RatF.add (EllAlg.mul (EllAlg.deriv g) inv).f0 (EllAlg.mul (EllAlg.deriv g) inv).f0) ⟨M, N, hN0⟩ := by
    have h1 := r_trans (r_symm (r_mul_congr hNr_eq (r_refl _))) (r_trans hNr_prod hRHS_M)
    unfold RatF.Eq RatF.mul at h1; unfold RatF.Eq; dsimp only at h1 ⊢
    have hDD0 : Poly.mul D D ≠ Poly.zero F := (RatF.add ⟨a, D, hD0⟩ ⟨b, D, hD0⟩).den_ne
    apply p_mul_right_cancel hDD0
    rw [p_mul_comm (RatF.add _ _).num N]
    exact h1.trans (by rw [p_mul_comm (Poly.mul D D) (RatF.add _ _).den, ← p_mul_assoc])
  let two := F.ofNat 2
  have h2ne : two ≠ F.zero := f_ofNat_ne_zero F (by omega)
  have hx_eq : RatF.Eq (RatF.mul (RatF.const F (F.inv two)) ⟨M, N, hN0⟩) (EllAlg.mul (EllAlg.deriv g) inv).f0 := by
    refine r_trans (r_mul_congr (r_refl _) (r_symm h2x_eq)) ?_
    have h2 : RatF.Eq (RatF.add (EllAlg.mul (EllAlg.deriv g) inv).f0 (EllAlg.mul (EllAlg.deriv g) inv).f0)
                      (RatF.mul (RatF.const F two) (EllAlg.mul (EllAlg.deriv g) inv).f0) := by
      unfold RatF.Eq RatF.add RatF.mul RatF.const RatF.ofPoly; dsimp only
      rw [p_one_mul, ← p_right_distrib, p_mul_assoc]
      congr 1
      change Poly.add _ _ = Poly.mul (Poly.const F (F.add (F.add F.zero F.one) F.one)) _
      rw [F.zero_add, ← p_const_add, p_right_distrib, p_const_one_mul]
    refine r_trans (r_mul_congr (r_refl _) h2) (r_trans (r_symm (r_mul_assoc _ _ _)) ?_)
    refine r_trans (r_mul_congr (r_trans (r_ofPoly_mul _ _) ?_) (r_refl _)) (r_one_mul _)
    rw [p_const_mul_const, F.mul_comm, F.mul_inv two h2ne]; exact r_refl _
  exact goodRat_of_eq hx_eq (goodRat_const_mul (F.inv two) (goodRat_log_term F m hm0 hm1 a b hN0))

/-! ### Section 10: Pole and degree obstruction on `s^2 = (r' A + r halfA') + L` -/

private lemma no_ell_antideriv_rat (F : FieldCharZero) (m : F.α) (hm0 : m ≠ F.zero) (hm1 : m ≠ F.one)
    (r L : RatF F) (hL : GoodRat (polyA F m) L)
    (heq : RatF.Eq (RatF.mul (RatF.varS F) (RatF.varS F))
                   (RatF.add (RatF.add (RatF.mul (RatF.deriv r) (RatF.ofPoly (polyA F m)))
                                       (RatF.mul r (RatF.ofPoly (polyHalfA' F m)))) L)) : False := by
  let A := polyA F m
  let halfA' := polyHalfA' F m
  -- Reduce r = P / Q to coprime polynomials P, Q with Q ≠ 0
  obtain ⟨g, P, Q, hg0, hrnum, hrden, hcop⟩ := poly_coprime_reduce r.num r.den (Or.inr r.den_ne)
  have hQ0 : Q ≠ Poly.zero F := fun h => r.den_ne (by rw [hrden, h, p_mul_zero])
  have hr_eq : RatF.Eq r ⟨P, Q, hQ0⟩ := by
    unfold RatF.Eq; dsimp only; rw [hrnum, hrden, p_mul_comm g P, p_mul_assoc]
  -- First show polyDeg Q = 0!
  have hQdeg0 : polyDeg Q = 0 := by
    by_contra hQpos
    obtain ⟨q, hq, hqQ⟩ := exists_irred_factor Q (by omega)
    obtain ⟨e, Q0, hQ_eq, hndQ0⟩ := irred_valuation hq Q hQ0
    have he_pos : 1 ≤ e := by
      cases e with
      | zero => exfalso; rw [polyPow, p_one_mul] at hQ_eq; exact hndQ0 (hQ_eq ▸ hqQ)
      | succ _ => omega
    have hnqP : ¬ PolyDvd q P := fun hqP => coprime_not_both_dvd hq hcop hqP hqQ
    have hQ0_ne : Q0 ≠ Poly.zero F := fun h => hQ0 (by rw [hQ_eq, h, p_mul_zero])
    -- Write r' A + r halfA' = numR / (q^(e+1) * Q0^2)
    -- Wait: let's express deriv ⟨P, Q, hQ0⟩ directly!
    -- deriv ⟨P, Q, hQ0⟩ = (P' Q - P Q') / Q^2
    -- Substitute Q = q^e * Q0, Q' = q^(e-1) * (e * q' * Q0 + q * Q0')
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    let Q'red := Poly.add (Poly.mul (Poly.const F (F.ofNat (e' + 1))) (Poly.mul (Poly.deriv q) Q0))
                          (Poly.mul q (Poly.deriv Q0))
    have hQ'_eq : Poly.deriv Q = Poly.mul (polyPow q e') Q'red := by
      rw [hQ_eq, p_deriv_mul, p_pow_deriv]
      unfold Q'red
      rw [p_left_distrib]
      congr 1
      · rw [p_mul_assoc (Poly.const F _), p_mul_assoc (polyPow q e') (Poly.deriv q) Q0,
            ← p_mul_assoc (Poly.const F _) (polyPow q e'), p_mul_comm (Poly.const F _) (polyPow q e'),
            p_mul_assoc (polyPow q e')]
      · rw [polyPow, p_mul_assoc]
    let numR := Poly.add (Poly.sub (Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A)
                                   (Poly.mul (Poly.mul P Q'red) A))
                         (Poly.mul (Poly.mul P (Poly.mul q Q0)) halfA')
    let denR := Poly.mul (polyPow q (e' + 2)) (Poly.mul Q0 Q0)
    have hdenR_ne : denR ≠ Poly.zero F := fun h =>
      (p_mul_eq_zero h).elim (p_pow_ne_zero (irred_ne_zero hq) _) (fun h2 => (p_mul_eq_zero h2).elim hQ0_ne hQ0_ne)
    -- Verify RatF.Eq (r' A + r halfA') ⟨numR, denR, hdenR_ne⟩
    have hr_deriv_eq : RatF.Eq (RatF.add (RatF.mul (RatF.deriv r) (RatF.ofPoly A))
                                         (RatF.mul r (RatF.ofPoly halfA')))
                               ⟨numR, denR, hdenR_ne⟩ := by
      refine r_trans (r_add_congr (r_mul_congr (r_deriv_congr hr_eq) (r_refl _)) (r_mul_congr hr_eq (r_refl _))) ?_
      unfold RatF.Eq RatF.add RatF.mul RatF.deriv RatF.ofPoly; dsimp only
      rw [p_mul_one, p_mul_one]
      -- LHS num = ((P' Q - P Q') A) * Q + (P halfA') * (Q * Q)
      -- LHS den = (Q * Q) * Q
      -- Factor out Q = q^(e'+1) * Q0 and Q' = q^e' * Q'red!
      -- Specifically: LHS_num = (q^e' * Q) * numR and LHS_den = (q^e' * Q) * denR!
      have hQ_split : Q = Poly.mul (polyPow q e') (Poly.mul q Q0) := by
        rw [hQ_eq, polyPow, p_mul_assoc]
      have hnum_fac : Poly.add (Poly.mul (Poly.mul (Poly.sub (Poly.mul (Poly.deriv P) Q) (Poly.mul P (Poly.deriv Q))) A) Q)
                               (Poly.mul (Poly.mul P halfA') (Poly.mul Q Q)) =
                      Poly.mul (Poly.mul (polyPow q e') Q) numR := by
        unfold numR
        rw [p_left_distrib, p_mul_sub]
        congr 1
        · rw [p_sub_mul, p_sub_mul, hQ'_eq]
          congr 1
          · have h1 : Poly.mul (Poly.mul (Poly.deriv P) Q) A = Poly.mul (polyPow q e') (Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A) := by
              rw [hQ_split, ← p_mul_assoc (Poly.deriv P) (polyPow q e'), p_mul_comm (Poly.deriv P) (polyPow q e'),
                  p_mul_assoc (polyPow q e'), p_mul_assoc (polyPow q e')]
            rw [h1, p_mul_assoc (polyPow q e'), p_mul_comm _ Q, ← p_mul_assoc (polyPow q e') Q]
          · have h2 : Poly.mul (Poly.mul P (Poly.mul (polyPow q e') Q'red)) A = Poly.mul (polyPow q e') (Poly.mul (Poly.mul P Q'red) A) := by
              rw [← p_mul_assoc P (polyPow q e'), p_mul_comm P (polyPow q e'), p_mul_assoc (polyPow q e'), p_mul_assoc (polyPow q e')]
            rw [h2, p_mul_assoc (polyPow q e'), p_mul_comm _ Q, ← p_mul_assoc (polyPow q e') Q]
        · have hQQ : Poly.mul Q Q = Poly.mul (Poly.mul (polyPow q e') Q) (Poly.mul q Q0) := by
            rw [p_mul_assoc (polyPow q e') Q (Poly.mul q Q0), p_mul_comm Q (Poly.mul q Q0),
                ← p_mul_assoc (polyPow q e') (Poly.mul q Q0) Q, ← hQ_split]
          rw [p_mul_assoc P halfA', p_mul_comm halfA' (Poly.mul Q Q), ← p_mul_assoc P, hQQ,
              ← p_mul_assoc P, p_mul_comm P (Poly.mul (polyPow q e') Q),
              p_mul_assoc (Poly.mul (polyPow q e') Q) P (Poly.mul q Q0), p_mul_assoc (Poly.mul (polyPow q e') Q)]
      have hden_fac : Poly.mul (Poly.mul Q Q) Q = Poly.mul (Poly.mul (polyPow q e') Q) denR := by
        unfold denR
        have hQQ : Poly.mul Q Q = Poly.mul (polyPow q e') (Poly.mul (polyPow q (e' + 2)) (Poly.mul Q0 Q0)) := by
          rw [hQ_eq]
          have hpow : Poly.mul (polyPow q (e' + 1)) (polyPow q (e' + 1)) = Poly.mul (polyPow q e') (polyPow q (e' + 2)) := by
            show Poly.mul (Poly.mul (polyPow q e') q) (polyPow q (e' + 1)) =
                 Poly.mul (polyPow q e') (Poly.mul (polyPow q (e' + 1)) q)
            rw [p_mul_assoc, p_mul_comm q (polyPow q (e' + 1))]
          rw [p_mul_assoc (polyPow q (e' + 1)) Q0, ← p_mul_assoc Q0 (polyPow q (e' + 1)) Q0,
              p_mul_comm Q0 (polyPow q (e' + 1)), p_mul_assoc (polyPow q (e' + 1)) Q0 Q0,
              ← p_mul_assoc (polyPow q (e' + 1)), hpow, p_mul_assoc]
        rw [hQQ, p_mul_comm (Poly.mul (polyPow q e') _) Q, ← p_mul_assoc Q (polyPow q e'),
            p_mul_comm Q (polyPow q e'), p_mul_assoc]
      rw [hnum_fac, hden_fac, p_mul_assoc, p_mul_comm (Poly.mul (polyPow q e') Q) (Poly.mul numR denR), p_mul_assoc numR denR, p_mul_comm denR (Poly.mul (polyPow q e') Q)]
    -- Now split on PolyDvd q A vs ¬ PolyDvd q A!
    by_cases hqA : PolyDvd q A
    · -- Case q | A: A = q * A0, q ∤ A0 (by squarefreeness), 2 * (r' A + r halfA') has pole of order e'+1 ≥ 1 at q,
      -- contradicting GoodRat A L (which says L = u/v with q ∤ v)!
      obtain ⟨A0, hA0_eq⟩ := hqA
      have hndA0 : ¬ PolyDvd q A0 := fun ⟨A1, hA1⟩ =>
        polyA_bezout_squarefree F m hm1 hq ⟨A1, by change A = _; rw [hA0_eq, hA1, ← p_mul_assoc]⟩
      obtain ⟨u, v, hv0, hL_eq, hndv⟩ := (hL.2 q hq).1 ⟨A0, hA0_eq⟩
      -- Multiply 2 * numR = q * numR2 where numR2 ≡ (1 - 2(e'+1)) * P * Q0 * q' * A0 (mod q)
      let two := Poly.const F (F.ofNat 2)
      have htwo_add : ∀ p : Poly F, Poly.add p p = Poly.mul two p := by
        intro p; change _ = Poly.mul (Poly.const F (F.add (F.add F.zero F.one) F.one)) p
        rw [F.zero_add, ← p_const_add, p_right_distrib, p_const_one_mul]
      have h2half : Poly.mul two halfA' = Poly.add (Poly.mul (Poly.deriv q) A0) (Poly.mul q (Poly.deriv A0)) := by
        have h2A : Poly.add halfA' halfA' = Poly.deriv A := poly_halfA'_double F m
        rw [← htwo_add, h2A, hA0_eq, p_deriv_mul]
      -- From heq, hr_deriv_eq, hL_eq:
      -- s^2 = numR / denR + u / v  =>  (s^2 * v - u) * denR = numR * v
      -- Multiply by 2: 2 * (s^2 * v - u) * (q^(e'+2) * Q0^2) = (2 * numR) * v
      -- Cancel one factor of q: 2 * (s^2 * v - u) * (q^(e'+1) * Q0^2) = numR2 * v!
      let numR2 := Poly.add (Poly.sub (Poly.mul two (Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A0))
                                      (Poly.mul two (Poly.mul (Poly.mul P Q'red) A0)))
                            (Poly.mul (Poly.mul P Q0) (Poly.add (Poly.mul (Poly.deriv q) A0) (Poly.mul q (Poly.deriv A0))))
      have h2numR : Poly.mul two numR = Poly.mul q numR2 := by
        unfold numR numR2
        rw [p_left_distrib two, p_mul_sub two, p_left_distrib q, p_mul_sub q]
        congr 1
        · congr 1
          · rw [hA0_eq, ← p_mul_assoc (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) q A0,
                p_mul_comm (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) q,
                p_mul_assoc q, ← p_mul_assoc two q, p_mul_comm two q, p_mul_assoc q two]
          · rw [hA0_eq, ← p_mul_assoc (Poly.mul P Q'red) q A0,
                p_mul_comm (Poly.mul P Q'red) q, p_mul_assoc q,
                ← p_mul_assoc two q, p_mul_comm two q, p_mul_assoc q two]
        · rw [← h2half, ← p_mul_assoc two, p_mul_comm two (Poly.mul P (Poly.mul q Q0)),
              p_mul_assoc (Poly.mul P (Poly.mul q Q0)) two halfA',
              ← p_mul_assoc P q Q0, p_mul_comm P q, p_mul_assoc q P Q0, p_mul_assoc q (Poly.mul P Q0)]
      -- Show q ∤ numR2!
      have hnd_numR2 : ¬ PolyDvd q numR2 := by
        intro hq_numR2
        -- Reduce numR2 mod q: all terms with explicit `q` are div by q, leaving
        -- (1 - 2(e'+1)) * P * Q0 * q' * A0
        have hterm1 : PolyDvd q (Poly.mul two (Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A0)) :=
          dvd_mul_left _ (dvd_mul_right _ (dvd_mul_left _ (dvd_mul_right _ (dvd_refl q))))
        have hterm3b : PolyDvd q (Poly.mul (Poly.mul P Q0) (Poly.mul q (Poly.deriv A0))) :=
          dvd_mul_left _ (dvd_mul_right _ (dvd_refl q))
        have hterm2b : PolyDvd q (Poly.mul two (Poly.mul (Poly.mul P (Poly.mul q (Poly.deriv Q0))) A0)) :=
          dvd_mul_left _ (dvd_mul_right _ (dvd_mul_left _ (dvd_mul_right _ (dvd_refl q))))
        -- Isolate the non-q part:
        let ccoeff := F.sub F.one (F.mul (F.ofNat 2) (F.ofNat (e' + 1)))
        let rem := Poly.mul (Poly.const F ccoeff) (Poly.mul (Poly.mul P Q0) (Poly.mul (Poly.deriv q) A0))
        have hq_rem : PolyDvd q rem := by
          -- Express rem = numR2 - hterm1 + hterm2b - hterm3b!
          have hrem_eq : Poly.add (Poly.sub numR2 (Poly.mul two (Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A0)))
                                  (Poly.sub (Poly.mul two (Poly.mul (Poly.mul P (Poly.mul q (Poly.deriv Q0))) A0))
                                            (Poly.mul (Poly.mul P Q0) (Poly.mul q (Poly.deriv A0)))) = rem := by
            unfold numR2 Q'red rem ccoeff
            rw [p_left_distrib P, p_right_distrib, p_left_distrib two, p_left_distrib (Poly.mul P Q0)]
            let X1 := Poly.mul two (Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A0)
            let X2a := Poly.mul two (Poly.mul (Poly.mul P (Poly.mul (Poly.const F (F.ofNat (e' + 1))) (Poly.mul (Poly.deriv q) Q0))) A0)
            let X2b := Poly.mul two (Poly.mul (Poly.mul P (Poly.mul q (Poly.deriv Q0))) A0)
            let X3a := Poly.mul (Poly.mul P Q0) (Poly.mul (Poly.deriv q) A0)
            let X3b := Poly.mul (Poly.mul P Q0) (Poly.mul q (Poly.deriv A0))
            have hsimp : Poly.add (Poly.sub (Poly.add (Poly.sub X1 (Poly.add X2a X2b)) (Poly.add X3a X3b)) X1) (Poly.sub X2b X3b) =
                         Poly.sub X3a X2a := by
              unfold Poly.sub
              rw [p_neg_add_distrib, p_add_comm X1 (Poly.add (Poly.neg X2a) (Poly.neg X2b)),
                  p_add_assoc (Poly.add (Poly.neg X2a) (Poly.neg X2b)) X1,
                  p_add_comm X1 (Poly.add X3a X3b), ← p_add_assoc (Poly.add (Poly.neg X2a) (Poly.neg X2b)),
                  p_add_assoc _ X1 (Poly.neg X1), p_add_neg, p_add_zero,
                  p_add_assoc (Poly.neg X2a) (Poly.neg X2b), p_add_assoc (Poly.neg X2a),
                  p_add_comm (Poly.neg X2b) (Poly.add X3a X3b),
                  p_add_assoc (Poly.add X3a X3b) (Poly.neg X2b),
                  ← p_add_assoc (Poly.neg X2b) X2b (Poly.neg X3b), p_neg_add, p_zero_add,
                  p_add_assoc X3a X3b (Poly.neg X3b), p_add_neg, p_add_zero, p_add_comm]
            rw [hsimp]
            have hX2a : X2a = Poly.mul (Poly.const F (F.mul (F.ofNat 2) (F.ofNat (e' + 1)))) X3a := by
              unfold X2a X3a two
              rw [← p_const_mul_const, p_mul_assoc (Poly.const F (F.ofNat 2))]
              congr 1
              rw [← p_mul_assoc P (Poly.const F (F.ofNat (e' + 1))),
                  p_mul_comm P (Poly.const F (F.ofNat (e' + 1))),
                  p_mul_assoc (Poly.const F (F.ofNat (e' + 1))),
                  p_mul_assoc (Poly.const F (F.ofNat (e' + 1)))]
              congr 1
              rw [p_mul_comm (Poly.deriv q) Q0, ← p_mul_assoc P Q0 (Poly.deriv q), p_mul_assoc]
            rw [hX2a]
            unfold FieldCharZero.sub Poly.sub
            rw [← p_const_add, p_right_distrib, p_const_one_mul, ← p_const_neg, p_neg_mul]
          rw [← hrem_eq]
          exact dvd_add (dvd_sub hq_numR2 hterm1) (dvd_sub hterm2b hterm3b)
        -- Show ccoeff ≠ 0: 1 - 2(e'+1) = -(2e' + 1) ≠ 0!
        have hcc_ne : ccoeff ≠ F.zero := by
          intro h0
          have h1 : F.one = F.mul (F.ofNat 2) (F.ofNat (e' + 1)) := f_sub_eq_zero F h0
          have h2 : F.mul (F.ofNat 2) (F.ofNat (e' + 1)) = F.ofNat (2 * (e' + 1)) := by
            change F.mul (F.add (F.add F.zero F.one) F.one) _ = _
            rw [F.zero_add, f_right_distrib, F.one_mul, ← f_ofNat_add]
            congr 1; omega
          rw [h2] at h1
          have h3 : F.ofNat (2 * e' + 1) = F.zero := by
            have hadd : F.add (F.ofNat (2 * e' + 1)) F.one = F.ofNat (2 * (e' + 1)) := by
              have hn : 2 * (e' + 1) = (2 * e' + 1) + 1 := by omega
              rw [hn]; rfl
            rw [← h1] at hadd
            exact f_add_right_cancel F (hadd.trans (F.zero_add F.one).symm)
          exact f_ofNat_ne_zero F (by omega) h3
        rcases irred_dvd_mul hq hq_rem with h1 | h2
        · exact irred_not_dvd_const hq hcc_ne h1
        · rcases irred_dvd_mul hq h2 with h3 | h4
          · exact (irred_dvd_mul hq h3).elim hnqP hndQ0
          · exact (irred_dvd_mul hq h4).elim (irred_not_dvd_deriv hq) hndA0
      -- Now derive q | v from the cross-multiplied equation!
      have heq' : RatF.Eq (RatF.sub (RatF.mul (RatF.varS F) (RatF.varS F)) ⟨u, v, hv0⟩)
                          ⟨numR, denR, hdenR_ne⟩ := by
        -- From s^2 = numR/denR + u/v
        have h1 : RatF.Eq (RatF.mul (RatF.varS F) (RatF.varS F))
                          (RatF.add ⟨numR, denR, hdenR_ne⟩ ⟨u, v, hv0⟩) :=
          r_trans heq (r_add_congr hr_deriv_eq hL_eq)
        have h2 := r_add_congr h1 (r_refl (RatF.neg ⟨u, v, hv0⟩))
        exact r_trans h2 (r_trans (r_add_assoc _ _ _) (r_trans (r_add_congr (r_refl _) (r_add_neg _)) (r_add_zero _)))
      -- Cross-multiply and multiply by 2:
      have hcross : Poly.mul (Poly.mul two (RatF.sub (RatF.mul (RatF.varS F) (RatF.varS F)) ⟨u, v, hv0⟩).num) denR =
                    Poly.mul (Poly.mul two numR) (RatF.sub (RatF.mul (RatF.varS F) (RatF.varS F)) ⟨u, v, hv0⟩).den := by
        unfold RatF.Eq at heq'; dsimp only at heq'
        rw [p_mul_assoc two, heq', p_mul_assoc two]
      -- Note (RatF.sub s^2 ⟨u, v, hv0⟩).den = (1 * 1) * v = v!
      have hden_sub : (RatF.sub (RatF.mul (RatF.varS F) (RatF.varS F)) ⟨u, v, hv0⟩).den = v := by
        unfold RatF.sub RatF.add RatF.neg RatF.mul RatF.varS RatF.ofPoly; dsimp only
        rw [p_one_mul, p_one_mul]
      rw [hden_sub, h2numR] at hcross
      -- Cancel q from both sides: denR = q * (q^(e'+1) * Q0^2)
      have hdenR_q : denR = Poly.mul q (Poly.mul (polyPow q (e' + 1)) (Poly.mul Q0 Q0)) := by
        unfold denR; rw [polyPow, p_mul_comm (polyPow q (e' + 1)) q, p_mul_assoc]
      rw [hdenR_q, ← p_mul_assoc _ q, p_mul_comm _ q, p_mul_assoc q, p_mul_assoc q numR2 v] at hcross
      have hcancel := p_mul_left_cancel (irred_ne_zero hq) hcross
      have hq_nv : PolyDvd q (Poly.mul numR2 v) := by
        rw [← hcancel]
        exact dvd_mul_left _ (dvd_mul_right _ ⟨polyPow q e', by rw [polyPow, p_mul_comm]⟩)
      exact (irred_dvd_mul hq hq_nv).elim hnd_numR2 hndv
    · -- Case q ∤ A: numR ≡ -(e'+1) * P * q' * Q0 * A (mod q), so q ∤ numR,
      -- and q^2 | denR forces q^2 | v, contradicting GoodRat A L!
      obtain ⟨u, v, hv0, hL_eq, hndv2⟩ := (hL.2 q hq).2 hqA
      have hnd_numR : ¬ PolyDvd q numR := by
        intro hq_numR
        have ht1 : PolyDvd q (Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A) :=
          dvd_mul_right _ (dvd_mul_left _ (dvd_mul_right _ (dvd_refl q)))
        have ht3 : PolyDvd q (Poly.mul (Poly.mul P (Poly.mul q Q0)) halfA') :=
          dvd_mul_right _ (dvd_mul_left _ (dvd_mul_right _ (dvd_refl q)))
        have ht2b : PolyDvd q (Poly.mul (Poly.mul P (Poly.mul q (Poly.deriv Q0))) A) :=
          dvd_mul_right _ (dvd_mul_left _ (dvd_mul_right _ (dvd_refl q)))
        have hq_rem : PolyDvd q (Poly.mul (Poly.const F (F.ofNat (e' + 1))) (Poly.mul P (Poly.mul (Poly.deriv q) (Poly.mul Q0 A)))) := by
          -- numR = ht1 - (rem + ht2b) + ht3 => rem = ht1 + ht3 - ht2b - numR!
          have hrem_eq : Poly.sub (Poly.sub (Poly.add (Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A)
                                                      (Poly.mul (Poly.mul P (Poly.mul q Q0)) halfA'))
                                            (Poly.mul (Poly.mul P (Poly.mul q (Poly.deriv Q0))) A))
                                  numR =
                         Poly.mul (Poly.const F (F.ofNat (e' + 1))) (Poly.mul P (Poly.mul (Poly.deriv q) (Poly.mul Q0 A))) := by
            unfold numR Q'red
            rw [p_left_distrib P, p_right_distrib]
            let Y1 := Poly.mul (Poly.mul (Poly.deriv P) (Poly.mul q Q0)) A
            let Y2a := Poly.mul (Poly.mul P (Poly.mul (Poly.const F (F.ofNat (e' + 1))) (Poly.mul (Poly.deriv q) Q0))) A
            let Y2b := Poly.mul (Poly.mul P (Poly.mul q (Poly.deriv Q0))) A
            let Y3 := Poly.mul (Poly.mul P (Poly.mul q Q0)) halfA'
            have hsimp : Poly.sub (Poly.sub (Poly.add Y1 Y3) Y2b) (Poly.add (Poly.sub Y1 (Poly.add Y2a Y2b)) Y3) = Y2a := by
              unfold Poly.sub
              rw [p_neg_add_distrib, p_neg_add_distrib, p_neg_add_distrib, p_neg_add_distrib, p_neg_neg, p_neg_neg,
                  p_add_comm (Poly.neg Y1) (Poly.add Y2a Y2b),
                  p_add_assoc (Poly.add Y2a Y2b) (Poly.neg Y1) (Poly.neg Y3),
                  ← p_add_assoc (Poly.add (Poly.add Y1 Y3) (Poly.neg Y2b)) (Poly.add Y2a Y2b),
                  p_add_assoc (Poly.add Y1 Y3) (Poly.neg Y2b) (Poly.add Y2a Y2b),
                  p_add_comm Y2a Y2b, ← p_add_assoc (Poly.neg Y2b) Y2b Y2a, p_neg_add, p_zero_add,
                  p_add_assoc (Poly.add Y1 Y3) Y2a, p_add_comm Y2a (Poly.add (Poly.neg Y1) (Poly.neg Y3)),
                  ← p_add_assoc (Poly.add Y1 Y3), ← p_neg_add_distrib Y1 Y3, p_add_neg, p_zero_add]
            rw [hsimp]
            unfold Y2a
            rw [← p_mul_assoc P (Poly.const F (F.ofNat (e' + 1))), p_mul_comm P (Poly.const F (F.ofNat (e' + 1))),
                p_mul_assoc (Poly.const F (F.ofNat (e' + 1))), p_mul_assoc (Poly.const F (F.ofNat (e' + 1))),
                p_mul_assoc P, p_mul_assoc (Poly.deriv q)]
          rw [← hrem_eq]
          exact dvd_sub (dvd_sub (dvd_add ht1 ht3) ht2b) hq_numR
        rcases irred_dvd_mul hq hq_rem with h1 | h2
        · exact irred_not_dvd_const hq (f_ofNat_ne_zero F (by omega)) h1
        · rcases irred_dvd_mul hq h2 with h3 | h4
          · exact hnqP h3
          · rcases irred_dvd_mul hq h4 with h5 | h6
            · exact irred_not_dvd_deriv hq h5
            · exact (irred_dvd_mul hq h6).elim hndQ0 hqA
      have heq' : RatF.Eq (RatF.sub (RatF.mul (RatF.varS F) (RatF.varS F)) ⟨u, v, hv0⟩)
                          ⟨numR, denR, hdenR_ne⟩ := by
        have h1 : RatF.Eq (RatF.mul (RatF.varS F) (RatF.varS F))
                          (RatF.add ⟨numR, denR, hdenR_ne⟩ ⟨u, v, hv0⟩) :=
          r_trans heq (r_add_congr hr_deriv_eq hL_eq)
        have h2 := r_add_congr h1 (r_refl (RatF.neg ⟨u, v, hv0⟩))
        exact r_trans h2 (r_trans (r_add_assoc _ _ _) (r_trans (r_add_congr (r_refl _) (r_add_neg _)) (r_add_zero _)))
      have hden_sub : (RatF.sub (RatF.mul (RatF.varS F) (RatF.varS F)) ⟨u, v, hv0⟩).den = v := by
        unfold RatF.sub RatF.add RatF.neg RatF.mul RatF.varS RatF.ofPoly; dsimp only
        rw [p_one_mul, p_one_mul]
      unfold RatF.Eq at heq'; dsimp only at heq'
      rw [hden_sub] at heq'
      -- q^2 | denR => q^2 | numR * v; since q ∤ numR, q^2 | v!
      have hqq_denR : PolyDvd (Poly.mul q q) denR := ⟨Poly.mul (polyPow q e') (Poly.mul Q0 Q0), by
        unfold denR; rw [polyPow, polyPow, p_mul_assoc (polyPow q e') q q,
                         p_mul_comm (polyPow q e') (Poly.mul q q), p_mul_assoc]⟩
      have hqq_nv : PolyDvd (Poly.mul q q) (Poly.mul numR v) := by
        rw [← heq']; exact dvd_mul_left _ hqq_denR
      have hqv : PolyDvd q v :=
        (irred_dvd_mul hq (dvd_trans ⟨q, rfl⟩ hqq_nv)).resolve_left hnd_numR
      obtain ⟨v1, rfl⟩ := hqv
      obtain ⟨z, hz⟩ := hqq_nv
      have hz' : Poly.mul numR v1 = Poly.mul q z :=
        p_mul_left_cancel (irred_ne_zero hq) (by
          rw [← p_mul_assoc q numR v1, p_mul_comm q numR, p_mul_assoc numR q v1, hz, p_mul_assoc])
      have hqv1 : PolyDvd q v1 := (irred_dvd_mul hq ⟨z, hz'⟩).resolve_left hnd_numR
      obtain ⟨v2, rfl⟩ := hqv1
      exact hndv2 ⟨v2, (p_mul_assoc q q v2).symm⟩
  -- Step B: Now polyDeg Q = 0, so r = ofPoly R for a polynomial R!
  let c0 := Q.coeff 0
  have hQc : Q = Poly.const F c0 := p_eq_const_of_deg_zero Q hQdeg0
  have hQ0c : c0 ≠ F.zero := by have := p_coeff_deg_ne_zero hQ0; rwa [hQdeg0] at this
  let R := Poly.mul (Poly.const F (F.inv c0)) P
  have hr_poly : RatF.Eq r (RatF.ofPoly R) := by
    refine r_trans hr_eq ?_
    unfold RatF.Eq RatF.ofPoly R; dsimp only
    rw [p_mul_one, hQc, p_mul_comm (Poly.const F (F.inv c0)) P, p_mul_assoc,
        p_const_mul_const, F.mul_comm, F.mul_inv _ hQ0c]; exact (p_mul_one P).symm
  -- Hence T := s^2 - (R' A + R halfA') satisfies GoodRat A (ofPoly T), so T = 0 ∨ polyDeg T ≤ 1!
  let T := Poly.sub (Poly.mul (Poly.varS F) (Poly.varS F))
                    (Poly.add (Poly.mul (Poly.deriv R) A) (Poly.mul R halfA'))
  have hT_eq : RatF.Eq L (RatF.ofPoly T) := by
    have hD : RatF.Eq (RatF.add (RatF.mul (RatF.deriv r) (RatF.ofPoly A)) (RatF.mul r (RatF.ofPoly halfA')))
                      (RatF.ofPoly (Poly.add (Poly.mul (Poly.deriv R) A) (Poly.mul R halfA'))) :=
      r_trans (r_add_congr (r_mul_congr (r_trans (r_deriv_congr hr_poly) (r_ofPoly_deriv R)) (r_refl _))
                           (r_mul_congr hr_poly (r_refl _)))
              (r_trans (r_add_congr (r_ofPoly_mul _ _) (r_ofPoly_mul _ _)) (r_ofPoly_add _ _))
    have h1 : RatF.Eq (RatF.ofPoly (Poly.mul (Poly.varS F) (Poly.varS F)))
                      (RatF.add (RatF.ofPoly (Poly.add (Poly.mul (Poly.deriv R) A) (Poly.mul R halfA'))) L) :=
      r_trans (r_symm (r_ofPoly_mul _ _)) (r_trans heq (r_add_congr hD (r_refl L)))
    have h2 : RatF.Eq (RatF.sub (RatF.ofPoly (Poly.mul (Poly.varS F) (Poly.varS F)))
                                (RatF.ofPoly (Poly.add (Poly.mul (Poly.deriv R) A) (Poly.mul R halfA')))) L := by
      have h3 := r_add_congr h1 (r_refl (RatF.neg (RatF.ofPoly (Poly.add (Poly.mul (Poly.deriv R) A) (Poly.mul R halfA')))))
      refine r_trans h3 (r_trans (r_add_congr (r_add_comm _ _) (r_refl _)) ?_)
      exact r_trans (r_add_assoc _ _ _) (r_trans (r_add_congr (r_refl L) (r_add_neg _)) (r_add_zero L))
    exact r_trans (r_symm h2) (r_ofPoly_sub _ _)
  have hT_good : GoodRat A (RatF.ofPoly T) := goodRat_of_eq hT_eq hL
  have hT_deg : T = Poly.zero F ∨ polyDeg T ≤ 1 := by
    rcases hT_good.1 with h0 | hle
    · exact Or.inl h0
    · right; simpa [RatF.ofPoly, Poly.one, p_deg_const] using hle
  -- Now contradict hT_deg!
  have hAdeg := polyA_deg F m hm0
  have hhdeg := polyHalfA'_deg F m hm0
  by_cases hR0 : R = Poly.zero F
  · -- T = s^2, which has coeff 2 = 1 ≠ 0!
    have hTs2 : T = Poly.mul (Poly.varS F) (Poly.varS F) := by
      unfold T; rw [hR0, p_deriv_zero, p_zero_mul, p_zero_mul, p_zero_add]
      unfold Poly.sub; rw [p_neg_zero, p_add_zero]
    have hT2 : T.coeff 2 = F.one := by
      rw [hTs2]
      show F.finSum 3 (fun i => F.mul ((Poly.varS F).coeff i) ((Poly.varS F).coeff (2 - i))) = F.one
      rw [f_finSum_single F 3 _ 1 (by omega)]
      · exact F.one_mul F.one
      · intro i hi hne
        have : (Poly.varS F).coeff i = F.zero := by cases i with | zero => rfl | succ j => cases j with | zero => omega | succ _ => rfl
        rw [this, f_zero_mul]
    rcases hT_deg with h0 | hle
    · rw [h0] at hT2; exact F.zero_ne_one hT2
    · exact F.zero_ne_one ((p_coeff_gt_deg T (by omega)).symm.trans hT2)
  · -- R ≠ 0 of degree d: compute T.coeff (d + 3) = -((d + 2) * R.coeff d * m) ≠ 0!
    let d := polyDeg R
    have hcoef_RA : (Poly.mul (Poly.deriv R) A).coeff (d + 3) = F.mul (F.mul (F.ofNat d) (R.coeff d)) m := by
      cases hd : d with
      | zero =>
        have hdR0 : Poly.deriv R = Poly.zero F := by rw [p_eq_const_of_deg_zero R hd]; exact p_deriv_const _
        rw [hdR0, p_zero_mul, f_ofNat_zero, f_zero_mul, f_zero_mul]; rfl
      | succ d' =>
        have hdR_ne : Poly.deriv R ≠ Poly.zero F := p_deriv_ne_zero_of_deg_pos (by omega)
        have hdR_deg : polyDeg (Poly.deriv R) = d' := by
          apply p_deg_eq_of_spec
          · show F.mul (F.ofNat (d' + 1)) (R.coeff (d' + 1)) ≠ F.zero
            rw [← hd]; exact f_mul_ne_zero F (f_ofNat_ne_zero F (by omega)) (p_coeff_deg_ne_zero hR0)
          · intro n hn
            show F.mul (F.ofNat (n + 1)) (R.coeff (n + 1)) = F.zero
            rw [p_coeff_gt_deg R (by omega), f_mul_zero]
        have hmul := p_mul_coeff_deg (Poly.deriv R) A
        rw [hdR_deg, hAdeg.1, hAdeg.2] at hmul
        have hidx : d' + 4 = d' + 1 + 3 := by omega
        rw [hidx] at hmul
        exact hmul
    have hcoef_Rh : (Poly.mul R halfA').coeff (d + 3) = F.mul (R.coeff d) (F.mul (F.ofNat 2) m) := by
      have hmul := p_mul_coeff_deg R halfA'
      rw [hhdeg.1, hhdeg.2] at hmul
      exact hmul
    have hcoef_s2 : (Poly.mul (Poly.varS F) (Poly.varS F)).coeff (d + 3) = F.zero := by
      apply f_finSum_zero F (d + 3 + 1); intro i hi
      by_cases h1 : i = 1
      · subst h1
        have : (Poly.varS F).coeff (d + 3 - 1) = F.zero := by
          have h2 : d + 3 - 1 = d + 2 := by omega
          rw [h2]; rfl
        rw [this, f_mul_zero]
      · have : (Poly.varS F).coeff i = F.zero := by cases i with | zero => rfl | succ j => cases j with | zero => omega | succ _ => rfl
        rw [this, f_zero_mul]
    have hT_c : T.coeff (d + 3) = F.neg (F.mul (F.ofNat (d + 2)) (F.mul (R.coeff d) m)) := by
      show F.add ((Poly.mul (Poly.varS F) (Poly.varS F)).coeff (d + 3))
                 (F.neg (F.add ((Poly.mul (Poly.deriv R) A).coeff (d + 3))
                               ((Poly.mul R halfA').coeff (d + 3)))) = _
      rw [hcoef_s2, F.zero_add, hcoef_RA, hcoef_Rh]
      congr 1
      rw [F.mul_assoc (F.ofNat d), ← F.mul_assoc (R.coeff d) (F.ofNat 2) m,
          F.mul_comm (R.coeff d) (F.ofNat 2), F.mul_assoc (F.ofNat 2),
          ← f_right_distrib, ← f_ofNat_add]
    have hT_cne : T.coeff (d + 3) ≠ F.zero := by
      rw [hT_c]
      intro h0
      have h1 := congrArg F.neg h0
      rw [f_neg_neg, f_neg_zero] at h1
      exact f_mul_ne_zero F (f_ofNat_ne_zero F (by omega)) (f_mul_ne_zero F (p_coeff_deg_ne_zero hR0) hm0) h1
    rcases hT_deg with h0 | hle
    · rw [h0] at hT_cne; exact hT_cne rfl
    · exact hT_cne (p_coeff_gt_deg T (by omega))

/-! ### Section 11: Main proof assembly -/

private lemma main_proof : type_of% @OMA.S_mo_458836.main := by
  intro F m hm0 hm1
  refine ⟨ell_part1 F m, ?_⟩
  rintro ⟨g0, logs, hunits, heq⟩
  have hL_aux : ∀ ls : List (F.α × EllAlg F m × EllAlg F m),
      (∀ t ∈ ls, EllAlg.Eq (EllAlg.mul t.2.1 t.2.2) (EllAlg.one F m)) →
      GoodRat (polyA F m) (EllAlg.logSum ls).f0 := by
    intro ls
    induction ls with
    | nil => intro _; exact goodRat_zero (polyA F m)
    | cons hd tl ih =>
      intro hls
      rcases hd with ⟨c, g, inv⟩
      have hu : EllAlg.Eq (EllAlg.mul g inv) (EllAlg.one F m) := hls (c, g, inv) (List.Mem.head _)
      have htl : GoodRat (polyA F m) (EllAlg.logSum tl).f0 := ih (fun t ht => hls t (List.Mem.tail _ ht))
      have hterm : GoodRat (polyA F m) (EllAlg.mul (EllAlg.const F m c) (EllAlg.mul (EllAlg.deriv g) inv)).f0 := by
        have h1 := goodRat_const_mul c (ell_log_term_good F m hm0 hm1 g inv hu)
        refine goodRat_of_eq ?_ h1
        -- (EllAlg.mul (EllAlg.const F m c) x).f0 = RatF.mul (RatF.const F c) x.f0
        unfold EllAlg.mul EllAlg.const; dsimp only
        have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
        have hzadd : ∀ x y : RatF F, RatF.Eq x (RatF.zero F) → RatF.Eq y (RatF.zero F) →
            RatF.Eq (RatF.add x y) (RatF.zero F) := fun x y hx hy => r_trans (r_add_congr hx hy) (r_zero_add _)
        have hzmulL : ∀ x y : RatF F, RatF.Eq x (RatF.zero F) → RatF.Eq (RatF.mul x y) (RatF.zero F) :=
          fun x y hx => r_trans (r_mul_congr hx (r_refl y)) (r_zero_mul y)
        have hzmulR : ∀ x y : RatF F, RatF.Eq y (RatF.zero F) → RatF.Eq (RatF.mul x y) (RatF.zero F) :=
          fun x y hy => r_trans (r_mul_congr (r_refl x) hy) (r_mul_zero x)
        exact r_symm (r_trans (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))
          (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _))
      exact goodRat_add hterm htl
  have hL : GoodRat (polyA F m) (EllAlg.logSum logs).f0 := hL_aux logs hunits
  -- Extract f0 component of heq!
  have hf0 : RatF.Eq (RatF.mul (RatF.varS F) (RatF.varS F))
                     (RatF.add (RatF.add (RatF.mul (RatF.deriv g0.f3) (RatF.ofPoly (polyA F m)))
                                         (RatF.mul g0.f3 (RatF.ofPoly (polyHalfA' F m))))
                               (EllAlg.logSum logs).f0) := by
    have h0 := heq.1
    have hsn2 : RatF.Eq (EllAlg.mul (EllAlg.sn F m) (EllAlg.sn F m)).f0 (RatF.mul (RatF.varS F) (RatF.varS F)) := by
      unfold EllAlg.mul EllAlg.sn; dsimp only
      have hz0 : RatF.Eq (RatF.zero F) (RatF.zero F) := rfl
      have hzadd : ∀ x y : RatF F, RatF.Eq x (RatF.zero F) → RatF.Eq y (RatF.zero F) →
          RatF.Eq (RatF.add x y) (RatF.zero F) := fun x y hx hy => r_trans (r_add_congr hx hy) (r_zero_add _)
      have hzmulL : ∀ x y : RatF F, RatF.Eq x (RatF.zero F) → RatF.Eq (RatF.mul x y) (RatF.zero F) :=
        fun x y hx => r_trans (r_mul_congr hx (r_refl y)) (r_zero_mul y)
      have hzmulR : ∀ x y : RatF F, RatF.Eq y (RatF.zero F) → RatF.Eq (RatF.mul x y) (RatF.zero F) :=
        fun x y hy => r_trans (r_mul_congr (r_refl x) hy) (r_mul_zero x)
      exact r_trans (r_add_congr (r_trans (r_add_congr (r_refl _) (hzmulR _ _ (hzmulL _ _ hz0))) (r_add_zero _))
        (hzadd _ _ (hzmulR _ _ (hzmulL _ _ hz0)) (hzmulR _ _ (hzmulL _ _ hz0)))) (r_add_zero _)
    have hdg0 : RatF.Eq (EllAlg.deriv g0).f0
                        (RatF.add (RatF.mul (RatF.deriv g0.f3) (RatF.ofPoly (polyA F m)))
                                  (RatF.mul g0.f3 (RatF.ofPoly (polyHalfA' F m)))) := by
      unfold EllAlg.deriv polyA polyHalfA'; dsimp only
      exact r_add_congr (r_mul_congr (r_refl _) (r_ofPoly_mul _ _))
                        (r_mul_congr (r_refl _) (r_trans (r_neg_congr (r_ofPoly_mul _ _)) (r_ofPoly_neg _)))
    exact r_trans (r_symm hsn2) (r_trans h0 (r_add_congr hdg0 (r_refl _)))
  exact no_ell_antideriv_rat F m hm0 hm1 g0.f3 (EllAlg.logSum logs).f0 hL hf0

end OMA.P_mo_458836

open OMA.S_mo_458836 OMA.P_mo_458836 in
theorem OMA.solution : type_of% @OMA.S_mo_458836.main :=
  main_proof
