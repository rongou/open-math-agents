import OMAReductions.R_Erdos78_erdos_78_R1

-- Step Erdos78.erdos_78.R1.H3: hypothesis H3 of reduction Erdos78.erdos_78.R1
-- Credit: @vincentkoc
-- H3: (xs, u, v) ↦ (List.replicate (2 ^ Nat.size xs.length) true, u, v) is polynomial time.
-- A hand-built five-stack TM2 machine. The step-budget bookkeeping (`q0`) follows the
-- style of @adammcarter's padding machine for the strongly explicit variant.

open ComplexityTheory
open Turing Computability

namespace Erdos78R1Pad

-- Reachability within a step budget.

def q0 {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma q0.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    q0 f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma q0.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : q0 f a (some b) m₁) (h₂ : q0 f b c m₂) : q0 f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma q0.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : q0 f a b m) (hm : m ≤ m') : q0 f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

-- The machine. Stack `M` holds input and output; `A`, `B` halve the element count,
-- `C`, `D` double a unary counter.

inductive Stk | M | A | B | C | D
  deriving DecidableEq

instance : Fintype Stk :=
  ⟨{.M, .A, .B, .C, .D}, by intro x; cases x <;> simp⟩

inductive Lab | p0 | p1 | p2 | chk | h | pB | dbl | pD | o0 | o
  deriving DecidableEq

instance : Fintype Lab :=
  ⟨{.p0, .p1, .p2, .chk, .h, .pB, .dbl, .pD, .o0, .o}, by intro x; cases x <;> simp⟩

abbrev q1 : Stk → Type := fun _ => Bool

abbrev q2 := TM2.Stmt q1 Lab (Option Bool)

def q3 (k : Stk) (q : q2) : q2 := .pop k (fun _ o => o) q
def q4 (k : Stk) (b : Bool) (q : q2) : q2 := .push k (fun _ => b) q
def q5 (q₁ q₂ : q2) : q2 := .branch (fun v => v.isSome) q₁ q₂

def q6 : Lab → q2
  | .p0 => q3 .M <| .branch (fun v => v == some true)
      (q3 .M <| q4 .A true <| .goto fun _ => .p1)
      (q4 .C true <| .goto fun _ => .chk)
  | .p1 => q3 .M <| q3 .M <| .goto fun _ => .p2
  | .p2 => q3 .M <| q3 .M <| .goto fun _ => .p0
  | .chk => .peek .A (fun _ o => o) <| q5 (.goto fun _ => .h) (.goto fun _ => .o0)
  | .h => q3 .A <| q5
      (q3 .A <| q5 (q4 .B true <| .goto fun _ => .h) (.goto fun _ => .pB))
      (.goto fun _ => .pB)
  | .pB => q3 .B <| q5 (q4 .A true <| .goto fun _ => .pB) (.goto fun _ => .dbl)
  | .dbl => q3 .C <| q5 (q4 .D true <| q4 .D true <| .goto fun _ => .dbl)
      (.goto fun _ => .pD)
  | .pD => q3 .D <| q5 (q4 .C true <| .goto fun _ => .pD) (.goto fun _ => .chk)
  | .o0 => q4 .M false <| .goto fun _ => .o
  | .o => q3 .C <| q5
      (q4 .M false <| q4 .M true <| q4 .M true <| q4 .M true <| q4 .M true <|
        q4 .M true <| .goto fun _ => .o)
      (.load (fun _ => none) .halt)

def q7 : FinTM2 :=
  { K := Stk
    k₀ := .M
    k₁ := .M
    Γ := q1
    Λ := Lab
    main := .p0
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := q6 }

def q8 (m a b c d : List Bool) : ∀ k : Stk, List (q1 k)
  | .M => m
  | .A => a
  | .B => b
  | .C => c
  | .D => d

@[simp] lemma upd_M (m a b c d x : List Bool) :
    Function.update (q8 m a b c d) Stk.M x = q8 x a b c d := by
  funext k; cases k <;> simp [Function.update, q8]
@[simp] lemma upd_A (m a b c d x : List Bool) :
    Function.update (q8 m a b c d) Stk.A x = q8 m x b c d := by
  funext k; cases k <;> simp [Function.update, q8]
@[simp] lemma upd_B (m a b c d x : List Bool) :
    Function.update (q8 m a b c d) Stk.B x = q8 m a x c d := by
  funext k; cases k <;> simp [Function.update, q8]
@[simp] lemma upd_C (m a b c d x : List Bool) :
    Function.update (q8 m a b c d) Stk.C x = q8 m a b x d := by
  funext k; cases k <;> simp [Function.update, q8]
@[simp] lemma upd_D (m a b c d x : List Bool) :
    Function.update (q8 m a b c d) Stk.D x = q8 m a b c x := by
  funext k; cases k <;> simp [Function.update, q8]

@[simp] lemma mk_M (m a b c d : List Bool) : q8 m a b c d Stk.M = m := rfl
@[simp] lemma mk_A (m a b c d : List Bool) : q8 m a b c d Stk.A = a := rfl
@[simp] lemma mk_B (m a b c d : List Bool) : q8 m a b c d Stk.B = b := rfl
@[simp] lemma mk_C (m a b c d : List Bool) : q8 m a b c d Stk.C = c := rfl
@[simp] lemma mk_D (m a b c d : List Bool) : q8 m a b c d Stk.D = d := rfl

def q9 (l : Option Lab) (v : Option Bool) (m a b c d : List Bool) : q7.Cfg :=
  ⟨l, v, q8 m a b c d⟩

lemma q10 (l : Lab) (v : Option Bool) (m a b c d : List Bool) :
    q7.step (q9 (some l) v m a b c d) = some (TM2.stepAux (q6 l) v (q8 m a b c d)) := rfl


-- Single steps.

lemma q11 (v : Option Bool) (x : Bool) (m a : List Bool) :
    q7.step (q9 (some .p0) v (true :: x :: m) a [] [] []) =
      some (q9 (some .p1) (some x) m (true :: a) [] [] []) := by
  rw [q10]; simp [q6, q3, q4, TM2.stepAux, q9]
  rfl

lemma q12 (v : Option Bool) (m a : List Bool) :
    q7.step (q9 (some .p0) v (false :: m) a [] [] []) =
      some (q9 (some .chk) (some false) m a [] [true] []) := by
  rw [q10]; simp [q6, q3, q4, TM2.stepAux, q9]
  rfl

lemma q13 (v : Option Bool) (x y : Bool) (m a : List Bool) :
    q7.step (q9 (some .p1) v (x :: y :: m) a [] [] []) =
      some (q9 (some .p2) (some y) m a [] [] []) := by
  rw [q10]; simp [q6, q3, TM2.stepAux, q9]
  rfl

lemma q14 (v : Option Bool) (x y : Bool) (m a : List Bool) :
    q7.step (q9 (some .p2) v (x :: y :: m) a [] [] []) =
      some (q9 (some .p0) (some y) m a [] [] []) := by
  rw [q10]; simp [q6, q3, TM2.stepAux, q9]
  rfl

lemma q15 (v : Option Bool) (m a c : List Bool) :
    q7.step (q9 (some .chk) v m (true :: a) [] c []) =
      some (q9 (some .h) (some true) m (true :: a) [] c []) := by
  rw [q10]; simp [q6, q5, TM2.stepAux, q9]
  rfl

lemma q16 (v : Option Bool) (m c : List Bool) :
    q7.step (q9 (some .chk) v m [] [] c []) =
      some (q9 (some .o0) none m [] [] c []) := by
  rw [q10]; simp [q6, q5, TM2.stepAux, q9]
  rfl

lemma q17 (v : Option Bool) (m b c : List Bool) :
    q7.step (q9 (some .h) v m [] b c []) = some (q9 (some .pB) none m [] b c []) := by
  rw [q10]; simp [q6, q3, q5, TM2.stepAux, q9]
  rfl

lemma q18 (v : Option Bool) (m b c : List Bool) :
    q7.step (q9 (some .h) v m [true] b c []) = some (q9 (some .pB) none m [] b c []) := by
  rw [q10]; simp [q6, q3, q5, TM2.stepAux, q9]
  rfl

lemma q19 (v : Option Bool) (m a b c : List Bool) :
    q7.step (q9 (some .h) v m (true :: true :: a) b c []) =
      some (q9 (some .h) (some true) m a (true :: b) c []) := by
  rw [q10]; simp [q6, q3, q4, q5, TM2.stepAux, q9]
  rfl

lemma q20 (v : Option Bool) (m a b c : List Bool) :
    q7.step (q9 (some .pB) v m a (true :: b) c []) =
      some (q9 (some .pB) (some true) m (true :: a) b c []) := by
  rw [q10]; simp [q6, q3, q4, q5, TM2.stepAux, q9]
  rfl

lemma q21 (v : Option Bool) (m a c : List Bool) :
    q7.step (q9 (some .pB) v m a [] c []) = some (q9 (some .dbl) none m a [] c []) := by
  rw [q10]; simp [q6, q3, q5, TM2.stepAux, q9]
  rfl

lemma q22 (v : Option Bool) (m a c d : List Bool) :
    q7.step (q9 (some .dbl) v m a [] (true :: c) d) =
      some (q9 (some .dbl) (some true) m a [] c (true :: true :: d)) := by
  rw [q10]; simp [q6, q3, q4, q5, TM2.stepAux, q9]
  rfl

lemma q23 (v : Option Bool) (m a d : List Bool) :
    q7.step (q9 (some .dbl) v m a [] [] d) = some (q9 (some .pD) none m a [] [] d) := by
  rw [q10]; simp [q6, q3, q5, TM2.stepAux, q9]
  rfl

lemma q24 (v : Option Bool) (m a c d : List Bool) :
    q7.step (q9 (some .pD) v m a [] c (true :: d)) =
      some (q9 (some .pD) (some true) m a [] (true :: c) d) := by
  rw [q10]; simp [q6, q3, q4, q5, TM2.stepAux, q9]
  rfl

lemma q25 (v : Option Bool) (m a c : List Bool) :
    q7.step (q9 (some .pD) v m a [] c []) = some (q9 (some .chk) none m a [] c []) := by
  rw [q10]; simp [q6, q3, q5, TM2.stepAux, q9]
  rfl

lemma q26 (v : Option Bool) (m c : List Bool) :
    q7.step (q9 (some .o0) v m [] [] c []) = some (q9 (some .o) v (false :: m) [] [] c []) := by
  rw [q10]; simp [q6, q4, TM2.stepAux, q9]
  rfl

lemma q27 (v : Option Bool) (m c : List Bool) :
    q7.step (q9 (some .o) v m [] [] (true :: c) []) =
      some (q9 (some .o) (some true) (true :: true :: true :: true :: true :: false :: m)
        [] [] c []) := by
  rw [q10]; simp [q6, q3, q4, q5, TM2.stepAux, q9]
  rfl

lemma q28 (v : Option Bool) (m : List Bool) :
    q7.step (q9 (some .o) v m [] [] [] []) = some (q9 none none m [] [] [] []) := by
  rw [q10]; simp [q6, q3, q5, TM2.stepAux, q9]
  rfl


-- The phases.

def q29 : List Bool → List Bool
  | [] => [false]
  | b :: xs => true :: true :: true :: b :: true :: false :: q29 xs

def q30 : List Bool := [true, true, true, true, true, false]

def q31 (n : ℕ) : List Bool := (List.replicate n q30).flatten

lemma q32 (n : ℕ) (l : List Bool) : ((List.replicate n true)) ++ true :: l = true :: (((List.replicate n true)) ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

lemma q33 (xs t a : List Bool) (v : Option Bool) :
    q0 q7.step (q9 (some .p0) v (q29 xs ++ t) a [] [] [])
      (some (q9 (some .chk) (some false) t (((List.replicate xs.length true)) ++ a) [] [true] []))
      (3 * xs.length + 1) := by
  induction xs generalizing a v with
  | nil => simpa [q29] using q0.single (q12 v t a)
  | cons b xs ih =>
    have h1 := q0.single (q11 v true (true :: b :: true :: false :: (q29 xs ++ t)) a)
    have h2 := q0.single (q13 (some true) true b (true :: false :: (q29 xs ++ t)) (true :: a))
    have h3 := q0.single (q14 (some b) true false (q29 xs ++ t) (true :: a))
    have h4 := ih (true :: a) (some false)
    have := q0.trans (q0.trans (q0.trans h1 h2) h3) h4
    simp only [q29, List.cons_append, List.length_cons, List.replicate_succ, q32] at this ⊢
    exact this.mono (by omega)

lemma q34 (m b c : List Bool) (n : ℕ) (v : Option Bool) :
    q0 q7.step (q9 (some .h) v m ((List.replicate n true)) b c [])
      (some (q9 (some .pB) none m [] (((List.replicate (n / 2) true)) ++ b) c [])) (n / 2 + 1) := by
  induction n using Nat.strong_induction_on generalizing b v with
  | _ n ih =>
    match n with
    | 0 => simpa using q0.single (q17 v m b c)
    | 1 => simpa using q0.single (q18 v m b c)
    | k + 2 =>
      have h1 := q0.single (q19 v m ((List.replicate k true)) b c)
      have h2 := ih k (by omega) (true :: b) (some true)
      have := q0.trans h1 h2
      have e : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [e]
      simp only [List.replicate_succ, q32, List.cons_append] at this ⊢
      exact this.mono (by omega)

lemma q35 (m a c : List Bool) (n : ℕ) (v : Option Bool) :
    q0 q7.step (q9 (some .pB) v m a ((List.replicate n true)) c [])
      (some (q9 (some .dbl) none m (((List.replicate n true)) ++ a) [] c [])) (n + 1) := by
  induction n generalizing a v with
  | zero => simpa using q0.single (q21 v m a c)
  | succ n ih =>
    have := q0.trans (q0.single (q20 v m a ((List.replicate n true)) c)) (ih (true :: a) (some true))
    simp only [List.replicate_succ, q32, List.cons_append] at this ⊢
    exact this.mono (by omega)

lemma q36 (m a d : List Bool) (n : ℕ) (v : Option Bool) :
    q0 q7.step (q9 (some .dbl) v m a [] ((List.replicate n true)) d)
      (some (q9 (some .pD) none m a [] [] (((List.replicate (2 * n) true)) ++ d))) (n + 1) := by
  induction n generalizing d v with
  | zero => simpa using q0.single (q23 v m a d)
  | succ n ih =>
    have := q0.trans (q0.single (q22 v m a ((List.replicate n true)) d)) (ih (true :: true :: d) (some true))
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e]
    simp only [List.replicate_succ, q32, List.cons_append] at this ⊢
    exact this.mono (by omega)

lemma q37 (m a c : List Bool) (n : ℕ) (v : Option Bool) :
    q0 q7.step (q9 (some .pD) v m a [] c ((List.replicate n true)))
      (some (q9 (some .chk) none m a [] (((List.replicate n true)) ++ c) [])) (n + 1) := by
  induction n generalizing c v with
  | zero => simpa using q0.single (q25 v m a c)
  | succ n ih =>
    have := q0.trans (q0.single (q24 v m a c ((List.replicate n true)))) (ih (true :: c) (some true))
    simp only [List.replicate_succ, q32, List.cons_append] at this ⊢
    exact this.mono (by omega)

lemma q38 (n : ℕ) : q31 (n + 1) = q31 n ++ q30 := by
  simp [q31, List.replicate_succ']

lemma q39 (m : List Bool) (n : ℕ) (v : Option Bool) :
    q0 q7.step (q9 (some .o) v m [] [] ((List.replicate n true)) [])
      (some (q9 none none (q31 n ++ m) [] [] [] [])) (n + 1) := by
  induction n generalizing m v with
  | zero => simpa [q31] using q0.single (q28 v m)
  | succ n ih =>
    have := q0.trans (q0.single (q27 v m ((List.replicate n true)))) (ih _ (some true))
    rw [q38, List.replicate_succ, List.append_assoc]
    exact this.mono (by omega)

lemma q40 (n : ℕ) : q29 ((List.replicate n true)) = q31 n ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, q29, ih, q31, q30]

lemma q41 {a : ℕ} (ha : 0 < a) : Nat.size a = Nat.size (a / 2) + 1 := by
  apply le_antisymm
  · rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self (a / 2)
    omega
  · rw [Nat.succ_le, Nat.lt_size]
    rcases Nat.eq_zero_or_pos (Nat.size (a / 2)) with h0 | hpos
    · rw [h0]; simp; omega
    · have h := Nat.lt_size.mp (show Nat.size (a / 2) - 1 < Nat.size (a / 2) by omega)
      have e : 2 ^ Nat.size (a / 2) = 2 * 2 ^ (Nat.size (a / 2) - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega

lemma q42 (t : List Bool) (a c : ℕ) (v : Option Bool) (ha : 0 < a) :
    q0 q7.step (q9 (some .chk) v t ((List.replicate a true)) [] ((List.replicate c true)) [])
      (some (q9 (some .chk) none t ((List.replicate (a / 2) true)) [] ((List.replicate (2 * c) true)) [])) (a + 3 * c + 5) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have h0 := q0.single (q15 v t ((List.replicate a' true)) ((List.replicate c true)))
  have h1 := q34 t [] ((List.replicate c true)) (a' + 1) (some true)
  have h2 := q35 t [] ((List.replicate c true)) ((a' + 1) / 2) none
  have h3 := q36 t (((List.replicate ((a' + 1) / 2) true)) ++ []) [] c none
  have h4 := q37 t (((List.replicate ((a' + 1) / 2) true)) ++ []) [] (2 * c) none
  simp only [List.append_nil] at h1 h2 h3 h4
  have := q0.trans (q0.trans (q0.trans (q0.trans h0 (by simpa [List.replicate_succ] using h1))
    h2) h3) h4
  exact this.mono (by omega)

lemma q43 (t : List Bool) (a c : ℕ) (v : Option Bool) :
    q0 q7.step (q9 (some .chk) v t ((List.replicate a true)) [] ((List.replicate c true)) [])
      (some (q9 (some .o0) none t [] [] ((List.replicate (c * 2 ^ Nat.size a) true)) []))
      ((Nat.size a + 1) * (a + 3 * (c * 2 ^ Nat.size a) + 6)) := by
  induction a using Nat.strong_induction_on generalizing c v with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [List.replicate_zero, Nat.size_zero, pow_zero, mul_one]
      exact (q0.single (q16 v t ((List.replicate c true)))).mono (by omega)
    · have h1 := q42 t a c v ha
      have h2 := ih (a / 2) (by omega) (2 * c) none
      have hs := q41 ha
      set s := Nat.size (a / 2) with hsdef
      have e : 2 * c * 2 ^ s = c * 2 ^ Nat.size a := by rw [hs, pow_succ]; ring
      rw [e] at h2
      refine (q0.trans h1 h2).mono ?_
      rw [hs]
      set X := c * 2 ^ (s + 1) with hX
      have hcX : c ≤ X := by
        rw [hX]; exact Nat.le_mul_of_pos_right c (by positivity)
      have hK : a / 2 + 3 * X + 6 ≤ a + 3 * X + 6 := by omega
      have hm := Nat.mul_le_mul_left (s + 1) hK
      have e2 : (s + 1 + 1) * (a + 3 * X + 6) = (s + 1) * (a + 3 * X + 6) + (a + 3 * X + 6) := by
        ring
      rw [e2]
      omega

lemma q44 (l : List Bool) : initList q7 l = q9 (some .p0) none l [] [] [] [] := by
  simp only [initList, q9]
  congr 1
  funext k
  cases k <;> rfl

lemma q45 (l : List Bool) : haltList q7 l = q9 none none l [] [] [] [] := by
  simp only [haltList, q9]
  congr 1
  funext k
  cases k <;> rfl

lemma q46 (xs t : List Bool) :
    q0 q7.step (initList q7 (q29 xs ++ t))
      (some (haltList q7 (q29 ((List.replicate (2 ^ Nat.size xs.length) true)) ++ t)))
      (3 * xs.length + 1 + (Nat.size xs.length + 1) *
        (xs.length + 3 * (2 ^ Nat.size xs.length) + 6) + 1 + (2 ^ Nat.size xs.length + 1)) := by
  rw [q44, q45]
  have h1 := q33 xs t [] none
  have h2 := q43 t xs.length 1 (some false)
  have h3 := q0.single (q26 none t ((List.replicate (1 * 2 ^ Nat.size xs.length) true)))
  have h4 := q39 (false :: t) (1 * 2 ^ Nat.size xs.length) none
  simp only [List.append_nil] at h1
  have := q0.trans (q0.trans (q0.trans h1 (by simpa using h2)) h3) h4
  simp only [one_mul] at this
  rw [q40]
  simpa [List.append_assoc] using this

lemma q47 (xs : List Bool) :
    BitstringEncoding.delimit
      (((xs.map fun b => [b]).map BitstringEncoding.delimit).flatten) = q29 xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    show BitstringEncoding.delimit (BitstringEncoding.delimit [b] ++
      ((xs.map fun b => [b]).map BitstringEncoding.delimit).flatten) = _
    simp only [BitstringEncoding.delimit, List.cons_append, List.nil_append, q29, ih]

end Erdos78R1Pad

namespace Erdos78R1Pad

lemma q48 (xs : List Bool) : (q29 xs).length = 6 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [q29, ih]; ring

lemma q49 (L : ℕ) : 2 ^ Nat.size L ≤ 2 * L + 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hpos : 0 < Nat.size L := Nat.size_pos.mpr hL
    have h := Nat.lt_size.mp (show Nat.size L - 1 < Nat.size L by omega)
    have e : 2 ^ Nat.size L = 2 * 2 ^ (Nat.size L - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

lemma q50 (L : ℕ) : Nat.size L ≤ L := Nat.size_le.mpr (Nat.lt_two_pow_self)

end Erdos78R1Pad

open Erdos78R1Pad in
/-- Unary padding of the first slot to the next power of two is polynomial time. -/
theorem q51 :
    IsPolyTime (fun x : List Bool × ℕ × ℕ =>
      (List.replicate (2 ^ Nat.size x.1.length) true, x.2)) := by
  refine ⟨{ tm := q7
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 7 * (Polynomial.X + 2) ^ 2
            outputsFun := fun x => ?_ }⟩
  obtain ⟨xs, r⟩ := x
  set t := BitstringEncoding.bitEncode r with ht
  have henc : (BitstringEncoding.toEncoding (α := List Bool × ℕ × ℕ)).encode (xs, r) =
      q29 xs ++ t := by
    rw [← q47]; rfl
  have hout : (BitstringEncoding.toEncoding (α := List Bool × ℕ × ℕ)).encode
      (List.replicate (2 ^ Nat.size xs.length) true, r) =
      q29 (List.replicate (2 ^ Nat.size xs.length) true) ++ t := by
    rw [← q47]; rfl
  have hn : ((BitstringEncoding.toEncoding (α := List Bool × ℕ × ℕ)).encode (xs, r)).length =
      6 * xs.length + 1 + t.length := by
    rw [henc, List.length_append, q48]
  set L := xs.length with hLdef
  have hb : 3 * L + 1 + (Nat.size L + 1) * (L + 3 * 2 ^ Nat.size L + 6) + 1 +
      (2 ^ Nat.size L + 1) ≤ (7 * (Polynomial.X + 2) ^ 2 : Polynomial ℕ).eval
        ((BitstringEncoding.toEncoding (α := List Bool × ℕ × ℕ)).encode (xs, r)).length := by
    rw [hn]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    have hs := q50 L
    have hP := q49 L
    have hm : (Nat.size L + 1) * (L + 3 * 2 ^ Nat.size L + 6) ≤ (L + 1) * (7 * L + 9) :=
      Nat.mul_le_mul (by omega) (by omega)
    set n := 6 * L + 1 + t.length
    have hLn : L ≤ n := by omega
    nlinarith
  have key : ∀ l l' : List Bool, l = q29 xs ++ t →
      l' = q29 (List.replicate (2 ^ Nat.size L) true) ++ t →
      TM2OutputsInTime q7 l (some l')
        ((7 * (Polynomial.X + 2) ^ 2 : Polynomial ℕ).eval
          ((BitstringEncoding.toEncoding (α := List Bool × ℕ × ℕ)).encode (xs, r)).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := (q46 xs t).mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ (by rw [henc]; exact List.map_id _) (by rw [hout]; exact List.map_id _)

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R1.H3 :=
  q51
