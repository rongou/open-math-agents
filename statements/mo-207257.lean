import Mathlib.Order.Filter.Ultrafilter.Basic

/-
Problem: mo-207257
Title: Induction and nonstandard halting times of standard machines
Source: https://mathoverflow.net/questions/207257/induction-and-nonstandard-halting-times-of-standard-machines
-/

namespace OMA.S_mo_207257

/-- Terms in the first-order language of arithmetic {0, 1, +, *, <=} with n free variables. -/
inductive ArithTerm (n : Nat) : Type where
  | var : Fin n → ArithTerm n
  | zero : ArithTerm n
  | one : ArithTerm n
  | add : ArithTerm n → ArithTerm n → ArithTerm n
  | mul : ArithTerm n → ArithTerm n → ArithTerm n

/-- Formulas in the first-order language of arithmetic {0, 1, +, *, <=},
including primitive bounded existential quantification (exists x <= t, phi). -/
inductive ArithFormula : Nat → Type where
  | eq {n : Nat} : ArithTerm n → ArithTerm n → ArithFormula n
  | le {n : Nat} : ArithTerm n → ArithTerm n → ArithFormula n
  | falsum {n : Nat} : ArithFormula n
  | imp {n : Nat} : ArithFormula n → ArithFormula n → ArithFormula n
  | bex {n : Nat} : ArithTerm n → ArithFormula (n + 1) → ArithFormula n
  | ex {n : Nat} : ArithFormula (n + 1) → ArithFormula n

/-- Negation in the language of arithmetic. -/
def ArithFormula.not {n : Nat} (φ : ArithFormula n) : ArithFormula n :=
  .imp φ .falsum

/-- Universal quantification in the language of arithmetic. -/
def ArithFormula.all {n : Nat} (φ : ArithFormula (n + 1)) : ArithFormula n :=
  .not (.ex (.not φ))

/-- Bounded universal quantification (forall x <= t, phi). -/
def ArithFormula.ball {n : Nat} (t : ArithTerm n) (φ : ArithFormula (n + 1)) : ArithFormula n :=
  .not (.bex t (.not φ))

/-- Weakening a term by inserting one unused variable at index k. -/
def ArithTerm.liftAt {n : Nat} (k : Fin (n + 1)) : ArithTerm n → ArithTerm (n + 1)
  | .var i => .var (k.succAbove i)
  | .zero => .zero
  | .one => .one
  | .add a b => .add (a.liftAt k) (b.liftAt k)
  | .mul a b => .mul (a.liftAt k) (b.liftAt k)

/-- Weakening a formula by inserting one unused variable at index k. -/
def ArithFormula.liftAt : {n : Nat} → Fin (n + 1) → ArithFormula n → ArithFormula (n + 1)
  | _, k, .eq a b => .eq (a.liftAt k) (b.liftAt k)
  | _, k, .le a b => .le (a.liftAt k) (b.liftAt k)
  | _, _, .falsum => .falsum
  | _, k, .imp φ ψ => .imp (φ.liftAt k) (ψ.liftAt k)
  | _, k, .bex t φ => .bex (t.liftAt k) (φ.liftAt k.succ)
  | _, k, .ex φ => .ex (φ.liftAt k.succ)

/-- Bounded (Delta_0) formulas: built from atomic formulas, Boolean connectives,
and bounded quantifiers. -/
inductive IsBounded : {n : Nat} → ArithFormula n → Prop where
  | eq {n : Nat} (a b : ArithTerm n) : IsBounded (.eq a b)
  | le {n : Nat} (a b : ArithTerm n) : IsBounded (.le a b)
  | falsum {n : Nat} : IsBounded (.falsum (n := n))
  | imp {n : Nat} {φ ψ : ArithFormula n} : IsBounded φ → IsBounded ψ → IsBounded (.imp φ ψ)
  | bex {n : Nat} (t : ArithTerm n) {φ : ArithFormula (n + 1)} :
      IsBounded φ → IsBounded (.bex t φ)

/-- Sigma_1 formulas: bounded formulas closed under existential quantification. -/
inductive IsSigma1 : {n : Nat} → ArithFormula n → Prop where
  | ofBounded {n : Nat} {φ : ArithFormula n} : IsBounded φ → IsSigma1 φ
  | ex {n : Nat} {φ : ArithFormula (n + 1)} : IsSigma1 φ → IsSigma1 (.ex φ)

/-- A model of discretely ordered commutative semiring arithmetic (PA^-). -/
structure ArithModel : Type 1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  le : Carrier → Carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  zero_le : ∀ a, le zero a
  add_le_add_left : ∀ a b c, le a b ↔ le (add c a) (add c b)
  mul_le_mul_of_nonneg_left : ∀ a b c, le a b → le (mul c a) (mul c b)
  le_iff_eq_or_succ_le : ∀ a b, le a b ↔ a = b ∨ le (add a one) b
  zero_or_succ : ∀ a, a = zero ∨ ∃ b, a = add b one

/-- Strict order on an arithmetic model. -/
def ArithModel.lt (M : ArithModel) (a b : M.Carrier) : Prop :=
  M.le a b ∧ a ≠ b

/-- Standard numeral embedding omega -> M. -/
def ArithModel.std (M : ArithModel) : Nat → M.Carrier
  | 0 => M.zero
  | n + 1 => M.add (M.std n) M.one

/-- The standard model of arithmetic on Nat. -/
def natModel : ArithModel where
  Carrier := Nat
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  le := Nat.le
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  one_mul := Nat.one_mul
  zero_mul := Nat.zero_mul
  left_distrib := Nat.mul_add
  zero_ne_one := Nat.zero_ne_one
  le_refl := Nat.le_refl
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun _ _ => Nat.le_antisymm
  le_total := Nat.le_total
  zero_le := Nat.zero_le
  add_le_add_left := fun a b c => by
    constructor
    · exact fun h => Nat.add_le_add_left h c
    · exact fun h => Nat.le_of_add_le_add_left h
  mul_le_mul_of_nonneg_left := fun a b c h => Nat.mul_le_mul_left c h
  le_iff_eq_or_succ_le := fun a b => by
    constructor
    · intro h
      cases Nat.eq_or_lt_of_le h with
      | inl heq => exact Or.inl heq
      | inr hlt => exact Or.inr hlt
    · intro h
      cases h with
      | inl heq => rw [heq]; exact Nat.le_refl b
      | inr hlt => exact Nat.le_of_succ_le hlt
  zero_or_succ := fun a => by
    cases a with
    | zero => exact Or.inl rfl
    | succ b => exact Or.inr ⟨b, rfl⟩

/-- A model is nonstandard if it contains an element strictly above all standard numerals. -/
def IsNonstandard (M : ArithModel) : Prop :=
  ∃ a : M.Carrier, ∀ n : Nat, M.lt (M.std n) a

/-- Prepend a value at index 0 of a finite environment. -/
def envCons {α : Type} {n : Nat} (a : α) (env : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a env

/-- Two-element environment ![a, b]. -/
def env2 {α : Type} (a b : α) : Fin 2 → α :=
  envCons a (envCons b Fin.elim0)

/-- Evaluation of an arithmetic term in a model M under variable assignment env. -/
def evalTerm (M : ArithModel) {n : Nat} (env : Fin n → M.Carrier) : ArithTerm n → M.Carrier
  | .var i => env i
  | .zero => M.zero
  | .one => M.one
  | .add a b => M.add (evalTerm M env a) (evalTerm M env b)
  | .mul a b => M.mul (evalTerm M env a) (evalTerm M env b)

/-- Tarski satisfaction of an arithmetic formula in a model M under assignment env. -/
def evalFormula (M : ArithModel) : {n : Nat} → (Fin n → M.Carrier) → ArithFormula n → Prop
  | _, env, .eq a b => evalTerm M env a = evalTerm M env b
  | _, env, .le a b => M.le (evalTerm M env a) (evalTerm M env b)
  | _, _, .falsum => False
  | _, env, .imp φ ψ => evalFormula M env φ → evalFormula M env ψ
  | _, env, .bex t φ =>
      ∃ x : M.Carrier, M.le x (evalTerm M env t) ∧ evalFormula M (envCons x env) φ
  | _, env, .ex φ =>
      ∃ x : M.Carrier, evalFormula M (envCons x env) φ

/-- The Sigma_1 induction schema I Sigma_1 in a model M (with arbitrary parameters from M). -/
def SatisfiesISigma1 (M : ArithModel) : Prop :=
  ∀ (k : Nat) (φ : ArithFormula (k + 1)), IsSigma1 φ →
    ∀ (p : Fin k → M.Carrier),
      evalFormula M (envCons M.zero p) φ →
      (∀ x : M.Carrier, evalFormula M (envCons x p) φ →
        evalFormula M (envCons (M.add x M.one) p) φ) →
      ∀ x : M.Carrier, evalFormula M (envCons x p) φ

/-- M satisfies every true Pi_1 sentence of standard arithmetic. -/
def SatisfiesTruePi1 (M : ArithModel) : Prop :=
  ∀ (θ : ArithFormula 1), IsBounded θ →
    evalFormula natModel Fin.elim0 (.all θ) →
    evalFormula M Fin.elim0 (.all θ)

/-- A bounded deterministic halting-time predicate tau(e, s) on an arithmetic model M:
tau(e, s) asserts that standard machine e on input 0 halts in exactly s steps,
every standard step count n is realized by some standard machine in N, and
halting times are unique in M. -/
structure HaltingPredicate (M : ArithModel) : Type where
  tau : ArithFormula 2
  tau_bounded : IsBounded tau
  functional_in_model : ∀ e s₁ s₂ : M.Carrier,
    evalFormula M (env2 e s₁) tau →
    evalFormula M (env2 e s₂) tau →
    s₁ = s₂
  realizes_std : ∀ n : Nat, ∃ e : Nat,
    evalFormula natModel (env2 e n) tau

/-- The set SH(M) of halting times of standard machines relative to M. -/
def SHSet (M : ArithModel) (H : HaltingPredicate M) : M.Carrier → Prop :=
  fun s => ∃ e : Nat, evalFormula M (env2 (M.std e) s) H.tau

/-- Closure of SH(M) under the arithmetic operations and predecessor, making SH(M) a submodel. -/
structure SHClosed (M : ArithModel) (H : HaltingPredicate M) : Prop where
  zero_mem : SHSet M H M.zero
  one_mem : SHSet M H M.one
  add_mem : ∀ a b, SHSet M H a → SHSet M H b → SHSet M H (M.add a b)
  mul_mem : ∀ a b, SHSet M H a → SHSet M H b → SHSet M H (M.mul a b)
  pred_mem : ∀ a, SHSet M H a → a ≠ M.zero → ∃ b, SHSet M H b ∧ a = M.add b M.one

/-- The submodel SH(M) of M equipped with the restricted arithmetic operations and order. -/
def shModel (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H) : ArithModel where
  Carrier := {x : M.Carrier // SHSet M H x}
  zero := ⟨M.zero, hC.zero_mem⟩
  one := ⟨M.one, hC.one_mem⟩
  add := fun a b => ⟨M.add a.val b.val, hC.add_mem a.val b.val a.property b.property⟩
  mul := fun a b => ⟨M.mul a.val b.val, hC.mul_mem a.val b.val a.property b.property⟩
  le := fun a b => M.le a.val b.val
  add_assoc := fun a b c => Subtype.ext (M.add_assoc a.val b.val c.val)
  add_comm := fun a b => Subtype.ext (M.add_comm a.val b.val)
  zero_add := fun a => Subtype.ext (M.zero_add a.val)
  mul_assoc := fun a b c => Subtype.ext (M.mul_assoc a.val b.val c.val)
  mul_comm := fun a b => Subtype.ext (M.mul_comm a.val b.val)
  one_mul := fun a => Subtype.ext (M.one_mul a.val)
  zero_mul := fun a => Subtype.ext (M.zero_mul a.val)
  left_distrib := fun a b c => Subtype.ext (M.left_distrib a.val b.val c.val)
  zero_ne_one := fun h => M.zero_ne_one (congrArg Subtype.val h)
  le_refl := fun a => M.le_refl a.val
  le_trans := fun a b c => M.le_trans a.val b.val c.val
  le_antisymm := fun a b h1 h2 => Subtype.ext (M.le_antisymm a.val b.val h1 h2)
  le_total := fun a b => M.le_total a.val b.val
  zero_le := fun a => M.zero_le a.val
  add_le_add_left := fun a b c => M.add_le_add_left a.val b.val c.val
  mul_le_mul_of_nonneg_left := fun a b c => M.mul_le_mul_of_nonneg_left a.val b.val c.val
  le_iff_eq_or_succ_le := fun a b => by
    constructor
    · intro h
      cases (M.le_iff_eq_or_succ_le a.val b.val).mp h with
      | inl heq => exact Or.inl (Subtype.ext heq)
      | inr hle => exact Or.inr hle
    · intro h
      apply (M.le_iff_eq_or_succ_le a.val b.val).mpr
      cases h with
      | inl heq => exact Or.inl (congrArg Subtype.val heq)
      | inr hle => exact Or.inr hle
  zero_or_succ := fun a => by
    by_cases h0 : a.val = M.zero
    · exact Or.inl (Subtype.ext h0)
    · rcases hC.pred_mem a.val a.property h0 with ⟨b, hb, hab⟩
      exact Or.inr ⟨⟨b, hb⟩, Subtype.ext hab⟩

/-- SH(M) correctly evaluates the halting-time predicate tau (absoluteness of tau on SH(M)). -/
def TauAbsolute (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H) : Prop :=
  ∀ e s : (shModel M H hC).Carrier,
    evalFormula (shModel M H hC) (env2 e s) H.tau ↔ evalFormula M (env2 e.val s.val) H.tau

/-- Universality of tau for Pi_1 sentences: every bounded formula theta(s) is equivalent
(in both N and M) to the non-halting of some standard machine e. -/
def IsPi1Universal (M : ArithModel) (H : HaltingPredicate M) : Prop :=
  ∀ (θ : ArithFormula 1), IsBounded θ →
    ∃ e : Nat,
      (evalFormula natModel Fin.elim0 (.all θ) ↔
        ∀ s : Nat, ¬ evalFormula natModel (env2 e s) H.tau) ∧
      (evalFormula M Fin.elim0 (.all θ) ↔
        ∀ s : M.Carrier, ¬ evalFormula M (env2 (M.std e) s) H.tau)

/-- SH(M) coincides with the standard cut omega inside M. -/
def SHIsStandard (M : ArithModel) (H : HaltingPredicate M) : Prop :=
  ∀ s : M.Carrier, SHSet M H s ↔ ∃ n : Nat, s = M.std n

/-- The explicit Sigma_1 formula psi(x) := exists s, forall e <= x, not tau(e, s)
that defines the standard cut omega inside SH(M).
In the inner body under (e = var 0, s = var 1, x = var 2), tau(e, s) is obtained
by lifting tau(var 0, var 1) at index 2. -/
def omegaDefFormula (tau : ArithFormula 2) : ArithFormula 1 :=
  .ex (.ball (.var ⟨1, by omega⟩) (.not (tau.liftAt ⟨2, by omega⟩)))

/-- Main theorem for mo-207257 (Induction and nonstandard halting times of standard machines):
1. For any arithmetic model M and bounded deterministic halting-time predicate tau whose
   halting-time set SH(M) is a submodel on which tau is absolute, the explicit Sigma_1 formula
   psi(x) := exists s, forall e <= x, not tau(e, s) defines omega inside SH(M).
2. Consequently, SH(M) satisfies I Sigma_1 if and only if SH(M) = omega.
3. When tau is Pi_1-universal on M, SH(M) satisfies I Sigma_1 if and only if M satisfies
   every true Pi_1 sentence of standard arithmetic.
4. There exists a nonstandard model M of I Sigma_1 (and all true Pi_1 sentences) such that
   for every halting-time predicate H on M, SH(M) = omega is a submodel satisfying I Sigma_1.
5. Non-degeneracy: concrete halting-time predicates exist on both N and the nonstandard model M. -/
theorem main :
    (∀ (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H),
      TauAbsolute M H hC →
      IsSigma1 (omegaDefFormula H.tau) ∧
      ∀ x : (shModel M H hC).Carrier,
        evalFormula (shModel M H hC) (envCons x Fin.elim0) (omegaDefFormula H.tau) ↔
          ∃ n : Nat, x.val = M.std n) ∧
    (∀ (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H),
      TauAbsolute M H hC →
      (SatisfiesISigma1 (shModel M H hC) ↔ SHIsStandard M H)) ∧
    (∀ (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H),
      TauAbsolute M H hC →
      IsPi1Universal M H →
      (SatisfiesISigma1 (shModel M H hC) ↔ SatisfiesTruePi1 M)) ∧
    (∃ M : ArithModel,
      IsNonstandard M ∧
      SatisfiesISigma1 M ∧
      SatisfiesTruePi1 M ∧
      (∀ H : HaltingPredicate M,
        SHIsStandard M H ∧
        ∃ hC : SHClosed M H,
          TauAbsolute M H hC ∧ SatisfiesISigma1 (shModel M H hC)) ∧
      Nonempty (HaltingPredicate M)) ∧
    Nonempty (HaltingPredicate natModel) := by
  sorry

end OMA.S_mo_207257
