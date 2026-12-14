import Mathlib.Init

/-!
# Gap Ordinals and Real Well-Orderings in $L_\beta$ (MathOverflow 421544)

Formalization of Lemma 2.4 of Marek and Srebrny (*Gaps in the constructible universe*, 1973):
if $\beta$ is a gap ordinal (meaning $(L_{\beta+1} \setminus L_\beta) \cap \mathcal{P}(\omega) = \emptyset$),
then no real $X \in L_\beta \cap \mathcal{P}(\omega)$ coding a well-ordering via Cantor's
pairing bijection $J : \omega \times \omega \xrightarrow{\sim} \omega$ can have order-type $\ge \beta$.

We formalize:
1. **Cantor Pairing Bijection**: Explicit `cantorPair` and `cantorUnpair` forming a bijection
   $\mathbb{N} \times \mathbb{N} \xrightarrow{\sim} \mathbb{N}$, together with the decoded
   binary relation `relOfReal X` and `IsRealWellOrder X`.
2. **First-Order $\mathcal{L}_\in$ Syntax, Semantics, and Syntactic Substitution**:
   De Bruijn first-order formulas `SetFormula`, Tarskian satisfaction `Sat`, variable
   renaming `substVar`, definable reals `IsDefinableReal`, and gap ordinals `IsGapOrdinal`.
3. **Syntactic Cantor Diagonalization**: Explicit formula `diagFormula` proving that any
   model $(M, E)$ admitting a first-order definable enumeration of its reals is not a gap
   ordinal (yielding an explicit definable real outside $M$).
4. **Marek–Srebrny Lemma 2.4**: In any constructible level structure with definable arithmetic
   and tree-coding along real well-orderings, if $\beta$ is a gap ordinal and $X \in L_\beta \cap \mathcal{P}(\omega)$
   is a real well-ordering, then there is no order-embedding of the stages $\{\gamma < \beta\}$
   into $(\mathrm{fld}(R_X), R_X)$ (i.e. $\mathrm{ot}(X) < \beta$).
5. **Concrete Non-Gap Witness**: Explicit real well-ordering $X_\omega$ of order-type $\omega$
   in a countable model admitting definable enumeration, witnessing $\neg \mathrm{IsGapOrdinal}$.
-/

namespace OMA.S_mo_421544

/-- Cantor pairing function $J(m, n) = \frac{(m + n)(m + n + 1)}{2} + n$. -/
def cantorPair (m n : Nat) : Nat :=
  (m + n) * (m + n + 1) / 2 + n

/-- Explicit inverse of the Cantor pairing function. -/
def cantorUnpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | z + 1 =>
    let p := cantorUnpair z
    match p.1 with
    | 0 => (p.2 + 1, 0)
    | m' + 1 => (m', p.2 + 1)

/-- Binary relation on $\mathbb{N}$ coded by a real $X \subseteq \mathbb{N}$ via `cantorPair`. -/
def relOfReal (X : Nat → Prop) (m n : Nat) : Prop :=
  X (cantorPair m n)

/-- Field of the binary relation coded by $X$. -/
def fieldOfReal (X : Nat → Prop) (m : Nat) : Prop :=
  ∃ n : Nat, relOfReal X m n ∨ relOfReal X n m

/-- A real $X \subseteq \mathbb{N}$ codes a strict well-ordering on its field. -/
structure IsRealWellOrder (X : Nat → Prop) : Prop where
  irrefl : ∀ m, ¬ relOfReal X m m
  trans : ∀ a b c, relOfReal X a b → relOfReal X b c → relOfReal X a c
  trichot : ∀ a b, fieldOfReal X a → fieldOfReal X b →
    relOfReal X a b ∨ a = b ∨ relOfReal X b a
  wf : WellFounded (relOfReal X)

/-- Order-embedding of a strictly ordered stage type `(Stage, stageLt)` into the
field of a real relation `(fieldOfReal X, relOfReal X)`, witnessing $\mathrm{ot}(X) \ge \beta$. -/
structure StageOrderEmbedding (Stage : Type) (stageLt : Stage → Stage → Prop)
    (X : Nat → Prop) where
  toFun : Stage → Nat
  inField : ∀ s, fieldOfReal X (toFun s)
  strictMono : ∀ s1 s2, stageLt s1 s2 → relOfReal X (toFun s1) (toFun s2)

/-- First-order formulas in the language $\mathcal{L}_\in = \{\in, =\}$ with de Bruijn indices. -/
inductive SetFormula : Type where
  | mem : Nat → Nat → SetFormula
  | eq : Nat → Nat → SetFormula
  | neg : SetFormula → SetFormula
  | imp : SetFormula → SetFormula → SetFormula
  | ex : SetFormula → SetFormula

/-- Prepend an element to a variable assignment. -/
def envCons {M : Type} (a : M) (ρ : Nat → M) : Nat → M
  | 0 => a
  | k + 1 => ρ k

/-- Tarskian satisfaction of a `SetFormula` in a structure $(M, E)$. -/
def Sat (M : Type) (E : M → M → Prop) : SetFormula → (Nat → M) → Prop
  | .mem i j, ρ => E (ρ i) (ρ j)
  | .eq i j, ρ => ρ i = ρ j
  | .neg φ, ρ => ¬ Sat M E φ ρ
  | .imp φ ψ, ρ => Sat M E φ ρ → Sat M E ψ ρ
  | .ex φ, ρ => ∃ a : M, Sat M E φ (envCons a ρ)

/-- Lift a de Bruijn variable renaming under one existential binder. -/
def liftRenaming (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => σ k + 1

/-- Syntactic variable renaming on `SetFormula`. -/
def substVar : SetFormula → (Nat → Nat) → SetFormula
  | .mem i j, σ => .mem (σ i) (σ j)
  | .eq i j, σ => .eq (σ i) (σ j)
  | .neg φ, σ => .neg (substVar φ σ)
  | .imp φ ψ, σ => .imp (substVar φ σ) (substVar ψ σ)
  | .ex φ, σ => .ex (substVar φ (liftRenaming σ))

/-- Syntactic Cantor diagonal formula $\neg \varphi(x, x, \vec{p})$ built from a
binary-index formula $\varphi(n, m, \vec{p})$. -/
def diagFormula (φ : SetFormula) : SetFormula :=
  .neg (substVar φ (fun i => match i with
    | 0 => 0
    | 1 => 0
    | k + 2 => k + 1))

/-- The real $Y \subseteq \mathbb{N}$ represented by an element $a \in M$ via `natEmb`. -/
def realOfElem {M : Type} (E : M → M → Prop) (natEmb : Nat → M) (a : M) : Nat → Prop :=
  fun n => E (natEmb n) a

/-- A real $Y \subseteq \mathbb{N}$ belongs to $L_{\beta+1} \cap \mathcal{P}(\omega)$,
i.e., is first-order $\mathcal{L}_\in$-definable over $(M, E)$ with parameters in $M$. -/
def IsDefinableReal (M : Type) (E : M → M → Prop) (natEmb : Nat → M) (Y : Nat → Prop) : Prop :=
  ∃ (φ : SetFormula) (params : Nat → M),
    ∀ n : Nat, Y n ↔ Sat M E φ (envCons (natEmb n) params)

/-- Gap ordinal condition $(L_{\beta+1} \setminus L_\beta) \cap \mathcal{P}(\omega) = \emptyset$:
every first-order definable real over $(M, E)$ is already represented by an element of $M$. -/
def IsGapOrdinal (M : Type) (E : M → M → Prop) (natEmb : Nat → M) : Prop :=
  ∀ Y : Nat → Prop, IsDefinableReal M E natEmb Y →
    ∃ a : M, ∀ n : Nat, Y n ↔ realOfElem E natEmb a n

/-- A level $(L_\beta, \in)$ of the constructible hierarchy indexed by well-ordered stages
`Stage`, equipped with definable $\omega$, definable Cantor pairing, and Marek–Srebrny's
tree-coding of levels along any real well-ordering $X \in L_\beta \cap \mathcal{P}(\omega)$. -/
structure ConstructibleLevel where
  M : Type
  E : M → M → Prop
  natEmb : Nat → M
  natEmb_inj : ∀ m n, natEmb m = natEmb n → m = n
  Stage : Type
  stageLt : Stage → Stage → Prop
  stageOf : M → Stage
  natPred : SetFormula
  pairForm : SetFormula
  baseParams : Nat → M
  natPred_spec : ∀ x : M,
    Sat M E natPred (envCons x baseParams) ↔ ∃ n : Nat, x = natEmb n
  pairForm_spec : ∀ k e n : Nat,
    Sat M E pairForm (envCons (natEmb k) (envCons (natEmb e) (envCons (natEmb n) baseParams))) ↔
      cantorPair k e = n
  treeCoding : ∀ (x : M), IsRealWellOrder (realOfElem E natEmb x) →
    ∀ (emb : StageOrderEmbedding Stage stageLt (realOfElem E natEmb x)),
      ∃ (treeForm : SetFormula),
        ∀ (a : M), ∃ e : Nat, ∀ m : Nat,
          realOfElem E natEmb a m ↔
            Sat M E treeForm
              (envCons (natEmb (emb.toFun (stageOf a)))
                (envCons (natEmb e) (envCons (natEmb m) baseParams)))

/-- Main theorem establishing:
1. Bijectivity of the Cantor pairing function `cantorPair` / `cantorUnpair`;
2. The syntactic substitution lemma for `SetFormula`;
3. Syntactic Cantor diagonalization via `diagFormula` (any definable enumeration of reals
   refutes `IsGapOrdinal`);
4. Marek–Srebrny Lemma 2.4: if a `ConstructibleLevel` is a gap ordinal and $x \in L_\beta$
   codes a real well-ordering $X$, then there is no `StageOrderEmbedding` of `Stage` into $X$
   (i.e. $\mathrm{ot}(X) < \beta$);
5. Concrete non-gap witness: a countable model containing the standard well-ordering $X_\omega$
   of order-type $\omega$ together with a `StageOrderEmbedding` of $\mathbb{N}$ into $X_\omega$
   and a proof of `¬ IsGapOrdinal`. -/
theorem main :
    -- Pillar 1: Cantor pairing bijection
    ((∀ m n : Nat, cantorUnpair (cantorPair m n) = (m, n)) ∧
     (∀ z : Nat, cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z)) ∧
    -- Pillar 2: Syntactic substitution lemma for SetFormula
    (∀ (M : Type) (E : M → M → Prop) (φ : SetFormula) (σ : Nat → Nat) (ρ : Nat → M),
      Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i))) ∧
    -- Pillar 3: Syntactic Cantor diagonalization refutes IsGapOrdinal
    (∀ (M : Type) (E : M → M → Prop) (natEmb : Nat → M)
      (enumForm : SetFormula) (params : Nat → M),
      (∀ a : M, ∃ n : Nat, ∀ m : Nat,
        realOfElem E natEmb a m ↔
          Sat M E enumForm (envCons (natEmb n) (envCons (natEmb m) params))) →
      IsDefinableReal M E natEmb
        (fun n => Sat M E (diagFormula enumForm) (envCons (natEmb n) params)) ∧
      (∀ a : M, ¬ ∀ n : Nat,
        Sat M E (diagFormula enumForm) (envCons (natEmb n) params) ↔
          realOfElem E natEmb a n) ∧
      ¬ IsGapOrdinal M E natEmb) ∧
    -- Pillar 4: Marek–Srebrny Lemma 2.4 (gap ordinal forbids real well-ordering of order-type ≥ β)
    (∀ (L : ConstructibleLevel),
      IsGapOrdinal L.M L.E L.natEmb →
      ∀ (x : L.M), IsRealWellOrder (realOfElem L.E L.natEmb x) →
        ∀ (_ : StageOrderEmbedding L.Stage L.stageLt (realOfElem L.E L.natEmb x)),
          False) ∧
    -- Pillar 5: Concrete witness of X_ω of order-type ω forcing ¬ IsGapOrdinal
    (∃ (M : Type) (E : M → M → Prop) (natEmb : Nat → M) (xω : M),
      IsRealWellOrder (realOfElem E natEmb xω) ∧
      Nonempty (StageOrderEmbedding Nat (fun a b => a < b) (realOfElem E natEmb xω)) ∧
      ¬ IsGapOrdinal M E natEmb) := by
  sorry

end OMA.S_mo_421544
