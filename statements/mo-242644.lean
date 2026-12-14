import Mathlib

namespace OMA.S_mo_242644

/- A membership structure with names for specific set operations. All sets,
   including all function graphs, are internal to the structure. -/
structure Sets where
  V : Type
  edge : V → V → Prop
  zero : V
  omega : V
  succ : V → V
  upair : V → V → V
  unions : V → V
  power : V → V
  app : V → V → V
  maps : V → V → V
  ran : V → V

instance (S : Sets) : Membership S.V S.V where
  mem y x := S.edge x y

namespace Sets

variable (S : Sets)

def sub (a b : S.V) : Prop := ∀ x ∈ a, x ∈ b

def pair (a b : S.V) : S.V := S.upair (S.upair a a) (S.upair a b)

def value (f x y : S.V) : Prop := ∀ z, S.pair x z ∈ f ↔ z = y

def isMap (f a b : S.V) : Prop :=
  (∀ p, p ∈ f ↔ ∃ x ∈ a, p = S.pair x (S.app f x)) ∧
  ∀ x ∈ a, S.app f x ∈ b

def inductiveSet (a : S.V) : Prop := S.zero ∈ a ∧ ∀ x ∈ a, S.succ x ∈ a

/- First-order definability with parameters for the ZF schemes. The term
   constructors use definitional extensions specified in ZF below. -/
inductive Term (n : ℕ) : ((Fin n → S.V) → S.V) → Prop where
  | var (j : Fin n) : Term n fun v => v j
  | param (a : S.V) : Term n fun _ => a
  | pair {f g} : Term n f → Term n g → Term n fun v => S.pair (f v) (g v)
  | app {f g} : Term n f → Term n g → Term n fun v => S.app (f v) (g v)
  | maps {f g} : Term n f → Term n g → Term n fun v => S.maps (f v) (g v)
  | power {f} : Term n f → Term n fun v => S.power (f v)
  | succ {f} : Term n f → Term n fun v => S.succ (f v)

inductive Definable : {n : ℕ} → ((Fin n → S.V) → Prop) → Prop where
  | mem {n : ℕ} {f g : (Fin n → S.V) → S.V} :
      S.Term n f → S.Term n g → Definable fun v => f v ∈ g v
  | eq {n : ℕ} {f g : (Fin n → S.V) → S.V} :
      S.Term n f → S.Term n g → Definable fun v => f v = g v
  | neg {n : ℕ} {p : (Fin n → S.V) → Prop} :
      Definable p → Definable fun v => ¬p v
  | conj {n : ℕ} {p q : (Fin n → S.V) → Prop} :
      Definable p → Definable q → Definable fun v => p v ∧ q v
  | ex {n : ℕ} {p : (Fin (n+1) → S.V) → Prop} :
      Definable p → Definable (n := n) fun v => ∃ x, p (Matrix.vecCons x v)

structure ZF : Prop where
  ext : ∀ a b : S.V, (∀ x, x ∈ a ↔ x ∈ b) → a = b
  empty : ∀ x, x ∉ S.zero
  pairing : ∀ a b x, x ∈ S.upair a b ↔ x = a ∨ x = b
  union : ∀ a x, x ∈ S.unions a ↔ ∃ b ∈ a, x ∈ b
  powers : ∀ a x, x ∈ S.power a ↔ S.sub x a
  successor : ∀ a x, x ∈ S.succ a ↔ x ∈ a ∨ x = a
  infinity : S.inductiveSet S.omega ∧ ∀ a, S.inductiveSet a → S.sub S.omega a
  foundation : ∀ a : S.V, a ≠ S.zero → ∃ b ∈ a, ∀ x ∈ b, x ∉ a
  separation : ∀ (a : S.V) (p : (Fin 1 → S.V) → Prop), S.Definable p →
    ∃ b : S.V, ∀ x, x ∈ b ↔ x ∈ a ∧ p ![x]
  replacement : ∀ (a : S.V) (p : (Fin 2 → S.V) → Prop), S.Definable p →
    (∀ x ∈ a, ∃! y, p ![x,y]) → ∃ b : S.V, ∀ y, y ∈ b ↔ ∃ x ∈ a, p ![x,y]
  evaluation : ∀ f x, S.value f x (S.app f x) ∨
    ((¬ ∃ y, S.value f x y) ∧ S.app f x = S.zero)
  functions : ∀ a b f, f ∈ S.maps a b ↔ S.isMap f a b
  range : ∀ f y, y ∈ S.ran f ↔ ∃ x, S.pair x y ∈ f

def injOn (f a : S.V) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, S.app f x = S.app f y → x = y

def countable (a : S.V) : Prop := ∃ f ∈ S.maps a S.omega, S.injOn f a

/- Countable choice in the equivalent form for total relations on countable sets. -/
def ACC : Prop :=
  ∀ a b r : S.V, S.countable a → (∀ x ∈ a, ∃ y ∈ b, S.pair x y ∈ r) →
    ∃ f ∈ S.maps a b, ∀ x ∈ a, S.pair x (S.app f x) ∈ r

def ordinal (a : S.V) : Prop :=
  (∀ x ∈ a, S.sub x a) ∧ ∀ x ∈ a, ∀ y ∈ a, x ∈ y ∨ x = y ∨ y ∈ x

def firstUncountable (a : S.V) : Prop :=
  S.ordinal a ∧ ¬S.countable a ∧ ∀ x ∈ a, S.countable x

def equipotent (a b : S.V) : Prop :=
  ∃ f ∈ S.maps a b, S.injOn f a ∧ S.ran f = b

def finite (a : S.V) : Prop := ∃ n ∈ S.omega, S.equipotent n a

def reals : S.V := S.power S.omega

def continuum (c : S.V) : Prop :=
  S.ordinal c ∧ S.equipotent c S.reals ∧ ∀ b ∈ c, ¬S.equipotent b S.reals

/- An ultrafilter relative to a Boolean algebra of subsets of I. -/
def ultra (I U : S.V) (alg : S.V → Prop) : Prop :=
  I ∈ U ∧ S.zero ∉ U ∧ (∀ X ∈ U, alg X) ∧
  (∀ X ∈ U, ∀ Y, alg Y → S.sub X Y → Y ∈ U) ∧
  (∀ X ∈ U, ∀ Y ∈ U, ∃ Z ∈ U, ∀ i, i ∈ Z ↔ i ∈ X ∧ i ∈ Y) ∧
  ∀ X, alg X → X ∈ U ∨ ∃ Y ∈ U, ∀ i, i ∈ Y ↔ i ∈ I ∧ i ∉ X

def axes (A : S.V) : Prop :=
  ∀ a, a ∈ A ↔ ∃ c, S.continuum c ∧ a ∈ S.maps c S.reals ∧
    S.ultra S.omega (S.ran a) (fun X => X ∈ S.reals)

def agrees (u x y : S.V) : Prop := ∀ j ∈ u, S.app x j = S.app y j

def axisLT (a b : S.V) : Prop :=
  ∃ ξ p q, S.pair ξ p ∈ a ∧ S.pair ξ q ∈ b ∧ S.agrees ξ a b ∧
    ∃ k ∈ S.omega, k ∉ p ∧ k ∈ q ∧ ∀ j ∈ k, (j ∈ p ↔ j ∈ q)

def indices (A : S.V) : S.V := S.maps A S.omega

def supports (A u X : S.V) : Prop :=
  ∀ x ∈ S.indices A, ∀ y ∈ S.indices A, S.agrees u x y → (x ∈ X ↔ y ∈ X)

def cylinder (A X : S.V) : Prop :=
  S.sub X (S.indices A) ∧ ∃ u ∈ S.power A, S.finite u ∧ S.supports A u X

def change (a x y j : S.V) : Prop :=
  ∀ k ∈ a, k ≠ j → S.app x k = S.app y k

def large (I U : S.V) (p : S.V → Prop) : Prop :=
  ∃ X ∈ U, ∀ i ∈ I, i ∈ X ↔ p i

/- The j-th step eliminates coordinate s(j) by its ultrafilter. Thus the
   smallest coordinate is the innermost generalized quantifier. -/
def tensorTest (A X n s : S.V) : Prop :=
  ∃ h ∈ S.maps (S.succ n) (S.power (S.indices A)),
    S.app h S.zero = X ∧ S.app h n = S.indices A ∧
    ∀ j ∈ n, ∀ x ∈ S.indices A,
      let a := S.app s j
      x ∈ S.app h (S.succ j) ↔
        S.large S.omega (S.ran a) (fun k =>
          ∃ y ∈ S.app h j, S.change A x y a ∧ S.app y a = k)

def tensor (A D : S.V) : Prop :=
  S.ultra (S.indices A) D (S.cylinder A) ∧
  ∀ X, S.cylinder A X → ∀ n ∈ S.omega, ∀ s ∈ S.maps n A,
    (∀ j ∈ n, ∀ k ∈ j, S.axisLT (S.app s k) (S.app s j)) →
    S.supports A (S.ran s) X → (X ∈ D ↔ S.tensorTest A X n s)

def supportedMap (A B f : S.V) : Prop :=
  f ∈ S.maps (S.indices A) B ∧ ∃ u ∈ S.power A, S.finite u ∧
    ∀ x ∈ S.indices A, ∀ y ∈ S.indices A, S.agrees u x y → S.app f x = S.app f y

def isClass (A D B f c : S.V) : Prop :=
  S.supportedMap A B f ∧ ∀ g, g ∈ c ↔ S.supportedMap A B g ∧
    S.large (S.indices A) D (fun x => S.app f x = S.app g x)

def imageTuple (n e t u : S.V) : Prop :=
  ∀ j ∈ n, S.app u j = S.app e (S.app t j)

def symbols (n : S.V) : S.V := S.power (S.maps n S.reals)

end Sets

/- The arrays of carriers, transition maps, and relation interpretations
   are internal sets, also for a model with externally ill-founded ordinals. -/
structure Iteration (S : Sets) where
  A : S.V
  D : S.V
  last : S.V
  spaces : S.V
  arrows : S.V
  relations : S.V

namespace Iteration

variable {S : Sets} (K : Iteration S)

def stages : S.V := S.succ K.last

def space (α : S.V) : S.V := S.app K.spaces α

def arrow (α β : S.V) : S.V := S.app K.arrows (S.pair α β)

def rel (α m E : S.V) : S.V := S.app K.relations (S.pair α (S.pair m E))

def tuples (α n : S.V) : S.V := S.maps n (K.space α)

def coherent : Prop :=
  (∀ α ∈ K.stages, ∀ x ∈ K.space α, S.app (K.arrow α α) x = x) ∧
  ∀ γ ∈ K.stages, ∀ β ∈ S.succ γ,
    K.arrow β γ ∈ S.maps (K.space β) (K.space γ) ∧
    S.injOn (K.arrow β γ) (K.space β) ∧
    ∀ α ∈ S.succ β, ∀ x ∈ K.space α,
      S.app (K.arrow α γ) x = S.app (K.arrow β γ) (S.app (K.arrow α β) x)

def initial : Prop :=
  K.space S.zero = S.reals ∧
  ∀ m ∈ S.omega, m ≠ S.zero → ∀ E ∈ S.symbols m, K.rel S.zero m E = E

/- For a tuple t of classes, p(i) is the tuple of values at index i of
   the chosen representatives. Each column must belong to its class. -/
def represents (α m t p : S.V) : Prop :=
  p ∈ S.maps (S.indices K.A) (K.tuples α m) ∧
  ∀ j ∈ m, ∃ f ∈ S.app t j, ∀ i ∈ S.indices K.A, S.app (S.app p i) j = S.app f i

def successor (α : S.V) : Prop :=
  let β := S.succ α
  (∀ c, c ∈ K.space β ↔ ∃ f, S.isClass K.A K.D (K.space α) f c) ∧
  (∀ x ∈ K.space α, ∃ f, S.isClass K.A K.D (K.space α) f (S.app (K.arrow α β) x) ∧
    ∀ i ∈ S.indices K.A, S.app f i = x) ∧
  ∀ m ∈ S.omega, m ≠ S.zero → ∀ E ∈ S.symbols m, ∀ t ∈ K.tuples β m,
    t ∈ K.rel β m E ↔ ∃ p, K.represents α m t p ∧
      S.large (S.indices K.A) K.D (fun i => S.app p i ∈ K.rel α m E)

/- At a limit each element is tagged by the first stage where it appears.
   The maps respect these tags, and relations pull back to every earlier stage. -/
def firstAppears (α x : S.V) : Prop :=
  x ∈ K.space α ∧ ∀ γ ∈ α, x ∉ S.ran (K.arrow γ α)

def directLimit (δ : S.V) : Prop :=
  (∀ p, p ∈ K.space δ ↔ ∃ α ∈ δ, ∃ x, K.firstAppears α x ∧ p = S.pair α x) ∧
  (∀ α ∈ δ, ∀ x ∈ K.space α, ∃ γ ∈ S.succ α, ∃ y, K.firstAppears γ y ∧
    S.app (K.arrow γ α) y = x ∧ S.app (K.arrow α δ) x = S.pair γ y) ∧
  ∀ α ∈ δ, ∀ m ∈ S.omega, m ≠ S.zero → ∀ E ∈ S.symbols m,
    ∀ t ∈ K.tuples α m, ∀ u ∈ K.tuples δ m, S.imageTuple m (K.arrow α δ) t u →
      (u ∈ K.rel δ m E ↔ t ∈ K.rel α m E)

def kanoveiShelah : Prop :=
  S.axes K.A ∧ S.tensor K.A K.D ∧ S.firstUncountable K.last ∧
  K.coherent ∧ K.initial ∧
  (∀ α ∈ K.last, K.successor α) ∧
  (∀ δ ∈ K.stages, δ ≠ S.zero → (∀ α ∈ δ, S.succ α ≠ δ) → K.directLimit δ) ∧
  ∀ α ∈ K.stages, ∀ m ∈ S.omega, m ≠ S.zero → ∀ E ∈ S.symbols m,
    S.sub (K.rel α m E) (K.tuples α m)

/- A row of an internal truth table records all satisfying assignments of
   one subformula at each stage. The same operation and operands apply at
   every stage. The finite variable set n includes the bound variables. -/
def records (T i α t : S.V) : Prop := S.pair (S.pair i α) t ∈ T

def row (n T i : S.V) (P : S.V → S.V → Prop) : Prop :=
  ∀ α ∈ K.stages, ∀ t ∈ K.tuples α n, records T i α t ↔ P α t

def formulaStep (n T i : S.V) : Prop :=
  (∃ j ∈ n, ∃ k ∈ n, K.row n T i fun _ t => S.app t j = S.app t k) ∨
  (∃ m ∈ S.omega, m ≠ S.zero ∧ ∃ E ∈ S.symbols m, ∃ v ∈ S.maps m n,
    K.row n T i fun α t =>
      ∃ u ∈ K.tuples α m, (∀ j ∈ m, S.app u j = S.app t (S.app v j)) ∧
        u ∈ K.rel α m E) ∨
  (∃ h ∈ i, K.row n T i fun α t => ¬records T h α t) ∨
  (∃ h ∈ i, ∃ j ∈ i, K.row n T i fun α t => records T h α t ∧ records T j α t) ∨
  (∃ h ∈ i, ∃ j ∈ n, K.row n T i fun α t =>
    ∃ u ∈ K.tuples α n, S.change n t u j ∧ records T h α u)

def transferFails : Prop :=
  ∃ n ∈ S.omega, ∃ l ∈ S.omega, ∃ T : S.V,
    (∀ i ∈ S.succ l, K.formulaStep n T i) ∧
    ∃ t ∈ K.tuples S.zero n, ∃ u ∈ K.tuples K.last n,
      S.imageTuple n (K.arrow S.zero K.last) t u ∧
      ¬(records T l S.zero t ↔ records T l K.last u)

end Iteration

/--
Mikhail Katz, https://mathoverflow.net/questions/242644

Is there a model of ZF with countable choice in which a first-order formula
with real parameters changes truth value under the canonical map into the
Kanovei–Shelah hyperreals?

* The question asks, IS there a model of ZF+ACC where transfer actually fails
  for the definable hyperreal field of Kanovei and Shelah?
  The model is an arbitrary set-sized membership structure. The ZF schemes
  range over first-order formulas with parameters. Its ordinals, finite sets,
  functions and satisfaction tables are internal, with no external
  well-foundedness or standardness requirement.
* The sentence about the usual proof of Los and transfer specifies ACC
  (countable choice). It is expressed by uniformization of total relations
  on sets admitting an injection into the model's natural numbers.
* The opening sentence, In 2003 Kanovei and Shelah constructed a definable
  hyperreal field, links to https://arxiv.org/abs/math/0311165. Sections 1–3
  specify the lexicographic array, the finite-support tensor ultrapower and
  its iteration to the first uncountable ordinal, with direct limits at
  limit stages. The tensor can be evaluated on any finite support by
  Proposition 2(iv). The array uses maps onto entire ultrafilters.
* The continuum in Section 1 is read as the least ordinal equinumerous with
  the power set of omega. The ordinal is quantified inside the condition
  defining an axis. If the continuum cannot be well ordered there are no
  axes, since enumerating an ultrafilter also enumerates all subsets via
  complements. The empty array gives the trivial extension, which Katz
  explicitly includes in his comment on the question.
* Transfer has the meaning in Theorems 1 and 4 of the linked paper. The
  language names every finitary relation of positive arity. The reals are
  coded by subsets of omega, using the ZF bijection obtained from rational
  cuts and the ternary Cantor set injection by Cantor–Bernstein. With all
  relations named this recoding just transports the language. A formula is
  evaluated as a finite list of rows for atoms, equality, negation,
  conjunction and existential quantification. Every row uses the same
  syntax at all stages. Failure compares the last row at a real tuple and
  at its image in the final stage.

Finite controls used a two-point analogue of omega. For zero through three
axes all 2662 tests over principal points, subsets and supporting coordinate
sets agreed with evaluation at the point. With two axes and a four-element
base the 256 functions gave four classes of size 64. For all 65536 binary
relations and all 16 assignments, the rows for ∃ y, R(x,y) ∧ x ≠ y agreed
on the base and the quotient. These checks concern finite analogues only.
-/
theorem main :
    ∃ S : Sets, S.ZF ∧ S.ACC ∧ ∃ K : Iteration S, K.kanoveiShelah ∧ K.transferFails := by
  sorry

end OMA.S_mo_242644
