import Mathlib.Logic.Equiv.Defs

/-
Problem: mo-57763
Title: Restricted Versions of Hechler Forcing
Source: https://mathoverflow.net/questions/57763/restricted-versions-of-hechler-forcing
-/

namespace OMA.S_mo_57763

/-- Baire space omega^omega. -/
abbrev Baire : Type := Nat → Nat

/-- Finite sequences of natural numbers (stems in omega^{<omega}). -/
abbrev Stem : Type := List Nat

/-- Pointwise order on Baire space. -/
def PtLe (f g : Baire) : Prop :=
  ∀ n : Nat, f n ≤ g n

/-- Eventual dominance on a subset A subseteq omega. -/
def DomOn (A : Nat → Prop) (f g : Baire) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → A n → g n ≤ f n

/-- Pointwise maximum of two functions in Baire space. -/
def ptMax (f g : Baire) : Baire :=
  fun n => max (f n) (g n)

/-- Directedness of F subseteq omega^omega: any two elements have a common upper bound in F. -/
def IsDirected (F : Baire → Prop) : Prop :=
  ∀ f g : Baire, F f → F g → ∃ h : Baire, F h ∧ PtLe f h ∧ PtLe g h

/-- Closure of F under finite pointwise suprema (max). -/
def ClosedUnderMax (F : Baire → Prop) : Prop :=
  ∀ f g : Baire, F f → F g → F (ptMax f g)

/-- F has no maximal elements (for every f in F there is g in F strictly above f somewhere). -/
def NoMaximal (F : Baire → Prop) : Prop :=
  ∀ f : Baire, F f → ∃ g : Baire, F g ∧ PtLe f g ∧ ∃ n : Nat, f n < g n

/-- F is closed downwards under pointwise <=. -/
def DownwardClosed (F : Baire → Prop) : Prop :=
  ∀ f g : Baire, F g → PtLe f g → F f

/-- Prefix relation on stems. -/
def StemPrefix (s t : Stem) : Prop :=
  ∃ r : Stem, t = s ++ r

/-- Conditions of restricted Hechler forcing D(F). -/
structure HechlerCond (F : Baire → Prop) : Type where
  stem : Stem
  bound : Baire
  bound_mem : F bound

/-- Forcing order on D(F): (t, g) <= (s, f) iff t extends s, f <= g, and t(n) > f(n)
for all n in dom(t) \ dom(s). -/
def HechlerLe {F : Baire → Prop} (q p : HechlerCond F) : Prop :=
  StemPrefix p.stem q.stem ∧
  PtLe p.bound q.bound ∧
  ∀ (n : Nat) (hn : n < q.stem.length), p.stem.length ≤ n → p.bound n < q.stem[n]

/-- Conditions of Jech's finite-subset Hechler forcing D_Jech(F): pairs (s, E)
where s is a stem and E is a nonempty finite list (head :: tail) of functions in F. -/
structure JechCond (F : Baire → Prop) : Type where
  stem : Stem
  head : {f : Baire // F f}
  tail : List {f : Baire // F f}

/-- Membership in the nonempty finite family E = head :: tail of a Jech condition. -/
def JechMem {F : Baire → Prop} (e : {f : Baire // F f}) (p : JechCond F) : Prop :=
  e = p.head ∨ e ∈ p.tail

/-- Forcing order on D_Jech(F): (t, F') <= (s, E) iff t extends s, E subseteq F',
and t(n) > e(n) for all e in E and n in dom(t) \ dom(s). -/
def JechLe {F : Baire → Prop} (q p : JechCond F) : Prop :=
  StemPrefix p.stem q.stem ∧
  (∀ e : {f : Baire // F f}, JechMem e p → JechMem e q) ∧
  ∀ (e : {f : Baire // F f}), JechMem e p →
    ∀ (n : Nat) (hn : n < q.stem.length), p.stem.length ≤ n → e.val n < q.stem[n]

/-- Compatibility in a forcing poset (preorder). -/
def Compatible {P : Type} (le : P → P → Prop) (p q : P) : Prop :=
  ∃ r : P, le r p ∧ le r q

/-- Antichain in a forcing poset. -/
def IsAntichain {P : Type} (le : P → P → Prop) (A : P → Prop) : Prop :=
  ∀ p q : P, A p → A q → p ≠ q → ¬ Compatible le p q

/-- Pointwise supremum f_E(n) = sup { e(n) : e in E } with base f0 when E = []. -/
def supList (f0 : Baire) : List Baire → Baire
  | [] => f0
  | e :: es => ptMax e (supList f0 es)

/-- The canonical map (s, E) |-> (s, f_E) from D_Jech(F) to D(F). -/
def jechToHechler {F : Baire → Prop} (hmax : ClosedUnderMax F) (p : JechCond F) :
    HechlerCond F where
  stem := p.stem
  bound := supList p.head.val (p.tail.map Subtype.val)
  bound_mem := by
    induction p.tail with
    | nil => exact p.head.property
    | cons e es ih => exact hmax e.val _ e.property ih

/-- A P-name for a function omega -> omega, represented by dense deciding sets:
for each n and k, `decides n k p` means condition `p` forces `d_dot(n) = k`. -/
structure BaireName (P : Type) (le : P → P → Prop) : Type where
  decides : Nat → Nat → P → Prop
  monotone : ∀ n k p q, le q p → decides n k p → decides n k q
  consistent : ∀ n k₁ k₂ p, decides n k₁ p → decides n k₂ p → k₁ = k₂
  dense : ∀ n p, ∃ q k, le q p ∧ decides n k q

/-- A P-name d_dot is forced to be eventually dominating if for every ground-model
function g and every condition p, there is q <= p and N such that for all n >= N,
q forces g(n) <= d_dot(n) (i.e., any r <= q deciding d_dot(n) = k satisfies g(n) <= k). -/
def ForcesDominating {P : Type} (le : P → P → Prop) (d : BaireName P le) : Prop :=
  ∀ (g : Baire) (p : P), ∃ (q : P) (N : Nat), le q p ∧
    ∀ (n k : Nat) (r : P), N ≤ n → le r q → d.decides n k r → g n ≤ k

/-- Concrete family from Question 2 of mo-57763:
F_h = { f in omega^omega : lim_{n -> infty} (h(n) - f(n)) = infty }. -/
def diffTendstoInftyFamily (h : Baire) : Baire → Prop :=
  fun f => ∀ M : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → f n + M ≤ h n

/-- Main theorem for mo-57763 (Restricted Versions of Hechler Forcing):
1. Directedness => ccc: If F is directed, conditions with the same stem are compatible
   and every antichain in D(F) injects into Nat (is countable).
2. Forcing equivalence with Jech's poset: If F is nonempty and closed under finite maxima,
   jechToHechler preserves order, preserves and reflects compatibility, and is surjective
   onto D(F).
3. Obstructions to adding dominating reals:
   (a) If F is pointwise bounded by b, D(F) does not force the generic real to dominate b + 1
       (every condition (s, f) has an extension (t, f) with a value <= b(m) + 1 above N).
   (b) If F is countable, there exists b in omega^omega eventually dominating all f in F.
   (c) Any forcing poset with a countable dense subset adds no dominating real for any P-name.
4. Dominating real on an infinite subset: If A subseteq omega is infinite and F|_A dominates
   omega^A, then every (s, f) extends to (s, f') forcing the generic real on A to dominate g.
5. Concrete witnesses: F_h for h(n) = n is directed, downward closed, has no maximal
   elements, and is bounded above by h; full Baire space is directed, closed under max,
   and dominates omega^omega. -/
theorem main :
    (∀ (F : Baire → Prop), IsDirected F →
      (∀ (s : Stem) (f g : Baire) (hf : F f) (hg : F g),
        Compatible (HechlerLe (F := F)) ⟨s, f, hf⟩ ⟨s, g, hg⟩) ∧
      (∀ (A : HechlerCond F → Prop), IsAntichain (HechlerLe (F := F)) A →
        ∃ enc : {p : HechlerCond F // A p} → Nat, Function.Injective enc)) ∧
    (∀ (F : Baire → Prop) (hmax : ClosedUnderMax F),
      (∀ p q : JechCond F, JechLe q p →
        HechlerLe (jechToHechler hmax q) (jechToHechler hmax p)) ∧
      (∀ p q : JechCond F,
        Compatible (JechLe (F := F)) p q ↔
        Compatible (HechlerLe (F := F))
          (jechToHechler hmax p) (jechToHechler hmax q)) ∧
      (∀ r : HechlerCond F, ∃ p : JechCond F,
        jechToHechler hmax p = r)) ∧
    ((∀ (F : Baire → Prop) (b : Baire),
      (∀ f : Baire, F f → DomOn (fun _ => True) b f) →
      ∀ (p : HechlerCond F) (N : Nat),
        ∃ (q : HechlerCond F) (m : Nat) (hm : m < q.stem.length),
          HechlerLe q p ∧ N ≤ m ∧ q.stem[m] ≤ b m + 1) ∧
     (∀ (F : Baire → Prop) (enum : Nat → Baire),
      (∀ f : Baire, F f → ∃ i : Nat, f = enum i) →
      ∃ b : Baire, ∀ f : Baire, F f → DomOn (fun _ => True) b f) ∧
     (∀ (P : Type) (p0 : P) (le : P → P → Prop) (d : BaireName P le) (D : Nat → P),
      (∀ a b c : P, le a b → le b c → le a c) →
      (∀ p : P, ∃ i : Nat, le (D i) p) →
      ¬ ForcesDominating le d)) ∧
    (∀ (F : Baire → Prop) (A : Nat → Prop),
      IsDirected F →
      (∀ N : Nat, ∃ n : Nat, N ≤ n ∧ A n) →
      (∀ g : Baire, ∃ f : Baire, F f ∧ DomOn A f g) →
      ∀ (g : Baire) (p : HechlerCond F),
        ∃ (q : HechlerCond F) (N : Nat),
          HechlerLe q p ∧
          ∀ (r : HechlerCond F) (m : Nat) (hm : m < r.stem.length),
            HechlerLe r q → N ≤ m → p.stem.length ≤ m → A m → g m < r.stem[m]) ∧
    (IsDirected (diffTendstoInftyFamily id) ∧
     DownwardClosed (diffTendstoInftyFamily id) ∧
     NoMaximal (diffTendstoInftyFamily id) ∧
     (∀ f : Baire, diffTendstoInftyFamily id f → DomOn (fun _ => True) id f)) ∧
    (IsDirected (fun _ => True) ∧
     ClosedUnderMax (fun _ => True) ∧
     (∀ g : Baire, ∃ f : Baire, (fun _ => True) f ∧ DomOn (fun _ => True) f g)) := by
  sorry

end OMA.S_mo_57763
