import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_448515

/-!
# MathOverflow 448515: Can any pair of associate parabolics be related by opposite parabolics?

Formalization of the main theorem and all three structural lemmas from MO 448515
for parabolic root subsets of any finite root system `Phi subset Z^r` (closed under
negation, with no zero root), together with a concrete non-degenerate positive witness
and coupled negative contrast in type `A_2` (`SL_3`).

In a split reductive group `G` with maximal torus `T` and root system `Phi`, each
parabolic subgroup `P` containing `T` is determined by a cocharacter `lam : Z^r` via
`P_lam = { alpha in Phi | <lam, alpha> >= 0 }`, with Levi roots
`L(P_lam) = { alpha in Phi | <lam, alpha> = 0 }`.
Two parabolics are:
- *associate* (relative to `T`) iff they have the same Levi roots `L(P_1) = L(P_2)`;
- *opposite* iff `P_1 cap P_2 = L(P_1) = L(P_2)`;
- *somewhat opposite* iff there exists a parabolic `Q` containing both `P_1` and `P_2`
  such that their images `P_1 cap L(Q)` and `P_2 cap L(Q)` in the Levi quotient `L(Q)`
  are opposite parabolics.
-/

/-! ## 1. Finite Root Systems and Parabolic Subsets -/

/-- Sum of an integer-valued function over `Fin n`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSumInt (fun i => f i.castSucc) + f (Fin.last _)

/-- Standard pairing `<lam, alpha>` between a cocharacter `lam : Fin r -> Int`
and a root `alpha : Fin r -> Int`. -/
def intDot {r : Nat} (lam alpha : Fin r → Int) : Int :=
  finSumInt (fun k => lam k * alpha k)

/-- A finite root system (more generally, a finite central hyperplane arrangement)
in `Z^r`: a finite list of nonzero roots closed under negation. -/
structure FiniteRootSystem (r m : Nat) where
  root : Fin m → Fin r → Int
  nonzero : ∀ i : Fin m, ∃ k : Fin r, root i k ≠ 0
  negClosed : ∀ i : Fin m, ∃ j : Fin m, ∀ k : Fin r, root j k = - root i k

/-- Parabolic root subset `P_lam = { alpha in Phi | <lam, alpha> >= 0 }`. -/
def parabolicSet {r m : Nat} (Φ : FiniteRootSystem r m) (lam : Fin r → Int) (i : Fin m) : Prop :=
  0 ≤ intDot lam (Φ.root i)

/-- Levi root subset `L(P_lam) = { alpha in Phi | <lam, alpha> = 0 }`. -/
def leviSet {r m : Nat} (Φ : FiniteRootSystem r m) (lam : Fin r → Int) (i : Fin m) : Prop :=
  intDot lam (Φ.root i) = 0

/-- Equality of parabolic subsets `P_1 = P_2`. -/
def SameParabolic {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) : Prop :=
  ∀ i : Fin m, parabolicSet Φ l1 i ↔ parabolicSet Φ l2 i

/-- Inclusion of parabolic subsets `P_1 subseteq P_2`. -/
def ParabolicSub {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) : Prop :=
  ∀ i : Fin m, parabolicSet Φ l1 i → parabolicSet Φ l2 i

/-- Associate parabolics: `P_1` and `P_2` share the same Levi root system `L(P_1) = L(P_2)`. -/
def Associate {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) : Prop :=
  ∀ i : Fin m, leviSet Φ l1 i ↔ leviSet Φ l2 i

/-- Opposite parabolics: `P_1` and `P_2` are associate and `P_1 cap P_2 = L(P_1)`. -/
def Opposite {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) : Prop :=
  Associate Φ l1 l2 ∧
  ∀ i : Fin m, (parabolicSet Φ l1 i ∧ parabolicSet Φ l2 i) ↔ leviSet Φ l1 i

/-- Somewhat opposite parabolics: `P_1` and `P_2` are associate and there exists a
parabolic `Q = P_mu` containing both `P_1` and `P_2` such that their images in `L(Q)`
are opposite parabolics. -/
def SomewhatOpposite {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) : Prop :=
  Associate Φ l1 l2 ∧
  ∃ mu : Fin r → Int,
    ParabolicSub Φ l1 mu ∧
    ParabolicSub Φ l2 mu ∧
    ∀ i : Fin m, leviSet Φ mu i →
      ((parabolicSet Φ l1 i ∧ parabolicSet Φ l2 i) ↔ leviSet Φ l1 i)

/-- A Borel parabolic has trivial Levi root system (`<rho, alpha> != 0` for all roots). -/
def IsBorel {r m : Nat} (Φ : FiniteRootSystem r m) (rho : Fin r → Int) : Prop :=
  ∀ i : Fin m, intDot rho (Φ.root i) ≠ 0

/-- A submaximal parabolic is a maximal element in the poset of proper parabolics. -/
def IsSubmaximal {r m : Nat} (Φ : FiniteRootSystem r m) (lam : Fin r → Int) : Prop :=
  (∃ i : Fin m, ¬ parabolicSet Φ lam i) ∧
  ∀ mu : Fin r → Int, ParabolicSub Φ lam mu →
    SameParabolic Φ lam mu ∨ ∀ i : Fin m, parabolicSet Φ mu i

/-! ## 2. Chains of Pairwise Somewhat-Opposite Parabolics -/

/-- Strict growth of the intersection with a target parabolic `P_target`. -/
def StrictIntersectionGrow {r m : Nat} (Φ : FiniteRootSystem r m)
    (target l1 l2 : Fin r → Int) : Prop :=
  (∀ i : Fin m, (parabolicSet Φ l1 i ∧ parabolicSet Φ target i) →
    (parabolicSet Φ l2 i ∧ parabolicSet Φ target i)) ∧
  ∃ i : Fin m,
    ¬ (parabolicSet Φ l1 i ∧ parabolicSet Φ target i) ∧
    (parabolicSet Φ l2 i ∧ parabolicSet Φ target i)

/-- A chain of parabolics where consecutive elements are somewhat opposite and the
intersection with `target` grows strictly at each step. -/
def SomewhatOppositeChain {r m : Nat} (Φ : FiniteRootSystem r m) (target : Fin r → Int) :
    List (Fin r → Int) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
      SomewhatOpposite Φ a b ∧
      StrictIntersectionGrow Φ target a b ∧
      SomewhatOppositeChain Φ target (b :: rest)

/-- An unrestricted chain of pairwise somewhat-opposite parabolics (used for the
negative contrast showing non-associate parabolics cannot be connected by any chain). -/
def AnySomewhatOppositeChain {r m : Nat} (Φ : FiniteRootSystem r m) :
    List (Fin r → Int) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
      SomewhatOpposite Φ a b ∧ AnySomewhatOppositeChain Φ (b :: rest)

/-! ## 3. Concrete Type A_2 (SL_3) Root System -/

/-- The 6 roots of type `A_2` in `Z^3`: `e_i - e_j` for `i != j`. -/
def a2Root : Fin 6 → Fin 3 → Int
  | ⟨0, _⟩ => fun k => if k.val = 0 then 1 else if k.val = 1 then -1 else 0
  | ⟨1, _⟩ => fun k => if k.val = 0 then 1 else if k.val = 2 then -1 else 0
  | ⟨2, _⟩ => fun k => if k.val = 1 then 1 else if k.val = 2 then -1 else 0
  | ⟨3, _⟩ => fun k => if k.val = 0 then -1 else if k.val = 1 then 1 else 0
  | ⟨4, _⟩ => fun k => if k.val = 0 then -1 else if k.val = 2 then 1 else 0
  | ⟨5, _⟩ => fun k => if k.val = 1 then -1 else if k.val = 2 then 1 else 0

/-- Cocharacter `(2, 1, 0)` defining the standard upper-triangular Borel `B_1` in `SL_3`. -/
def a2Borel1 : Fin 3 → Int
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

/-- Cocharacter `(0, 2, 1)` defining an associate Borel `B_2` in `SL_3` at distance 2 from `B_1`. -/
def a2Borel2 : Fin 3 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- Cocharacter `(1, 1, 0)` defining a maximal proper parabolic `P` in `SL_3` (not associate to `B_1`). -/
def a2MaxParabolic : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

/-! ## 4. Main Theorem -/

theorem main :
    -- Part 1: Three structural warm-up lemmas from MO 448515
    (∀ {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int),
      Associate Φ l1 l2 →
      -- (1a) Two associate parabolics containing a common Borel are equal.
      (∀ rho : Fin r → Int, IsBorel Φ rho →
        ParabolicSub Φ rho l1 → ParabolicSub Φ rho l2 → SameParabolic Φ l1 l2) ∧
      -- (1b) Any parabolic associate to a submaximal parabolic is equal or opposite to it.
      (IsSubmaximal Φ l1 → SameParabolic Φ l1 l2 ∨ Opposite Φ l1 l2) ∧
      -- (1c) For any parabolic Q containing the common Levi, the induced parabolics in L(Q)
      -- are associate with the same common Levi.
      (∀ q : Fin r → Int,
        (∀ i : Fin m, leviSet Φ l1 i → parabolicSet Φ q i) →
        ∀ i : Fin m, leviSet Φ q i →
          ((parabolicSet Φ l1 i ∧ ∃ j, (∀ k, Φ.root j k = - Φ.root i k) ∧ parabolicSet Φ l1 j) ↔
           (parabolicSet Φ l2 i ∧ ∃ j, (∀ k, Φ.root j k = - Φ.root i k) ∧ parabolicSet Φ l2 j)))) ∧
    -- Part 2: Main theorem — any two associate parabolics are connected by a finite chain of
    -- pairwise somewhat-opposite associate parabolics whose intersection with P_2 strictly grows
    (∀ {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int),
      Associate Φ l1 l2 →
      ∃ chain : List (Fin r → Int),
        chain.head? = some l1 ∧
        (∃ last, chain.getLast? = some last ∧ SameParabolic Φ last l2) ∧
        (∀ lam ∈ chain, Associate Φ l1 lam) ∧
        SomewhatOppositeChain Φ l2 chain) ∧
    -- Part 3: Concrete non-degenerate positive witness in type A_2 (SL_3):
    -- B_1 and B_2 are associate, neither equal nor opposite nor 1-step somewhat opposite,
    -- yet connected by a 2-step chain of pairwise somewhat-opposite parabolics
    (∃ Φ : FiniteRootSystem 3 6,
      Φ.root = a2Root ∧
      Associate Φ a2Borel1 a2Borel2 ∧
      ¬ SameParabolic Φ a2Borel1 a2Borel2 ∧
      ¬ Opposite Φ a2Borel1 a2Borel2 ∧
      ¬ SomewhatOpposite Φ a2Borel1 a2Borel2 ∧
      ∃ mid : Fin 3 → Int,
        SomewhatOpposite Φ a2Borel1 mid ∧
        SomewhatOpposite Φ mid a2Borel2 ∧
        -- Part 4: Coupled negative contrast in the same A_2 root system:
        -- B_1 and the maximal parabolic P are not associate and cannot be connected by any chain
        ¬ Associate Φ a2Borel1 a2MaxParabolic ∧
        ∀ chain : List (Fin 3 → Int),
          chain.head? = some a2Borel1 →
          (∃ last, chain.getLast? = some last ∧ SameParabolic Φ last a2MaxParabolic) →
          ¬ AnySomewhatOppositeChain Φ chain) := by
  sorry

end OMA.S_mo_448515
