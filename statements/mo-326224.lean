import Mathlib

/-!
# Infinite products from fake Laver tables

Source: https://mathoverflow.net/questions/326224 (Joseph Van Name).

The table uses representatives from one to its size, with the size representing
zero. Products of table entries are left-associated, as in the author's comment
computing the factors for the thread constantly equal to one. A first hit at
level `n + 1` defines the factor with index `n`. The strict inequality in the
factor definition is applied to every nonempty proper prefix, as in the
preceding definition of admissibility.

The closed form and the polynomial-time condition may be read under any
specified interpretation. The theorem quantifies over those interpretations,
including the least restrictive one, since the incompatibility occurs before
either condition is imposed. The critical-class requirement is imposed for
every represented critical value. The obstruction also applies if that
requirement is imposed for every natural number.
-/

namespace OMA.S_mo_326224

open Filter
open scoped BigOperators Topology

abbrev Table := ℕ → ℕ → ℕ → ℕ
abbrev Threads (k : ℕ) := Fin k → ℕ → ℕ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def entry (n x : ℕ) : Prop := 1 ≤ x ∧ x ≤ 2 ^ n

def project (n x : ℕ) : ℕ :=
  if x % 2 ^ n = 0 then 2 ^ n else x % 2 ^ n

structure IsFakeSystem (T : Table) : Prop where
  closed : ∀ n x y, entry n x → entry n y → entry n (T n x y)
  leftIdentity : ∀ n x, entry n x → T n (2 ^ n) x = x
  successor : ∀ n x, entry n x → T n x 1 = project n (x + 1)
  compatible : ∀ m n x y, m ≤ n → entry n x → entry n y →
    project m (T n x y) = T m (project m x) (project m y)
  rows : ∀ n x, entry n x → ∃ m ≤ n,
    (∀ a b, 1 ≤ a → a < b → b ≤ 2 ^ m → T n x a < T n x b) ∧
    T n x (2 ^ m) = 2 ^ n ∧
    (∀ y, 1 ≤ y → y < 2 ^ n - 2 ^ m → T n x y = T n x (y + 2 ^ m))

structure AreThreads {k : ℕ} (X : Threads k) : Prop where
  entries : ∀ i n, entry n (X i n)
  compatible : ∀ i m n, m ≤ n → project m (X i n) = X i m

def wordValue {k : ℕ} (T : Table) (X : Threads k) (n : ℕ)
    (w : List (Fin k)) : ℕ :=
  w.foldl (fun x i => T n x (X i n)) (2 ^ n)

def FirstHit {k : ℕ} (T : Table) (X : Threads k) (n : ℕ)
    (w : List (Fin k)) : Prop :=
  w ≠ [] ∧ wordValue T X (n + 1) w = 2 ^ n ∧
  ∀ r, 0 < r → r < w.length → wordValue T X (n + 1) (w.take r) < 2 ^ n

def Admissible {k : ℕ} (T : Table) (X : Threads k) : Prop :=
  ∀ w : List (Fin k), w ≠ [] → ∃ n, FirstHit T X n w

def Critical {k : ℕ} (X : Threads k) (i : Fin k) (a : ℕ) : Prop :=
  (∃ n, X i n ≠ 2 ^ n) ∧
    ∃ N, ∀ n ≥ N, Nat.gcd (X i n) (2 ^ n) = a

noncomputable def classSum {k d : ℕ} (X : Threads k) (A : Fin k → Mat d)
    (a : ℕ) : Mat d := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => Critical X i a), A i

noncomputable def factor {k d : ℕ} (T : Table) (X : Threads k)
    (A : Fin k → Mat d) (n : ℕ) : Mat d := by
  classical
  exact 1 + ∑ᶠ w : List (Fin k), if FirstHit T X n w then (w.map A).prod else 0

noncomputable def partialProduct {k d : ℕ} (T : Table) (X : Threads k)
    (A : Fin k → Mat d) : ℕ → Mat d
  | 0 => factor T X A 0
  | n + 1 => factor T X A (n + 1) * partialProduct T X A n

def ExampleConditions {k d : ℕ} (T : Table) (X : Threads k) (A : Fin k → Mat d)
    (ClosedForm : (ℕ → Mat d) → Prop)
    (PolynomialTime : Table → Threads k → (ℕ → Mat d) → Prop) : Prop :=
  let B := partialProduct T X A
  let D : Mat d := 1 - ∑ i, A i
  (∀ i r c, IsAlgebraic ℚ (A i r c)) ∧
  IsUnit D.det ∧
  Tendsto B atTop (𝓝 D⁻¹) ∧
  (∀ N, ∃ n ≥ N, factor T X A n ≠ 1) ∧
  (∀ a, (∃ i, Critical X i a) → IsUnit (classSum X A a).det) ∧
  ClosedForm B ∧
  PolynomialTime T X B

/-- The six requirements cannot hold for an admissible nonempty tuple. -/
theorem main :
    ∀ (k d : ℕ) (ClosedForm : (ℕ → Mat d) → Prop)
      (PolynomialTime : Table → Threads k → (ℕ → Mat d) → Prop),
    0 < k → 0 < d →
    ¬ ∃ (T : Table) (X : Threads k) (A : Fin k → Mat d),
      IsFakeSystem T ∧ AreThreads X ∧ Admissible T X ∧
        ExampleConditions T X A ClosedForm PolynomialTime := by
  sorry

end OMA.S_mo_326224
