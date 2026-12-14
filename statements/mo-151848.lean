import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Rat

namespace OMA.S_mo_151848

/-- Uniform expectation of a rational-valued function over a finite type. -/
def unifAvg {α : Type*} [Fintype α] (f : α → ℚ) : ℚ :=
  (∑ x : α, f x) / (Fintype.card α : ℚ)

/-- Acceptance probability of a Boolean predicate under the uniform distribution. -/
def boolProb {α : Type*} [Fintype α] (p : α → Bool) : ℚ :=
  unifAvg (fun x => if p x then (1 : ℚ) else 0)

/-- Root pair of an auxiliary seed table for a complete binary tree of depth `d + 1`. -/
def auxRoot {α : Type*} {d : ℕ} (aux : Fin (2 ^ (d + 1) - 1) → α) : α :=
  aux ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero d))⟩

/-- Left-subtree slice of an auxiliary seed table for depth `d + 1`. -/
def auxLeft {α : Type*} {d : ℕ} (aux : Fin (2 ^ (d + 1) - 1) → α) :
    Fin (2 ^ d - 1) → α :=
  fun j => aux ⟨j.1 + 1, by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : j.1 < 2 ^ d - 1 := j.2
    have h3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    omega⟩

/-- Right-subtree slice of an auxiliary seed table for depth `d + 1`. -/
def auxRight {α : Type*} {d : ℕ} (aux : Fin (2 ^ (d + 1) - 1) → α) :
    Fin (2 ^ d - 1) → α :=
  fun j => aux ⟨j.1 + 2 ^ d, by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : j.1 < 2 ^ d - 1 := j.2
    have h3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    omega⟩

/-- Pure GGM binary-tree leaf evaluation from a root seed `s` using PRG `G`. -/
def ggmEval {k : ℕ}
    (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) :
    (d : ℕ) → (Fin (k + 1) → Bool) → (Fin d → Bool) → (Fin (k + 1) → Bool)
  | 0, s, _ => s
  | d + 1, s, x =>
      if x 0 = false then
        ggmEval G d (G s).1 (fun j => x j.succ)
      else
        ggmEval G d (G s).2 (fun j => x j.succ)

/-- The GGM pseudorandom Boolean function on `d` bits obtained by reading bit `0` of each leaf. -/
def ggmFunc {k : ℕ}
    (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))
    (d : ℕ) (s : Fin (k + 1) → Bool) : (Fin d → Bool) → Bool :=
  fun x => ggmEval G d s x 0

/-- Pre-order hybrid GGM tree evaluation with the first `cut` internal nodes replaced by
independent uniform seed pairs from `aux`, and all remaining internal nodes evaluated via `G`. -/
def ggmTree {k : ℕ}
    (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) :
    (d : ℕ) → (cut : ℕ) → (Fin (k + 1) → Bool) →
      (Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) →
      (Fin d → Bool) → (Fin (k + 1) → Bool)
  | 0, _, s, _, _ => s
  | d + 1, 0, s, aux, x =>
      if x 0 = false then
        ggmTree G d 0 (G s).1 (auxLeft aux) (fun j => x j.succ)
      else
        ggmTree G d 0 (G s).2 (auxRight aux) (fun j => x j.succ)
  | d + 1, c + 1, _, aux, x =>
      if x 0 = false then
        ggmTree G d (min c (2 ^ d - 1)) (auxRoot aux).1 (auxLeft aux) (fun j => x j.succ)
      else
        ggmTree G d (c - (2 ^ d - 1)) (auxRoot aux).2 (auxRight aux) (fun j => x j.succ)

/-- Hybrid Boolean function on `d` bits corresponding to `ggmTree`. -/
def hybridFunc {k : ℕ}
    (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))
    (d cut : ℕ) (s : Fin (k + 1) → Bool)
    (aux : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) :
    (Fin d → Bool) → Bool :=
  fun x => ggmTree G d cut s aux x 0

/-- Single deterministic tree construction at internal node `i`: plugs the input pair
`z = (zL, zR)` directly into the two children of internal node `i` and applies `G` identically
downward from both children, using `aux` outside the subtree of node `i`. -/
def ggmPlug {k : ℕ}
    (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) :
    (d : ℕ) → (i : ℕ) → ((Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) →
      (Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) →
      (Fin d → Bool) → (Fin (k + 1) → Bool)
  | 0, _, z, _, _ => z.1
  | d + 1, 0, z, _, x =>
      if x 0 = false then
        ggmEval G d z.1 (fun j => x j.succ)
      else
        ggmEval G d z.2 (fun j => x j.succ)
  | d + 1, c + 1, z, aux, x =>
      if c < 2 ^ d - 1 then
        if x 0 = false then
          ggmPlug G d c z (auxLeft aux) (fun j => x j.succ)
        else
          ggmEval G d (auxRoot aux).2 (fun j => x j.succ)
      else
        if x 0 = false then
          ggmTree G d (2 ^ d - 1) (auxRoot aux).1 (auxLeft aux) (fun j => x j.succ)
        else
          ggmPlug G d (c - (2 ^ d - 1)) z (auxRight aux) (fun j => x j.succ)

/-- Single deterministic Boolean-function constructor obtained by reading bit `0` of `ggmPlug`. -/
def plugFunc {k : ℕ}
    (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))
    (d i : ℕ) (z : (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))
    (aux : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) :
    (Fin d → Bool) → Bool :=
  fun x => ggmPlug G d i z aux x 0

/-- Resolution of the Razborov-Rudich / GGM hybrid-argument puzzle:
1. The hybrid sequence interpolates exactly from the GGM pseudorandom function (`cut = 0`)
   to the uniform distribution over all Boolean functions (`cut = 2 ^ m - 1`).
2. At every internal node `i < 2 ^ m - 1`, the exact same deterministic map `plugFunc G m i · ω`
   produces hybrid `i` when fed `G s` (`s` uniform) and hybrid `i + 1` when fed a uniform pair
   `z = (zL, zR)`, because both branches apply `G` identically below the two children of node `i`.
3. By telescoping and averaging over `ω`, a single node `i` and a single fixed `ω` yield one
   deterministic distinguisher `z ↦ C (plugFunc G m i z ω)` with advantage at least
   `|Pr[C(U)] - Pr[C(GGM)]| / (2 ^ m - 1)`.
4. In particular, any combinatorial property `C` that rejects all GGM functions and accepts at
   least a `δ`-fraction of uniform functions breaks `G` with advantage at least `δ / (2 ^ m - 1)`. -/
theorem main :
    ∀ (k m : ℕ), 1 ≤ m →
    ∀ (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))
      (C : ((Fin m → Bool) → Bool) → Bool),
      (boolProb (fun p : (Fin (k + 1) → Bool) ×
          (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
          C (hybridFunc G m 0 p.1 p.2)) =
        boolProb (fun s => C (ggmFunc G m s))) ∧
      (boolProb (fun p : (Fin (k + 1) → Bool) ×
          (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
          C (hybridFunc G m (2 ^ m - 1) p.1 p.2)) =
        boolProb C) ∧
      (∀ i : ℕ, i < 2 ^ m - 1 →
        (unifAvg (fun ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
            boolProb (fun s => C (plugFunc G m i (G s) ω))) =
          boolProb (fun p : (Fin (k + 1) → Bool) ×
            (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
            C (hybridFunc G m i p.1 p.2))) ∧
        (unifAvg (fun ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
            boolProb (fun z => C (plugFunc G m i z ω))) =
          boolProb (fun p : (Fin (k + 1) → Bool) ×
            (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
            C (hybridFunc G m (i + 1) p.1 p.2)))) ∧
      (∃ (i : Fin (2 ^ m - 1))
          (ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)),
        |boolProb C - boolProb (fun s => C (ggmFunc G m s))| / ((2 ^ m - 1 : ℕ) : ℚ) ≤
          |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
           boolProb (fun s => C (plugFunc G m i.1 (G s) ω))|) ∧
      (∀ δ : ℚ,
        (∀ s, C (ggmFunc G m s) = false) →
        δ ≤ boolProb C →
        ∃ (i : Fin (2 ^ m - 1))
            (ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)),
          δ / ((2 ^ m - 1 : ℕ) : ℚ) ≤
            |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
             boolProb (fun s => C (plugFunc G m i.1 (G s) ω))|) := by
  sorry

end OMA.S_mo_151848
