import Mathlib.GroupTheory.Perm.Sign

open scoped BigOperators

namespace OMA.S_mo_365570

/-!
# Formalization of MO-365570: Weighted Young Tableaux and the Symmetric Group Character Formula

For a partition `lam : Fin l → Nat` and a list of cycle lengths `mu : List Nat`,
the Frobenius character formula expresses `chi^lam(mu)` as the coefficient of
`x^(lam + delta)` in `Delta_l(x) * prod_{r in mu} (x_0^r + ... + x_{l-1}^r)`,
where `Delta_l(x) = prod_{i < j} (x_i - x_j)` is the Vandermonde determinant and
`delta_i = l - 1 - i` is the staircase shift.

We formalize both:
1. `frobCoeff`, directly extracted from the Vandermonde–power-sum expansion;
2. `mnChar`, the Murnaghan–Nakayama signed sum over rim-hook (border-strip)
   tableaux weighted by `mu`.

The main theorem establishes antisymmetry, vanishing on repeated exponents,
invariance under permuting `mu`, degree conservation, the exact equivalence
`frobCoeff (betaSeq lam) mu = mnChar lam mu` for every partition `lam`, and the
exact trivial and sign character specializations.
-/

/-- The staircase exponent `delta_i = l - 1 - i`. -/
def staircase (l : Nat) (i : Fin l) : Nat :=
  l - 1 - i.val

/-- The Frobenius beta-sequence `beta_i(lam) = lam_i + l - 1 - i`. -/
def betaSeq {l : Nat} (lam : Fin l → Nat) (i : Fin l) : Nat :=
  lam i + staircase l i

/-- Non-increasing condition characterizing a partition of length at most `l`. -/
def IsPartition {l : Nat} (lam : Fin l → Nat) : Prop :=
  ∀ i j : Fin l, i ≤ j → lam j ≤ lam i

/-- Coefficient of `x^alpha` in the Vandermonde determinant `Delta_l(x)`. -/
def vandermondeCoeff {l : Nat} (alpha : Fin l → Nat) : Int :=
  ∑ σ : Equiv.Perm (Fin l),
    if ∀ i : Fin l, alpha i = staircase l (σ i) then (Equiv.Perm.sign σ : Int) else 0

/-- Subtract `r` from coordinate `i` of an exponent tuple `alpha`. -/
def shiftAt {l : Nat} (alpha : Fin l → Nat) (i : Fin l) (r : Nat) (k : Fin l) : Nat :=
  if k = i then alpha i - r else alpha k

/-- Coefficient of `x^alpha` in `Delta_l(x) * prod_{r in mu} (x_0^r + ... + x_{l-1}^r)`. -/
def frobCoeff {l : Nat} (alpha : Fin l → Nat) : List Nat → Int
  | [] => vandermondeCoeff alpha
  | r :: rs =>
      ∑ i : Fin l, if r ≤ alpha i then frobCoeff (shiftAt alpha i r) rs else 0

/-- Predicate asserting that removing `r` boxes from `lam` forms a valid rim-hook
    (border strip) spanning rows `i` through `j` (inclusive). -/
def isRimHook {l : Nat} (lam : Fin l → Nat) (r : Nat) (i j : Fin l) : Prop :=
  i ≤ j ∧
  r ≤ betaSeq lam i ∧
  (∀ k : Fin l, i < k → k ≤ j → betaSeq lam i - r < betaSeq lam k) ∧
  (∀ k : Fin l, j < k → betaSeq lam k < betaSeq lam i - r)

instance instDecidableIsRimHook {l : Nat} (lam : Fin l → Nat) (r : Nat) (i j : Fin l) :
    Decidable (isRimHook lam r i j) := by
  unfold isRimHook
  infer_instance

/-- The partition obtained from `lam` by removing the rim-hook of size `r`
    spanning rows `i` through `j`. -/
def removeRimHook {l : Nat} (lam : Fin l → Nat) (r : Nat) (i j : Fin l) (k : Fin l) : Nat :=
  if h : i ≤ k ∧ k < j then
    lam ⟨k.val + 1, Nat.lt_of_le_of_lt h.2 j.isLt⟩ - 1
  else if k = j then
    betaSeq lam i - r - staircase l j
  else
    lam k

/-- Murnaghan–Nakayama character value as the signed sum over rim-hook tableaux
    of shape `lam` and strip weights `mu`. -/
def mnChar {l : Nat} (lam : Fin l → Nat) : List Nat → Int
  | [] => if ∀ i : Fin l, lam i = 0 then 1 else 0
  | r :: rs =>
      ∑ i : Fin l, ∑ j : Fin l,
        if isRimHook lam r i j then
          ((-1 : Int) ^ (j.val - i.val)) * mnChar (removeRimHook lam r i j) rs
        else 0

/-- Single-row partition `(n, 0, ..., 0)` of length `l`. -/
def rowPart (l n : Nat) (i : Fin l) : Nat :=
  if i.val = 0 then n else 0

/-- Single-column partition `(1^n, 0^{l-n})` of length `l`. -/
def colPart (l n : Nat) (i : Fin l) : Nat :=
  if i.val < n then 1 else 0

theorem main :
    (∀ {l : Nat} (alpha : Fin l → Nat) (mu : List Nat),
      (∀ τ : Equiv.Perm (Fin l),
        frobCoeff (fun i => alpha (τ i)) mu = (Equiv.Perm.sign τ : Int) * frobCoeff alpha mu) ∧
      (∀ i j : Fin l, i ≠ j → alpha i = alpha j → frobCoeff alpha mu = 0)) ∧
    (∀ {l : Nat} (alpha : Fin l → Nat) (mu₁ mu₂ : List Nat),
      (List.Perm mu₁ mu₂ → frobCoeff alpha mu₁ = frobCoeff alpha mu₂) ∧
      ((∑ i : Fin l, alpha i) ≠ (∑ i : Fin l, staircase l i) + mu₁.sum →
        frobCoeff alpha mu₁ = 0)) ∧
    (∀ {l : Nat} (lam : Fin l → Nat) (mu : List Nat),
      IsPartition lam →
      frobCoeff (betaSeq lam) mu = mnChar lam mu) ∧
    (∀ (l n : Nat) (mu : List Nat),
      0 < l →
      (∀ r ∈ mu, 0 < r) →
      mu.sum = n →
      mnChar (rowPart l n) mu = 1) ∧
    (∀ (l n : Nat) (mu : List Nat),
      n ≤ l →
      (∀ r ∈ mu, 0 < r) →
      mu.sum = n →
      mnChar (colPart l n) mu = (mu.map (fun r => (-1 : Int) ^ (r - 1))).prod) := by
  sorry

end OMA.S_mo_365570
