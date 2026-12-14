import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Range
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Factorial.Basic

namespace OMA.S_mo_301569

/-- A signed permutation in the hyperoctahedral group `B_n`, represented as a
permutation of `Fin n` together with a sign assignment (`true` = `+1`, `false` = `-1`). -/
abbrev SignedPerm (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- Wreath-product multiplication on `B_n = (ℤ/2ℤ) ≀ S_n`. -/
def signedPermMul {n : ℕ} (a b : SignedPerm n) : SignedPerm n :=
  (a.1 * b.1, fun i => !(a.2 (b.1 i) != b.2 i))

/-- Inverse in `B_n`. -/
def signedPermInv {n : ℕ} (a : SignedPerm n) : SignedPerm n :=
  (a.1⁻¹, fun i => a.2 (a.1⁻¹ i))

/-- Number of negative signs in a signed permutation. -/
def negCount {n : ℕ} (w : SignedPerm n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => w.2 i = false).card

/-- Even signed permutations: elements of the type-`D` Coxeter group `D_n ≤ B_n`. -/
abbrev EvenSignedPerm (n : ℕ) := { w : SignedPerm n // Even (negCount w) }

/-- A Young diagram (partition) shape: a weakly decreasing list of positive row lengths. -/
def IsYoungShape (sh : List ℕ) : Prop :=
  sh.Pairwise (· ≥ ·) ∧ ∀ r ∈ sh, 0 < r

/-- A standard Young tableau of shape `sh` whose entries are exactly the finite set `S`. -/
def IsSYTOn (S : Finset ℕ) (sh : List ℕ) (T : List (List ℕ)) : Prop :=
  T.map List.length = sh ∧
  (∀ r ∈ T, r.Pairwise (· < ·)) ∧
  (∀ (i j : ℕ) (h1 : i < T.length) (h2 : i + 1 < T.length)
      (hj1 : j < (T[i]'h1).length) (hj2 : j < (T[i + 1]'h2).length),
      (T[i]'h1)[j]'hj1 < (T[i + 1]'h2)[j]'hj2) ∧
  T.flatten.Nodup ∧
  ∀ x, x ∈ T.flatten ↔ x ∈ S

/-- Standard Young tableaux of shape `sh` on `{0, ..., sh.sum - 1}`. -/
abbrev SYT (sh : List ℕ) := { T : List (List ℕ) // IsSYTOn (Finset.range sh.sum) sh T }

/-- Standard Young bitableaux of bi-partition shape `(sh₁, sh₂)` on `{0, ..., n - 1}`. -/
abbrev SYBT (n : ℕ) (sh₁ sh₂ : List ℕ) :=
  { P : List (List ℕ) × List (List ℕ) //
    ∃ S₁ S₂ : Finset ℕ, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.range n ∧
      IsSYTOn S₁ sh₁ P.1 ∧ IsSYTOn S₂ sh₂ P.2 }

/-- The `+`-half of equal-shape standard Young bitableaux `(sh, sh)`:
those in which the smallest label `0` lies in the first tableau. -/
abbrev SYBTPlus (n : ℕ) (sh : List ℕ) :=
  { P : SYBT n sh sh // 0 ∈ P.1.1.flatten }

/-- The Clifford / irreducible-representation Young-bitableau pair space for `D_n`:
pairs of same-shape standard bitableaux for ordered distinct shapes `sh₁ < sh₂`,
plus two split copies of `SYBTPlus` pairs for each equal shape `(sh, sh)`. -/
abbrev CliffordPairs (n : ℕ) :=
  (Σ p : { p : List ℕ × List ℕ //
      IsYoungShape p.1 ∧ IsYoungShape p.2 ∧ p.1.sum + p.2.sum = n ∧ p.1 < p.2 },
    SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2) ⊕
  (Σ sh : { sh : List ℕ // IsYoungShape sh ∧ 2 * sh.sum = n },
    Bool × (SYBTPlus n sh.1 × SYBTPlus n sh.1))

/-- Robinson-Schensted and Clifford Young-bitableau correspondences for the
even signed permutations `D_n` (alongside types `A_n` and `B_n`):
1. Type `A` RSK: `S_n` bijects with same-shape pairs of standard Young tableaux.
2. Type `B` RSK (Stanley): `B_n` bijects with same-shape pairs of standard Young
   bitableaux of total size `n`, and `|B_n| = 2^n * n!`.
3. Type `D` subgroup and direct RSK: `D_n` is closed under `signedPermMul` and
   `signedPermInv`, has cardinality `2^(n - 1) * n!` for `n ≥ 1`, and bijects with
   same-shape pairs of standard Young bitableaux whose second shape has even size.
4. Type `D` Clifford correspondence: for `n ≥ 1`, every equal-shape bitableau set
   splits evenly (`2 * |SYBTPlus n sh| = |SYBT n sh sh|`) and `D_n` bijects with
   `CliffordPairs n`. -/
theorem main :
    (∀ n : ℕ,
      Nonempty (Equiv.Perm (Fin n) ≃
        Σ sh : { sh : List ℕ // IsYoungShape sh ∧ sh.sum = n },
          SYT sh.1 × SYT sh.1)) ∧
    (∀ n : ℕ,
      Nonempty (SignedPerm n ≃
        Σ p : { p : List ℕ × List ℕ //
            IsYoungShape p.1 ∧ IsYoungShape p.2 ∧ p.1.sum + p.2.sum = n },
          SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2) ∧
      Nat.card (SignedPerm n) = 2 ^ n * n.factorial) ∧
    (∀ n : ℕ,
      (∀ a b : EvenSignedPerm n, Even (negCount (signedPermMul a.1 b.1))) ∧
      (∀ a : EvenSignedPerm n, Even (negCount (signedPermInv a.1))) ∧
      (1 ≤ n → Nat.card (EvenSignedPerm n) = 2 ^ (n - 1) * n.factorial) ∧
      Nonempty (EvenSignedPerm n ≃
        Σ p : { p : List ℕ × List ℕ //
            IsYoungShape p.1 ∧ IsYoungShape p.2 ∧
            p.1.sum + p.2.sum = n ∧ Even p.2.sum },
          SYBT n p.1.1 p.1.2 × SYBT n p.1.1 p.1.2)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ sh : List ℕ, IsYoungShape sh → 2 * sh.sum = n →
        2 * Nat.card (SYBTPlus n sh) = Nat.card (SYBT n sh sh)) ∧
      Nonempty (EvenSignedPerm n ≃ CliffordPairs n)) := by
  sorry

end OMA.S_mo_301569
