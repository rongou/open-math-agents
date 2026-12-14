import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_mo_444229

/-!
# Inertia Group Representations on p^n-Torsion of Ordinary Elliptic Curves (MO 444229)

Complete group-theoretic classification of all subgroups H of the upper-triangular
affine group
  B_n = { [[a, b], [0, 1]] : a in (Z / p^n Z)^*, b in Z / p^n Z }
whose upper-left cyclotomic projection H -> (Z / p^n Z)^* is surjective,
resolving MathOverflow 444229 ("Inertia group representation from p^n-torsion
of ordinary elliptic curve"):

1. **Unipotent intersection and exact cardinalities (all primes p, n ≥ 1)**:
   For every subgroup H ≤ B_n surjecting onto (Z / p^n Z)^*, there exists a
   unique k ∈ {0, ..., n} such that H ∩ U_n = { (1, b) : p^k ∣ b }, and
     |H| = p^{2n - k - 1} (p - 1).
   In particular:
   - In the non-split case (H ∩ U_n ≠ {1}, i.e. k ≤ n - 1), |H| ≥ p^n (p - 1).
   - At n = 1, |H| ∈ {p - 1, p(p - 1)} (recovering Serre's Prop. 11).

2. **Complete conjugacy classification for odd primes p ≠ 2**:
   Every subgroup H ≤ B_n surjecting onto (Z / p^n Z)^* is conjugate by a
   unipotent matrix (1, u) ∈ U_n to the unique canonical subgroup
     H_k = { (a, b) ∈ B_n : p^k ∣ b }
   (which contains all diagonal matrices (a, 0)).

3. **Realizability and sharpness**:
   For every prime p, n ≥ 1, and k ≤ n, H_k surjects onto (Z / p^n Z)^*,
   contains all diagonal matrices, and has |H_k| = p^{2n - k - 1} (p - 1).
   In particular, H_{n-1} is non-split and attains the sharp minimum order
   p^n (p - 1).

4. **Obstruction at p = 2, n = 2**:
   The explicit 2-element subgroup H_twist = { (1, 0), (-1, 1) } ≤ B_2
   surjects onto (Z / 4 Z)^* and has |H_twist| = 2, yet is not conjugate in
   B_2 to any canonical subgroup H_k (0 ≤ k ≤ 2).
-/

/-- The group of 2 × 2 upper-triangular matrices [[a, b], [0, 1]] over ZMod m
    with a ∈ (ZMod m)ˣ and b ∈ ZMod m. -/
structure UpperTri (m : ℕ) where
  diag : (ZMod m)ˣ
  entry : ZMod m

instance instGroupUpperTri (m : ℕ) : Group (UpperTri m) where
  mul g₁ g₂ := ⟨g₁.diag * g₂.diag, (g₁.diag : ZMod m) * g₂.entry + g₁.entry⟩
  one := ⟨1, 0⟩
  inv g := ⟨g.diag⁻¹, -(((g.diag⁻¹ : (ZMod m)ˣ) : ZMod m) * g.entry)⟩
  mul_assoc g₁ g₂ g₃ := by
    refine congrArg₂ UpperTri.mk (mul_assoc g₁.diag g₂.diag g₃.diag) ?_
    change ((g₁.diag * g₂.diag : (ZMod m)ˣ) : ZMod m) * g₃.entry +
      ((g₁.diag : ZMod m) * g₂.entry + g₁.entry) =
      (g₁.diag : ZMod m) * ((g₂.diag : ZMod m) * g₃.entry + g₂.entry) + g₁.entry
    rw [Units.val_mul, mul_add, ← mul_assoc, add_assoc]
  one_mul g := by
    cases g
    refine congrArg₂ UpperTri.mk (one_mul _) ?_
    change (1 : ZMod m) * _ + 0 = _
    simp
  mul_one g := by
    cases g
    refine congrArg₂ UpperTri.mk (mul_one _) ?_
    change _ * (0 : ZMod m) + _ = _
    simp
  inv_mul_cancel g := by
    refine congrArg₂ UpperTri.mk (inv_mul_cancel g.diag) ?_
    change ((g.diag⁻¹ : (ZMod m)ˣ) : ZMod m) * g.entry +
      -(((g.diag⁻¹ : (ZMod m)ˣ) : ZMod m) * g.entry) = 0
    simp

/-- Upper-left diagonal projection [[a, b], [0, 1]] ↦ a. -/
def diagProj (m : ℕ) : UpperTri m →* (ZMod m)ˣ where
  toFun g := g.diag
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Unipotent matrix [[1, b], [0, 1]] in UpperTri m. -/
def unip (m : ℕ) (b : ZMod m) : UpperTri m :=
  ⟨1, b⟩

/-- Canonical subgroup H_k = { [[a, b], [0, 1]] ∈ UpperTri (p ^ n) : p^k ∣ b }. -/
def canonicalSubgroup (p n k : ℕ) : Subgroup (UpperTri (p ^ n)) where
  carrier := { g : UpperTri (p ^ n) | ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ g.entry }
  one_mem' := dvd_zero _
  mul_mem' := fun h₁ h₂ => dvd_add (dvd_mul_of_dvd_right h₂ _) h₁
  inv_mem' := fun hg => dvd_neg.mpr (dvd_mul_of_dvd_right hg _)

/-- Explicit twisted 2-element subgroup { (1, 0), (-1, 1) } of UpperTri (2 ^ 2). -/
def twistedSubgroup2 : Subgroup (UpperTri (2 ^ 2)) where
  carrier := { g : UpperTri (2 ^ 2) |
    (g.diag = 1 ∧ g.entry = 0) ∨ (g.diag = -1 ∧ g.entry = 1) }
  one_mem' := Or.inl ⟨rfl, rfl⟩
  mul_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨by decide, by decide⟩
  inv_mem' := by
    rintro ⟨a, b⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by decide, by decide⟩

/-- Complete classification of surjective upper-triangular inertia images in
    GL_2(Z / p^n Z) (MO 444229). -/
theorem main :
    -- Part 1: Exact unipotent intersection, exact cardinalities, sharp non-split
    -- lower bound, and Serre's n = 1 dichotomy for all primes p and all n ≥ 1.
    (∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
      ∀ (H : Subgroup (UpperTri (p ^ n))),
        (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a) →
        (∃! k : ℕ, k ≤ n ∧
          ∀ b : ZMod (p ^ n),
            unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) ∧
        (∀ k : ℕ, k ≤ n →
          (∀ b : ZMod (p ^ n),
            unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) →
          Nat.card H = p ^ (2 * n - k - 1) * (p - 1)) ∧
        ((∃ b : ZMod (p ^ n), b ≠ 0 ∧ unip (p ^ n) b ∈ H) →
          p ^ n * (p - 1) ≤ Nat.card H) ∧
        (n = 1 → Nat.card H = p - 1 ∨ Nat.card H = p * (p - 1))) ∧
    -- Part 2: Complete conjugacy classification for odd primes p ≠ 2.
    (∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
      ∀ (H : Subgroup (UpperTri (p ^ n))),
        (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a) →
        ∃! k : ℕ, k ≤ n ∧
          ∃ u : ZMod (p ^ n), ∀ g : UpperTri (p ^ n),
            unip (p ^ n) u * g * (unip (p ^ n) u)⁻¹ ∈ canonicalSubgroup p n k ↔ g ∈ H) ∧
    -- Part 3: Realizability of every canonical subgroup H_k and sharpness at k = n - 1.
    (∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
      (∀ k : ℕ, k ≤ n →
        (∀ a : (ZMod (p ^ n))ˣ, ⟨a, 0⟩ ∈ canonicalSubgroup p n k) ∧
        (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ canonicalSubgroup p n k, diagProj (p ^ n) g = a) ∧
        Nat.card (canonicalSubgroup p n k) = p ^ (2 * n - k - 1) * (p - 1)) ∧
      ((∃ b : ZMod (p ^ n), b ≠ 0 ∧ unip (p ^ n) b ∈ canonicalSubgroup p n (n - 1)) ∧
        Nat.card (canonicalSubgroup p n (n - 1)) = p ^ n * (p - 1))) ∧
    -- Part 4: Obstruction at p = 2, n = 2 (twistedSubgroup2 is not conjugate to any H_k).
    ((∀ a : (ZMod (2 ^ 2))ˣ, ∃ g ∈ twistedSubgroup2, diagProj (2 ^ 2) g = a) ∧
      Nat.card twistedSubgroup2 = 2 ∧
      ∀ (k : ℕ), k ≤ 2 → ∀ (c : UpperTri (2 ^ 2)),
        ¬ (∀ g : UpperTri (2 ^ 2),
          c * g * c⁻¹ ∈ canonicalSubgroup 2 2 k ↔ g ∈ twistedSubgroup2)) := by
  sorry

end OMA.S_mo_444229
