import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_455918

/-!
# Maximal Number of (n-2)-Linear Spaces on a Degree-d Hypersurface in A^n (MO 455918)

We formalize the core algebraic-geometric phenomena governing affine `(n - 2)`-planes
lying on degree-`d` hypersurfaces `V(f) ⊂ A^n`:

1. **Linear-factor obstruction**: If `f` is divisible by a linear form `x_0 - c_0`,
   then `V(f)` contains an `R`-indexed injective family of affine `(n - 2)`-planes
   (infinitely many over any infinite ring).
2. **Characteristic-0 Fermat benchmark**: On the Fermat hypersurface
   `x_0^d + x_1^d + x_2^d = 1` in `A^n` (`n ≥ 3`), given `d` distinct `d`-th roots of `1`
   and `d` distinct `d`-th roots of `-1` in a nontrivial commutative ring `R`, there are
   at least `3 * d^2` pairwise distinct affine `(n - 2)`-planes (in particular `27` for `d = 3`).
3. **Positive-characteristic Hermitian separation**:
   - Over any commutative ring `R` with Frobenius additivity `(u + v)^q = u^q + v^q`,
     every basepoint `(a, b, c)` on `x_0^(q+1) + x_1^(q+1) + x_2^(q+1) = 1` together with
     a non-annihilating Hermitian-isotropic direction `(u, v, w)` generates an affine
     `(n - 2)`-plane on the hypersurface.
   - Over any nontrivial characteristic-`3` commutative ring containing `i` with `i^2 = -1`
     (such as `F_9` or `F_3(t)-bar`), the quartic `x_0^4 + x_1^4 + x_2^4 = 1` in `A^n`
     (`n ≥ 3`) contains `112` pairwise distinct affine `(n - 2)`-planes — strictly exceeding
     both `3 * 4^2 = 48` and the characteristic-`0` smooth quartic bound `64` — and in
     general `(q^3 + 1) * (q + 1) > 3 * (q + 1)^2` for all `q ≥ 3`.
4. **Degree-2 quadric dimension transition**:
   - In `A^3`, the smooth quadric `x_0 * x_1 - x_2 = 0` contains an `R`-indexed injective
     family of affine lines.
   - Over any field `k` with `2 ≠ 0` and any `n ≥ 5`, no nondegenerate diagonal quadric
     `∑ a_i x_i^2 = c` (`a_i ≠ 0`) in `A^n` contains an affine `(n - 2)`-plane, because
     the direction subspace must be totally isotropic (`2 * (n - 2) ≤ n`).
-/

/-- Sum of a finite family `Fin m → R` in an additive commutative monoid. -/
def sumFin {R : Type} [AddCommMonoid R] : {m : Nat} → (Fin m → R) → R
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun j => f j.succ)

/-- Affine-linear map `u ↦ p + A u` from `R^m` to `R^n`. -/
def affineEval {R : Type} [CommRing R] {m n : Nat}
    (p : Fin n → R) (A : Fin n → Fin m → R) (u : Fin m → R) : Fin n → R :=
  fun i => p i + sumFin (fun j => A i j * u j)

/-- Predicate that a subset `P` of `A^n(R)` is an affine `(n - 2)`-dimensional linear space,
i.e., the image of an injective affine-linear map `A^(n - 2)(R) → A^n(R)`. -/
def IsAffineCodim2Plane (R : Type) [CommRing R] (n : Nat) (P : (Fin n → R) → Prop) : Prop :=
  ∃ (p : Fin n → R) (A : Fin n → Fin (n - 2) → R),
    (∀ u v : Fin (n - 2) → R,
      (∀ i, sumFin (fun j => A i j * u j) = sumFin (fun j => A i j * v j)) → u = v) ∧
    ∀ x : Fin n → R, P x ↔ ∃ u : Fin (n - 2) → R, affineEval p A u = x

/-- An affine subset `P ⊂ A^n(R)` lies on the hypersurface `V(f)` if `f` vanishes on `P`. -/
def LiesOnHypersurface {R : Type} [CommRing R] {n : Nat}
    (f : (Fin n → R) → R) (P : (Fin n → R) → Prop) : Prop :=
  ∀ x : Fin n → R, P x → f x = 0

/-- The Fermat hypersurface `x_0^d + x_1^d + x_2^d - 1 = 0` in `A^n` (`n ≥ 3`). -/
def fermatPoly {R : Type} [CommRing R] (n d : Nat) (hn : 3 ≤ n) (x : Fin n → R) : R :=
  (x ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩) ^ d +
  (x ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩) ^ d +
  (x ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩) ^ d - 1

/-- Nondegenerate diagonal quadric `∑ a_i x_i^2 - c = 0` in `A^n`. -/
def diagQuadric {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (c : R) (x : Fin n → R) : R :=
  sumFin (fun i => a i * (x i) ^ 2) - c

theorem main :
    -- (1) Linear-factor obstruction: infinitely many (R-indexed) (n - 2)-planes on V(f).
    (∀ (R : Type) [CommRing R] (n : Nat) (hn : 3 ≤ n) (c0 : R)
      (f g : (Fin n → R) → R),
      (∀ x, f x = (x ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ - c0) * g x) →
      ∃ P : R → (Fin n → R) → Prop,
        (∀ t, IsAffineCodim2Plane R n (P t)) ∧
        (∀ t, LiesOnHypersurface f (P t)) ∧
        (∀ t1 t2, P t1 = P t2 → t1 = t2)) ∧
    -- (2) Fermat hypersurface x_0^d + x_1^d + x_2^d = 1: 3 * d^2 distinct (n - 2)-planes.
    (∀ (R : Type) [CommRing R] (_h01 : (1 : R) ≠ 0) (n d : Nat) (hn : 3 ≤ n) (_hd : 2 ≤ d)
      (α β : Fin d → R),
      (∀ i j, α i = α j → i = j) →
      (∀ i j, β i = β j → i = j) →
      (∀ i, (α i) ^ d = 1) →
      (∀ j, (β j) ^ d = -1) →
      ∃ P : Fin 3 × Fin d × Fin d → (Fin n → R) → Prop,
        (∀ idx, IsAffineCodim2Plane R n (P idx)) ∧
        (∀ idx, LiesOnHypersurface (fermatPoly n d hn) (P idx)) ∧
        (∀ idx1 idx2, P idx1 = P idx2 → idx1 = idx2)) ∧
    -- (3a) Positive-characteristic Hermitian isotropy: Frobenius-isotropic direction gives an (n - 2)-plane.
    (∀ (R : Type) [CommRing R] (n q : Nat) (hn : 3 ≤ n)
      (_hfrob : ∀ u v : R, (u + v) ^ q = u ^ q + v ^ q)
      (a b c u v w : R),
      a ^ (q + 1) + b ^ (q + 1) + c ^ (q + 1) = 1 →
      u ^ (q + 1) + v ^ (q + 1) + w ^ (q + 1) = 0 →
      a ^ q * u + b ^ q * v + c ^ q * w = 0 →
      a * u ^ q + b * v ^ q + c * w ^ q = 0 →
      (∀ t : R, t * u = 0 → t * v = 0 → t * w = 0 → t = 0) →
      ∃ P : (Fin n → R) → Prop,
        IsAffineCodim2Plane R n P ∧
        LiesOnHypersurface (fermatPoly n (q + 1) hn) P ∧
        P (fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0)) ∧
    -- (3b) Char-3 quartic x_0^4 + x_1^4 + x_2^4 = 1 has 112 distinct (n - 2)-planes (beating 3 * 4^2 = 48
    -- and char-0 max 64), and (q^3 + 1) * (q + 1) > 3 * (q + 1)^2 for all q ≥ 3.
    ((∀ (R : Type) [CommRing R] (_h3 : (3 : R) = 0) (_h01 : (1 : R) ≠ 0) (i : R) (_hi : i ^ 2 = -1)
      (n : Nat) (hn : 3 ≤ n),
      ∃ P : Fin 112 → (Fin n → R) → Prop,
        (∀ k, IsAffineCodim2Plane R n (P k)) ∧
        (∀ k, LiesOnHypersurface (fermatPoly n 4 hn) (P k)) ∧
        (∀ k1 k2, P k1 = P k2 → k1 = k2)) ∧
      (∀ q : Nat, 3 ≤ q → 3 * (q + 1) ^ 2 < (q ^ 3 + 1) * (q + 1))) ∧
    -- (4) Degree-2 quadric transition: infinitely many lines in A^3 vs. none on nondegenerate quadrics in A^n (n ≥ 5).
    ((∀ (R : Type) [CommRing R],
      ∃ P : R → (Fin 3 → R) → Prop,
        (∀ t, IsAffineCodim2Plane R 3 (P t)) ∧
        (∀ t, LiesOnHypersurface (fun x => x ⟨0, by decide⟩ * x ⟨1, by decide⟩ - x ⟨2, by decide⟩) (P t)) ∧
        (∀ t1 t2, P t1 = P t2 → t1 = t2)) ∧
      (∀ (k : Type) [Field k] (_h2 : (2 : k) ≠ 0) (n : Nat) (_hn : 5 ≤ n)
        (a : Fin n → k) (_ha : ∀ i, a i ≠ 0) (c : k) (P : (Fin n → k) → Prop),
        IsAffineCodim2Plane k n P → ¬ LiesOnHypersurface (diagQuadric a c) P)) := by
  sorry

end OMA.S_mo_455918
