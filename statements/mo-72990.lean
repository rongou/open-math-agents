import Mathlib.Init

namespace OMA.S_mo_72990

/-- Sum of `f i` for `i = 0, ..., n - 1`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Element of the standard unimodular indefinite lattice `I_{p,q} = ℤ^p ⊕ ℤ^q`. -/
abbrev LatVec (p q : Nat) := (Fin p → Int) × (Fin q → Int)

/-- Zero vector in `I_{p,q}`. -/
def vecZero (p q : Nat) : LatVec p q :=
  (fun _ => 0, fun _ => 0)

/-- Vector negation in `I_{p,q}`. -/
def vecNeg {p q : Nat} (v : LatVec p q) : LatVec p q :=
  (fun i => -v.1 i, fun j => -v.2 j)

/-- Vector subtraction in `I_{p,q}`. -/
def vecSub {p q : Nat} (u v : LatVec p q) : LatVec p q :=
  (fun i => u.1 i - v.1 i, fun j => u.2 j - v.2 j)

/-- Scalar multiplication in `I_{p,q}`. -/
def vecSmul {p q : Nat} (c : Int) (v : LatVec p q) : LatVec p q :=
  (fun i => c * v.1 i, fun j => c * v.2 j)

/-- Standard positive basis vector `e_k ∈ I_{p,q}` (with `Q(e_k) = +1`). -/
def posBasis {p q : Nat} (k : Fin p) : LatVec p q :=
  (fun i => if i.val = k.val then 1 else 0, fun _ => 0)

/-- Standard negative basis vector `f_k ∈ I_{p,q}` (with `Q(f_k) = -1`). -/
def negBasis {p q : Nat} (k : Fin q) : LatVec p q :=
  (fun _ => 0, fun j => if j.val = k.val then 1 else 0)

/-- Indefinite symmetric bilinear form `⟨u, v⟩_{p,q} = ∑_{i<p} u_i v_i - ∑_{j<q} u_{p+j} v_{p+j}`. -/
def bilin {p q : Nat} (u v : LatVec p q) : Int :=
  sumFin p (fun i => u.1 i * v.1 i) - sumFin q (fun j => u.2 j * v.2 j)

/-- Quadratic form `Q(v) = ⟨v, v⟩_{p,q}` on `I_{p,q}`. -/
def quad {p q : Nat} (v : LatVec p q) : Int :=
  bilin v v

/-- Integral hyperplane reflection `s_r(v) = v - (2 ⟨v, r⟩ / Q(r)) r` for a unit-norm root
`r ∈ I_{p,q}` (`Q(r) = ±1`, so `1 / Q(r) = Q(r)`). -/
def refl {p q : Nat} (r v : LatVec p q) : LatVec p q :=
  vecSub v (vecSmul (2 * quad r * bilin v r) r)

/-- Predicate that `r ∈ I_{p,q}` is a unit-norm root (`Q(r) = 1` or `Q(r) = -1`). -/
def isUnitRoot {p q : Nat} (r : LatVec p q) : Prop :=
  quad r = 1 ∨ quad r = -1

/-- Action of a word of unit-root reflections in the lattice reflection group `W(I_{p,q})`. -/
def applyReflWord {p q : Nat} : List (LatVec p q) → LatVec p q → LatVec p q
  | [], v => v
  | r :: rs, v => refl r (applyReflWord rs v)

/-- Predicate that every generator in a reflection word is a unit-norm root of `I_{p,q}`. -/
def isReflWord {p q : Nat} : List (LatVec p q) → Prop
  | [] => True
  | r :: rs => isUnitRoot r ∧ isReflWord rs

/-- Reflection groups on indefinite unimodular lattices `I_{p,q}` and quadrics `{Q = ±1}`:
1. Every unit-root reflection `s_r` (`Q(r) = ±1`) is an involutive orthogonal isometry of
   `(I_{p,q}, bilin)` negating `r` and fixing `v` iff `⟨v, r⟩ = 0`.
2. For all `p ≥ 2, q ≥ 2`, the stabilizer of `e₀ ∈ {Q = +1}` in the reflection group
   `W(I_{p,q})` is infinite: there exists a family of reflection words `w_n` fixing `e₀`
   whose actions on `e₁ ∈ {Q = +1}` are pairwise distinct (`(w_n · e₁).1 1 = 2n² + 1`).
3. For all `p ≥ 2, q ≥ 2`, the stabilizer of `f₀ ∈ {Q = -1}` in `W(I_{p,q})` is likewise
   infinite: there exists a family of reflection words `w'_n` fixing `f₀` whose actions on
   `f₁ ∈ {Q = -1}` are pairwise distinct (`(w'_n · f₁).2 1 = 2n² + 1`).
4. Hyperbolic contrast (Vinberg/Kobayashi sign condition):
   - In signature `(1, q)`, `e₀⊥` is negative definite (`Q(v) ≤ 0` with equality iff `v = 0`)
     and every unit root `r ∈ e₀⊥` satisfies `|r.2 j| ≤ 1` for all `j` (finite root stabilizer);
   - In signature `(p, 1)`, `f₀⊥` is positive definite (`Q(v) ≥ 0` with equality iff `v = 0`)
     and every unit root `r ∈ f₀⊥` satisfies `|r.1 i| ≤ 1` for all `i`;
   - On the wrong-sign quadric `{Q = +1}` in signature `(p, 1)` with `p ≥ 3`, the stabilizer
     of `e₀` in `W(I_{p,1})` is again infinite. -/
theorem main :
    (∀ (p q : Nat) (r u v : LatVec p q),
      isUnitRoot r →
      refl r (refl r v) = v ∧
      bilin (refl r u) (refl r v) = bilin u v ∧
      quad (refl r v) = quad v ∧
      refl r r = vecNeg r ∧
      (refl r v = v ↔ bilin v r = 0))
    ∧ (∀ (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q),
        let e0 : LatVec p q := posBasis ⟨0, by omega⟩
        let e1 : LatVec p q := posBasis ⟨1, by omega⟩
        quad e0 = 1 ∧ quad e1 = 1 ∧
        ∃ (w : Nat → List (LatVec p q)),
          (∀ n, isReflWord (w n) ∧
            applyReflWord (w n) e0 = e0 ∧
            quad (applyReflWord (w n) e1) = 1 ∧
            (applyReflWord (w n) e1).1 ⟨1, by omega⟩ = 2 * (n : Int) * (n : Int) + 1) ∧
          (∀ m n, applyReflWord (w m) e1 = applyReflWord (w n) e1 → m = n))
    ∧ (∀ (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q),
        let f0 : LatVec p q := negBasis ⟨0, by omega⟩
        let f1 : LatVec p q := negBasis ⟨1, by omega⟩
        quad f0 = -1 ∧ quad f1 = -1 ∧
        ∃ (w : Nat → List (LatVec p q)),
          (∀ n, isReflWord (w n) ∧
            applyReflWord (w n) f0 = f0 ∧
            quad (applyReflWord (w n) f1) = -1 ∧
            (applyReflWord (w n) f1).2 ⟨1, by omega⟩ = 2 * (n : Int) * (n : Int) + 1) ∧
          (∀ m n, applyReflWord (w m) f1 = applyReflWord (w n) f1 → m = n))
    ∧ ((∀ (q : Nat) (v : LatVec 1 q),
          bilin v (posBasis ⟨0, by omega⟩) = 0 →
          quad v ≤ 0 ∧ (quad v = 0 ↔ v = vecZero 1 q) ∧
          (isUnitRoot v → ∀ (j : Fin q), -1 ≤ v.2 j ∧ v.2 j ≤ 1)) ∧
       (∀ (p : Nat) (v : LatVec p 1),
          bilin v (negBasis ⟨0, by omega⟩) = 0 →
          0 ≤ quad v ∧ (quad v = 0 ↔ v = vecZero p 1) ∧
          (isUnitRoot v → ∀ (i : Fin p), -1 ≤ v.1 i ∧ v.1 i ≤ 1)) ∧
       (∀ (p : Nat) (hp : 3 ≤ p),
          let e0 : LatVec p 1 := posBasis ⟨0, by omega⟩
          let f0 : LatVec p 1 := negBasis ⟨0, by omega⟩
          quad e0 = 1 ∧
          ∃ (w : Nat → List (LatVec p 1)),
            (∀ n, isReflWord (w n) ∧
              applyReflWord (w n) e0 = e0 ∧
              (applyReflWord (w n) f0).2 ⟨0, by omega⟩ = 2 * (n : Int) * (n : Int) + 1) ∧
            (∀ m n, applyReflWord (w m) f0 = applyReflWord (w n) f0 → m = n))) := by
  sorry

end OMA.S_mo_72990
