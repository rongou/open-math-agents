import Mathlib.Tactic.Ring

namespace OMA.S_mo_424850

/-- Standard Bourbaki Cartan matrix of the root system `E_6`
    (nodes `0..5` correspond to simple roots `α₁..α₆`, with edges `0-2-3-4-5` and `1-3`). -/
def e6Cartan : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 2  | 0, 2 => -1
  | 1, 1 => 2  | 1, 3 => -1
  | 2, 0 => -1 | 2, 2 => 2  | 2, 3 => -1
  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 2  | 3, 4 => -1
  | 4, 3 => -1 | 4, 4 => 2  | 4, 5 => -1
  | 5, 4 => -1 | 5, 5 => 2
  | _, _ => 0

/-- Symmetric bilinear pairing `⟨u, v⟩ = uᵀ C_{E_6} v` on the `E_6` root lattice `ℤ⁶`. -/
def e6Pair (u v : Fin 6 → ℤ) : ℤ :=
  2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5) -
  (u 0 * v 2 + u 2 * v 0 +
   u 1 * v 3 + u 3 * v 1 +
   u 2 * v 3 + u 3 * v 2 +
   u 3 * v 4 + u 4 * v 3 +
   u 4 * v 5 + u 5 * v 4)

/-- The `k`-th simple root `α_{k+1}` in the simple-root basis of `E_6`. -/
def simpleRoot (k : Fin 6) : Fin 6 → ℤ :=
  fun i => if i = k then 1 else 0

/-- Simple reflection `s_k(v) = v - ⟨v, α_k⟩ α_k` in the Weyl group `W(E_6)`. -/
def e6Refl (k : Fin 6) (v : Fin 6 → ℤ) : Fin 6 → ℤ :=
  fun i => v i - e6Pair v (simpleRoot k) * simpleRoot k i

/-- Action of a word in the simple reflections of `W(E_6)` (applied left to right). -/
def applyWeylWord : List (Fin 6) → (Fin 6 → ℤ) → (Fin 6 → ℤ)
  | [], v => v
  | k :: ks, v => applyWeylWord ks (e6Refl k v)

/-- Highest root `θ = α₁ + 2α₂ + 2α₃ + 3α₄ + 2α₅ + α₆` of `E_6`. -/
def e6HighestRoot : Fin 6 → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 1

/-- Extended affine root `α₀ = -θ` of the extended Dynkin diagram `Ẽ_6`. -/
def e6Alpha0 : Fin 6 → ℤ := fun i => -(e6HighestRoot i)

/-- Integer linear combination of 6 root vectors in `ℤ⁶`. -/
def intComb6 (B : Fin 6 → Fin 6 → ℤ) (c : Fin 6 → ℤ) : Fin 6 → ℤ :=
  fun i =>
    c 0 * B 0 i + c 1 * B 1 i + c 2 * B 2 i +
    c 3 * B 3 i + c 4 * B 4 i + c 5 * B 5 i

/-- Predicate: `v` lies in the `ℤ`-span of a 6-element root basis `B`. -/
def inIntSpan6 (B : Fin 6 → Fin 6 → ℤ) (v : Fin 6 → ℤ) : Prop :=
  ∃ c : Fin 6 → ℤ, intComb6 B c = v

/-- Cartan matrix of `A_2 × A_2 × A_2`. -/
def cartanA2x3 : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 2  | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2
  | 2, 2 => 2  | 2, 3 => -1 | 3, 2 => -1 | 3, 3 => 2
  | 4, 4 => 2  | 4, 5 => -1 | 5, 4 => -1 | 5, 5 => 2
  | _, _ => 0

/-- Cartan matrix of `A_5 × A_1`. -/
def cartanA5xA1 : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 2  | 0, 1 => -1
  | 1, 0 => -1 | 1, 1 => 2  | 1, 2 => -1
  | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => -1
  | 3, 2 => -1 | 3, 3 => 2  | 3, 4 => -1
  | 4, 3 => -1 | 4, 4 => 2
  | 5, 5 => 2
  | _, _ => 0

/-- Cartan matrix of `D_5` (nodes `0..4` with branch at `2`, edges `0-2, 1-2, 2-3, 3-4`). -/
def cartanD5 : Fin 5 → Fin 5 → ℤ
  | 0, 0 => 2  | 0, 2 => -1
  | 1, 1 => 2  | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => -1
  | 3, 2 => -1 | 3, 3 => 2  | 3, 4 => -1
  | 4, 3 => -1 | 4, 4 => 2
  | _, _ => 0

/-- Cartan matrix of `A_5`. -/
def cartanA5 : Fin 5 → Fin 5 → ℤ
  | 0, 0 => 2  | 0, 1 => -1
  | 1, 0 => -1 | 1, 1 => 2  | 1, 2 => -1
  | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => -1
  | 3, 2 => -1 | 3, 3 => 2  | 3, 4 => -1
  | 4, 3 => -1 | 4, 4 => 2
  | _, _ => 0

/-- Cartan matrix of `A_2 × A_2 × A_1`. -/
def cartanA2xA2xA1 : Fin 5 → Fin 5 → ℤ
  | 0, 0 => 2  | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2
  | 2, 2 => 2  | 2, 3 => -1 | 3, 2 => -1 | 3, 3 => 2
  | 4, 4 => 2
  | _, _ => 0

/-- Explicit basis of `A_2 × A_2 × A_2 ⊂ E_6` (deleting `α₄` with label `m₄ = 3` from `Ẽ_6`):
    `{α₁, α₃} ⊔ {α₅, α₆} ⊔ {α₂, -θ}`. -/
def basisA2x3 : Fin 6 → Fin 6 → ℤ
  | 0 => simpleRoot 0
  | 1 => simpleRoot 2
  | 2 => simpleRoot 4
  | 3 => simpleRoot 5
  | 4 => simpleRoot 1
  | 5 => e6Alpha0

/-- Explicit basis of `A_5 × A_1 ⊂ E_6` (deleting `α₂` with label `m₂ = 2` from `Ẽ_6`):
    `{α₁, α₃, α₄, α₅, α₆} ⊔ {-θ}`. -/
def basisA5xA1Del2 : Fin 6 → Fin 6 → ℤ
  | 0 => simpleRoot 0
  | 1 => simpleRoot 2
  | 2 => simpleRoot 3
  | 3 => simpleRoot 4
  | 4 => simpleRoot 5
  | 5 => e6Alpha0

/-- Explicit basis of `A_5 × A_1 ⊂ E_6` (deleting `α₃` with label `m₃ = 2` from `Ẽ_6`):
    `{-θ, α₂, α₄, α₅, α₆} ⊔ {α₁}`. -/
def basisA5xA1Del3 : Fin 6 → Fin 6 → ℤ
  | 0 => e6Alpha0
  | 1 => simpleRoot 1
  | 2 => simpleRoot 3
  | 3 => simpleRoot 4
  | 4 => simpleRoot 5
  | 5 => simpleRoot 0

/-- Explicit Levi basis of `D_5 ⊂ E_6` (deleting `α₁`): `{α₂, α₃, α₄, α₅, α₆}`. -/
def basisD5 : Fin 5 → Fin 6 → ℤ
  | 0 => simpleRoot 1
  | 1 => simpleRoot 2
  | 2 => simpleRoot 3
  | 3 => simpleRoot 4
  | 4 => simpleRoot 5

/-- Explicit Levi basis of `A_5 ⊂ E_6` (deleting `α₂`): `{α₁, α₃, α₄, α₅, α₆}`. -/
def basisA5 : Fin 5 → Fin 6 → ℤ
  | 0 => simpleRoot 0
  | 1 => simpleRoot 2
  | 2 => simpleRoot 3
  | 3 => simpleRoot 4
  | 4 => simpleRoot 5

/-- Explicit Levi basis of `A_2 × A_2 × A_1 ⊂ E_6` (deleting `α₄`): `{α₁, α₃} ⊔ {α₅, α₆} ⊔ {α₂}`. -/
def basisA2xA2xA1 : Fin 5 → Fin 6 → ℤ
  | 0 => simpleRoot 0
  | 1 => simpleRoot 2
  | 2 => simpleRoot 4
  | 3 => simpleRoot 5
  | 4 => simpleRoot 1

/--
Borel–de Siebenthal construction and explicit simple-root bases of maximal subroot systems of `E_6`:
1. The `E_6` Cartan pairing on `ℤ⁶` is symmetric, strictly positive definite, agrees with `e6Cartan` on
   simple roots, is preserved by involutive simple reflections `e6Refl`, and the highest root
   `θ = (1,2,2,3,2,1)` lies in the Weyl orbit of `α₁` with extended Dynkin pairings `⟨-θ, α_k⟩ = -δ_{k,2}`.
2. Deleting the prime-labeled nodes `α₄` (`m₄ = 3`) and `α₂` (`m₂ = 2`) from `Ẽ_6` yields the maximal
   proper closed full-rank subroot systems `A_2 × A_2 × A_2` (index 3, `3 ∣ v₄`) and `A_5 × A_1`
   (index 2, `2 ∣ v₂`), with exact Gram matrices and strict containment in the `E_6` root lattice.
3. Deleting `α₃` (`m₃ = 2`) yields a second `A_5 × A_1` basis that is explicitly Weyl-equivalent to
   `basisA5xA1Del2` via an explicit word in `W(E_6)` preserving `e6Pair`.
4. Deleting nodes of the unextended `E_6` diagram gives the maximal Levi subroot systems
   `D_5`, `A_5`, and `A_2 × A_2 × A_1` explicitly in the simple-root basis.
-/
theorem main :
    ((∀ u v : Fin 6 → ℤ, e6Pair u v = e6Pair v u) ∧
     (∀ i j : Fin 6, e6Pair (simpleRoot i) (simpleRoot j) = e6Cartan i j) ∧
     (∀ v : Fin 6 → ℤ, (∃ i : Fin 6, v i ≠ 0) → 0 < e6Pair v v) ∧
     (∀ k : Fin 6, ∀ u v : Fin 6 → ℤ,
        e6Refl k (e6Refl k u) = u ∧ e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v) ∧
     (e6Pair e6HighestRoot e6HighestRoot = 2 ∧
      (∃ w : List (Fin 6), applyWeylWord w (simpleRoot 0) = e6HighestRoot) ∧
      (∀ k : Fin 6, e6Pair e6Alpha0 (simpleRoot k) = if k = 1 then -1 else 0))) ∧
    ((∀ i j : Fin 6, e6Pair (basisA2x3 i) (basisA2x3 j) = cartanA2x3 i j) ∧
     (∀ v : Fin 6 → ℤ, inIntSpan6 basisA2x3 v → 3 ∣ v 3) ∧
     ¬ inIntSpan6 basisA2x3 (simpleRoot 3) ∧
     (∀ i j : Fin 6, e6Pair (basisA5xA1Del2 i) (basisA5xA1Del2 j) = cartanA5xA1 i j) ∧
     (∀ v : Fin 6 → ℤ, inIntSpan6 basisA5xA1Del2 v → 2 ∣ v 1) ∧
     ¬ inIntSpan6 basisA5xA1Del2 (simpleRoot 1)) ∧
    ((∀ i j : Fin 6, e6Pair (basisA5xA1Del3 i) (basisA5xA1Del3 j) = cartanA5xA1 i j) ∧
     ∃ w : List (Fin 6),
       (∀ u v : Fin 6 → ℤ, e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v) ∧
       (∀ i : Fin 6, inIntSpan6 basisA5xA1Del3 (applyWeylWord w (basisA5xA1Del2 i))) ∧
       (∀ i : Fin 6, inIntSpan6 basisA5xA1Del2 (applyWeylWord w.reverse (basisA5xA1Del3 i)))) ∧
    ((∀ i j : Fin 5, e6Pair (basisD5 i) (basisD5 j) = cartanD5 i j) ∧
     (∀ i j : Fin 5, e6Pair (basisA5 i) (basisA5 j) = cartanA5 i j) ∧
     (∀ i j : Fin 5, e6Pair (basisA2xA2xA1 i) (basisA2xA2xA1 j) = cartanA2xA2xA1 i j)) := by
  sorry

end OMA.S_mo_424850
