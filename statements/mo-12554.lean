import Mathlib.Data.Matrix.Mul

/-!
# Cell Complexes and Higher Graph Theory: 2-Graphs and Derived `∂^2 = 0` (MO 12554)

Given finite sets of vertices `V`, oriented edges `E` (with endpoints `src, tgt : E → V`),
and oriented faces `F` (each with a boundary `bdry f : List (E × Bool)` of signed edges),
we formalize the combinatorial 2-graph `(V, E, F, ∂₀, ∂₁)` directly via integer incidence
matrices `∂₀ : Matrix V E Int` and `∂₁ : Matrix E F Int`:

1. **Augmentation / column-sum law**: Every column of `∂₀` sums to `0`, hence every
   boundary `∂₀ x` has total vertex sum `0`.
2. **Telescoping boundary of oriented walks**: For any nonempty oriented walk `s :: rest`,
   `∂₀ (walkChain (s :: rest))` equals `1_{head(last)} - 1_{tail(s)}`.
3. **Derivation of `∂₀ * ∂₁ = 0`**: Whenever every face boundary is an oriented closed walk
   (cycle), the chain-complex identity `∂₀ * ∂₁ = 0` follows automatically as a theorem
   rather than an imposed axiom.
4. **Kirchhoff cycle law**: An edge-chain `x : E → Int` lies in `ker ∂₀` if and only if
   incoming and outgoing flows balance at every vertex.
5. **Combinatorial 1-Laplacian and discrete Hodge theorem**: For `L₁ = ∂₀ᵀ ∂₀ + ∂₁ ∂₁ᵀ`,
   `L₁` is symmetric, `x ⬝ L₁ x = ∑_v (∂₀ x)_v^2 + ∑_f (∂₁ᵀ x)_f^2 ≥ 0`,
   `L₁ x = 0 ↔ ∂₀ x = 0 ∧ ∂₁ᵀ x = 0`, and when `∂₀ * ∂₁ = 0`, coboundaries `∂₀ᵀ u` are
   orthogonal to face boundaries `∂₁ y`.
-/

namespace OMA.S_mo_12554

/-- Vertex-edge incidence matrix `∂₀ : Matrix V E Int` of an oriented graph `(src, tgt)`. -/
def incidenceMat {V E : Type} [DecidableEq V] (src tgt : E → V) : Matrix V E Int :=
  fun v e => (if v = tgt e then 1 else 0) - (if v = src e then 1 else 0)

/-- Head (terminal vertex) of a signed edge step `(e, forward?)`. -/
def stepHead {V E : Type} (src tgt : E → V) (s : E × Bool) : V :=
  if s.2 then tgt s.1 else src s.1

/-- Tail (initial vertex) of a signed edge step `(e, forward?)`. -/
def stepTail {V E : Type} (src tgt : E → V) (s : E × Bool) : V :=
  if s.2 then src s.1 else tgt s.1

/-- Consecutive signed edge steps match head-to-tail. -/
def IsOrientedWalk {V E : Type} (src tgt : E → V) : List (E × Bool) → Prop
  | [] => True
  | [_] => True
  | s₁ :: s₂ :: rest =>
      stepHead src tgt s₁ = stepTail src tgt s₂ ∧ IsOrientedWalk src tgt (s₂ :: rest)

/-- Closed oriented walk (cycle): an oriented walk whose last head meets its first tail. -/
def IsClosedWalk {V E : Type} (src tgt : E → V) : List (E × Bool) → Prop
  | [] => True
  | s :: rest =>
      IsOrientedWalk src tgt (s :: rest) ∧
      stepHead src tgt (rest.getLastD s) = stepTail src tgt s

/-- Signed edge-characteristic 1-chain `E → Int` of a list of signed edges. -/
def walkChain {E : Type} [DecidableEq E] : List (E × Bool) → (E → Int)
  | [] => 0
  | (e, b) :: rest =>
      fun e' => (if e' = e then (if b then 1 else -1) else 0) + walkChain rest e'

/-- Edge-face incidence matrix `∂₁ : Matrix E F Int` determined by face boundaries `bdry`. -/
def faceIncidenceMat {E F : Type} [DecidableEq E] (bdry : F → List (E × Bool)) : Matrix E F Int :=
  fun e f => walkChain (bdry f) e

/-- Combinatorial 1-form Hodge Laplacian `L₁ = ∂₀ᵀ ∂₀ + ∂₁ ∂₁ᵀ`. -/
def laplacian1 {V E F : Type} [Fintype V] [Fintype F]
    (d0 : Matrix V E Int) (d1 : Matrix E F Int) : Matrix E E Int :=
  d0.transpose * d0 + d1 * d1.transpose

theorem main :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
      (∀ e : E, (∑ v : V, incidenceMat src tgt v e) = 0) ∧
      (∀ x : E → Int, (∑ v : V, Matrix.mulVec (incidenceMat src tgt) x v) = 0)) ∧
    (∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E] (src tgt : E → V)
      (s : E × Bool) (rest : List (E × Bool)),
      IsOrientedWalk src tgt (s :: rest) →
      ∀ v : V,
        Matrix.mulVec (incidenceMat src tgt) (walkChain (s :: rest)) v =
          (if v = stepHead src tgt (rest.getLastD s) then 1 else 0) -
          (if v = stepTail src tgt s then 1 else 0)) ∧
    (∀ (V E F : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
      (src tgt : E → V) (bdry : F → List (E × Bool)),
      (∀ f : F, IsClosedWalk src tgt (bdry f)) →
      incidenceMat src tgt * faceIncidenceMat bdry = 0) ∧
    (∀ (V E : Type) [DecidableEq V] [Fintype E] (src tgt : E → V) (x : E → Int),
      Matrix.mulVec (incidenceMat src tgt) x = 0 ↔
        ∀ v : V,
          (∑ e : E, if v = tgt e then x e else 0) =
          (∑ e : E, if v = src e then x e else 0)) ∧
    (∀ (V E F : Type) [Fintype V] [Fintype E] [Fintype F]
      (d0 : Matrix V E Int) (d1 : Matrix E F Int),
      (laplacian1 d0 d1).transpose = laplacian1 d0 d1 ∧
      (∀ x : E → Int,
        dotProduct x (Matrix.mulVec (laplacian1 d0 d1) x) =
          (∑ v : V, Matrix.mulVec d0 x v * Matrix.mulVec d0 x v) +
          (∑ f : F, Matrix.mulVec d1.transpose x f * Matrix.mulVec d1.transpose x f)) ∧
      (∀ x : E → Int,
        Matrix.mulVec (laplacian1 d0 d1) x = 0 ↔
          Matrix.mulVec d0 x = 0 ∧ Matrix.mulVec d1.transpose x = 0) ∧
      (d0 * d1 = 0 →
        ∀ (u : V → Int) (y : F → Int),
          dotProduct (Matrix.mulVec d0.transpose u) (Matrix.mulVec d1 y) = 0)) := by
  sorry

end OMA.S_mo_12554
