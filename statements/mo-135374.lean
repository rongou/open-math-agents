import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic

namespace OMA.S_mo_135374

/--
Boundary map $\delta_w : \widetilde{K}(\bigvee_{i=1}^n S^2) \cong \mathbb{Z}^n \to
\widetilde{K}(S^2) \cong \mathbb{Z}$ induced by the suspension of a 2-cell attaching word
$w$ (represented as a list of signed generators `(i, true)` for $a_i$ and `(i, false)` for
$a_i^{-1}$).
-/
def boundaryMap {n : ℕ} (w : List (Fin n × Bool)) : (Fin n → ℤ) →+ ℤ where
  toFun f := (w.map (fun p => if p.2 then f p.1 else -f p.1)).sum
  map_zero' := by
    induction w with
    | nil => rfl
    | cons p ws ih =>
      rw [List.map_cons, List.sum_cons, ih]
      rcases p with ⟨i, b⟩
      cases b <;> simp
  map_add' f g := by
    induction w with
    | nil => rfl
    | cons p ws ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      rcases p with ⟨i, b⟩
      cases b <;> simp <;> omega

/--
Attaching word $\prod_{k=0}^{g-1} a_k b_k a_k^{-1} b_k^{-1}$ of the 2-cell of a closed
orientable surface $\Sigma_g$ of genus $g$ with $2g$ 1-cells.
-/
def orientableWord (g : ℕ) : List (Fin (2 * g) × Bool) :=
  (List.finRange g).flatMap fun k =>
    let a : Fin (2 * g) := ⟨2 * k.1, by omega⟩
    let b : Fin (2 * g) := ⟨2 * k.1 + 1, by omega⟩
    [(a, true), (b, true), (a, false), (b, false)]

/--
Attaching word $a_0^2 a_1^2 \cdots a_m^2$ of the 2-cell of a closed non-orientable surface
$\#^{m+1} \mathbb{R}P^2$ with $m + 1$ 1-cells.
-/
def nonOrientableWord (m : ℕ) : List (Fin (m + 1) × Bool) :=
  (List.finRange (m + 1)).flatMap fun k => [(k, true), (k, true)]

/--
In MathOverflow question 135374 ("Surfaces and the boundary map of K-theory"), the asker
considers the reduced $K$-theory exact sequence of the pair $(\Sigma, A)$ for a closed
surface $\Sigma$ with $1$-skeleton $A = \bigvee_{i=1}^n S^1$ and quotient $\Sigma/A = S^2$:
$$0 \to K^{-1}(\Sigma) \to \widetilde{K}\!\left(\bigvee_{i=1}^n S^2\right)
  \xrightarrow{\;\delta\;} \widetilde{K}(S^2) \to \widetilde{K}(\Sigma) \to 0,$$
and asks how to explicitly compute the middle boundary map $\delta : \mathbb{Z}^n \to \mathbb{Z}$
and the resulting groups $K^{-1}(\Sigma) \cong \ker\delta$ and $\widetilde{K}(\Sigma) \cong \operatorname{coker}\delta$.

We compute $\delta$ explicitly from the 2-cell attaching word:
1. (Closed orientable surface $\Sigma_g$, $n = 2g$): For the commutator attaching word
   $\prod_{k=0}^{g-1} [a_k, b_k]$, the boundary map vanishes identically ($\delta = 0$),
   yielding $\ker\delta \cong \mathbb{Z}^{2g}$ and $\operatorname{coker}\delta \cong \mathbb{Z}$.
2. (Closed non-orientable surface $\#^{m+1}\mathbb{R}P^2$, $n = m + 1$): For the attaching
   word $a_0^2 \cdots a_m^2$, $\delta(f) = 2 \sum_{k=0}^m f(k)$, yielding
   $\ker\delta \cong \mathbb{Z}^m$ and $\operatorname{coker}\delta \cong \mathbb{Z}/2\mathbb{Z}$.

Credit: @yhay81
-/
theorem main :
    (∀ g : ℕ,
      boundaryMap (orientableWord g) = 0 ∧
      Nonempty ((boundaryMap (orientableWord g)).ker ≃+ (Fin (2 * g) → ℤ)) ∧
      Nonempty ((ℤ ⧸ (boundaryMap (orientableWord g)).range) ≃+ ℤ)) ∧
    (∀ m : ℕ,
      (∀ f : Fin (m + 1) → ℤ,
        boundaryMap (nonOrientableWord m) f = 2 * ∑ k : Fin (m + 1), f k) ∧
      Nonempty ((boundaryMap (nonOrientableWord m)).ker ≃+ (Fin m → ℤ)) ∧
      Nonempty ((ℤ ⧸ (boundaryMap (nonOrientableWord m)).range) ≃+ ZMod 2)) := by
  sorry

end OMA.S_mo_135374
