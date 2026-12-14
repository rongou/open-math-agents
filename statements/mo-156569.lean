import Mathlib

/-!
# Bimodule coherence of preprojective algebras

Source: MathOverflow question 156569, https://mathoverflow.net/questions/156569

Let `Π = Π(Q)` be the preprojective algebra of a connected non-Dynkin quiver `Q` over an
algebraically closed field `k` of characteristic zero. Minamoto proved that `Π` is graded left
and right coherent. The question asks:

Is `Π` also bimodule coherent, i.e. is the kernel of any morphism between finite rank free
`Π`-bimodules finitely generated?

(The post also asks, more vaguely, for any example of a bimodule coherent 2-Calabi-Yau algebra;
that part is not formalized.) For extended Dynkin quivers `Π` is finite over its finitely
generated center, so its enveloping algebra is Noetherian and the answer is yes; the open case is
that of wild quivers.

`main` states the positive answer for every connected non-Dynkin quiver; a disproof is such a
quiver and a morphism of finite rank free `Π`-bimodules whose kernel is not finitely generated.

Formalization.
* A finite quiver has vertices `Fin n` and arrows `Fin m`, the arrow `a` going from `s a` to
  `t a`. The double quiver adds an arrow `a*` from `t a` to `s a` for every `a`.
* `Π` is the quotient of the free `k`-algebra on symbols `e_i`, `a`, `a*` by the relations
  `e_i e_j = δ_{ij} e_i`, `∑ e_i = 1`, `a = e_{t a} a e_{s a}`, `a* = e_{s a} a* e_{t a}` (these
  present the path algebra of the double quiver) and the preprojective relation
  `∑_a (a a* - a* a) = 0`.
* Connected means that the underlying graph on the vertices is connected (in particular `n ≥ 1`).
  For a connected quiver, being Dynkin (of type `A`, `D`, `E`) is equivalent to positive
  definiteness of the Tits form `q(x) = ∑ x_i² - ∑_a x_{s a} x_{t a}`; since `q` has integer
  coefficients this is the same as `q(x) > 0` for all nonzero `x ∈ ℤⁿ`. So non-Dynkin means
  `q(x) ≤ 0` for some nonzero integer vector `x`.
* `Π`-bimodules are left modules over the enveloping algebra `Env k s t = Π ⊗_k Πᵐᵒᵖ`, finite
  rank free bimodules are `Fin p → Env k s t`, and bimodule coherence says that every linear map
  between two of them has a finitely generated kernel.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_156569

open scoped TensorProduct

abbrev Gen (n m : ℕ) : Type := Fin n ⊕ (Fin m ⊕ Fin m)

def vert (k : Type) [Field k] {n m : ℕ} (i : Fin n) : FreeAlgebra k (Gen n m) :=
  FreeAlgebra.ι k (Sum.inl i)

def arr (k : Type) [Field k] {n m : ℕ} (a : Fin m) : FreeAlgebra k (Gen n m) :=
  FreeAlgebra.ι k (Sum.inr (Sum.inl a))

def arrStar (k : Type) [Field k] {n m : ℕ} (a : Fin m) : FreeAlgebra k (Gen n m) :=
  FreeAlgebra.ι k (Sum.inr (Sum.inr a))

def preprojRel (k : Type) [Field k] {n m : ℕ} (s t : Fin m → Fin n)
    (x y : FreeAlgebra k (Gen n m)) : Prop :=
  (∃ i j : Fin n, x = vert k i * vert k j ∧ y = if i = j then vert k i else 0) ∨
    (x = ∑ i, vert k i ∧ y = 1) ∨
    (∃ a : Fin m, x = arr k a ∧ y = vert k (t a) * arr k a * vert k (s a)) ∨
    (∃ a : Fin m, x = arrStar k a ∧ y = vert k (s a) * arrStar k a * vert k (t a)) ∨
    (x = ∑ a, (arr k a * arrStar k a - arrStar k a * arr k a) ∧ y = 0)

abbrev Preproj (k : Type) [Field k] {n m : ℕ} (s t : Fin m → Fin n) : Type :=
  RingQuot (preprojRel k s t)

abbrev Env (k : Type) [Field k] {n m : ℕ} (s t : Fin m → Fin n) : Type :=
  Preproj k s t ⊗[k] (Preproj k s t)ᵐᵒᵖ

def IsConnectedQuiver {n m : ℕ} (s t : Fin m → Fin n) : Prop :=
  (SimpleGraph.fromRel fun i j : Fin n => ∃ a, s a = i ∧ t a = j).Connected

def IsNonDynkin {n m : ℕ} (s t : Fin m → Fin n) : Prop :=
  ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∑ i, x i ^ 2 - ∑ a, x (s a) * x (t a) ≤ 0

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ) (s t : Fin m → Fin n),
      IsConnectedQuiver s t → IsNonDynkin s t → ∀ (p q : ℕ)
        (f : (Fin p → Env k s t) →ₗ[Env k s t] (Fin q → Env k s t)),
        (LinearMap.ker f).FG := by
  sorry

end OMA.S_mo_156569
