import Mathlib

/-!
# Is `U_q(𝔰𝔩₃)` a subalgebra of `U_p(𝔤₂)`?

Source: https://mathoverflow.net/questions/346408

Over `ℂ`, the Lie algebra of type `A₂` is a subalgebra of the Lie algebra of type `G₂` (spanned
by the long root spaces and a Cartan subalgebra). The source asks whether this persists for the
Drinfeld–Jimbo quantized enveloping algebras, viewed only as associative algebras.

**Question.** Do there exist `p, q` such that `U_q(𝔰𝔩₃)` is isomorphic to a subalgebra of
`U_p(𝔤₂)` as an associative `ℂ`-algebra?

`main` states yes. A disproof shows that for all admissible `p, q` there is no injective
`ℂ`-algebra homomorphism `U_q(𝔰𝔩₃) → U_p(𝔤₂)`.

Formalization. For a Cartan matrix `A` with symmetrizer `d` (so `d i * A i j = d j * A j i`,
`A i j = 2 (αᵢ, αⱼ) / (αᵢ, αᵢ)` and `qᵢ = q ^ d i`), `Uq A d q` is the `ℂ`-algebra with
generators `Eᵢ, Fᵢ, Kᵢ, Kᵢ⁻¹` and the standard relations: `Kᵢ Kᵢ⁻¹ = Kᵢ⁻¹ Kᵢ = 1`, the `K`'s
commute, `Kᵢ Eⱼ = qᵢ^{A i j} Eⱼ Kᵢ`, `Kᵢ Fⱼ = qᵢ^{-A i j} Fⱼ Kᵢ`,
`Eᵢ Fⱼ - Fⱼ Eᵢ = δᵢⱼ (Kᵢ - Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)` and, for `i ≠ j`, the quantum Serre relations
`∑ₛ (-1)ˢ [1 - A i j choose s]_{qᵢ} Eᵢ^{1 - A i j - s} Eⱼ Eᵢˢ = 0` and likewise for `F`. Type `A₂`
uses `A = [[2, -1], [-1, 2]]` and `d = (1, 1)`; type `G₂` uses `A = [[2, -3], [-1, 2]]` and
`d = (1, 3)`, with simple root `0` short and `1` long. As usual for `U_q` over `ℂ`, both
parameters are nonzero and not roots of unity. A subalgebra isomorphic to `U_q(𝔰𝔩₃)` is the
image of an injective `ℂ`-algebra homomorphism; no compatibility with the coalgebra structure is
asked, as the source stresses.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_346408

noncomputable def qint (t : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, t ^ ((n : ℤ) - 1 - 2 * (k : ℤ))

noncomputable def qfact (t : ℂ) (n : ℕ) : ℂ :=
  ∏ m ∈ Finset.range n, qint t (m + 1)

noncomputable def qbinom (t : ℂ) (n k : ℕ) : ℂ :=
  qfact t n / (qfact t k * qfact t (n - k))

inductive Gen (I : Type) where
  | E (i : I)
  | F (i : I)
  | K (i : I)
  | Kinv (i : I)

abbrev FreeU (I : Type) : Type := FreeAlgebra ℂ (Gen I)

def X {I : Type} (g : Gen I) : FreeU I := FreeAlgebra.ι ℂ g

noncomputable def serreE {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i j : I) : FreeU I :=
  ∑ s ∈ Finset.range ((1 - A i j).toNat + 1),
    ((-1 : ℂ) ^ s * qbinom (q ^ d i) (1 - A i j).toNat s) •
      (X (.E i) ^ ((1 - A i j).toNat - s) * X (.E j) * X (.E i) ^ s)

noncomputable def serreF {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (i j : I) : FreeU I :=
  ∑ s ∈ Finset.range ((1 - A i j).toNat + 1),
    ((-1 : ℂ) ^ s * qbinom (q ^ d i) (1 - A i j).toNat s) •
      (X (.F i) ^ ((1 - A i j).toNat - s) * X (.F j) * X (.F i) ^ s)

inductive Rel {I : Type} [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) :
    FreeU I → FreeU I → Prop where
  | K_Kinv (i : I) : Rel A d q (X (.K i) * X (.Kinv i)) 1
  | Kinv_K (i : I) : Rel A d q (X (.Kinv i) * X (.K i)) 1
  | K_K (i j : I) : Rel A d q (X (.K i) * X (.K j)) (X (.K j) * X (.K i))
  | K_E (i j : I) :
      Rel A d q (X (.K i) * X (.E j)) (q ^ ((d i : ℤ) * A i j) • (X (.E j) * X (.K i)))
  | K_F (i j : I) :
      Rel A d q (X (.K i) * X (.F j)) (q ^ (-((d i : ℤ) * A i j)) • (X (.F j) * X (.K i)))
  | E_F (i j : I) :
      Rel A d q (X (.E i) * X (.F j) - X (.F j) * X (.E i))
        (if i = j then (q ^ d i - (q ^ d i)⁻¹)⁻¹ • (X (.K i) - X (.Kinv i)) else 0)
  | serre_E (i j : I) : i ≠ j → Rel A d q (serreE A d q i j) 0
  | serre_F (i j : I) : i ≠ j → Rel A d q (serreF A d q i j) 0

abbrev Uq {I : Type} [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) : Type :=
  RingQuot (Rel A d q)

def cartanA₂ : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

def symA₂ : Fin 2 → ℕ := ![1, 1]

def cartanG₂ : Matrix (Fin 2) (Fin 2) ℤ := !![2, -3; -1, 2]

def symG₂ : Fin 2 → ℕ := ![1, 3]

def IsGeneric (q : ℂ) : Prop := q ≠ 0 ∧ ∀ n : ℕ, 0 < n → q ^ n ≠ 1

theorem main : ∃ p q : ℂ, IsGeneric p ∧ IsGeneric q ∧
    ∃ f : Uq cartanA₂ symA₂ q →ₐ[ℂ] Uq cartanG₂ symG₂ p, Function.Injective f := by
  sorry

end OMA.S_mo_346408
