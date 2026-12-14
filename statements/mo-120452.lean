import Mathlib

/-!
# Is Lusztig's braid group action on a quantized enveloping algebra faithful?

Source: https://mathoverflow.net/questions/120452

Let `𝔤` be a finite-dimensional simple Lie algebra over `ℂ` and let `U_q(𝔤)` be its
Drinfeld–Jimbo quantized enveloping algebra, where `q ∈ ℂ^×` is not a root of unity. Lusztig
showed that the braid group `B_𝔤` of `𝔤` (the Artin–Tits group of the Weyl group) acts on
`U_q(𝔤)` by algebra automorphisms `T_i`, one for each simple root.

**Question.** Is this action faithful, i.e. is the homomorphism `B_𝔤 → Aut(U_q(𝔤))` injective?

`main` states yes. A disproof is a simple type and a `q` that is not a root of unity for which
some non-identity braid acts trivially on `U_q(𝔤)`.

Formalization. The simple Lie algebra is given by its Cartan matrix `A` with a symmetrizer `d`:
`A i i = 2`, `A i j ≤ 0` for `i ≠ j`, `d i > 0`, `d i * A i j = d j * A j i`, the symmetrized
matrix `(d i * A i j)` is positive definite (finite type) and the Dynkin diagram is connected
(simplicity). Here `A i j = 2 (αᵢ, αⱼ) / (αᵢ, αᵢ)` and `(αᵢ, αⱼ) = d i * A i j`. Rescaling `d` by
a positive integer `c` amounts to replacing `q` by `q ^ c`, which is again not a root of unity.
`U_q(𝔤)` is the `ℂ`-algebra with generators `Eᵢ, Fᵢ, Kᵢ, Kᵢ⁻¹` and the standard relations
(with `qᵢ = q ^ d i`): `Kᵢ Kᵢ⁻¹ = Kᵢ⁻¹ Kᵢ = 1`, the `K`'s commute, `Kᵢ Eⱼ = qᵢ^{A i j} Eⱼ Kᵢ`,
`Kᵢ Fⱼ = qᵢ^{-A i j} Fⱼ Kᵢ`, `Eᵢ Fⱼ - Fⱼ Eᵢ = δᵢⱼ (Kᵢ - Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)` and the quantum Serre
relations `∑ₛ (-1)ˢ [1 - A i j choose s]_{qᵢ} Eᵢ^{1 - A i j - s} Eⱼ Eᵢˢ = 0` (likewise for `F`)
for `i ≠ j`. This is the incarnation whose `K`'s range over the root lattice; the source notes
that the choice of lattice does not matter. The braid group is the `PresentedGroup` on the simple
roots with the braid relations of length `mᵢⱼ = 2, 3, 4, 6` according as
`A i j * A j i = 0, 1, 2, 3`. The action is the one of Jantzen, *Lectures on Quantum Groups*,
Chapter 8: `Tᵢ Eᵢ = -Fᵢ Kᵢ`, `Tᵢ Fᵢ = -Kᵢ⁻¹ Eᵢ`, `Tᵢ Kⱼ = Kⱼ Kᵢ^{-A i j}` (so `Tᵢ Kᵢ = Kᵢ⁻¹`),
and for `j ≠ i`, with `r = -A i j` and divided powers `X^{(n)} = Xⁿ / [n]_{qᵢ}!`,
`Tᵢ Eⱼ = ∑_{s=0}^{r} (-1)ˢ qᵢ^{-s} Eᵢ^{(r-s)} Eⱼ Eᵢ^{(s)}` and
`Tᵢ Fⱼ = ∑_{s=0}^{r} (-1)ˢ qᵢ^{s} Fᵢ^{(s)} Fⱼ Fᵢ^{(r-s)}`; the source says the different
standard versions of the action are closely related and the choice does not matter. A group
homomorphism from the braid group to the algebra automorphisms with these values on generators
is unique if it exists, and it exists by Lusztig's theorem, so the statement that such a
homomorphism exists and is injective is exactly the faithfulness of Lusztig's action.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_120452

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

def gen {I : Type} [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ) (g : Gen I) :
    Uq A d q :=
  RingQuot.mkAlgHom ℂ (Rel A d q) (X g)

def coxeterNum {I : Type} [DecidableEq I] (A : Matrix I I ℤ) (i j : I) : ℕ :=
  if i = j then 1
  else if A i j * A j i = 0 then 2
  else if A i j * A j i = 1 then 3
  else if A i j * A j i = 2 then 4
  else if A i j * A j i = 3 then 6
  else 0

def alt {I : Type} : I → I → ℕ → FreeGroup I
  | _, _, 0 => 1
  | i, j, n + 1 => FreeGroup.of i * alt j i n

def braidRels {I : Type} [DecidableEq I] (A : Matrix I I ℤ) : Set (FreeGroup I) :=
  Set.range fun p : I × I =>
    alt p.1 p.2 (coxeterNum A p.1 p.2) * (alt p.2 p.1 (coxeterNum A p.1 p.2))⁻¹

abbrev BraidGroup {I : Type} [DecidableEq I] (A : Matrix I I ℤ) : Type :=
  PresentedGroup (braidRels A)

def IsFiniteTypeCartan {I : Type} [Fintype I] (A : Matrix I I ℤ) (d : I → ℕ) : Prop :=
  (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ i, 0 < d i) ∧
    (∀ i j, (d i : ℤ) * A i j = d j * A j i) ∧
    (Matrix.of fun i j => (d i : ℝ) * A i j).PosDef ∧
    Nonempty I ∧ ∀ i j, Relation.ReflTransGen (fun a b => A a b ≠ 0) i j

def IsLusztigAction {I : Type} [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ)
    (ρ : BraidGroup A →* (Uq A d q ≃ₐ[ℂ] Uq A d q)) : Prop :=
  ∀ i : I,
    ρ (PresentedGroup.of i) (gen A d q (.E i)) = -(gen A d q (.F i) * gen A d q (.K i)) ∧
    ρ (PresentedGroup.of i) (gen A d q (.F i)) = -(gen A d q (.Kinv i) * gen A d q (.E i)) ∧
    ρ (PresentedGroup.of i) (gen A d q (.K i)) = gen A d q (.Kinv i) ∧
    ρ (PresentedGroup.of i) (gen A d q (.Kinv i)) = gen A d q (.K i) ∧
    ∀ j, j ≠ i →
      ρ (PresentedGroup.of i) (gen A d q (.K j)) =
        gen A d q (.K j) * gen A d q (.K i) ^ (-A i j).toNat ∧
      ρ (PresentedGroup.of i) (gen A d q (.Kinv j)) =
        gen A d q (.Kinv j) * gen A d q (.Kinv i) ^ (-A i j).toNat ∧
      ρ (PresentedGroup.of i) (gen A d q (.E j)) =
        ∑ s ∈ Finset.range ((-A i j).toNat + 1),
          ((-1 : ℂ) ^ s * (q ^ d i) ^ (-(s : ℤ)) /
              (qfact (q ^ d i) ((-A i j).toNat - s) * qfact (q ^ d i) s)) •
            (gen A d q (.E i) ^ ((-A i j).toNat - s) * gen A d q (.E j) *
              gen A d q (.E i) ^ s) ∧
      ρ (PresentedGroup.of i) (gen A d q (.F j)) =
        ∑ s ∈ Finset.range ((-A i j).toNat + 1),
          ((-1 : ℂ) ^ s * (q ^ d i) ^ (s : ℤ) /
              (qfact (q ^ d i) s * qfact (q ^ d i) ((-A i j).toNat - s))) •
            (gen A d q (.F i) ^ s * gen A d q (.F j) *
              gen A d q (.F i) ^ ((-A i j).toNat - s))

theorem main : ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ),
    IsFiniteTypeCartan A d → q ≠ 0 → (∀ n : ℕ, 0 < n → q ^ n ≠ 1) →
      ∃ ρ : BraidGroup A →* (Uq A d q ≃ₐ[ℂ] Uq A d q),
        IsLusztigAction A d q ρ ∧ Function.Injective ρ := by
  sorry

end OMA.S_mo_120452
