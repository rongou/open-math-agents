import Mathlib

/-!
# Explicit splitting of the projection to a free pro-p group

Source: https://mathoverflow.net/questions/324430

For rank k, use every action on a finite set as a permutation test of words.
Cayley's theorem makes these tests cofinal among finite quotients. The free
profinite group is the closure of word evaluations in the product of the tests.
The free pro-p group uses exactly the tests whose evaluation images are p-groups.
The closure is written using the finite-coordinate basis of the product of discrete
groups. Eventual agreement on each coordinate is convergence in that product.
-/

namespace OMA.S_mo_324430

abbrev Word (k : ℕ) := FreeGroup (Fin k)

abbrev Test (k : ℕ) := (m : ℕ) × (Fin k → Equiv.Perm (Fin m))

abbrev PermAt {k : ℕ} (j : Test k) := Equiv.Perm (Fin j.1)

def eval {k : ℕ} (j : Test k) : Word k →* PermAt j := FreeGroup.lift j.2

abbrev PTest (k p : ℕ) := {j : Test k // IsPGroup p (eval j).range}

abbrev AllValues (k : ℕ) := (j : Test k) → PermAt j

abbrev PValues (k p : ℕ) := (j : PTest k p) → PermAt j.val

def allEval (k : ℕ) : Word k →* AllValues k :=
  MonoidHom.pi eval

def restrictP (k p : ℕ) : AllValues k →* PValues k p :=
  MonoidHom.pi fun j => Pi.evalMonoidHom PermAt j.val

def pEval (k p : ℕ) : Word k →* PValues k p :=
  (restrictP k p).comp (allEval k)

/-- The closure of a homomorphism's image in a product of discrete groups. -/
def finiteClosure {I G : Type} {A : I → Type} [Group G] [∀ i, Group (A i)]
    (f : G →* ∀ i, A i) : Subgroup (∀ i, A i) where
  carrier := {x | ∀ s : Finset I, ∃ u : G, ∀ i ∈ s, f u i = x i}
  one_mem' := fun s => ⟨1, fun i _ => congrFun f.map_one i⟩
  mul_mem' := by
    intro x y hx hy s
    obtain ⟨u, hu⟩ := hx s
    obtain ⟨v, hv⟩ := hy s
    exact ⟨u * v, fun i hi => by rw [map_mul]; exact congrArg₂ (· * ·) (hu i hi) (hv i hi)⟩
  inv_mem' := by
    intro x hx s
    obtain ⟨u, hu⟩ := hx s
    exact ⟨u⁻¹, fun i hi => by rw [map_inv]; exact congrArg Inv.inv (hu i hi)⟩

abbrev Completion (k : ℕ) := finiteClosure (allEval k)

abbrev PCompletion (k p : ℕ) := finiteClosure (pEval k p)

abbrev Generated {k : ℕ} (v : Fin k → AllValues k) :=
  finiteClosure (FreeGroup.lift v)

/--
The words converge to lifts of the free generators. Their closed generated
subgroup is pro-p, as certified by its coordinate images, and restriction
to the p-tests is an isomorphism onto the free pro-p completion.
The inverse homomorphism is continuous because each output coordinate
depends on a single input coordinate.
-/
theorem main : ∀ (k p : ℕ), p.Prime →
    ∃ (words : ℕ → Fin k → Word k) (v : Fin k → AllValues k),
      (∀ j : Test k, ∃ N, ∀ n ≥ N, ∀ i, eval j (words n i) = v i j) ∧
      (∀ j : Test k, IsPGroup p (FreeGroup.lift (fun i => v i j)).range) ∧
      (∀ i, restrictP k p (v i) = pEval k p (FreeGroup.of i)) ∧
      Generated v ≤ Completion k ∧
      ∃ s : PCompletion k p →* Generated v,
        (∀ x (j : PTest k p), (s x).val j.val = x.val j) ∧
        Function.Surjective s ∧
        (∀ j : Test k, ∃ q : PTest k p, ∀ x y : PCompletion k p,
          x.val q = y.val q → (s x).val j = (s y).val j) := by
  sorry

end OMA.S_mo_324430
