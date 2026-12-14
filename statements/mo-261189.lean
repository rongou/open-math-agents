import Mathlib

/-!
# Simplicity of a finite group in its table of characters

Source: https://mathoverflow.net/questions/261189
Credit: @markbentzjr

The question asks whether the Jordan–Hölder length `ℓ(G)` of a finite group can be read from
its table of characters. The post isolates the base case `ℓ(G) = 1`: a nontrivial finite
group is simple exactly when no nonprincipal irreducible character takes the same value at
some nonidentity element as at the identity. The statement below formalizes that sharp base
case, not the general problem of extracting every composition length from the table.

## Conventions

* Rows of the complex character table are represented by characters of finite-dimensional
  complex representations `ρ` satisfying `Representation.IsIrreducible ρ`.
* The principal row is the constant character `1`; being nonprincipal is expressed directly as
  inequality of character functions.
* Representation spaces are quantified in `Type`. This is no restriction for the present
  statement, since every finite-dimensional complex vector space is isomorphic to one in that
  universe.
* The nontriviality clause is necessary because the trivial group has no nonprincipal
  irreducible character but is not simple in Mathlib's sense.
-/

namespace OMA.S_mo_261189

/-- No nonprincipal irreducible complex character of `G` agrees, at a nonidentity element,
with its value at the identity. -/
noncomputable def NoNonprincipalIrreducibleCharacterRepeatsIdentityValue
    (G : Type*) [Group G] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] (g : G),
    ρ.character ≠ (fun _ => (1 : ℂ)) → g ≠ 1 → ρ.character g ≠ ρ.character 1

/-- The sharp `ℓ(G) = 1` case isolated in the question: simplicity of a finite group is
detected by the stated absence of repeated identity values in rows of its character table. -/
noncomputable def SimplicityDetectedByIrreducibleCharacters : Prop :=
  ∀ (G : Type*) [Group G] [Fintype G],
    IsSimpleGroup G ↔
      (Nontrivial G ∧ NoNonprincipalIrreducibleCharacterRepeatsIdentityValue G)

/-- Is a nontrivial finite group simple exactly when no nonprincipal character takes the
identity value at a nonidentity element? -/
theorem main : SimplicityDetectedByIrreducibleCharacters := by
  sorry

end OMA.S_mo_261189
