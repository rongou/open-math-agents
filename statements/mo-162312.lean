import Mathlib
/-! # Characters on unipotent group
https://mathoverflow.net/questions/162312 -/
namespace OMA.S_mo_162312
open Matrix NumberField
abbrev Ad (F : Type) [Field F] [NumberField F] := AdeleRing (RingOfIntegers F) F
abbrev I := Fin 2 ⊕ Fin 1
def N {A : Type} [CommRing A] (u : Matrix I I A) : Prop :=
  ∃ (x : A) (v : Matrix (Fin 2) (Fin 1) A), u = fromBlocks !![1,x;0,1] v 0 1
def embed {A : Type} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) : Matrix I I A := fromBlocks g 0 0 1
def firstRoot {A : Type} (u : Matrix I I A) := u (.inl 0) (.inl 1)
def standardArg {A : Type} [Add A] (u : Matrix I I A) := firstRoot u + u (.inl 1) (.inr 0)
/-- The nontrivial character χ(u)=ψ(u₁₂) has no representative at all in GL₂(F), hence none modulo the mirabolic. -/
theorem main : ∀ (F : Type) [Field F] [NumberField F] (ψ : Ad F →+ Additive ℂˣ), Continuous ψ → ψ ≠ 0 → (∀ t : F, ψ (algebraMap F (Ad F) t) = 0) →
    ¬ ∃ γ : (Matrix (Fin 2) (Fin 2) F)ˣ, ∀ u : Matrix I I (Ad F), N u →
      let g := embed (γ.val.map (algebraMap F (Ad F)))
      let h := embed (γ.inv.map (algebraMap F (Ad F)))
      N (g * u * h) ∧ ψ (firstRoot u) = ψ (standardArg (g * u * h)) := by sorry
end OMA.S_mo_162312
