import Mathlib
/-! # When is the essential extension commutes with colimits(or push forward)
https://mathoverflow.net/questions/8865 -/
namespace OMA.S_mo_8865
universe u
variable {R : Type u} [CommRing R]
def Inj (R : Type u) [CommRing R] (B : Type u) [AddCommGroup B] [Module R B] : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (a : X →ₗ[R] Y) (b : X →ₗ[R] B), Function.Injective a → ∃ c : Y →ₗ[R] B, c.comp a = b
def Hered (R : Type u) [CommRing R] : Prop := ∀ (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (q : A →ₗ[R] B), Inj R A → Function.Surjective q → Inj R B
def Ess {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (a : A →ₗ[R] B) : Prop := Function.Injective a ∧ ∀ x : B, x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ r • x ∈ LinearMap.range a
def prodMap {E : Type u} [AddCommGroup E] [Module R E] (j : R →ₗ[R] E) (I : Type u) : (I → R) →ₗ[R] (I → E) := LinearMap.pi fun k => j.comp (LinearMap.proj k)
theorem main : ∀ (R : Type u) [CommRing R] (I E M N : Type u) [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (j : R →ₗ[R] E) (p : (I → R) →ₗ[R] M) (f : M →ₗ[R] N) (g : (I → E) →ₗ[R] N), Hered R → Inj R E → Ess j → Function.Surjective p → Function.Surjective g → Function.Injective f → (∀ a, g (prodMap j I a) = f (p a)) → (∀ x, g x = 0 → ∃ a, p a = 0 ∧ prodMap j I a = x) → ∀ t : R, Function.Injective (fun x : E => t • x) → (∀ a, p a = 0 → ∃ b, t • b = a) → (∀ x : I → E, ∃ k : ℕ, t ^ k • x ∈ LinearMap.range (prodMap j I)) → Inj R N ∧ Ess f := by sorry
end OMA.S_mo_8865
