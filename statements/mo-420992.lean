import Mathlib

/-!
# Classification of finite minimal nonsolvable groups

Source: https://mathoverflow.net/questions/420992
Credit: Leyli Jafari (MathOverflow question); John G. Thompson (minimal
simple group classification).

A finite group is minimal nonsolvable exactly when its quotient by its
Frattini subgroup is one of Thompson's minimal simple groups. The
Suzuki family is given by explicit 4-by-4 generators, following
Breuillard, Green, and Tao, Definition 3.1,
https://www.imo.universite-paris-saclay.fr/~emmanuel.breuillard/suzuki.pdf.
-/

namespace OMA.S_mo_420992

def MinimalNonsolvable (G : Type) [Group G] : Prop :=
  ¬ Group.IsSolvable G ∧ ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H

def suzukiGenerators (F : Type) [Field F] (m : ℕ) : Set (Matrix (Fin 4) (Fin 4) F) :=
  let θ := fun x : F => x ^ (2 ^ (m + 1) : ℕ)
  {M |
    (∃ a b : F, M =
      !![1, 0, 0, 0;
        a, 1, 0, 0;
        a * θ a + b, θ a, 1, 0;
        a ^ 2 * θ a + a * b + θ b, b, a, 1]) ∨
    (∃ c : F, c ≠ 0 ∧ M = Matrix.diagonal ![θ c * c, c, c⁻¹, (θ c * c)⁻¹]) ∨
    M = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]}

def IsSuzukiType (G : Type) [Group G] : Prop :=
  ∃ (F : Type) (field : Field F) (finite : Fintype F),
    letI := field
    letI := finite
    ∃ m : ℕ, 0 < m ∧ (2 * m + 1).Prime ∧ Fintype.card F = 2 ^ (2 * m + 1) ∧
      ∃ f : G →* Matrix (Fin 4) (Fin 4) F, Function.Injective f ∧
        Set.range f = (Submonoid.closure (suzukiGenerators F m) : Set _)

def IsThompsonType (G : Type) [Group G] : Prop :=
  (∃ (F : Type) (field : Field F) (finite : Fintype F),
    letI := field
    letI := finite
    let q := Fintype.card F
    ((∃ p : ℕ, p.Prime ∧ q = 2 ^ p) ∨
     (∃ p : ℕ, p.Prime ∧ 2 < p ∧ q = 3 ^ p) ∨
     (q.Prime ∧ 3 < q ∧ (q % 5 = 2 ∨ q % 5 = 3))) ∧
      Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) ∨
  Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) ∨
  IsSuzukiType G

theorem main :
    ∀ (G : Type) [Group G] [Finite G],
      MinimalNonsolvable G ↔ IsThompsonType (G ⧸ frattini G) := by
  sorry

end OMA.S_mo_420992
