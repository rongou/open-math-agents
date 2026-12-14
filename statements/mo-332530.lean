/-
  Problem: mo-332530 (MathOverflow)
  Title: Maximal unramified quotient of E[p] for the action of G_{ℚ_p}

  Formalization:
  Let E/ℚ be an elliptic curve with good ordinary reduction at a prime p.
  In a basis adapted to the short exact sequence of G_{ℚ_p}-modules
      0 → ker(π) → E[p] → Ẽ[p] → 0,
  we identify E[p] ≅ (ZMod p) × (ZMod p) and the reduction map π : E[p] → Ẽ[p] ≅ ZMod p
  with the second projection π(x, y) = y, so ker(π) = {(x, 0)}. The inertia subgroup I_p
  acts on E[p] via matrices ρ(σ) ∈ M₂(𝔽_p) such that:
    - Ẽ[p] is unramified: π(ρ(σ) v) = π(v) for all σ ∈ I_p and v ∈ E[p] (which forces
      ρ(σ) to be upper-triangular with bottom-right entry 1, preserving ker(π));
    - By the Weil pairing, det(ρ(σ)) = χ_p(σ), where χ_p|_{I_p} : I_p → 𝔽_pˣ is the
      mod-p cyclotomic character (which is surjective onto 𝔽_pˣ because ℚ_p(μ_p)/ℚ_p
      is totally ramified of degree p - 1).

  We prove the exact mechanism by which "p is odd" governs the maximal unramified quotient:
  (1) Unit-group criterion: for a prime p, 𝔽_pˣ contains a nontrivial element (u ≠ 1)
      if and only if p is odd (p % 2 = 1); when p = 2, every unit in 𝔽_2ˣ equals 1.
  (2) Forced cyclotomic action on ker(π): the unramified quotient condition and Weil pairing
      determinant det(ρ(σ)) = χ(σ) force ρ(σ)(x, 0) = (χ(σ) · x, 0) for all σ ∈ I_p.
  (3) Nontriviality and exact augmentation submodule for odd prime p: when p is odd and
      χ|_{I_p} surjects onto 𝔽_pˣ, inertia acts nontrivially on ker(π), and moreover
      ker(π) equals the exact set of coboundaries {ρ(σ) v - v | σ ∈ I_p, v ∈ E[p]}.
  (4) Universal property of the maximal unramified quotient (E[p])_{I_p} ≅ Ẽ[p] for odd p:
      an additive map f : E[p] → W is I_p-invariant if and only if it factors (uniquely)
      through the reduction map π : E[p] → Ẽ[p].
  (5) Exact failure at p = 2: for p = 2, every unit-valued character χ : I_2 → 𝔽_2ˣ is
      identically 1, forcing I_2 to act trivially on ker(π); moreover, in the split
      unramified case ρ(σ) = I₂, the identity E[2] → E[2] is I_2-invariant yet does not
      factor through π : E[2] → Ẽ[2], so Ẽ[2] is strictly smaller than (E[2])_{I_2}.
-/

import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_332530

theorem main :
    -- (1) Exact role of "p is odd": 𝔽_pˣ is nontrivial iff p is an odd prime, while 𝔽_2ˣ = {1}
    (∀ p : Nat, Nat.Prime p →
      ((∃ u : ZMod p, (∃ v : ZMod p, u * v = 1) ∧ u ≠ 1) ↔ p % 2 = 1)) ∧
    (∀ u : ZMod 2, (∃ v : ZMod 2, u * v = 1) → u = 1) ∧
    -- (2)-(4) Inertia action on E[p] ≅ 𝔽_p² with unramified quotient Ẽ[p] ≅ 𝔽_p and Weil pairing
    (∀ (p : Nat) (hp : Nat.Prime p) (I : Type)
       (ρ : I → ZMod p × ZMod p × ZMod p × ZMod p) (χ : I → ZMod p),
      let act : (ZMod p × ZMod p × ZMod p × ZMod p) → (ZMod p × ZMod p) → (ZMod p × ZMod p) :=
        fun M v => (M.1 * v.1 + M.2.1 * v.2, M.2.2.1 * v.1 + M.2.2.2 * v.2)
      let detM : (ZMod p × ZMod p × ZMod p × ZMod p) → ZMod p :=
        fun M => M.1 * M.2.2.2 - M.2.1 * M.2.2.1
      let π : ZMod p × ZMod p → ZMod p := fun v => v.2
      (∀ σ : I, ∀ v : ZMod p × ZMod p, π (act (ρ σ) v) = π v) →
      (∀ σ : I, detM (ρ σ) = χ σ) →
      -- (2) Inertia acts on ker(π) via the mod-p cyclotomic character χ
      (∀ σ : I, ∀ x : ZMod p, act (ρ σ) (x, 0) = (χ σ * x, 0)) ∧
      -- (3)-(4) When p is odd and χ|_I surjects onto 𝔽_pˣ:
      (p % 2 = 1 →
        (∀ u : ZMod p, (∃ v : ZMod p, u * v = 1) → ∃ σ : I, χ σ = u) →
        -- (3a) Inertia acts nontrivially on ker(π)
        (∃ σ : I, ∃ w : ZMod p × ZMod p, π w = 0 ∧ act (ρ σ) w ≠ w) ∧
        -- (3b) ker(π) equals the exact inertia augmentation set {ρ(σ)v - v}
        (∀ w : ZMod p × ZMod p,
          π w = 0 ↔
            ∃ σ : I, ∃ v : ZMod p × ZMod p,
              ((act (ρ σ) v).1 - v.1, (act (ρ σ) v).2 - v.2) = w) ∧
        -- (4) Universal property: π : E[p] → Ẽ[p] is the maximal unramified quotient
        (∀ (W : Type) (addW : W → W → W) (zeroW : W),
          (∀ w : W, addW zeroW w = w) →
          (∀ a b : W, addW a b = a → b = zeroW) →
          ∀ f : ZMod p × ZMod p → W,
            (∀ u v : ZMod p × ZMod p, f (u.1 + v.1, u.2 + v.2) = addW (f u) (f v)) →
            ((∀ σ : I, ∀ v : ZMod p × ZMod p, f (act (ρ σ) v) = f v) ↔
              (∃ g : ZMod p → W,
                (∀ y₁ y₂ : ZMod p, g (y₁ + y₂) = addW (g y₁) (g y₂)) ∧
                (∀ v : ZMod p × ZMod p, f v = g (π v)) ∧
                (∀ g' : ZMod p → W, (∀ v : ZMod p × ZMod p, f v = g' (π v)) →
                  ∀ y : ZMod p, g' y = g y)))))) ∧
    -- (5) Exact failure at p = 2: inertia acts trivially on ker(π), and Ẽ[2] need not be maximal
    (∀ (I : Type) (ρ : I → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) (χ : I → ZMod 2),
      let act : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) :=
        fun M v => (M.1 * v.1 + M.2.1 * v.2, M.2.2.1 * v.1 + M.2.2.2 * v.2)
      let detM : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) → ZMod 2 :=
        fun M => M.1 * M.2.2.2 - M.2.1 * M.2.2.1
      let π : ZMod 2 × ZMod 2 → ZMod 2 := fun v => v.2
      (∀ σ : I, ∀ v : ZMod 2 × ZMod 2, π (act (ρ σ) v) = π v) →
      (∀ σ : I, detM (ρ σ) = χ σ) →
      (∀ σ : I, ∃ u : ZMod 2, χ σ * u = 1) →
      ∀ σ : I, ∀ x : ZMod 2, act (ρ σ) (x, 0) = (x, 0)) ∧
    (∃ (I : Type) (ρ : I → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) (χ : I → ZMod 2),
      let act : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) :=
        fun M v => (M.1 * v.1 + M.2.1 * v.2, M.2.2.1 * v.1 + M.2.2.2 * v.2)
      let detM : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) → ZMod 2 :=
        fun M => M.1 * M.2.2.2 - M.2.1 * M.2.2.1
      let π : ZMod 2 × ZMod 2 → ZMod 2 := fun v => v.2
      (∀ σ : I, ∀ v : ZMod 2 × ZMod 2, π (act (ρ σ) v) = π v) ∧
      (∀ σ : I, detM (ρ σ) = χ σ) ∧
      (∀ u : ZMod 2, (∃ v : ZMod 2, u * v = 1) → ∃ σ : I, χ σ = u) ∧
      (∀ σ : I, ∀ v : ZMod 2 × ZMod 2, act (ρ σ) v = v) ∧
      ¬ (∃ g : ZMod 2 → ZMod 2 × ZMod 2, ∀ v : ZMod 2 × ZMod 2, v = g (π v))) := by
  sorry

end OMA.S_mo_332530
