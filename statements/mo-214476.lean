import Mathlib

/-! # BCOV's holomorphic anomaly equation at genus one
Source: https://mathoverflow.net/questions/214476

Local calculation in a fixed mixed component `(i,j̄)`. `D` is the mixed
partial at a point on local scalar potentials; `L` is log det G, `H` is
log |f|² away from zeros. In a unitary frame `C,B` are the two Yukawa
slices, and `R` is the curvature slice with sign giving `D L = tr R`.
The early potential is `E`; the later convention uses half of it. `n` is
the number of moduli (the Hodge number in the coefficient).
-/
namespace OMA.S_mo_214476

theorem main : ∀ (n : ℕ) (i j : Fin n) (χ : ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (D : V →ₗ[ℂ] ℂ) (K L H E : V) (C B R : Fin n → Fin n → ℂ),
    D K = (if i = j then 1 else 0) → D H = 0 →
    E = ((3 : ℂ) + n - χ / 12) • K - L + H →
    D L = ∑ k, R k k →
    (∀ k l, R k l = (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = l then 1 else 0) * (if k = j then 1 else 0) - ∑ m, C k m * B l m) →
    D (((1 : ℂ) / 2) • E) = (∑ k, ∑ m, C k m * B k m) / 2 +
      (1 - (χ : ℂ) / 24) * (if i = j then 1 else 0) := by sorry

end OMA.S_mo_214476
