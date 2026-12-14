import Mathlib

/-! # Signs in Chevalley systems for reductive groups
https://mathoverflow.net/questions/391235

On split-field points, `N` models the torus normalizer, `p` the Weyl quotient,
and `χ b` the root character on the torus `p.ker`. The sign of a chosen lift
of a product satisfies a composition law corrected by the lift defect.
-/
namespace OMA.S_mo_391235

theorem main : ∀ {G W R K : Type*} [Group G] [Group W] [MulAction W R] [Field K]
    (N : Subgroup G) (p : N →* W) (n : W → N) (hp : ∀ w, p (n w) = w)
    (x : R → K → G) (hx : ∀ b, Function.Injective (x b))
    (χ : R → p.ker →* Kˣ)
    (ht : ∀ (a : p.ker) b c, ((a : N) : G) * x b c * ((a : N) : G)⁻¹ =
      x b ((χ b a : K) * c))
    (s : W → R → K)
    (hs : ∀ w b, s w b = 1 ∨ s w b = -1)
    (hn : ∀ w b c, (n w : G) * x b c * (n w : G)⁻¹ = x (w • b) (s w b * c)),
    ∀ u v b,
      let d : p.ker := ⟨(n (u*v))⁻¹ * (n u * n v), by simp [hp]⟩
      s (u*v) b * (χ b d : K) = s u (v • b) * s v b ∧
      ((χ b d : K) = 1 ∨ (χ b d : K) = -1) := by sorry

end OMA.S_mo_391235
