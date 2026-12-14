import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_mo_139686

/--
MathOverflow 139686: Negative self-intersection and section of the conormal sheaf
for a singular complex curve `C` in a smooth complex surface `M`.

Even when `C` is singular, because `M` is smooth `C` is a Cartier divisor (locally
cut out by a single nonzero equation `F = 0` in the local domain `R = O_{M,p}`):
1. (Conormal sheaf is locally free of rank 1) For any commutative domain `R` and
   nonzero `F : R`, letting `I = Ideal.span {F}`, the conormal module
   `I ⧸ (I ^ 2).comap I.subtype` is annihilated by `I` and is `R`-linearly
   isomorphic to `R ⧸ I` (free of rank 1 over `R ⧸ I`, with no smoothness
   assumption on `R ⧸ I`).
2. (Cocycle gluing of `g_j = f / F_j^k` in `O_M(-kC)|_C`) If on an overlap
   `F_i = u * F_j` and `f = F_i ^ k * g_i = F_j ^ k * g_j` in a domain `R` with
   `F_j ≠ 0`, then `g_j = u ^ k * g_i`, so `{g_j}` transforms by the transition
   cocycle `u^k` of `O_M(-kC)|_C`.
3. (Negative self-intersection) For any `k ≥ 1` and self-intersection `c : ℤ`, if
   `deg(O_M(-kC)|_C) = -k * c > 0` (from the nonzero global section `{g_j}` having
   a nonempty zero locus on `C`), then `c < 0`.

Credit: @yhay81
-/
theorem main :
    (∀ (R : Type*) [CommRing R] [IsDomain R] (F : R), F ≠ 0 →
      let I : Ideal R := Ideal.span {F}
      (∀ a ∈ I, ∀ x : I ⧸ Submodule.comap I.subtype (I ^ 2), a • x = 0) ∧
      Nonempty ((R ⧸ I) ≃ₗ[R] (I ⧸ Submodule.comap I.subtype (I ^ 2)))) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (f F_i F_j u g_i g_j : R) (k : ℕ),
      F_j ≠ 0 → F_i = u * F_j → f = F_i ^ k * g_i → f = F_j ^ k * g_j →
      g_j = u ^ k * g_i) ∧
    (∀ (k : ℕ) (c : ℤ), 1 ≤ k → 0 < -(k : ℤ) * c → c < 0) := by
  sorry

end OMA.S_mo_139686
