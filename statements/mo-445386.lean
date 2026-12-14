import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Discriminant of the $\ell$-division field of a semistable elliptic curve

This file formalizes the explicit relationship and sharp polynomial upper bound
relating the prime-to-$\ell$ part $\Delta$ of the absolute discriminant $|\Delta_L|$
of the $\ell$-division field $L = \mathbb{Q}(E[\ell])$ of a semistable elliptic curve
$E/\mathbb{Q}$ to the prime-to-$\ell$ part of $|\Delta_E|$ and the Artin conductor
$N_{\bar{\rho}}$ of the mod-$\ell$ Galois representation
$\bar{\rho} : \mathrm{Gal}(L/\mathbb{Q}) \hookrightarrow \mathrm{GL}_2(\mathbb{F}_\ell)$.

The statement establishes three coupled results:
1. **Dedekind's exact tame discriminant valuation formula for Galois number fields**:
   for any Galois number field $L/\mathbb{Q}$ and any rational prime $p$ with tame
   ramification index $e_p$ ($p \nmid e_p$),
   $e_p \cdot v_p(|\Delta_L|) = (e_p - 1) [L : \mathbb{Q}]$ and $e_p \mid [L : \mathbb{Q}]$.
2. **Exact group-theoretic structure of $\mathrm{GL}_2(\mathbb{F}_\ell)$**:
   for any prime $\ell$, $|\mathrm{GL}_2(\mathbb{F}_\ell)| = \ell (\ell - 1)^2 (\ell + 1)$,
   and any subgroup $G \le \mathrm{GL}_2(\mathbb{F}_\ell)$ containing a conjugate of the
   unipotent transvection $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ has order
   divisible by $\ell$ with $(|G| / \ell)(\ell - 1) \mid (\ell - 1)^3 (\ell + 1)$.
3. **Exact prime-to-$\ell$ discriminant formula and sharp polynomial bound**:
   for $L/\mathbb{Q}$ Galois with an injective representation
   $\rho : \mathrm{Gal}(L/\mathbb{Q}) \hookrightarrow \mathrm{GL}_2(\mathbb{F}_\ell)$
   satisfying the semistable Tate uniformization ramification law at every prime $p \neq \ell$,
   $\Delta^\ell = N_{\bar{\rho}}^{(\ell - 1)[L : \mathbb{Q}]}$,
   $\Delta \mid (\mathrm{rad}(\Delta_{E,(\ell)}))^{(\ell - 1)^3(\ell + 1)}$,
   $\Delta \le \Delta_{E,(\ell)}^{(\ell - 1)^3(\ell + 1)} \le X^{(\ell - 1)^3(\ell + 1)}$
   whenever $|\Delta_E| \le X$, with exact equality
   $\Delta = N_{\bar{\rho}}^{(\ell - 1)^3(\ell + 1)}$ when $\rho$ is surjective.
-/

namespace OMA.S_mo_445386

/-- The prime-to-`ℓ` part of a natural number `n`: the product of `p ^ v_p(n)` over all
prime divisors `p ≠ ℓ` of `n`. -/
noncomputable def primeToPart (n ℓ : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.erase ℓ, p ^ (n.factorization p)

/-- The prime-to-`ℓ` Artin conductor (Serre level) of the mod-`ℓ` Galois representation
attached to a semistable elliptic curve of minimal discriminant `Δ_E`: the squarefree
product of primes `p ≠ ℓ` dividing `Δ_E` with `ℓ ∤ v_p(Δ_E)`. -/
noncomputable def semistableArtinConductor (Δ_E : ℤ) (ℓ : ℕ) : ℕ :=
  ∏ p ∈ Δ_E.natAbs.primeFactors.filter (fun p => p ≠ ℓ ∧ ¬ ℓ ∣ Δ_E.natAbs.factorization p), p

/-- The radical (squarefree kernel) of a natural number `n`. -/
noncomputable def radical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

theorem main :
    -- Part 1: Dedekind's exact tame discriminant valuation formula for Galois number fields
    (∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (p : ℕ),
      p.Prime →
      ¬ p ∣ (Ideal.span {(p : ℤ)}).ramificationIdxIn (NumberField.RingOfIntegers L) →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (NumberField.RingOfIntegers L) ∣
        Module.finrank ℚ L ∧
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (NumberField.RingOfIntegers L) *
          (NumberField.discr L).natAbs.factorization p =
        ((Ideal.span {(p : ℤ)}).ramificationIdxIn (NumberField.RingOfIntegers L) - 1) *
          Module.finrank ℚ L) ∧
    -- Part 2: Exact order of GL_2(F_ℓ) and unipotent inertia subgroup divisibility
    (∀ (ℓ : ℕ) [Fact ℓ.Prime],
      Nat.card (GL (Fin 2) (ZMod ℓ)) = ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) ∧
      ∃ u : GL (Fin 2) (ZMod ℓ),
        orderOf u = ℓ ∧
        ∀ (G : Subgroup (GL (Fin 2) (ZMod ℓ))) (g : GL (Fin 2) (ZMod ℓ)),
          g * u * g⁻¹ ∈ G →
          ℓ ∣ Nat.card G ∧ (Nat.card G / ℓ) * (ℓ - 1) ∣ (ℓ - 1) ^ 3 * (ℓ + 1)) ∧
    -- Part 3: Exact prime-to-ℓ discriminant formula and sharp polynomial upper bound
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
      (ρ : (L ≃ₐ[ℚ] L) →* GL (Fin 2) (ZMod ℓ)),
      Function.Injective ρ →
      ∀ (Δ_E : ℤ), Δ_E ≠ 0 →
      (∀ p : ℕ, p.Prime → p ≠ ℓ →
        (Ideal.span {(p : ℤ)}).ramificationIdxIn (NumberField.RingOfIntegers L) =
          if p ∣ Δ_E.natAbs ∧ ¬ ℓ ∣ Δ_E.natAbs.factorization p then ℓ else 1) →
      let Δ := primeToPart (NumberField.discr L).natAbs ℓ
      let N_ρ := semistableArtinConductor Δ_E ℓ
      let Δ_E_primeTo := primeToPart Δ_E.natAbs ℓ
      let d := Module.finrank ℚ L
      d ∣ ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) ∧
      (N_ρ ≠ 1 → ℓ ∣ d) ∧
      Δ ^ ℓ = N_ρ ^ ((ℓ - 1) * d) ∧
      Δ ∣ (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∧
      (∀ X : ℕ, Δ_E.natAbs ≤ X →
        Δ ≤ (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∧
        (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ≤
          Δ_E_primeTo ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∧
        Δ_E_primeTo ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ≤ X ^ ((ℓ - 1) ^ 3 * (ℓ + 1))) ∧
      (Function.Surjective ρ →
        d = ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) ∧
        Δ = N_ρ ^ ((ℓ - 1) ^ 3 * (ℓ + 1)))) := by
  sorry

end OMA.S_mo_445386
