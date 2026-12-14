import Mathlib.Tactic.AdaptationNote

namespace OMA.S_mo_501971

/-- Cleared-denominator weight term `a_j · p^{2 r_j} · q^{2 (R - r_j)}` representing
`q^{2R} · a_j · (p/q)^{2 r_j}` along the 1-parameter subgroup `λ(s) · e_j = s^{r_j} e_j` at
rational parameter `s = p / q`. -/
def wTerm {N : Nat} (r a : Fin N → Nat) (R p q : Nat) (j : Fin N) : Int :=
  (a j : Int) * (p : Int) ^ (2 * r j) * (q : Int) ^ (2 * (R - r j))

/-- Cleared-denominator Kempf-Ness norm squared `q^{2R} ‖λ(p/q) · p̂‖² = ∑_j wTerm_j`. -/
def knNormSq (N : Nat) (r a : Fin N → Nat) (R p q : Nat) : Int :=
  (List.finRange N).foldl (fun acc j => acc + wTerm r a R p q j) 0

/-- Numerator of the Fubini-Study moment map pairing
`⟨μ(λ(p/q) · p), ξ⟩ = knMomentNum / knNormSq = (1/2) s (d/ds) log ‖λ(s) · p̂‖²`. -/
def knMomentNum (N : Nat) (r a : Fin N → Nat) (R p q : Nat) : Int :=
  (List.finRange N).foldl (fun acc j => acc + (r j : Int) * wTerm r a R p q j) 0

/-- Numerator of the second weight moment `∑_j r_j² wTerm_j`, governing the convexity
`(1/2) m''(t) = (knSecondNum · knNormSq - knMomentNum²) / knNormSq²` of the Kempf-Ness
functional. -/
def knSecondNum (N : Nat) (r a : Fin N → Nat) (R p q : Nat) : Int :=
  (List.finRange N).foldl (fun acc j => acc + (r j : Int) * (r j : Int) * wTerm r a R p q j) 0

/-- Volume-cleared Futaki integral `vol · ∫_M H (S(ω) - Ŝ) ω^n = ∫_M H (vol · S - ∫ S) ω^n`. -/
def futakiNum {M : Type} (I : (M → Int) → Int) (vol : Int) (S H : M → Int) : Int :=
  I (fun x => H x * (vol * S x - I S))

/-- Factorial `n!` scaling between the Donaldson-Futaki invariant `ℱ(Z)` (with `ω^n`) and
the `S¹`-Hamiltonian Futaki invariant `F(v)` (with `ω^n / n!`). -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/--
Futaki invariant as weight and Kempf-Ness moment-map asymptotics (MO 501971):

1. **Kempf-Ness positivity, convexity, and fixed-point criterion (Q1)**: For `0 < p, q`,
   `r_j ≤ R`, and some active coordinate `a_j > 0`, `knNormSq > 0`, the variance numerator
   `knSecondNum · knNormSq - knMomentNum² ≥ 0` (convexity of the Kempf-Ness functional), and
   equality holds iff all active coordinates share the same weight (projective fixed point).
2. **Geodesic monotonicity of the moment map (Q1)**: For `0 < s₁ = p₁/q₁ ≤ p₂/q₂ = s₂`,
   `⟨μ(λ(s₁) · p), ξ⟩ ≤ ⟨μ(λ(s₂) · p), ξ⟩`.
3. **Fixed-point GIT weight identity and `s → 0⁺` limit (Q1)**: At a fixed point of weight `r₀`,
   `⟨μ(λ(s) · p), ξ⟩ = r₀` identically (so `-⟨μ, ξ⟩ = -r₀` is the GIT weight); in general, if
   `rMin` is the minimum active weight (the weight of `q = lim_{s → 0} λ(s) · p`), then
   `⟨μ(λ(s) · p), ξ⟩ ≥ rMin` for all `s > 0`, and for every rational `ε = e₁/e₂ > 0` there exists
   `D > 0` such that `0 < p/q < 1/D` implies `⟨μ(λ(p/q) · p), ξ⟩ - rMin < e₁/e₂`.
4. **Equivalence of Futaki invariant definitions (Q2)**: The mean-zero scalar curvature
   `vol · S - I S` has vanishing integral, making `futakiNum` invariant under adding constants to
   potentials; for an `S¹`-action with Hamiltonian `H` and holomorphy potential
   `f = i·H + (cRe + i·cIm)`, `(ℱ_Re(Z), ℱ_Im(Z)) = (0, n! · F(v))` (where `n! · F(v) = futakiNum`),
   and `futakiNum` vanishes identically for constant scalar curvature (cscK) metrics.
-/
theorem main :
    (∀ (N R : Nat) (r a : Fin N → Nat),
      (∀ j, r j ≤ R) → (∃ j, 0 < a j) →
      (∀ p q : Nat, 0 < p → 0 < q →
        0 < knNormSq N r a R p q ∧
        knMomentNum N r a R p q * knMomentNum N r a R p q ≤
          knSecondNum N r a R p q * knNormSq N r a R p q ∧
        (knMomentNum N r a R p q * knMomentNum N r a R p q =
          knSecondNum N r a R p q * knNormSq N r a R p q ↔
          ∀ j k : Fin N, 0 < a j → 0 < a k → r j = r k)) ∧
      (∀ p₁ q₁ p₂ q₂ : Nat, 0 < p₁ → 0 < q₁ → 0 < p₂ → 0 < q₂ → p₁ * q₂ ≤ p₂ * q₁ →
        knMomentNum N r a R p₁ q₁ * knNormSq N r a R p₂ q₂ ≤
          knMomentNum N r a R p₂ q₂ * knNormSq N r a R p₁ q₁) ∧
      (∀ r₀ : Nat, (∀ j, 0 < a j → r j = r₀) →
        ∀ p q : Nat, 0 < p → 0 < q →
          knMomentNum N r a R p q = (r₀ : Int) * knNormSq N r a R p q ∧
          -knMomentNum N r a R p q = -(r₀ : Int) * knNormSq N r a R p q) ∧
      (∀ rMin : Nat, (∀ j, 0 < a j → rMin ≤ r j) → (∃ j, 0 < a j ∧ r j = rMin) →
        (∀ p q : Nat, 0 < p → 0 < q →
          (rMin : Int) * knNormSq N r a R p q ≤ knMomentNum N r a R p q) ∧
        (∀ e₁ e₂ : Nat, 0 < e₁ → 0 < e₂ →
          ∃ D : Nat, 0 < D ∧
            ∀ p q : Nat, 0 < p → 0 < q → p * D < q →
              (e₂ : Int) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) <
                (e₁ : Int) * knNormSq N r a R p q))) ∧
    (∀ (M : Type) (n : Nat) (I : (M → Int) → Int) (vol : Int) (S H : M → Int),
      (∀ u v : M → Int, I (fun x => u x + v x) = I u + I v) →
      (∀ c : Int, ∀ u : M → Int, I (fun x => c * u x) = c * I u) →
      I (fun _ => 1) = vol →
      0 < factNat n ∧
      I (fun x => vol * S x - I S) = 0 ∧
      (∀ c : Int, futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H) ∧
      (∀ cRe cIm Fval : Int, (factNat n : Int) * Fval = futakiNum I vol S H →
        (futakiNum I vol S (fun _ => cRe), futakiNum I vol S (fun x => H x + cIm)) =
          (0, (factNat n : Int) * Fval)) ∧
      (∀ s₀ : Int, (∀ x, S x = s₀) → futakiNum I vol S H = 0)) := by
  sorry

end OMA.S_mo_501971
