import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_155087

/-- An element of `SL_2(ℤ)` represented by its four integer entries with `ad - bc = 1`. -/
structure SL2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_eq : a * d - b * c = 1

/-- Identity element of `SL_2(ℤ)`. -/
def SL2Z.one : SL2Z where
  a := 1
  b := 0
  c := 0
  d := 1
  det_eq := by decide

/-- Matrix multiplication in `SL_2(ℤ)`. -/
def SL2Z.mul (g h : SL2Z) : SL2Z where
  a := g.a * h.a + g.b * h.c
  b := g.a * h.b + g.b * h.d
  c := g.c * h.a + g.d * h.c
  d := g.c * h.b + g.d * h.d
  det_eq := by
    calc (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
          (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c)
        = (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by ring
      _ = 1 * 1 := by rw [g.det_eq, h.det_eq]
      _ = 1 := by ring

/-- Matrix inverse in `SL_2(ℤ)`. -/
def SL2Z.inv (g : SL2Z) : SL2Z where
  a := g.d
  b := -g.b
  c := -g.c
  d := g.a
  det_eq := by
    calc g.d * g.a - -g.b * -g.c = g.a * g.d - g.b * g.c := by ring
      _ = 1 := g.det_eq

/-- Membership in the Hecke congruence subgroup `Γ_0(M) = {g ∈ SL_2(ℤ) | M ∣ c}`. -/
def InGamma0 (M : ℕ) (g : SL2Z) : Prop :=
  (M : ℤ) ∣ g.c

/-- Canonical left coset representative `L_x = [[1, 0], [-p x, 1]] ∈ Γ_0(p)`
    for `Γ_0(p) / Γ_0(p^2)` indexed by `x : ZMod p`. -/
def leftCosetRep (p : ℕ) (x : ZMod p) : SL2Z where
  a := 1
  b := 0
  c := -(p : ℤ) * (x.val : ℤ)
  d := 1
  det_eq := by ring

/-- The 1-dimensional affine general linear group `AGL_1(ℤ/pℤ) = (ℤ/pℤ) ⋊ (ℤ/pℤ)ˣ`. -/
structure AGL1 (p : ℕ) where
  scale : (ZMod p)ˣ
  shift : ZMod p

/-- Identity element of `AGL_1(ℤ/pℤ)`. -/
def AGL1.one (p : ℕ) : AGL1 p where
  scale := 1
  shift := 0

/-- Group multiplication in `AGL_1(ℤ/pℤ)` corresponding to composition
    `(a₁ x + b₁) ∘ (a₂ x + b₂) = (a₁ a₂) x + (a₁ b₂ + b₁)`. -/
def AGL1.mul {p : ℕ} (g h : AGL1 p) : AGL1 p where
  scale := g.scale * h.scale
  shift := (g.scale : ZMod p) * h.shift + g.shift

/-- Group inverse in `AGL_1(ℤ/pℤ)`. -/
def AGL1.inv {p : ℕ} (g : AGL1 p) : AGL1 p where
  scale := g.scale⁻¹
  shift := -((g.scale⁻¹ : (ZMod p)ˣ) : ZMod p) * g.shift

/-- Group commutator `[g, h] = g h g⁻¹ h⁻¹` in `AGL_1(ℤ/pℤ)`. -/
def AGL1.comm {p : ℕ} (g h : AGL1 p) : AGL1 p :=
  AGL1.mul (AGL1.mul g h) (AGL1.mul (AGL1.inv g) (AGL1.inv h))

/-- Affine action of `AGL_1(ℤ/pℤ)` on `ZMod p`. -/
def AGL1.act {p : ℕ} (g : AGL1 p) (x : ZMod p) : ZMod p :=
  (g.scale : ZMod p) * x + g.shift

/-- An element of `SL_2(ℤ/5ℤ)` represented by its four `ZMod 5` entries with `ad - bc = 1`. -/
structure SL2F5 where
  a : ZMod 5
  b : ZMod 5
  c : ZMod 5
  d : ZMod 5
  det_eq : a * d - b * c = 1

/-- Identity element of `SL_2(ℤ/5ℤ)`. -/
def SL2F5.one : SL2F5 where
  a := 1
  b := 0
  c := 0
  d := 1
  det_eq := by decide

/-- Matrix multiplication in `SL_2(ℤ/5ℤ)`. -/
def SL2F5.mul (g h : SL2F5) : SL2F5 where
  a := g.a * h.a + g.b * h.c
  b := g.a * h.b + g.b * h.d
  c := g.c * h.a + g.d * h.c
  d := g.c * h.b + g.d * h.d
  det_eq := by
    calc (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
          (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c)
        = (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by ring
      _ = 1 * 1 := by rw [g.det_eq, h.det_eq]
      _ = 1 := by ring

/-- Matrix inverse in `SL_2(ℤ/5ℤ)`. -/
def SL2F5.inv (g : SL2F5) : SL2F5 where
  a := g.d
  b := -g.b
  c := -g.c
  d := g.a
  det_eq := by
    calc g.d * g.a - -g.b * -g.c = g.a * g.d - g.b * g.c := by ring
      _ = 1 := g.det_eq

/-- Group commutator `[g, h] = g h g⁻¹ h⁻¹` in `SL_2(ℤ/5ℤ)`. -/
def SL2F5.comm (g h : SL2F5) : SL2F5 :=
  SL2F5.mul (SL2F5.mul g h) (SL2F5.mul (SL2F5.inv g) (SL2F5.inv h))

/-- Exact arithmetic genus of the modular curve `X_0(p)` for a prime `p`. -/
def genusX0Prime (p : ℕ) : ℕ :=
  if p ≤ 3 then 0
  else if p % 12 = 1 then (p - 13) / 12
  else if p % 12 = 5 then (p - 5) / 12
  else if p % 12 = 7 then (p - 7) / 12
  else (p + 1) / 12

/-- Complete group-theoretic and arithmetic resolution of why eta-quotient modular equations
    between `X_0(p^2)` and `X_0(p)` have solvable Galois groups for every prime `p`
    (including `p = 7`, `p = 13`, and all `p > 13`), in contrast to level-5 modular equations
    of `X_0(5) → X(1)`:
    1. Exact index-`p` coset decomposition `Γ_0(p) = ⨆_{x ∈ ZMod p} L_x Γ_0(p^2)` for every
       prime `p`.
    2. Exact monodromy/Galois homomorphism `Φ : Γ_0(p) → AGL_1(ℤ/pℤ)` realizing the
       permutation action on `Γ_0(p) / Γ_0(p^2)` with kernel equal to the normal core
       `Core_{Γ_0(p)}(Γ_0(p^2))`, embedding the Galois closure group into `AGL_1(ℤ/pℤ)`.
    3. Universal metabelian solvability of `AGL_1(ℤ/pℤ)` (every commutator is a pure
       translation, every double commutator is trivial) and exact order `p (p - 1)`
       (`42` for `p = 7`, `156` for `p = 13`) for every prime `p`.
    4. Contrast with level 5: `SL_2(ℤ/5ℤ)` is non-trivial and perfect (every subgroup
       closed under multiplication and containing all commutators is all of `SL_2(ℤ/5ℤ)`),
       so `PSL_2(ℤ/5ℤ)` is non-solvable.
    5. Genus-zero characterization: for prime `p`, `genusX0Prime p = 0 ↔ p ∈ {2, 3, 5, 7, 13}`,
       explaining why `p = 3, 5, 7, 13` admit single-parameter rational Hauptmoduln while
       `p > 13` still yield solvable degree-`p` extensions over `X_0(p)`. -/
theorem main :
    -- Part 1: Exact index-p left coset decomposition of Γ_0(p^2) in Γ_0(p)
    (∀ (p : ℕ), Nat.Prime p →
      (∀ x : ZMod p, InGamma0 p (leftCosetRep p x)) ∧
      (∀ g : SL2Z, InGamma0 p g →
        ∃! x : ZMod p, InGamma0 (p * p) (SL2Z.mul (SL2Z.inv (leftCosetRep p x)) g))) ∧
    -- Part 2: Exact monodromy/Galois homomorphism Φ : Γ_0(p) → AGL_1(ℤ/pℤ)
    (∀ (p : ℕ), Nat.Prime p →
      ∃ Φ : SL2Z → AGL1 p,
        Φ SL2Z.one = AGL1.one p ∧
        (∀ g₁ g₂ : SL2Z, InGamma0 p g₁ → InGamma0 p g₂ →
          Φ (SL2Z.mul g₁ g₂) = AGL1.mul (Φ g₁) (Φ g₂)) ∧
        (∀ g : SL2Z, InGamma0 p g → ∀ x : ZMod p,
          InGamma0 (p * p)
            (SL2Z.mul (SL2Z.inv (leftCosetRep p (AGL1.act (Φ g) x)))
              (SL2Z.mul g (leftCosetRep p x)))) ∧
        (∀ g : SL2Z, InGamma0 p g →
          (Φ g = AGL1.one p ↔
            ∀ h : SL2Z, InGamma0 p h →
              InGamma0 (p * p) (SL2Z.mul (SL2Z.inv h) (SL2Z.mul g h))))) ∧
    -- Part 3: Universal metabelian solvability & exact order p(p-1) of AGL_1(ℤ/pℤ)
    (∀ (p : ℕ), Nat.Prime p →
      (∀ g h : AGL1 p, (AGL1.comm g h).scale = 1) ∧
      (∀ g₁ h₁ g₂ h₂ : AGL1 p,
        AGL1.comm (AGL1.comm g₁ h₁) (AGL1.comm g₂ h₂) = AGL1.one p) ∧
      (∃ e : AGL1 p ≃ Fin (p * (p - 1)), Function.Bijective e)) ∧
    -- Part 4: Non-solvability (perfectness) of SL_2(ℤ/5ℤ)
    ((∃ g : SL2F5, g ≠ SL2F5.one) ∧
      ∀ (H : SL2F5 → Prop),
        (∀ g h : SL2F5, H (SL2F5.comm g h)) →
        (∀ g h : SL2F5, H g → H h → H (SL2F5.mul g h)) →
        ∀ g : SL2F5, H g) ∧
    -- Part 5: Genus-zero characterization of X_0(p) for primes p
    (∀ (p : ℕ), Nat.Prime p →
      (genusX0Prime p = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13)) := by
  sorry

end OMA.S_mo_155087
