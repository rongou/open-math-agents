import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1

/-!
# Separation of the crude remainder bound from the covolume comparison (ERH R2.H3 branch)

Splits the combined crude height-and-remainder bound `|h| + m * |rem| ≤ b^2 * x^99` in
`ERH.extended_riemann_hypothesis.R2.H3.R1.H2.R1.H1.R1.H3` into:

* `H1`: the unconditional elementary crude bound `m * |rem| ≤ b^2 * x^98` holding uniformly
  for every order `a ∈ [b, b^2]`, every set `T` of thick places, and every scale
  `u ∈ [10^6 log x, B / 10^6]`.
* `H2`: the geometric covolume comparison producing an order `a ∈ [b, b^2]` with main height
  `|h| ≤ b^2 * x^98` and the upper/lower covolume inequalities.

`main` combines the two halves via `|h| + m * |rem| ≤ 2 * (b^2 * x^98) ≤ b^2 * x^99` for `2 ≤ x`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

private lemma combine_crude_halves {A B c x : ℝ} (hx : 2 ≤ x) (hc : 0 ≤ c)
    (hA : A ≤ c * x ^ 98) (hB : B ≤ c * x ^ 98) : A + B ≤ c * x ^ 99 := by
  have hnonneg : 0 ≤ c * x ^ 98 := mul_nonneg hc (pow_nonneg (by linarith) _)
  have hmul : c * x ^ 99 = c * x ^ 98 * x := by ring
  rw [hmul]
  nlinarith

/-- Unconditional crude remainder estimate `m * |rem| ≤ b^2 * x^98` for every order `a ∈ [b, b^2]`. -/
def H1 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
    ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
      let m : ℕ := 2 ^ (e + 1)
      let s := (e + 1) * 22
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let B := x ^ ε
      let b := exp B
      (m : ℝ) ≤ 2 * √x → (s : ℝ) ≤ 32 * log x →
      ∀ (T : Finset (ZMod (M * A * 2 ^ s))ˣ) (u : ℝ), 1e6 * log x ≤ u → 1e6 * u ≤ B →
      ∀ a : ℕ, b ≤ a → (a : ℝ) ≤ b ^ 2 →
        let χ := quadraticChar (ZMod d)
        let κ := (logDeriv (DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
          eulerMascheroniConstant - 1
        let Q := M * A * 2 ^ s
        let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left
          (dvd_mul_right M A) (2 ^ s)) τ = 1
        let place (n : ℕ) : (ZMod Q)ˣ := if h : IsUnit (-(n : ZMod Q)) then h.unit else 1
        let W (σ : (ZMod Q)ˣ) := (a : ℝ) / (if σ ∈ T then x else exp u)
        let ask τ := ∑ n ∈ Icc 1 a, residueClass (1 : ZMod 1) n *
          (1 - (χ n : ℝ)) * ((a : ℝ) / n - W (place n * τ))⁺
        let avg := a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
        let rem := ∑ τ ∈ tops, (ask τ - avg)
        m * |rem| ≤ b ^ 2 * x ^ 98

/-- Geometric covolume comparison at an order `a ∈ [b, b^2]` with main height `|h| ≤ b^2 * x^98`. -/
def H2 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 → ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
      let m : ℕ := 2 ^ (e + 1)
      let s := (e + 1) * 22
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let B := x ^ ε
      let b := exp B
      (m : ℝ) ∈ Set.Icc (√x) (2 * √x) → (s : ℝ) ≤ 32 * log x →
      ∀ (p : 2 ^ (s + 1) ∣ M * A * 2 ^ s) (T : Finset (ZMod (M * A * 2 ^ s))ˣ),
      (∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1) →
      (∀ i j : ℕ, 0 < i → i < j → j ≤ 324 * s → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
        ZMod.unitsMap p (τ / σ) ^ j = ZMod.unitsMap p (ρ / σ) ^ i → ZMod.unitsMap p (τ / σ) = 1) →
      ∀ u : ℝ, 100 * log B ≤ log x → 1e6 * log x ≤ u → 1e6 * u ≤ B → 6 * log u ≤ log B →
      ∃ a : ℕ, b ≤ a ∧ (a : ℝ) ≤ b ^ 2 ∧
        let χ := quadraticChar (ZMod d)
        let κ := (logDeriv (DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
          eulerMascheroniConstant - 1
        let Q := M * A * 2 ^ s
        let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left
          (dvd_mul_right M A) (2 ^ s)) τ = 1
        let place (n : ℕ) : (ZMod Q)ˣ := if h : IsUnit (-(n : ZMod Q)) then h.unit else 1
        let W (σ : (ZMod Q)ˣ) := (a : ℝ) / (if σ ∈ T then x else exp u)
        let ask τ := ∑ n ∈ Icc 1 a, residueClass (1 : ZMod 1) n *
          (1 - (χ n : ℝ)) * ((a : ℝ) / n - W (place n * τ))⁺
        let avg := a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
        let rem := ∑ τ ∈ tops, (ask τ - avg)
        let budget := (M.totient : ℝ) * q * a * B ^ 3
        ∃ h V r δ : ℝ, r ∈ Set.Icc (1 - 4 / b ^ 2) 1 ∧ |h| ≤ b ^ 2 * x ^ 98 ∧
          δ ≤ 5 * log (1 + b ^ 2) * budget ∧ V ≤ r * (h - m * rem + B * budget) ∧
          h - 3 * (B * budget) ≤ V + 2 * δ

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro hcrude hgeom M d _ _ hM hd ε hε hsmall
  have hε0 : 0 < ε := by linarith
  filter_upwards [hcrude M d ε hε0 hsmall, hgeom M d hM hd ε hε hsmall,
    eventually_ge_atTop (2 : ℝ)] with x hxcrude hxgeom hx2
  intro e
  dsimp only at hxcrude hxgeom ⊢
  intro hm hs p T hT hsparse u hfirst hu hub hlog
  obtain ⟨a, hba, hab, h, V, r, δ, hr, hh, hδ, hV, hC⟩ :=
    hxgeom e hm hs p T hT hsparse u hfirst hu hub hlog
  have hrem := hxcrude e hm.2 hs T u hu hub a hba hab
  exact ⟨a, hba, h, V, r, δ, hr, combine_crude_halves hx2 (by positivity) hh hrem, hδ, hV, hC⟩

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
