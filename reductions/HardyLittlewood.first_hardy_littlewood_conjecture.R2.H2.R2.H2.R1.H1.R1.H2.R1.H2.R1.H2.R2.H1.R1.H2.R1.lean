import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1: Type II x Type I (Type Ia vs Type Ib) Split

This reduction splits the Type I weight `T1` in the physical-minus-major-arc Type II x Type I
cancellation hypothesis `R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2` pointwise as
`T1 = T1a + T1b`, where:
- `T1a` carries the small-`x` term, the Type Ia (`log`) divisor sum, and the balanced `- 1`.
- `T1b` carries the negated Type Ib (`Λ`) double divisor sum.

By linearity of both the physical correlation sum and the major-arc sum (via `map_add` on
`starRingEnd ℂ`), `parent.H2` splits cleanly into:
- `H1`: Physical-minus-major-arc Type II x (Type Ia + small-`n` - 1) cancellation.
- `H2`: Physical-minus-major-arc Type II x Type Ib cancellation.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Classical Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Physical-minus-major-arc (`Q = ⌊N^(1/8)⌋ + 1`) Type II x (Type Ia + small-`n` - 1) cancellation
with cutoff `U = ⌊N^(1/4)⌋ + 1`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      let T2 : ℕ → ℝ := fun x =>
        -((W.totient : ℝ) / (W : ℝ)) *
          (if x ≤ U then 0 else
            ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
      let T1a : ℕ → ℝ := fun x =>
        (W.totient : ℝ) / (W : ℝ) *
          (if x ≤ U then Λ x else
            ∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) - 1
      let e : ℕ → ℕ → ℂ := fun ξ n =>
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / (N : ℂ)) * (∑ n ∈ S, ((T2 (n + m i₁) * T1a (n + m i₂) : ℝ) : ℂ)) -
        ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
          ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor,
            (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
            starRingEnd ℂ (∑ n ∈ S, (T1a (n + m i₂) : ℂ) * e ξ n)‖ < ε

/-- Physical-minus-major-arc (`Q = ⌊N^(1/8)⌋ + 1`) Type II x Type Ib cancellation with cutoff
`U = ⌊N^(1/4)⌋ + 1`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      let T2 : ℕ → ℝ := fun x =>
        -((W.totient : ℝ) / (W : ℝ)) *
          (if x ≤ U then 0 else
            ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
      let T1b : ℕ → ℝ := fun x =>
        -((W.totient : ℝ) / (W : ℝ)) *
          (if x ≤ U then 0 else
            ∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
      let e : ℕ → ℕ → ℂ := fun ξ n =>
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / (N : ℂ)) * (∑ n ∈ S, ((T2 (n + m i₁) * T1b (n + m i₂) : ℝ) : ℂ)) -
        ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
          ∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor,
            (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
            starRingEnd ℂ (∑ n ∈ S, (T1b (n + m i₂) : ℂ) * e ξ n)‖ < ε

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  let U := Nat.sqrt (Nat.sqrt N) + 1
  let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
  let isMajor : ℕ → Prop := fun ξ =>
    ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
      Nat.Coprime a q ∧
      |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
  let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  let T2 : ℕ → ℝ := fun x =>
    -((W.totient : ℝ) / (W : ℝ)) *
      (if x ≤ U then 0 else
        ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
  let T1 : ℕ → ℝ := fun x =>
    (W.totient : ℝ) / (W : ℝ) *
      (if x ≤ U then Λ x else
        (∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) -
        (∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) - 1
  let T1a : ℕ → ℝ := fun x =>
    (W.totient : ℝ) / (W : ℝ) *
      (if x ≤ U then Λ x else
        ∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) - 1
  let T1b : ℕ → ℝ := fun x =>
    -((W.totient : ℝ) / (W : ℝ)) *
      (if x ≤ U then 0 else
        ∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
  let e : ℕ → ℕ → ℂ := fun ξ n =>
    Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  let M := (Finset.Ico 1 (N + 1)).filter isMajor
  let c1 : ℂ := (W : ℂ) / (N : ℂ)
  let c2 : ℂ := (W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))
  have hT1 : ∀ x : ℕ, T1 x = T1a x + T1b x := by
    intro x
    dsimp only [T1, T1a, T1b]
    split_ifs <;> ring
  have hphys :
      c1 * (∑ n ∈ S, ((T2 (n + m i₁) * T1 (n + m i₂) : ℝ) : ℂ)) =
        c1 * (∑ n ∈ S, ((T2 (n + m i₁) * T1a (n + m i₂) : ℝ) : ℂ)) +
        c1 * (∑ n ∈ S, ((T2 (n + m i₁) * T1b (n + m i₂) : ℝ) : ℂ)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hT1 (n + m i₂), mul_add]
    push_cast
    rfl
  have hmaj :
      c2 * (∑ ξ ∈ M,
          (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ) * e ξ n)) =
        c2 * (∑ ξ ∈ M,
          (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ (∑ n ∈ S, (T1a (n + m i₂) : ℂ) * e ξ n)) +
        c2 * (∑ ξ ∈ M,
          (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ (∑ n ∈ S, (T1b (n + m i₂) : ℂ) * e ξ n)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hsum :
        ∑ n ∈ S, (T1 (n + m i₂) : ℂ) * e ξ n =
          (∑ n ∈ S, (T1a (n + m i₂) : ℂ) * e ξ n) +
          (∑ n ∈ S, (T1b (n + m i₂) : ℂ) * e ξ n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hT1 (n + m i₂)]
      push_cast
      ring
    rw [hsum, map_add, mul_add]
  have hdecomp :
      c1 * (∑ n ∈ S, ((T2 (n + m i₁) * T1 (n + m i₂) : ℝ) : ℂ)) -
        c2 * (∑ ξ ∈ M,
          (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ) * e ξ n)) =
        (c1 * (∑ n ∈ S, ((T2 (n + m i₁) * T1a (n + m i₂) : ℝ) : ℂ)) -
          c2 * (∑ ξ ∈ M,
            (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
            starRingEnd ℂ (∑ n ∈ S, (T1a (n + m i₂) : ℂ) * e ξ n))) +
        (c1 * (∑ n ∈ S, ((T2 (n + m i₁) * T1b (n + m i₂) : ℝ) : ℂ)) -
          c2 * (∑ ξ ∈ M,
            (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
            starRingEnd ℂ (∑ n ∈ S, (T1b (n + m i₂) : ℂ) * e ξ n))) := by
    rw [hphys, hmaj]
    ring
  have hbound :
      ‖c1 * (∑ n ∈ S, ((T2 (n + m i₁) * T1 (n + m i₂) : ℝ) : ℂ)) -
        c2 * (∑ ξ ∈ M,
          (∑ n ∈ S, (T2 (n + m i₁) : ℂ) * e ξ n) *
          starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ) * e ξ n))‖ < ε := by
    rw [hdecomp]
    refine (norm_add_le _ _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
    · dsimp only [c1, c2, M, e, S, T1a, T2, isMajor, Q, U]
      convert h1N
    · dsimp only [c1, c2, M, e, S, T1b, T2, isMajor, Q, U]
      convert h2N
  dsimp only [c1, c2, M, e, S, T1, T2, isMajor, Q, U] at hbound
  convert hbound

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1
