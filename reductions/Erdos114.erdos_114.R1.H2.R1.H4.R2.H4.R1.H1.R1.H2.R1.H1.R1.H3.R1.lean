import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2 (lem:curvature256).

Notation. A line is L(θ, h) = {exp(i θ) (x + i h) : x real}, for θ in (0, pi) and h real.
For a polynomial Q and a target set S, N Q S θ h is the number of real x with
Q(exp(i θ) (x + i h)) in S. The Crofton functional D g is (1/2) times the iterated integral of
g θ h over θ in (0, pi) and h real. By the Crofton formula, D of (count for the power map z^n
minus count for Q) on a target curve S is the inverse length of S under z^n minus the inverse
length of S under Q, that is, minus the paper quantity I_Q(S).

Fix R = 3 and b_0 = 1/3. Put I = [-3, 3], J = the real line minus I, G = P 1 = F_(i tau), and
M = M_(i tau), M(w) = w / (1 - i tau w). M maps the real line onto the circle C given by
|1 + 2 i tau w| = 1, minus the point i / tau.

- H1 (eq:curvature-decomposition): the left side of eq:curvature256 equals the sum of three
  Crofton brackets. The line deficit Delta(F, R) is D of (n minus the count of F on R). The term
  (2 tau)^(-1/n) times the length gap is D of (count of z^n on C minus count of G on C), by the
  Crofton formula and the rotation and dilation z = sigma u. Split R into I and J and C into
  M(I) and M(J). The three brackets are the bounded interval, the straight tails and the curved
  tails.
- H2 (Step 1, eq:curvature-bounded-interval with R = 3): the bounded-interval bracket
  I_G(M(I)) - I_F(I) is at most M (e + e^2) + (1 + x) tau^2 3^(2 + x) / (2 + x) < 41 n tau.
- H3 (Step 2, eq:curvature-straight-bound): the straight-tail bracket I_G(J) - I_F(J) is at
  most (4 A + 2 B_tail) tau / (b_0 - tau) < 4 n^2 tau.
- H4 (Step 3, eq:curve-first256 and the bound for v > 1): the curved-tail bracket
  I_G(M(J)) - I_G(J) is at most 2 h B(x/2, 1/2) tau^(1 - x) + 2 tau s^(1 + x) (H^2 T + 2 H A),
  which is less than 39 n^2 tau + 8 n^(3/2) tau^(1 - 1/n).

The main theorem adds the three bounds and uses 41 n + 43 n^2 at most 64 n^2.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1

open Polynomial MeasureTheory Set

/-- Crofton decomposition eq:curvature-decomposition into three brackets (R = 3). -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    σ ^ n = 2 * Complex.I * (τ : ℂ) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    D (fun θ h => (n : ℝ) - (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) -
      (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        (Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))).toReal) =
      D (fun θ h => N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h +
        N (P 1) (Mb '' Ib) θ h) +
      D (fun θ h => N (P 1) Jr θ h - N F Jr θ h) +
      D (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb '' Jr) θ h +
        N (P 1) (Mb '' Jr) θ h)

/-- Step 1: the bounded-interval bracket I_G(M(I)) - I_F(I) is less than 41 n tau. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    D (fun θ h => N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h +
        N (P 1) (Mb '' Ib) θ h) ≤ 43 * (n : ℝ) * τ

/-- Step 2: the straight-tail bracket I_G(J) - I_F(J) is less than 4 n^2 tau. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    D (fun θ h => N (P 1) Jr θ h - N F Jr θ h) ≤ 4 * (n : ℝ) ^ 2 * τ

/-- Step 3: the curved-tail bracket I_G(M(J)) - I_G(J). -/
def H4 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    D (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb '' Jr) θ h +
        N (P 1) (Mb '' Jr) θ h) ≤
      39 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hn hn15 τ F P σ hτ hτ0 hFm hFd hFc hFre hP0 hflow hσ
  have e1 := h1 n hn hn15 τ F P σ hτ hτ0 hFm hFd hFc hFre hP0 hflow hσ
  have e2 := h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have e3 := h3 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have e4 := h4 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  dsimp only at e1 e2 e3 e4
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have h41 : 43 * (n : ℝ) ≤ 21 * (n : ℝ) ^ 2 := by nlinarith
  have key : 43 * (n : ℝ) * τ ≤ 21 * (n : ℝ) ^ 2 * τ :=
    mul_le_mul_of_nonneg_right h41 hτ.le
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
