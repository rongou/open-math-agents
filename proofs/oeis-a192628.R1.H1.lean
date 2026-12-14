import OMAReductions.R_oeis_a192628_R1
import Mathlib

/-!
This proof additionally closes the Cooper-Riasanovsky structural classification,
H1 of A192628. The full density conjecture and H2/H3 are not resolved here.
Reuses our A192718 H1 vanishing proof and the credited foundations below.
Parent reduction: @tarnhold PR160458; statement: Sudharsan Rajendiran PR75059.

Coefficients at 16m+15 vanish in the reciprocal divisor-sum series over ZMod 2.
This formalizes Corollary 28 of Joshua Cooper and Eric Riasanovsky,
On the Reciprocal of the Binary Generating Function for the Sum of Divisors,
Journal of Integer Sequences 16 (2013), Article 13.1.8.
https://www.maths.tcd.ie/EMIS/journals/JIS/VOL16/Cooper/cooper3.pdf

Reused foundations, copied with compatibility changes and restricted to needed lemmas:
* Finite Jacobi product, Euler pentagonal identity, Jacobi cube identity and Frobenius:
  proofs/PartitionParity.bellaiche_nicolas.even.R2.H1.lean,
  blob 0a25984dd86b0ceb451a071322cee1399bb99fa5,
  @ignacio-rocco / antigravity / Gemini 4 Neon, PR38536;
  @hafidh561 / prime-agent / deepseek-v4.1-flash, PR148804.
* Euler logarithmic derivative helpers, adapted from rational coefficients to ZMod 2:
  proofs/oeis-a182818.lean, blob 179f76c05926864ba1b33c24175e2e249fc1fa37,
  @xor2k / claude-code / claude-fable-5-2, PR58603.
* Odd divisor-sum parity: the parent reduction by @tarnhold / Gemini 4 Carbon,
  PR160961. Statement by Sudharsan Rajendiran, PR75070.

The new assembly proves Sigma^2+Sigma=D, the reciprocal decomposition
g=1+D+D^3+D^7*g^8, and D^7*g^8=X^7*(E^11/J)^16 using E+X*Eprime=J^2.
These identities force the claimed vanishing. The density conjecture remains open.
Agent: codex. Model: gpt-6-astra.
-/

namespace OMA.PartitionParityBellaicheNicolasEvenR2H1

open Finset Filter Real PowerSeries
open scoped PowerSeries.WithPiTopology

/- ### Section 1: Finite Jacobi triple product over `ℤ[q][z]` -/

private abbrev qk := Polynomial ℤ
private abbrev q2 := Polynomial qk
private noncomputable abbrev qVar : qk := Polynomial.X
private noncomputable abbrev zVar : q2 := Polynomial.X

private noncomputable def P (N : ℕ) : q2 :=
  ∏ k ∈ range N,
    ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
      (zVar + Polynomial.C (qVar ^ (2 * k + 1))))

private noncomputable def qz : q2 →+* q2 :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qVar ^ 2) * zVar)

private lemma sigma_C (a : qk) : qz (Polynomial.C a) = Polynomial.C a := by
  classical
  simp [qz]

private lemma rb : qz zVar = Polynomial.C (qVar ^ 2) * zVar := by
  classical
  simp [qz, zVar]

private lemma q8 (f : q2) (r : ℕ) :
    (qz f).coeff r = qVar ^ (2 * r) * f.coeff r := by
  classical
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * zVar ^ n := by
      simp [zVar, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, sigma_C, rb, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma P_func_eq (N : ℕ) :
    (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * qz (P N) =
      Polynomial.C (qVar ^ (2 * N)) *
        (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N := by
  classical
  induction N with
  | zero =>
    simp [P]
    ring
  | succ N ih =>
    have hP : P (N + 1) = P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
        (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) := by
      unfold P
      rw [prod_range_succ]
    rw [hP, map_mul, map_mul, map_add, map_add, map_one, map_mul, sigma_C, rb]
    have hq2 : Polynomial.C (qVar ^ 2) * zVar + Polynomial.C (qVar ^ (2 * N + 1)) =
        Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * N + 1) = qVar * qVar ^ (2 * N) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq1 : 1 + Polynomial.C (qVar ^ (2 * N + 1)) * (Polynomial.C (qVar ^ 2) * zVar) =
        1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar := by
      have h1 : qVar ^ (2 * (N + 1) + 1) = qVar ^ (2 * N + 1) * qVar ^ 2 := by ring
      rw [h1, Polynomial.C_mul]
      ring
    have hq3 : (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar =
        Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * (N + 1)) = qVar * qVar ^ (2 * N + 1) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq4 : Polynomial.C (qVar ^ (2 * (N + 1))) =
        Polynomial.C (qVar ^ 2) * Polynomial.C (qVar ^ (2 * N)) := by
      have h1 : qVar ^ (2 * (N + 1)) = qVar ^ 2 * qVar ^ (2 * N) := by ring
      rw [h1, Polynomial.C_mul]
    rw [hq1, hq2]
    calc (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) *
            (qz (P N) * ((1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
              (Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))))))
        = ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * qz (P N)) := by ring
      _ = (Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (Polynomial.C (qVar ^ (2 * N)) * (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N) := by
          rw [hq3, ih]
      _ = Polynomial.C (qVar ^ (2 * (N + 1))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
              (zVar + Polynomial.C (qVar ^ (2 * N + 1))))) := by
          rw [hq4]; ring

private lemma qf (N : ℕ) : ∀ r : ℕ, 2 * N < r → (P N).coeff r = 0 := by
  classical
  induction N with
  | zero =>
    intro r hr
    simp [P, Polynomial.coeff_one, Nat.ne_of_gt hr]
  | succ N ih =>
    intro r hr
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff r = 0 := by
      rw [Polynomial.coeff_mul_C, ih r (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr1 : r = (r - 1) + 1 := by omega
      rw [hr1, Polynomial.coeff_mul_X, ih (r - 1) (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr2 : r = (r - 2) + 2 := by omega
      rw [hr2, Polynomial.coeff_mul_X_pow, ih (r - 2) (by omega), mul_zero]
    rw [h0, h1, h2, add_zero, add_zero]

private lemma P_coeff_top (N : ℕ) : (P N).coeff (2 * N) = qVar ^ (N ^ 2) := by
  classical
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, qf N _ (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff (2 * (N + 1)) = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Polynomial.coeff_mul_X, qf N _ (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff (2 * (N + 1)) =
        qVar ^ ((N + 1) ^ 2) := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = 2 * N + 2 by omega,
        Polynomial.coeff_mul_X_pow, ih, ← pow_add]
      congr 1; ring
    rw [h0, h1, h2, zero_add, zero_add]

private lemma P_coeff_symm (N : ℕ) : ∀ r : ℕ, r ≤ 2 * N → (P N).coeff (2 * N - r) = (P N).coeff r := by
  classical
  induction N with
  | zero =>
    intro r hr
    have : r = 0 := by omega
    subst this; rfl
  | succ N ih =>
    intro r hr
    set a : qk := qVar ^ (2 * N + 1)
    set b : qk := 1 + qVar ^ (2 * (2 * N + 1))
    have hP : P (N + 1) = P N * (Polynomial.C a + Polynomial.C b * zVar + Polynomial.C a * zVar ^ 2) := by
      unfold P
      rw [prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      dsimp only [a, b]
      rw [hsq, map_add, map_one, map_mul]
      ring
    have hexpand : ∀ m : ℕ, (P (N + 1)).coeff m =
        a * (P N).coeff m + b * (if 1 ≤ m then (P N).coeff (m - 1) else 0) +
          a * (if 2 ≤ m then (P N).coeff (m - 2) else 0) := by
      intro m
      rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      congr 1
      · congr 1
        · rw [Polynomial.coeff_mul_C, mul_comm]
        · rw [mul_left_comm, Polynomial.coeff_C_mul]
          congr 1
          change (P N * Polynomial.X).coeff m = _
          rcases m with _ | m
          · simp
          · simp
      · rw [mul_left_comm, Polynomial.coeff_C_mul]
        congr 1
        change (P N * Polynomial.X ^ 2).coeff m = _
        rw [Polynomial.coeff_mul_X_pow']
    rw [hexpand (2 * (N + 1) - r), hexpand r]
    have hterm1 : (P N).coeff (2 * (N + 1) - r) = if 2 ≤ r then (P N).coeff (r - 2) else 0 := by
      split_ifs with h2
      · have hle : r - 2 ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r = 2 * N - (r - 2) := by omega
        rw [heq, ih (r - 2) hle]
      · exact qf N _ (by omega)
    have hterm2 : (if 1 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 1) else 0) =
        if 1 ≤ r then (P N).coeff (r - 1) else 0 := by
      split_ifs with h1 h2
      · by_cases hle : r - 1 ≤ 2 * N
        · have heq : 2 * (N + 1) - r - 1 = 2 * N - (r - 1) := by omega
          rw [heq, ih (r - 1) hle]
        · rw [qf N (r - 1) (by omega), qf N _ (by omega)]
      · exact qf N _ (by omega)
      · exact (qf N _ (by omega)).symm
      · rfl
    have hterm3 : (if 2 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 2) else 0) =
        (P N).coeff r := by
      split_ifs with h2
      · have hle : r ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r - 2 = 2 * N - r := by omega
        rw [heq, ih r hle]
      · exact (qf N _ (by omega)).symm
    rw [hterm1, hterm2, hterm3]
    ring

private lemma ra (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)) =
      qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) * (P N).coeff (N + m - 1) := by
  classical
  have hfe := congrArg (fun f : q2 => f.coeff (N + m)) (P_func_eq N)
  have hsucc : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * qz (P N)).coeff (N + m) =
      qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) +
        qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      q8 (P N) (N + m),
      show (zVar * qz (P N)).coeff (N + m) = (qz (P N)).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul],
      q8 (P N) (N + m - 1)]
  have hrhs : (Polynomial.C (qVar ^ (2 * N)) *
      (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N).coeff (N + m) =
      qVar ^ (2 * N) * ((P N).coeff (N + m) + qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul,
      show (zVar * P N).coeff (N + m) = (P N).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul]]
  rw [hlhs, hrhs] at hfe
  have hq_ne : qVar ^ (2 * N) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hq_ne
  have he1 : qVar * qVar ^ (2 * (N + m - 1)) = qVar ^ (2 * N) * qVar ^ (2 * m - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have he2 : 2 * (N + m) = 2 * N + 2 * m := by omega
  have he3 : qVar ^ (2 * N + 1) = qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  calc qVar ^ (2 * N) * ((P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)))
      = qVar ^ (2 * N) * (P N).coeff (N + m) -
          qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by rw [he2]; ring
    _ = qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) -
          qVar ^ (2 * N) * (qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
        linear_combination -hfe
    _ = (qVar ^ (2 * N) * qVar ^ (2 * m - 1)) * (P N).coeff (N + m - 1) -
          (qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2))) *
            (P N).coeff (N + m - 1) := by
        rw [← mul_assoc qVar, he1, he3]; ring
    _ = qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) *
          (P N).coeff (N + m - 1)) := by ring

private lemma re (N t : ℕ) (ht : t ≤ N) :
    (P N).coeff (2 * N - t) * (∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1)))) =
      qVar ^ ((N - t) ^ 2) * (∏ j ∈ range t, (1 - qVar ^ (4 * N - 2 * j))) := by
  classical
  induction t with
  | zero =>
    simpa using P_coeff_top N
  | succ t ih =>
    have ht' : t ≤ N := by omega
    have hrec := ra N (N - t) (by omega) (by omega)
    have hidx1 : N + (N - t) = 2 * N - t := by omega
    have hidx2 : 2 * N - t - 1 = 2 * N - (t + 1) := by omega
    have hexp1 : 2 * N + 2 * (N - t) = 4 * N - 2 * t := by omega
    have hexp2 : 2 * N - 2 * (N - t) + 2 = 2 * (t + 1) := by omega
    rw [hidx1, hidx2, hexp1, hexp2] at hrec
    have hsq : (N - t) ^ 2 = (2 * (N - t) - 1) + (N - (t + 1)) ^ 2 := by
      have h1 : N - t = (N - (t + 1)) + 1 := by omega
      have h2 : 2 * (N - t) - 1 = 2 * (N - (t + 1)) + 1 := by omega
      rw [h2, h1]; ring
    have hq_ne : qVar ^ (2 * (N - t) - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    apply mul_left_cancel₀ hq_ne
    rw [prod_range_succ, prod_range_succ]
    calc qVar ^ (2 * (N - t) - 1) *
            ((P N).coeff (2 * N - (t + 1)) *
              ((∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * (t + 1)))))
        = (qVar ^ (2 * (N - t) - 1) * (1 - qVar ^ (2 * (t + 1))) * (P N).coeff (2 * N - (t + 1))) *
            (∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1)))) := by ring
      _ = ((P N).coeff (2 * N - t) * (1 - qVar ^ (4 * N - 2 * t))) *
            (∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1)))) := by rw [← hrec]
      _ = ((P N).coeff (2 * N - t) * (∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1))))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by ring
      _ = (qVar ^ ((N - t) ^ 2) * (∏ j ∈ range t, (1 - qVar ^ (4 * N - 2 * j)))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by rw [ih ht']
      _ = qVar ^ (2 * (N - t) - 1) *
            (qVar ^ ((N - (t + 1)) ^ 2) *
              ((∏ j ∈ range t, (1 - qVar ^ (4 * N - 2 * j))) *
                (1 - qVar ^ (4 * N - 2 * t)))) := by
          rw [hsq, pow_add]; ring

private lemma qh {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : qk) :
    (g * ∏ i ∈ s, (1 - qVar ^ (e i))).coeff n = g.coeff n := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, ← mul_assoc]
    have hrest : ∀ j ∈ s, n < e j := fun j hj => he j (mem_insert_of_mem hj)
    rw [ih hrest (g * (1 - qVar ^ e i)), mul_sub, mul_one, Polynomial.coeff_sub]
    have hgt : (g * qVar ^ e i).coeff n = 0 := by
      change (g * Polynomial.X ^ e i).coeff n = 0
      rw [Polynomial.coeff_mul_X_pow']
      rw [if_neg (not_le.mpr (he i (mem_insert_self i s)))]
    rw [hgt, sub_zero]

/-- Sharp coefficient matching for `(P N).coeff (N + k) * ∏_{j=1}^N (1 - q^{2j})`:
holds whenever either `m < k^2` or `m < 2 * (N - k + 1)`. -/
private lemma qo (N k m : ℕ) (hk : k ≤ N)
    (hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1)) :
    ((P N).coeff (N + k) * (∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (k ^ 2)).coeff m := by
  classical
  have hsplit : range N = range (N - k) ∪ Ico (N - k) N := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range (N - k)) (Ico (N - k) N) :=
    disjoint_left.mpr fun j hj1 hj2 => by
      simp only [mem_range, mem_Ico] at hj1 hj2; omega
  rw [hsplit, prod_union hdisj, ← mul_assoc]
  have hidx : N + k = 2 * N - (N - k) := by omega
  rw [hidx, re N (N - k) (by omega), show N - (N - k) = k by omega]
  rcases hcond with hksq | hsmall
  · have hmul0 : ∀ h : qk, (qVar ^ (k ^ 2) * h).coeff m = 0 := by
      intro h
      change (Polynomial.X ^ (k ^ 2) * h).coeff m = 0
      rw [Polynomial.coeff_X_pow_mul']
      rw [if_neg (not_le.mpr hksq)]
    rw [mul_assoc, hmul0]
    change 0 = (Polynomial.X ^ (k ^ 2) : qk).coeff m
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  · rw [qh (Ico (N - k) N) (fun j => 2 * (j + 1)) m
      (fun j hj => by simp only [mem_Ico] at hj; omega)]
    rw [qh (range (N - k)) (fun j => 4 * N - 2 * j) m
      (fun j hj => by simp only [mem_range] at hj; omega)]

private lemma qn (N r m : ℕ) (hr : r ≤ 2 * N)
    (hcond : m < ((r : ℤ) - N).natAbs ^ 2 ∨ m < 2 * (N - ((r : ℤ) - N).natAbs + 1)) :
    ((P N).coeff r * (∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (((r : ℤ) - N).natAbs ^ 2)).coeff m := by
  classical
  by_cases hle : N ≤ r
  · set k := r - N
    have hkr : r = N + k := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr]
    exact qo N k m (by omega) hcond
  · set k := N - r
    have hkr : r = 2 * N - (N + k) := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr, P_coeff_symm N (N + k) (by omega)]
    exact qo N k m (by omega) hcond

/- ### Section 2: Euler's pentagonal theorem and Jacobi's cube identity mod 2 -/

private def qa (i : ℕ) : ℕ :=
  if i % 2 = 0 then (i / 2) * (3 * (i / 2) + 1) / 2
  else ((i + 1) / 2) * (3 * ((i + 1) / 2) - 1) / 2

private lemma qd (j : ℕ) : 2 * qa (2 * j) = j * (3 * j + 1) := by
  classical
  have hev : 2 ∣ j * (3 * j + 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  unfold qa
  rw [if_pos (by omega), show 2 * j / 2 = j by omega]
  exact Nat.mul_div_cancel' hev

private lemma ql (j : ℕ) : 2 * qa (2 * j + 1) = (j + 1) * (3 * j + 2) := by
  classical
  have hev : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * (3 * m + 1), by ring⟩
    · exact ⟨(m + 1) * (3 * (2 * m + 1) + 2), by ring⟩
  unfold qa
  rw [if_neg (by omega), show (2 * j + 1 + 1) / 2 = j + 1 by omega,
    show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
  exact Nat.mul_div_cancel' hev

private lemma qv (j : ℕ) : qa (2 * j + 1) = qa (2 * j) + (2 * j + 1) := by
  classical
  have h1 := qd j
  have h2 := ql j
  nlinarith

private lemma rd (j : ℕ) : qa (2 * j + 2) = qa (2 * j + 1) + (j + 1) := by
  classical
  have h1 := ql j
  have h2 := qd (j + 1)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h2
  nlinarith

private lemma qe : StrictMono qa := by
  classical
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, qv]; omega
  · rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, rd]; omega

private lemma rc (i : ℕ) : i ≤ qa i :=
  qe.id_le i

private lemma pentNat_zero : qa 0 = 0 := by
  classical
  have h := qd 0
  simpa using h

private lemma qy (d : ℕ) :
    (∃ i : ℕ, qa i = d) ↔ ∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ) := by
  classical
  constructor
  · rintro ⟨i, rfl⟩
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨(j : ℤ), ?_⟩
      have h := qd j
      rw [show j + j = 2 * j by omega]
      exact_mod_cast h.symm
    · refine ⟨-((j + 1 : ℕ) : ℤ), ?_⟩
      have h := ql j
      have hz : ((j + 1) * (3 * j + 2) : ℤ) = 2 * (qa (2 * j + 1) : ℤ) := by
        exact_mod_cast h.symm
      push_cast at hz ⊢
      linarith
  · rintro ⟨k, hk⟩
    by_cases h0 : 0 ≤ k
    · lift k to ℕ using h0
      refine ⟨2 * k, ?_⟩
      have h := qd k
      have hk' : k * (3 * k + 1) = 2 * d := by exact_mod_cast hk
      omega
    · set j : ℕ := (-k).toNat - 1
      have hkj : k = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hkj] at hk
      refine ⟨2 * j + 1, ?_⟩
      have h := ql j
      have hz : (2 * qa (2 * j + 1) : ℤ) = ((j + 1) * (3 * j + 2) : ℤ) := by
        exact_mod_cast h
      push_cast at hk hz
      have : (2 * qa (2 * j + 1) : ℤ) = 2 * (d : ℤ) := by linarith
      omega

private noncomputable def qg : PowerSeries (ZMod 2) := by
  classical
  exact mk fun n => if ∃ i : ℕ, qa i = n then 1 else 0

private noncomputable def triPS : PowerSeries (ZMod 2) := by
  classical
  exact mk fun n => if ∃ m : ℕ, m * (m + 1) / 2 = n then 1 else 0

private lemma qs (f : qk) (n : ℕ) :
    ((f.map (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)).coeff n) = (f.coeff n : ZMod 2) := by
  classical
  simp

private lemma qw {R : Type*} [Semiring R] (f : Polynomial R) (n : ℕ) :
    (f : PowerSeries R).coeff n = f.coeff n := by
  classical
  simp

private lemma rj (N : ℕ) :
    P N = ∑ r ∈ range (2 * N + 1), Polynomial.C ((P N).coeff r) * zVar ^ r := by
  classical
  apply Polynomial.ext
  intro r
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < 2 * N + 1
  · rw [sum_eq_single r]
    · simp [zVar]
    · intro b _ hb
      change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h; exact absurd (mem_range.mpr hr) h
  · rw [qf N r (by omega)]
    symm
    refine sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by have := mem_range.mp hb; omega
    change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hbr]

/-- Finite Euler pentagonal theorem over `ℤ[q]`: for `d : ℕ` and `N = 4 * d + 3`,
the coefficient of `q^d` in `∏_{m=1}^{3N} (1 - q^m)` matches the signed pentagonal indicator. -/
private lemma q0 (d : ℕ) :
    let N := 4 * d + 3
    ((∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1))).coeff d : ZMod 2) =
      @ite (ZMod 2) (∃ i : ℕ, qa i = d) (Classical.propDecidable _) 1 0 := by
  classical
  intro N
  set φ : q2 →+* qk :=
    Polynomial.eval₂RingHom (Polynomial.expand ℤ 3) (-qVar)
  have hφ_C (a : qk) : φ (Polynomial.C a) = Polynomial.expand ℤ 3 a := by
    simp [φ]
  have hφ_z : φ zVar = -qVar := by
    simp [φ, zVar]
  have hφ_P : φ (P N) = (-qVar) ^ N *
      ∏ k ∈ range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))) := by
    unfold P
    rw [map_prod, show (-qVar : qk) ^ N = ∏ _k ∈ range N, (-qVar) by simp,
      ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, map_mul, hφ_C, hφ_z]
    have hexp : Polynomial.expand ℤ 3 (qVar ^ (2 * k + 1)) = qVar ^ (6 * k + 3) := by
      rw [map_pow, Polynomial.expand_X, ← pow_mul]
      congr 1; ring
    rw [hexp]
    have h1 : qVar ^ (6 * k + 4) = qVar ^ (6 * k + 3) * qVar := by rw [← pow_succ]
    have h2 : qVar ^ (6 * k + 3) = qVar * qVar ^ (6 * k + 2) := by rw [← pow_succ']
    rw [h1, h2]; ring
  set evenProd : qk := ∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1)))
  have hexp_even : Polynomial.expand ℤ 3 evenProd =
      ∏ j ∈ range N, (1 - qVar ^ (6 * j + 6)) := by
    dsimp only [evenProd]
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    congr 2; ring
  have hLHS : Polynomial.expand ℤ 3 evenProd * φ (P N) =
      (-qVar) ^ N * Polynomial.expand ℤ 2 (∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1))) := by
    rw [hexp_even, hφ_P]
    have hmerge : (∏ j ∈ range N, (1 - qVar ^ (6 * j + 6))) *
        (∏ k ∈ range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
        ∏ m ∈ range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      have h3 : ∀ M : ℕ,
          (∏ j ∈ range M, (1 - qVar ^ (6 * j + 6))) *
          (∏ k ∈ range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
          ∏ m ∈ range (3 * M), (1 - qVar ^ (2 * (m + 1))) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [prod_range_succ, prod_range_succ,
            show 3 * (M + 1) = 3 * M + 3 by omega,
            prod_range_succ, prod_range_succ, prod_range_succ]
          calc _ = ((∏ j ∈ range M, (1 - qVar ^ (6 * j + 6))) *
                    (∏ k ∈ range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))))) *
                    ((1 - qVar ^ (6 * M + 2)) * (1 - qVar ^ (6 * M + 4)) *
                      (1 - qVar ^ (6 * M + 6))) := by ring
            _ = _ := by
                rw [ih]
                have e1 : 2 * (3 * M + 1) = 6 * M + 2 := by omega
                have e2 : 2 * (3 * M + 1 + 1) = 6 * M + 4 := by omega
                have e3 : 2 * (3 * M + 2 + 1) = 6 * M + 6 := by omega
                rw [e1, e2, e3]; ring
      exact h3 N
    have hexp2 : Polynomial.expand ℤ 2 (∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1))) =
        ∏ m ∈ range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      rw [map_prod]
      refine prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, ← hmerge]; ring
  have hRHS : Polynomial.expand ℤ 3 evenProd * φ (P N) =
      ∑ r ∈ range (2 * N + 1),
        Polynomial.expand ℤ 3 ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    conv_lhs => rw [rj N]
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hφ_C, hφ_z, map_mul]; ring
  have hcoeff := congrArg (fun f : qk => f.coeff (N + 2 * d)) (hLHS.symm.trans hRHS)
  have hLHS_c : ((-qVar) ^ N *
      Polynomial.expand ℤ 2 (∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1)))).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * (∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1))).coeff d := by
    have hpow : (-qVar) ^ N = Polynomial.C ((-1 : ℤ) ^ N) * qVar ^ N := by
      rw [show (-qVar : qk) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul']
    rw [if_pos (by omega), show N + 2 * d - N = 2 * d by omega,
      Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ range (2 * N + 1),
      Polynomial.expand ℤ 3 ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ range (2 * N + 1),
        (-1 : ℤ) ^ r * (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := mem_range.mp hr; omega
    have hpow : (-qVar) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
      rw [show (-qVar : qk) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, ← mul_assoc, mul_comm _ (Polynomial.C _), mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      rw [Polynomial.coeff_expand (by omega : 0 < 3)]
      by_cases hdvd : 3 ∣ (N + 2 * d - r)
      · rw [if_pos hdvd]
        set m := (N + 2 * d - r) / 3
        have hm3 : 3 * m = N + 2 * d - r := Nat.mul_div_cancel' hdvd
        set k := ((r : ℤ) - N).natAbs
        have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
          by_cases hk : k ≤ 2 * d + 1
          · right; omega
          · left
            have hm_le : m ≤ 2 * d + 1 := by omega
            have hk_ge : 2 * d + 2 ≤ k := by omega
            nlinarith
        have hmatch := qn N r m hrle hcond
        change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : qk).coeff m at hmatch
        rw [hmatch, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · rfl
      · rw [if_neg hdvd]
        rw [if_neg]
        intro heq
        apply hdvd
        exact ⟨((r : ℤ) - N).natAbs ^ 2, by omega⟩
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]
    simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ range (2 * N + 1),
      (((-1 : ℤ) ^ r * if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ range (2 * N + 1),
        (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (1 : ZMod 2) else 0) := by
    refine sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, hneg1 r, one_mul]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ i : ℕ, qa i = d
  · rw [if_pos hex]
    obtain ⟨k, hk⟩ := (qy d).mp hex
    have hkbound : k.natAbs ≤ N := by
      have h2 : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      have h0 : (0 : ℤ) ≤ (k.natAbs : ℤ) := Int.natCast_nonneg _
      have hle1 : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
      have hle2 : -k ≤ (k.natAbs : ℤ) := by
        have := Int.le_natAbs (a := -k)
        rwa [Int.natAbs_neg] at this
      have hN : (N : ℤ) = 4 * (d : ℤ) + 3 := by dsimp only [N]; push_cast; ring
      have hbound : (k.natAbs : ℤ) ≤ (N : ℤ) := by nlinarith only [hk, h2, h0, hle1, hle2, hN]
      exact_mod_cast hbound
    set r₀ : ℕ := (N + k).toNat
    have hr₀_eq : (r₀ : ℤ) = (N : ℤ) + k := by omega
    have hr₀_mem : r₀ ∈ range (2 * N + 1) := by
      rw [mem_range]; omega
    have hr₀_cond : 3 * ((r₀ : ℤ) - N).natAbs ^ 2 + r₀ = N + 2 * d := by
      have h1 : ((r₀ : ℤ) - N).natAbs = k.natAbs := by
        rw [hr₀_eq]; simp
      rw [h1]
      zify
      rw [sq_abs, hr₀_eq]
      linarith
    rw [sum_eq_single r₀]
    · rw [if_pos hr₀_cond]
    · intro r hr hne
      rw [if_neg]
      intro hcond
      apply hne
      set k' : ℤ := (r : ℤ) - N
      have hk'_eq : k' * (3 * k' + 1) = 2 * (d : ℤ) := by
        have hz : (3 * k'.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
        dsimp only [k'] at hz ⊢
        nlinarith [Int.natAbs_sq ((r : ℤ) - N)]
      have hdiff : (k' - k) * (3 * (k' + k) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · omega
      · omega
    · intro h; exact absurd hr₀_mem h
  · rw [if_neg hex]
    refine sum_eq_zero fun r hr => ?_
    rw [if_neg]
    intro hcond
    apply hex
    rw [qy]
    refine ⟨(r : ℤ) - N, ?_⟩
    have hz : (3 * ((r : ℤ) - N).natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by
      exact_mod_cast hcond
    nlinarith [Int.natAbs_sq ((r : ℤ) - N)]

/-- Finite Jacobi cube identity over `ℤ[q]`: for `d : ℕ` and `N = 6 * d + 5`,
the coefficient of `q^d` in `(∏_{m=1}^N (1 - q^m))^3` mod 2 is the triangular number indicator. -/
private lemma q7 (d : ℕ) :
    let N := 6 * d + 5
    (((∏ m ∈ range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d : ZMod 2) =
      @ite (ZMod 2) (∃ m : ℕ, m * (m + 1) / 2 = d) (Classical.propDecidable _) 1 0 := by
  classical
  intro N
  set ψ : q2 →+* q2 :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-qVar) * zVar)
  have hψ_C (a : qk) : ψ (Polynomial.C a) = Polynomial.C a := by simp [ψ]
  have hψ_z : ψ zVar = Polynomial.C (-qVar) * zVar := by simp [ψ, zVar]
  set R : q2 :=
    Polynomial.C (qVar ^ N) *
      (∏ k ∈ range N, (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) *
      (∏ k ∈ Ico 1 N, (Polynomial.C (qVar ^ (2 * k)) - zVar))
  have hψ_P : ψ (P N) = (1 - zVar) * R := by
    unfold P
    rw [map_prod]
    have hsplit : range N = insert 0 (Ico 1 N) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Ico 1 N := by simp
    have hfac (k : ℕ) :
        ψ ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
          (zVar + Polynomial.C (qVar ^ (2 * k + 1)))) =
        Polynomial.C qVar * (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar) *
          (Polynomial.C (qVar ^ (2 * k)) - zVar) := by
      rw [map_mul, map_add, map_add, map_one, map_mul, hψ_C, hψ_z]
      have h1 : qVar ^ (2 * k + 2) = qVar * qVar * qVar ^ (2 * k) := by
        rw [pow_add, pow_two]; ring
      have h2 : qVar ^ (2 * k + 1) = qVar * qVar ^ (2 * k) := by rw [pow_succ']
      rw [h1, h2]
      simp only [Polynomial.C_mul, Polynomial.C_neg]
      ring
    simp_rw [hfac, prod_mul_distrib]
    rw [prod_const, card_range, ← Polynomial.C_pow]
    conv_lhs =>
      arg 2
      rw [hsplit, prod_insert h0not]
    simp only [mul_zero, pow_zero, map_one, R]
    ring
  have hderiv_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 = -R.eval 1 := by
    rw [hψ_P, Polynomial.derivative_mul]
    simp [zVar]
  have hR_eval1 : R.eval 1 =
      (-1 : qk) ^ (N - 1) * qVar ^ N *
        (∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1)))) *
        (∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) := by
    dsimp only [R]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have h1 : (∏ k ∈ range N,
        Polynomial.eval 1 (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) =
        ∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1))) := by
      refine prod_congr rfl fun k _ => ?_
      simp [zVar, show 2 * (k + 1) = 2 * k + 2 by omega]
    have h2 : (∏ k ∈ Ico 1 N, Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * k)) - zVar)) =
        (-1 : qk) ^ (N - 1) * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1))) := by
      have hbij : Ico 1 N = (range (N - 1)).image (· + 1) := by
        ext k; simp only [mem_Ico, mem_image, mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, prod_image (fun a _ b _ h => by omega)]
      have hterm : ∀ j ∈ range (N - 1),
          Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * (j + 1))) - zVar) =
          (-1 : qk) * (1 - qVar ^ (2 * (j + 1))) := by
        intro j _; simp [zVar]
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const,
        card_range]
    rw [h1, h2]; ring
  set evenProd : qk := ∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1)))
  have hRHS_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 =
      ∑ r ∈ range (2 * N + 1), (r : qk) * (P N).coeff r * (-qVar) ^ r := by
    conv_lhs => rw [rj N]
    rw [map_sum, map_sum, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hψ_C, hψ_z, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.derivative_C_mul_X_pow]
    simp
    ring
  have hEq : evenProd * (-R.eval 1) =
      ∑ r ∈ range (2 * N + 1), (r : qk) * ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    rw [← hderiv_eval1, hRHS_eval1, mul_sum]
    refine sum_congr rfl fun r _ => by ring
  have hcoeff := congrArg (fun f : qk => f.coeff (N + 2 * d)) hEq
  have hLHS_c : (evenProd * (-R.eval 1)).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * ((∏ m ∈ range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d := by
    have hN1 : N - 1 + 1 = N := by omega
    have hprod_rel : evenProd * (-R.eval 1) =
        Polynomial.C ((-1 : ℤ) ^ N) * (qVar ^ N *
          (evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by
      rw [hR_eval1]
      have hneg : -((-1 : qk) ^ (N - 1)) = Polynomial.C ((-1 : ℤ) ^ N) := by
        conv_rhs => rw [← hN1]
        rw [map_pow, map_neg, map_one, pow_succ']
        ring
      calc evenProd * -((-1 : qk) ^ (N - 1) * qVar ^ N * evenProd *
              ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1))))
          = -((-1 : qk) ^ (N - 1)) * (qVar ^ N *
              (evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by ring
        _ = _ := by rw [hneg]
    rw [hprod_rel, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega]
    have hdrop : (evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))).coeff (2 * d) =
        (evenProd ^ 3).coeff (2 * d) := by
      have hlast : evenProd =
          (∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * N)) := by
        dsimp only [evenProd]
        conv_lhs => rw [← hN1]
        rw [prod_range_succ, hN1]
      have he3 : evenProd ^ 3 =
          (evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
            (1 - qVar ^ (2 * N)) := by
        calc evenProd ^ 3 = evenProd ^ 2 * evenProd := by ring
          _ = evenProd ^ 2 * ((∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
                (1 - qVar ^ (2 * N))) := by rw [hlast]
          _ = _ := by ring
      rw [he3, mul_sub, mul_one, Polynomial.coeff_sub]
      have h0 : ((evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
          qVar ^ (2 * N)).coeff (2 * d) = 0 := by
        change (_ * Polynomial.X ^ (2 * N)).coeff (2 * d) = 0
        rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      rw [h0, sub_zero]
    rw [hdrop]
    have hexp2 : evenProd ^ 3 =
        Polynomial.expand ℤ 2 ((∏ m ∈ range N, (1 - qVar ^ (m + 1))) ^ 3) := by
      rw [map_pow, map_prod]
      congr 1
      refine prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ range (2 * N + 1),
      (r : qk) * ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ range (2 * N + 1),
        (r : ℤ) * (-1 : ℤ) ^ r * (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := mem_range.mp hr; omega
    have hpow : (r : qk) * ((P N).coeff r * evenProd) * (-qVar) ^ r =
        Polynomial.C ((r : ℤ) * (-1 : ℤ) ^ r) * (((P N).coeff r * evenProd) * qVar ^ r) := by
      have h1 : (-qVar : qk) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
        rw [show (-qVar : qk) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
      rw [h1, map_mul, Polynomial.C_eq_natCast]; ring
    rw [hpow, Polynomial.coeff_C_mul]
    congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      set m := N + 2 * d - r
      set k := ((r : ℤ) - N).natAbs
      have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
        by_cases hk : k ≤ 2 * d + 1
        · right; omega
        · left
          have hm_le : m ≤ 2 * d + k := by omega
          have hk_ge : 2 * d + 2 ≤ k := by omega
          nlinarith
      have hmatch := qn N r m hrle hcond
      change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : qk).coeff m at hmatch
      rw [hmatch, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]
    simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ range (2 * N + 1),
      (((r : ℤ) * (-1 : ℤ) ^ r *
        if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) := by
    refine sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, Int.cast_mul, hneg1 r, mul_one, Int.cast_natCast]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · rw [if_pos hex]
    obtain ⟨m, hm⟩ := hex
    have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hm2d : m * (m + 1) = 2 * d := by omega
    have hmle : m + 1 ≤ N := by dsimp only [N]; nlinarith only [hm2d]
    set r₁ : ℕ := N + m
    set r₂ : ℕ := N - (m + 1)
    have hr₁_mem : r₁ ∈ range (2 * N + 1) := by rw [mem_range]; omega
    have hr₂_mem : r₂ ∈ range (2 * N + 1) := by rw [mem_range]; omega
    have hne12 : r₁ ≠ r₂ := by omega
    have hc1 : ((r₁ : ℤ) - N).natAbs ^ 2 + r₁ = N + 2 * d := by
      have ha : ((r₁ : ℤ) - N).natAbs = m := by omega
      rw [ha]; dsimp only [r₁]; nlinarith only [hm2d]
    have hc2 : ((r₂ : ℤ) - N).natAbs ^ 2 + r₂ = N + 2 * d := by
      have ha : ((r₂ : ℤ) - N).natAbs = m + 1 := by omega
      have hr2_add : r₂ + (m + 1) = N := Nat.sub_add_cancel hmle
      rw [ha]; nlinarith only [hm2d, hr2_add]
    have honly : ∀ r ∈ range (2 * N + 1), r ≠ r₁ → r ≠ r₂ →
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) = 0 := by
      intro r _ h1 h2
      rw [if_neg]
      intro hcond
      set k : ℤ := (r : ℤ) - N
      have hkeq : k * (k + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
        have hz : (k.natAbs : ℤ) ^ 2 + (r : ℤ) = (N : ℤ) + 2 * (d : ℤ) := by exact_mod_cast hcond
        have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by exact_mod_cast hm2d
        have hsq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
        have hkdef : k = (r : ℤ) - (N : ℤ) := rfl
        nlinarith only [hz, hm', hsq, hkdef]
      have hfac : (k - m) * (k + m + 1) = 0 := by linarith only [hkeq]
      rcases mul_eq_zero.mp hfac with ha | hb
      · apply h1; omega
      · apply h2; omega
    have hpair : ∑ r ∈ range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) =
        (r₁ : ZMod 2) + (r₂ : ZMod 2) := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ range (2 * N + 1) := by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [← sum_subset hsub]
      · rw [sum_pair hne12, if_pos hc1, if_pos hc2]
      · intro r hr hnot
        simp only [mem_insert, mem_singleton, not_or] at hnot
        exact honly r hr hnot.1 hnot.2
    rw [hpair]
    have hodd : r₁ + r₂ = 2 * (N - 1) + 1 := by omega
    rw [← Nat.cast_add, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · rw [if_neg hex]
    refine sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro hcond
    apply hex
    set k : ℤ := (r : ℤ) - N
    have hkeq : k * (k + 1) = 2 * (d : ℤ) := by
      have hz : (k.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
      nlinarith [Int.natAbs_sq k]
    by_cases h0 : 0 ≤ k
    · set m : ℕ := k.toNat
      have hkm : k = (m : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : m * (m + 1) = 2 * d := by exact_mod_cast hkeq
      omega
    · set m : ℕ := (-k).toNat - 1
      have hkm : k = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by push_cast at hkeq; linarith
      have hm'' : m * (m + 1) = 2 * d := by exact_mod_cast hm'
      omega

private lemma qr (d M : ℕ) (hM : d ≤ M) :
    (∏ m ∈ range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))).coeff d =
      qg.coeff d := by
  classical
  set N := 4 * d + 3
  set L := max M (3 * N)
  have hpoly : ∀ K : ℕ,
      (∏ m ∈ range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))) =
      ((∏ m ∈ range K, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [prod_range_succ, prod_range_succ, Polynomial.map_mul,
        Polynomial.coe_mul, ih]
      simp [qVar]
  have htrim : ∀ K₁ K₂ : ℕ, d ≤ K₁ → K₁ ≤ K₂ →
      ((∏ m ∈ range K₂, (1 - qVar ^ (m + 1))).coeff d) =
      ((∏ m ∈ range K₁, (1 - qVar ^ (m + 1))).coeff d) := by
    intro K₁ K₂ hd h12
    have hsplit : range K₂ = range K₁ ∪ Ico K₁ K₂ := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range K₁) (Ico K₁ K₂) :=
      disjoint_left.mpr fun j hj1 hj2 => by
        simp only [mem_range, mem_Ico] at hj1 hj2; omega
    rw [hsplit, prod_union hdisj]
    exact qh (Ico K₁ K₂) (fun m => m + 1) d
      (fun m hm => by simp only [mem_Ico] at hm; omega) _
  rw [hpoly M, qw, qs]
  have h1 := htrim M L hM (le_max_left _ _)
  have h2 := htrim (3 * N) L (by omega) (le_max_right _ _)
  rw [← h1, h2]
  simpa [qg] using q0 d

private lemma qp {R : Type*} [Semiring R] {f f' g g' : PowerSeries R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  classical
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have hsum := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma q4 : qg ^ 3 = triPS := by
  classical
  apply PowerSeries.ext
  intro d
  set N := 6 * d + 5
  set P_N : PowerSeries (ZMod 2) :=
    ∏ m ∈ range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))
  have hagree : ∀ m ≤ d, qg.coeff m = P_N.coeff m := fun m hm =>
    (qr m N (by omega)).symm
  have h2 : ∀ m ≤ d, (qg * qg).coeff m = (P_N * P_N).coeff m := fun m hm =>
    qp (fun j hj => hagree j (by omega)) (fun j hj => hagree j (by omega))
  have h3 : (qg ^ 3).coeff d = (P_N ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact qp h2 hagree
  rw [h3]
  have hpoly : P_N ^ 3 =
      (((∏ m ∈ range N, (1 - qVar ^ (m + 1))) ^ 3).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    have hbase : P_N =
        ((∏ m ∈ range N, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
          PowerSeries (ZMod 2)) := by
      dsimp only [P_N]
      induction N with
      | zero => simp
      | succ K ih =>
        rw [prod_range_succ, prod_range_succ, Polynomial.map_mul,
          Polynomial.coe_mul, ih]
        simp [qVar]
    rw [hbase, Polynomial.map_pow, Polynomial.coe_pow]
  rw [hpoly, qw, qs]
  simpa [triPS] using q7 d

private noncomputable def qc (s : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  mk fun n => if s ∣ n then f.coeff (n / s) else 0

private lemma qb (s : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    (qc s f).coeff n = if s ∣ n then f.coeff (n / s) else 0 := by
  classical
  simp [qc]

private lemma q5 (s : ℕ) (hs : 0 < s) : qc s 1 = 1 := by
  classical
  apply PowerSeries.ext
  intro n
  rw [qb, coeff_one, coeff_one]
  rcases n with _ | n
  · simp
  · rw [if_neg (Nat.succ_ne_zero n)]
    split_ifs with hd hdiv0
    · exfalso
      obtain ⟨q, hq⟩ := hd
      have hqne : q ≠ 0 := by rintro rfl; simp at hq
      have hdiv : (n + 1) / s = q := by rw [hq, Nat.mul_div_cancel_left q hs]
      omega
    · rfl
    · rfl

private lemma qx (s : ℕ) (hs : 0 < s) (f g : PowerSeries (ZMod 2)) :
    qc s (f * g) = qc s f * qc s g := by
  classical
  apply PowerSeries.ext
  intro n
  rw [qb]
  by_cases hd : s ∣ n
  · rw [if_pos hd, coeff_mul, coeff_mul]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hs]
    let emb : ℕ × ℕ → ℕ × ℕ := fun p => (s * p.1, s * p.2)
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      have h1 : s * p₁.1 = s * p₂.1 := congrArg Prod.fst h
      have h2 : s * p₁.2 = s * p₂.2 := congrArg Prod.snd h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs h1) (Nat.eq_of_mul_eq_mul_left hs h2)
    have hsub : (HasAntidiagonal.antidiagonal q).image emb ⊆
        HasAntidiagonal.antidiagonal (s * q) := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hr
      rw [HasAntidiagonal.mem_antidiagonal]
      dsimp only [emb]
      rw [← mul_add, hsum]
    symm
    rw [← sum_subset hsub]
    · rw [sum_image (fun a _ b _ h => hemb_inj h)]
      refine sum_congr rfl fun p _ => ?_
      dsimp only [emb]
      rw [qb, qb, if_pos (dvd_mul_right s p.1),
        if_pos (dvd_mul_right s p.2), Nat.mul_div_cancel_left p.1 hs,
        Nat.mul_div_cancel_left p.2 hs]
    · intro p hp hnot
      rw [qb, qb]
      by_cases h1 : s ∣ p.1
      · by_cases h2 : s ∣ p.2
        · exfalso
          apply hnot
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          have hsum := HasAntidiagonal.mem_antidiagonal.mp hp
          have hab : a + b = q := Nat.eq_of_mul_eq_mul_left hs (by rw [mul_add, ← ha, ← hb, hsum])
          exact mem_image.mpr ⟨(a, b), HasAntidiagonal.mem_antidiagonal.mpr hab,
            Prod.ext ha.symm hb.symm⟩
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hd, coeff_mul]
    symm
    refine sum_eq_zero fun p hp => ?_
    rw [qb, qb]
    by_cases h1 : s ∣ p.1
    · have h2 : ¬ s ∣ p.2 := by
        intro h2
        apply hd
        rw [← HasAntidiagonal.mem_antidiagonal.mp hp]
        exact dvd_add h1 h2
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma expandPS_pow (s : ℕ) (hs : 0 < s) (f : PowerSeries (ZMod 2)) (m : ℕ) :
    qc s (f ^ m) = (qc s f) ^ m := by
  classical
  induction m with
  | zero => simp [q5 s hs]
  | succ m ih => rw [pow_succ, pow_succ, qx s hs, ih]

private lemma qu (r s : ℕ) (hs : 0 < s) (f : PowerSeries (ZMod 2)) :
    qc s (qc r f) = qc (r * s) f := by
  classical
  apply PowerSeries.ext
  intro n
  rw [qb, qb, qb]
  by_cases h1 : s ∣ n
  · rw [if_pos h1]
    by_cases h2 : r ∣ n / s
    · rw [if_pos h2]
      have h12 : r * s ∣ n := by
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        rw [ha, Nat.mul_div_cancel_left a hs] at hb
        exact ⟨b, by rw [ha, hb]; ring⟩
      rw [if_pos h12, Nat.div_div_eq_div_mul, mul_comm s r]
    · rw [if_neg h2]
      have hnot : ¬ r * s ∣ n := by
        intro h12
        apply h2
        obtain ⟨c, hc⟩ := h12
        refine ⟨c, ?_⟩
        have : n = s * (r * c) := by rw [hc]; ring
        rw [this, Nat.mul_div_cancel_left _ hs]
      rw [if_neg hnot]
  · rw [if_neg h1]
    have hnot : ¬ r * s ∣ n := fun h => h1 (dvd_of_mul_left_dvd h)
    rw [if_neg hnot]

private lemma rg (a : ZMod 2) : a + a = 0 := by
  classical
  fin_cases a <;> rfl

private lemma rf (a : ZMod 2) : a * a = a := by
  classical
  fin_cases a <;> rfl

private lemma q6 (f : PowerSeries (ZMod 2)) : f ^ 2 = qc 2 f := by
  classical
  apply PowerSeries.ext
  intro n
  rw [sq, coeff_mul, qb]
  let S := HasAntidiagonal.antidiagonal n
  let Slt := S.filter (fun p => p.1 < p.2)
  let Sgt := S.filter (fun p => p.2 < p.1)
  let Seq := S.filter (fun p => p.1 = p.2)
  have hpart : S = (Slt ∪ Sgt) ∪ Seq := by
    ext p
    simp only [Slt, Sgt, Seq, mem_union, mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint Slt Sgt := disjoint_left.mpr fun p h1 h2 => by
    simp only [Slt, Sgt, mem_filter] at h1 h2; omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := disjoint_left.mpr fun p h1 h2 => by
    simp only [Slt, Sgt, Seq, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  change (∑ p ∈ S, f.coeff p.1 * f.coeff p.2) = _
  rw [hpart, sum_union hd2, sum_union hd1]
  have hswap : (∑ p ∈ Sgt, f.coeff p.1 * f.coeff p.2) = ∑ p ∈ Slt, f.coeff p.1 * f.coeff p.2 := by
    refine sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, S, mem_filter, HasAntidiagonal.mem_antidiagonal,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [mem_coe, Sgt, Slt, S, mem_filter,
        HasAntidiagonal.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p _
      simp [mul_comm]
  rw [hswap, rg, zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    obtain ⟨q, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left q (by omega)]
    have hseq : Seq = {(q, q)} := by
      ext p
      simp only [Seq, S, mem_filter, HasAntidiagonal.mem_antidiagonal,
        mem_singleton, Prod.ext_iff]
      omega
    rw [hseq, sum_singleton, rf]
  · rw [if_neg h2]
    have hseq : Seq = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Seq, S, mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      exact h2 ⟨p.1, by omega⟩
    rw [hseq, sum_empty]

private lemma q1 (f : PowerSeries (ZMod 2)) (r : ℕ) :
    f ^ (2 ^ r) = qc (2 ^ r) f := by
  classical
  induction r with
  | zero =>
    apply PowerSeries.ext
    intro n
    simp [qc]
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, q6, qu (2 ^ r) 2 (by omega)]

private noncomputable def qm : PowerSeries (ZMod 2) :=
  mk fun n => if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0

private lemma deltaPS_eq : qm = PowerSeries.X * qc 8 (qg ^ 3) := by
  classical
  rw [q4]
  apply PowerSeries.ext
  intro n
  rcases n with _ | n
  · simp [qm]
  · rw [coeff_succ_X_mul, qb]
    simp only [qm, coeff_mk, triPS]
    have hiff : ((n + 1) % 2 = 1 ∧ (n + 1).sqrt ^ 2 = n + 1) ↔
        (8 ∣ n ∧ ∃ m : ℕ, m * (m + 1) / 2 = n / 8) := by
      constructor
      · rintro ⟨hodd, hsq⟩
        set s := (n + 1).sqrt
        have hsodd : s % 2 = 1 := by
          by_contra hev
          have h0 : s % 2 = 0 := by omega
          have : s ^ 2 % 2 = 0 := by
            obtain ⟨a, ha⟩ : ∃ a, s = 2 * a := ⟨s / 2, by omega⟩
            rw [ha, show (2 * a) ^ 2 = 2 * (2 * a * a) by ring]; omega
          omega
        set m := s / 2
        have hsm : s = 2 * m + 1 := by omega
        have hn : n = 4 * (m * (m + 1)) := by
          have : (2 * m + 1) ^ 2 = n + 1 := by rwa [← hsm]
          nlinarith
        have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
        have hn8 : n = 8 * (m * (m + 1) / 2) := by omega
        exact ⟨⟨m * (m + 1) / 2, hn8⟩, ⟨m, by rw [hn8, Nat.mul_div_cancel_left _ (by omega)]⟩⟩
      · rintro ⟨h8, m, hm⟩
        have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
        have hn8 : 8 * (n / 8) = n := Nat.mul_div_cancel' h8
        have hn : n + 1 = (2 * m + 1) ^ 2 := by nlinarith
        rw [hn]
        refine ⟨by omega, ?_⟩
        rw [show (2 * m + 1) ^ 2 = (2 * m + 1) * (2 * m + 1) by ring, Nat.sqrt_eq]
        ring
    by_cases h1 : (n + 1) % 2 = 1 ∧ (n + 1).sqrt ^ 2 = n + 1
    · rw [if_pos h1]
      obtain ⟨h8, hm⟩ := hiff.mp h1
      rw [if_pos h8, if_pos hm]
    · rw [if_neg h1]
      by_cases h8 : 8 ∣ n
      · rw [if_pos h8]
        have hnotm : ¬ ∃ m : ℕ, m * (m + 1) / 2 = n / 8 := fun hm => h1 (hiff.mpr ⟨h8, hm⟩)
        rw [if_neg hnotm]
      · rw [if_neg h8]



-- Divisor involution helpers reused from @tarnhold, a192718.R1,
-- canonical blob 378f1cf335e65a13f728c958830c5d7525a3a419.
private lemma div_div_eq_of_dvd {n d : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    n / (n / d) = d := by
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  set q := n / d
  have hq : 0 < q := by nlinarith
  calc n / q = (d * q) / q := by rw [hmul]
    _ = d := Nat.mul_div_cancel d hq

private lemma odd_sigma_odd_iff_isSquare {u : ℕ} (hu : Odd u) :
    Odd (ArithmeticFunction.sigma 1 u) ↔ IsSquare u := by
  have hu_pos : 0 < u := Odd.pos hu
  rw [ArithmeticFunction.sigma_one_apply]
  by_cases hsq : IsSquare u
  · obtain ⟨r, rfl⟩ := hsq
    have hr_odd : Odd r := hu.of_dvd_nat ⟨r, rfl⟩
    have hr_div : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨⟨r, rfl⟩, by positivity⟩
    have hsplit := (Finset.add_sum_erase (r * r).divisors id hr_div).symm
    dsimp only [id] at hsplit
    simp only [show IsSquare (r * r) from ⟨r, rfl⟩, iff_true]
    rw [hsplit]
    have heven_rest : 2 ∣ ∑ d ∈ (r * r).divisors.erase r, d := by
      have hinv : ∀ d ∈ (r * r).divisors.erase r,
          (r * r / d) ∈ (r * r).divisors.erase r ∧ r * r / (r * r / d) = d ∧ r * r / d ≠ d := by
        intro d hd
        have hd_mem := Finset.mem_of_mem_erase hd
        have hd_ne : d ≠ r := Finset.ne_of_mem_erase hd
        obtain ⟨hddvd, hne0⟩ := Nat.mem_divisors.mp hd_mem
        have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hddvd
        have hq_mem : r * r / d ∈ (r * r).divisors :=
          Nat.mem_divisors.mpr ⟨⟨d, by linarith⟩, hne0⟩
        have hq_ne_r : r * r / d ≠ r := by
          intro hqr
          rw [hqr] at hmul
          have hr0 : 0 < r := Odd.pos hr_odd
          exact hd_ne (Nat.eq_of_mul_eq_mul_right hr0 hmul)
        have hq_ne_d : r * r / d ≠ d := by
          intro hqd
          rw [hqd] at hmul
          exact hd_ne (by nlinarith)
        exact ⟨Finset.mem_erase.mpr ⟨hq_ne_r, hq_mem⟩,
          div_div_eq_of_dvd hddvd hu_pos, hq_ne_d⟩
      have hpart : (r * r).divisors.erase r =
          ((r * r).divisors.filter (· < r)) ∪ ((r * r).divisors.filter (r < ·)) := by
        ext d
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hd⟩
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact Or.inl ⟨hd, h1⟩
          · exact Or.inr ⟨hd, h2⟩
        · rintro (⟨hd, h1⟩ | ⟨hd, h2⟩) <;> exact ⟨by omega, hd⟩
      have hdisj : Disjoint ((r * r).divisors.filter (· < r)) ((r * r).divisors.filter (r < ·)) := by
        rw [Finset.disjoint_filter]
        intro d _ h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hbij : ∑ d ∈ (r * r).divisors.filter (r < ·), d =
          ∑ d ∈ (r * r).divisors.filter (· < r), (r * r / d) := by
        symm
        refine Finset.sum_bij (fun d _ => r * r / d) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter] at hd ⊢
          have hmem := (hinv d (Finset.mem_erase.mpr ⟨by omega, hd.1⟩)).1
          have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1)
          exact ⟨Finset.mem_of_mem_erase hmem, by nlinarith⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          simp only [Finset.mem_filter] at hd₁ hd₂
          have h1 := (hinv d₁ (Finset.mem_erase.mpr ⟨by omega, hd₁.1⟩)).2.1
          have h2 := (hinv d₂ (Finset.mem_erase.mpr ⟨by omega, hd₂.1⟩)).2.1
          rw [← h1, ← h2, heq]
        · intro b hb
          simp only [Finset.mem_filter] at hb
          have hb_er : b ∈ (r * r).divisors.erase r := Finset.mem_erase.mpr ⟨by omega, hb.1⟩
          have hmul : b * (r * r / b) = r * r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb.1)
          have hq_lt : r * r / b < r := by
            by_contra hge
            have hle : (r + 1) * r ≤ b * (r * r / b) := Nat.mul_le_mul hb.2 (by omega)
            nlinarith
          refine ⟨r * r / b, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hinv b hb_er).1, hq_lt⟩,
            (hinv b hb_er).2.1⟩
        · intro _ _; rfl
      rw [hbij, ← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun d hd => ?_
      simp only [Finset.mem_filter] at hd
      have hd_odd : Odd d := hu.of_dvd_nat (Nat.dvd_of_mem_divisors hd.1)
      have hq_odd : Odd (r * r / d) :=
        hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1))
      exact (hd_odd.add_odd hq_odd).two_dvd
    obtain ⟨m, hm⟩ := heven_rest
    obtain ⟨k, hk⟩ := hr_odd
    exact ⟨k + m, by omega⟩
  · simp only [hsq, iff_false, Nat.not_odd_iff_even, even_iff_two_dvd]
    have hpart : u.divisors =
        (u.divisors.filter (fun d => d * d < u)) ∪ (u.divisors.filter (fun d => u < d * d)) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hne : d * d ≠ u := fun heq => hsq ⟨d, heq.symm⟩
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨hd, h1⟩
        · exact Or.inr ⟨hd, h2⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (u.divisors.filter (fun d => d * d < u))
        (u.divisors.filter (fun d => u < d * d)) := by
      rw [Finset.disjoint_filter]
      intro d _ h1 h2; omega
    conv_rhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have hbij : ∑ d ∈ u.divisors.filter (fun d => u < d * d), d =
        ∑ d ∈ u.divisors.filter (fun d => d * d < u), (u / d) := by
      symm
      refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        have hddvd := Nat.dvd_of_mem_divisors hd.1
        have hmul : d * (u / d) = u := Nat.mul_div_cancel' hddvd
        exact ⟨Nat.mem_divisors.mpr ⟨⟨d, by linarith⟩, by omega⟩, by nlinarith⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        have hm1 : d₁ * (u / d₁) = u := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁.1)
        have hm2 : d₂ * (u / d₂) = u := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂.1)
        rw [heq] at hm1
        have hpos : 0 < u / d₂ := by nlinarith
        exact Nat.eq_of_mul_eq_mul_right hpos (hm1.trans hm2.symm)
      · intro b hb
        simp only [Finset.mem_filter] at hb
        have hbdvd := Nat.dvd_of_mem_divisors hb.1
        have hmul : b * (u / b) = u := Nat.mul_div_cancel' hbdvd
        have hinv_b : u / (u / b) = b := div_div_eq_of_dvd hbdvd hu_pos
        exact ⟨u / b, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, by linarith⟩, by omega⟩,
          by
            by_contra hge
            have hle : b * b ≤ b * (u / b) := by nlinarith
            omega⟩, hinv_b⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    have hd_odd : Odd d := hu.of_dvd_nat (Nat.dvd_of_mem_divisors hd.1)
    have hq_odd : Odd (u / d) :=
      hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1))
    exact (hd_odd.add_odd hq_odd).two_dvd

private lemma sigma_double (n : ℕ) :
    (ArithmeticFunction.sigma 1 (2*n) : ZMod 2) =
      (ArithmeticFunction.sigma 1 n : ZMod 2) := by
  by_cases hn : n = 0
  · subst n; simp
  simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  symm
  apply Finset.sum_subset
  · intro d hd
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd 2, by omega⟩
  · intro d hd hnot
    apply (ZMod.natCast_eq_zero_iff d 2).mpr
    by_contra h2
    have hodd : Odd d := Nat.odd_iff.mpr (by omega)
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdn := hodd.coprime_two_right.dvd_mul_left.mp hdvd
    exact hnot (Nat.mem_divisors.mpr ⟨hdn,hn⟩)


open PowerSeries Finset

/-- logarithmic derivative relation F' = G * F -/
private def LD (F G : PowerSeries (ZMod 2)) : Prop := d⁄dX (ZMod 2) F = G * F

private lemma ld_one : LD 1 0 := by simp [LD, derivative_one]

private lemma ld_mul {F G H K : PowerSeries (ZMod 2)} (h1 : LD F G) (h2 : LD H K) : LD (F * H) (G + K) := by
  unfold LD at *
  rw [Derivation.leibniz, h1, h2, smul_eq_mul, smul_eq_mul]
  ring

private lemma ld_prod {ι : Type*} (s : Finset ι) (F G : ι → PowerSeries (ZMod 2)) (h : ∀ i ∈ s, LD (F i) (G i)) :
    LD (∏ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ld_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ld_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- log derivative of 1 - X^m -/
private noncomputable def g (m : ℕ) : PowerSeries (ZMod 2) := PowerSeries.mk fun i => -(if m ∣ i + 1 then (m : (ZMod 2)) else 0)

private lemma ld_factor (m : ℕ) (hm : 1 ≤ m) : LD (1 - X ^ m) (g m) := by
  unfold LD
  ext i
  rw [coeff_derivative, mul_sub, mul_one, map_sub, map_sub, coeff_mul_X_pow', coeff_one, coeff_X_pow]
  simp only [g, coeff_mk]
  by_cases him : m ≤ i
  · rw [if_pos him]
    have h1 : i + 1 = (i - m + 1) + m := by omega
    have h2 : (m ∣ i + 1 ↔ m ∣ i - m + 1) := by rw [h1, Nat.dvd_add_self_right]
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [h2]
    simp
  · rw [if_neg him, if_neg (by omega)]
    by_cases hi : i + 1 = m
    · rw [if_pos hi, if_pos (by rw [hi])]
      rw [← hi]; push_cast; ring
    · rw [if_neg hi, if_neg]
      · simp
      · intro h
        exact hi (Nat.le_antisymm (by omega) (Nat.le_of_dvd (by omega) h))

private lemma sum_Icc_dvd (d m N : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ k ∈ Icc 1 N, (if d * k ∣ m then ((d * k : ℕ) : (ZMod 2)) else 0)
      = if d ∣ m then (d : (ZMod 2)) * (ArithmeticFunction.sigma 1 (m / d) : (ZMod 2)) else 0 := by
  rw [← Finset.sum_filter]
  by_cases hdm : d ∣ m
  · rw [if_pos hdm]
    obtain ⟨t, rfl⟩ := hdm
    have ht0 : t ≠ 0 := by rintro rfl; simp at hm
    have hfil : (Icc 1 N).filter (fun k => d * k ∣ d * t) = t.divisors := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      rw [Nat.mul_dvd_mul_iff_left (by omega)]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, ht0⟩
      · rintro ⟨h, _⟩
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) h
        have h2 : t ≤ d * t := Nat.le_mul_of_pos_left t (by omega)
        have h3 : 0 < k := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero ht0)
        exact ⟨⟨h3, by omega⟩, h⟩
    rw [hfil, Nat.mul_div_cancel_left t (by omega), ArithmeticFunction.sigma_one_apply,
      Nat.cast_sum, Finset.mul_sum]
    push_cast; rfl
  · rw [if_neg hdm, Finset.sum_eq_zero]
    intro k hk
    exact absurd ((Dvd.intro k rfl).trans (Finset.mem_filter.1 hk).2) hdm



private noncomputable def ef (N : ℕ) : PowerSeries (ZMod 2) :=
  ∏ k ∈ Icc 1 N, (1 - X ^ k)

private lemma ef_range (N : ℕ) :
    ef N = ∏ k ∈ range N, (1 - (X : PowerSeries (ZMod 2)) ^ (k+1)) := by
  induction N with
  | zero => simp [ef]
  | succ N ih =>
    rw [ef, Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ← ih]
    rfl

private lemma ef_coeff (j N : ℕ) (h : j ≤ N) : (ef N).coeff j = qg.coeff j := by
  rw [ef_range]; exact qr j N h

private noncomputable def eg : PowerSeries (ZMod 2) :=
  mk fun i => -(ArithmeticFunction.sigma 1 (i+1) : ZMod 2)

private lemma eg_coeff (N i : ℕ) (h : i+1 ≤ N) :
    coeff i (∑ k ∈ Icc 1 N, g k) = coeff i eg := by
  rw [map_sum]
  simp only [g, eg, coeff_mk]
  rw [Finset.sum_neg_distrib]
  have hsum := sum_Icc_dvd 1 (i+1) N (by omega) (by omega) h
  simpa using congrArg Neg.neg hsum

private lemma euler_ld : LD qg eg := by
  unfold LD
  ext n
  have hf : LD (ef (n+1)) (∑ k ∈ Icc 1 (n+1), g k) :=
    ld_prod _ _ _ fun k hk => ld_factor k (Finset.mem_Icc.mp hk).1
  have h := congrArg (coeff n) hf
  change coeff n (d⁄dX (ZMod 2) (ef (n+1))) = _ at h
  rw [coeff_derivative, coeff_mul, ef_coeff (n+1) (n+1) le_rfl] at h
  rw [coeff_derivative, coeff_mul, h]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 := Finset.Nat.antidiagonal.fst_lt hp
  have h2 := Finset.Nat.antidiagonal.snd_lt hp
  rw [eg_coeff (n+1) p.1 (by omega), ef_coeff p.2 (n+1) (by omega)]

private noncomputable def sig : PowerSeries (ZMod 2) :=
  mk fun k => if k=0 then 1 else (ArithmeticFunction.sigma 1 k : ZMod 2)

private lemma sig_eg : sig = 1 + X * eg := by
  ext n
  rcases n with _ | n
  · simp [sig]
  · rw [map_add, coeff_succ_X_mul]
    simp only [sig, eg, coeff_mk, Nat.succ_ne_zero, if_false, coeff_one, zero_add]
    exact (neg_eq_iff_add_eq_zero.mpr (rg _)).symm

private lemma euler_sigma : sig * qg = qg + X * (d⁄dX (ZMod 2) qg) := by
  rw [sig_eg, add_mul, one_mul, mul_assoc, ← euler_ld]

private lemma euler_const : constantCoeff qg = 1 := by
  have h := qr 0 0 le_rfl
  simpa using h.symm

private lemma sigma_artin : sig ^ 2 + sig = qm := by
  ext n
  rw [map_add, q6, qb]
  simp only [sig, qm, coeff_mk]
  by_cases hn : n=0
  · subst n; norm_num; exact CharTwo.two_eq_zero
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, if_neg hn, if_neg (by omega : ¬ (n%2 = 1 ∧ n.sqrt^2=n))]
    have hn2 : n/2 ≠ 0 := by omega
    rw [if_neg hn2, ← sigma_double (n/2), Nat.mul_div_cancel' h2, rg]
  · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    rw [if_neg h2, if_neg hn, zero_add]
    have hs := odd_sigma_odd_iff_isSquare hodd
    have his : IsSquare n ↔ n.sqrt^2 = n := by
      constructor
      · rintro ⟨a, rfl⟩; rw [Nat.sqrt_eq]; ring
      · intro h; exact ⟨n.sqrt, by nlinarith⟩
    have hz : (ArithmeticFunction.sigma 1 n : ZMod 2) = 1 ↔ n.sqrt^2=n := by
      rw [ZMod.natCast_eq_one_iff_odd, hs, his]
    have hm : n%2=1 := Nat.odd_iff.mp hodd
    simp only [hm, true_and]
    by_cases hsq : n.sqrt^2=n
    · rw [if_pos hsq]; exact hz.mpr hsq
    · rw [if_neg hsq]
      have hnodd : ¬ Odd (ArithmeticFunction.sigma 1 n) := fun h => hsq (his.mp (hs.mp h))
      exact (Nat.not_odd_iff_even.mp hnodd).natCast_zmod_two


private noncomputable def eh : PowerSeries (ZMod 2) := qg + X * (d⁄dX (ZMod 2) qg)

private noncomputable def ej : PowerSeries (ZMod 2) := mk fun n => coeff (2*n) eh

private lemma eh_odd (n : ℕ) (hn : n%2=1) : coeff n eh = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  rw [eh, map_add, coeff_succ_X_mul, coeff_derivative]
  have hk : (k : ZMod 2) + 1 = 1 := by
    have hcast : (k : ZMod 2)=0 := (ZMod.natCast_eq_zero_iff k 2).mpr (by omega)
    rw [hcast, zero_add]
  rw [hk, mul_one, rg]

private lemma eh_square : eh = ej ^ 2 := by
  ext n
  rw [q6, qb]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn]
    simp only [ej, coeff_mk, Nat.mul_div_cancel' hn]
  · rw [if_neg hn]
    exact eh_odd n (by omega)

private lemma ej_const : constantCoeff ej = 1 := by
  simp only [ej, constantCoeff_mk, mul_zero, eh, map_add, map_mul, constantCoeff_X,
    zero_mul, add_zero, coeff_zero_eq_constantCoeff_apply]
  exact euler_const

private lemma inv_sigma_formula (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    a = qg * (ej⁻¹)^2 := by
  have h : ej^2 * a = qg := by
    rw [← eh_square]
    change (qg + X * d⁄dX (ZMod 2) qg)*a=qg
    rw [← euler_sigma]
    calc sig*qg*a = qg*(sig*a) := by ring
      _ = qg := by rw [ha, mul_one]
  have hj : ej * ej⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [ej_const]; exact one_ne_zero)
  calc a = (ej * ej⁻¹)^2 * a := by rw [hj, one_pow, one_mul]
    _ = (ej^2*a)*(ej⁻¹)^2 := by ring
    _ = qg*(ej⁻¹)^2 := by rw [h]

private lemma reciprocal_step (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    a = 1 + qm*a^2 := by
  have h := congrArg (fun z : PowerSeries (ZMod 2) => z*a^2) sigma_artin
  have hleft : (sig^2+sig)*a^2=1+a := by
    calc (sig^2+sig)*a^2 = (sig*a)^2+(sig*a)*a := by ring
      _ = 1+a := by rw [ha]; ring
  rw [hleft] at h
  have hone : (1 : PowerSeries (ZMod 2))+1=0 := by
    ext n; simp only [map_add, coeff_one]
    exact rg _
  calc a=1+(1+a) := by rw [← add_assoc, hone, zero_add]
    _ = 1+qm*a^2 := by rw [h]

private lemma ps_add_self (f : PowerSeries (ZMod 2)) : f+f=0 := by
  ext n; simp only [map_add, map_zero]; exact rg _

private lemma ps_add_sq (f h : PowerSeries (ZMod 2)) : (f+h)^2=f^2+h^2 := by
  rw [add_sq, two_mul, ps_add_self, zero_mul, add_zero]

private lemma reciprocal_dissection (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    a = 1 + qm + qm^3 + qm^7*a^8 := by
  have h := reciprocal_step a ha
  have h2 : a^2=1+qm^2*a^4 := by
    calc a^2=(1+qm*a^2)^2 := congrArg (fun z => z^2) h
      _ = 1+qm^2*a^4 := by rw [ps_add_sq, mul_pow]; ring
  have h4 : a^4=1+qm^4*a^8 := by
    calc a^4=(a^2)^2 := by ring
      _ = (1+qm^2*a^4)^2 := congrArg (fun z => z^2) h2
      _ = 1+qm^4*a^8 := by rw [ps_add_sq, mul_pow]; ring
  calc a=1+qm*a^2 := h
    _ = 1+qm+qm^3+qm^7*a^8 := by rw [h2, h4]; ring

private lemma delta_euler : qm = X*qg^24 := by
  have h := q1 (qg^3) 3
  change (qg^3)^8=qc 8 (qg^3) at h
  calc qm=X*qc 8 (qg^3) := deltaPS_eq
    _ = X*((qg^3)^8) := congrArg (fun f => X*f) h.symm
    _ = X*qg^24 := congrArg (fun f => X*f) (pow_mul qg 3 8).symm

private lemma reciprocal_residual (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    qm^7*a^8 = X^7*(qg^11*ej⁻¹)^16 := by
  rw [delta_euler, inv_sigma_formula a ha]
  ring

private lemma power_coeff_zero (f : PowerSeries (ZMod 2)) (r n : ℕ) (hn : ¬2^r ∣ n) :
    coeff n (f^(2^r))=0 := by
  rw [q1, qb, if_neg hn]

private lemma final_vanish (a : PowerSeries (ZMod 2)) (ha : sig*a=1) (m : ℕ) :
    coeff (16*m+15) a=0 := by
  rw [reciprocal_dissection a ha, reciprocal_residual a ha]
  simp only [map_add, coeff_one, show ¬16*m+15=0 by omega, if_false, zero_add]
  have h1 : coeff (16*m+15) qm=0 := by
    rw [deltaPS_eq, show 16*m+15=(16*m+14)+1 by omega, coeff_succ_X_mul, qb,
      if_neg (by omega)]
  have h3 : coeff (16*m+15) (qm^3)=0 := by
    rw [delta_euler, mul_pow, coeff_X_pow_mul', if_pos (by omega)]
    have he : (qg^24)^3=(qg^9)^8 := by ring
    rw [he]
    exact power_coeff_zero (qg^9) 3 _ (by norm_num; omega)
  have h7 : coeff (16*m+15) (X^7*(qg^11*ej⁻¹)^16)=0 := by
    rw [coeff_X_pow_mul', if_pos (by omega)]
    exact power_coeff_zero _ 4 _ (by norm_num; omega)
  rw [h1,h3,h7]; rfl




private lemma delta_support (k : ℕ) (hk : coeff k qm ≠ 0) :
    k%8=1 ∧ IsSquare k := by
  simp only [qm, coeff_mk] at hk
  split_ifs at hk with h
  · obtain ⟨hodd,hsq⟩ := h
    constructor
    · have hmod : (k.sqrt%8)^2%8=k%8 := by rw [← Nat.pow_mod, hsq]
      have hlt : k.sqrt%8<8 := Nat.mod_lt _ (by omega)
      interval_cases hval : k.sqrt%8 <;> norm_num [hval] at hmod <;> omega
    · exact ⟨k.sqrt, by nlinarith⟩
  · exact False.elim (hk rfl)

private lemma cube_support (k : ℕ) (hk : coeff k (qm^3) ≠ 0) :
    k%8=3 ∧ ∃ a b : ℕ, k=2*a^2+b^2 := by
  rw [show qm^3=qm^2*qm by ring, q6, coeff_mul] at hk
  obtain ⟨p,hp,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hne
  rw [qb] at ha
  by_cases hd : 2 ∣ p.1
  · rw [if_pos hd] at ha
    obtain ⟨hamod,a,haeq⟩ := delta_support (p.1/2) ha
    obtain ⟨hbmod,b,hbeq⟩ := delta_support p.2 hb
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hp
    have hdiv := Nat.mul_div_cancel' hd
    constructor
    · omega
    · refine ⟨a,b,?_⟩
      nlinarith
  · rw [if_neg hd] at ha
    exact False.elim (ha rfl)

private lemma residual_support (f : PowerSeries (ZMod 2)) (k : ℕ)
    (hk : coeff k (X^7*f^16) ≠ 0) : k%16=7 := by
  rw [coeff_X_pow_mul'] at hk
  by_cases hn : 7 ≤ k
  · rw [if_pos hn] at hk
    have hd : 16 ∣ k-7 := by
      by_contra hd
      exact hk (power_coeff_zero f 4 _ hd)
    omega
  · rw [if_neg hn] at hk
    exact False.elim (hk rfl)

private lemma structural (a : PowerSeries (ZMod 2)) (ha : sig*a=1) (k : ℕ)
    (hk : coeff k a ≠ 0) :
    k=0 ∨ (k%8=1 ∧ IsSquare k) ∨
      (k%8=3 ∧ ∃ a b : ℕ, k=2*a^2+b^2) ∨ k%16=7 := by
  by_cases h0 : k=0
  · exact Or.inl h0
  right
  by_cases h1 : coeff k qm ≠ 0
  · exact Or.inl (delta_support k h1)
  right
  by_cases h3 : coeff k (qm^3) ≠ 0
  · exact Or.inl (cube_support k h3)
  right
  apply residual_support (qg^11*ej⁻¹) k
  rw [reciprocal_dissection a ha, reciprocal_residual a ha] at hk
  simp only [map_add, coeff_one, if_neg h0, zero_add, not_not.mp h1,
    not_not.mp h3] at hk
  simpa using hk

end OMA.PartitionParityBellaicheNicolasEvenR2H1

theorem OMA.solution : OMA.R_oeis_a192628_R1.H1 := by
  intro k hk
  apply OMA.PartitionParityBellaicheNicolasEvenR2H1.structural
    OMA.S_oeis_a192628.Sigma⁻¹ ?_ k hk
  change OMA.S_oeis_a192628.Sigma * OMA.S_oeis_a192628.Sigma⁻¹ = 1
  apply PowerSeries.mul_inv_cancel
  simp [OMA.S_oeis_a192628.Sigma]
