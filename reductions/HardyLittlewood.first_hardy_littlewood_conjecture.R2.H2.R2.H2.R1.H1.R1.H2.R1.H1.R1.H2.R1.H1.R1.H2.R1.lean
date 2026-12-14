import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1: Type Ib Average Divisor-Interchange Reduction

This reduction applies `sum_typeIb_interchange` with constant weight `g := fun _ => 1`
to the Type Ib average over an arithmetic progression in
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2`, and splits each filtered progression
count `((S.filter (fun n => U < n + c ∧ b * d ∣ (n + c))).card : ℝ)` into its main term
`(N : ℝ) / ((W * (b * d) : ℕ) : ℝ)` plus its rounding remainder:
- `H1`: Pure Moebius-von Mangoldt harmonic `O(1)` bound.
- `H2`: Elementary arithmetic-progression count rounding remainder bound.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Pure Moebius-von Mangoldt harmonic `O(1)` bound over divisors coprime to `W`. -/
def H1 : Prop :=
  ∀ W : ℕ, 0 < W →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |((W.totient : ℝ) / ((W : ℝ) * (W : ℝ))) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            (μ d : ℝ) * Λ b / ((b * d : ℕ) : ℝ)| ≤ C

/-- Elementary arithmetic-progression count rounding remainder bound for the Type Ib average. -/
def H2 : Prop :=
  ∀ (W c : ℕ), 0 < W → ∀ (r : ZMod W), IsUnit (r + (c : ZMod W)) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      |((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            (μ d : ℝ) * Λ b *
              (((S.filter (fun n => U < n + c ∧ b * d ∣ (n + c))).card : ℝ) -
                (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| ≤ C

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 W c hW r hunit
  obtain ⟨C1, hC1pos, hC1ev⟩ := hH1 W hW
  obtain ⟨C2, hC2pos, hC2ev⟩ := hH2 W c hW r hunit
  refine ⟨C1 + C2, add_pos hC1pos hC2pos, ?_⟩
  filter_upwards [hC1ev, hC2ev] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  dsimp only at h1N h2N ⊢
  have hinter :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.sum_typeIb_interchange
      W U c r hunit S (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hinter
  set M : ℝ :=
    ((W.totient : ℝ) / ((W : ℝ) * (W : ℝ))) *
      ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b / ((b * d : ℕ) : ℝ)
  set E : ℝ :=
    ((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
      ∑ b ∈ D, ∑ d ∈ D,
        (μ d : ℝ) * Λ b *
          (((S.filter (fun n => U < n + c ∧ b * d ∣ (n + c))).card : ℝ) -
            (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))
  have hWne : (W : ℝ) ≠ 0 := by positivity
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hN1pos.ne'
  have hsplit :
      (∑ n ∈ S,
        if U < n + c then
          -((W.totient : ℝ) / (W : ℝ)) *
            ∑ a ∈ (n + c).divisors.filter (fun a => (n + c) / a ≤ U),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + c) / a)
        else 0) / ((N + 1 : ℕ) : ℝ) =
      -(((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * M + E) := by
    rw [hinter]
    have hsum_split :
        ∑ b ∈ D, ∑ d ∈ D,
          (μ d : ℝ) * Λ b * ((S.filter (fun n => U < n + c ∧ b * d ∣ (n + c))).card : ℝ) =
        ((N : ℝ) / (W : ℝ)) * (∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b / ((b * d : ℕ) : ℝ)) +
          ∑ b ∈ D, ∑ d ∈ D,
            (μ d : ℝ) * Λ b *
              (((S.filter (fun n => U < n + c ∧ b * d ∣ (n + c))).card : ℝ) -
                (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      push_cast
      field_simp [hWne]
      ring
    rw [hsum_split]
    dsimp only [M, E]
    field_simp [hWne, hN1ne]
  rw [hsplit, abs_neg]
  have hratio_nonneg : 0 ≤ (N : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
  have hratio_le : (N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hN1pos]
    exact_mod_cast Nat.le_succ N
  calc
    |((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * M + E|
        ≤ |((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * M| + |E| := abs_add_le _ _
    _ = ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * |M| + |E| := by
          rw [abs_mul, abs_of_nonneg hratio_nonneg]
    _ ≤ 1 * C1 + C2 := by
          gcongr
    _ = C1 + C2 := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
