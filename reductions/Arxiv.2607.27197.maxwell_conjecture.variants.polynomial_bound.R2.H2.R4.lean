import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2
import Mathlib.MeasureTheory.Constructions.Pi

/-! Reduce full-span Maxwell counting to one moving charge and visible equilibria. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R4

open Arxiv.«2607.27197» MeasureTheory Set
open scoped ENNReal

/-- Transfer any finite lower count to fixed tail sites in the cube and a
single uniformly sampled head, counting only equilibria where every tail force
has magnitude at most twice the head force magnitude. -/
def H1 : Prop :=
  ∃ B e : ℕ, ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective b → (∀ i, p i ≠ 0) →
    (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
    affineSpan ℝ (Set.range b) = ⊤ →
    ∀ k : ℕ, (k : ℕ∞) ≤ (equilibria p b).encard →
    ∃ (m s : ℕ) (w : ℝ) (q : Fin m → ℝ) (a : Fin m → Fin 3 → ℝ),
      0 < m ∧ w ≠ 0 ∧ (∀ j, q j ≠ 0) ∧ Function.Injective a ∧
      (∀ j i, a j i ∈ Icc 0 1) ∧ m + s + 1 ≤ B * (n + 1)^e ∧
      let μ := Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Icc 0 1))
      (1/2 : ℝ≥0∞)^s ≤ μ {v : Fin 3 → ℝ |
        (k : ℕ∞) ≤
          {x ∈ nondegenerateEquilibria (Fin.cons w q)
              (Fin.cons (WithLp.toLp 2 v) (fun j => WithLp.toLp 2 (a j))) |
            ∀ j, |q j| / ‖x - WithLp.toLp 2 (a j)‖^2 ≤
              2 * (|w| / ‖x - WithLp.toLp 2 v‖^2)}.encard}

/-- Bound a lower visible Morse count from the probability of its occurrence
when only the head moves. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (m s : ℕ), 0 < m → ∀ (w : ℝ) (q : Fin m → ℝ) (a : Fin m → Fin 3 → ℝ),
    w ≠ 0 → (∀ j, q j ≠ 0) → Function.Injective a → (∀ j i, a j i ∈ Icc 0 1) →
    ∀ k : ℕ, (let μ := Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Icc 0 1))
      (1/2 : ℝ≥0∞)^s ≤ μ {v : Fin 3 → ℝ |
        (k : ℕ∞) ≤
          {x ∈ nondegenerateEquilibria (Fin.cons w q)
              (Fin.cons (WithLp.toLp 2 v) (fun j => WithLp.toLp 2 (a j))) |
            ∀ j, |q j| / ‖x - WithLp.toLp 2 (a j)‖^2 ≤
              2 * (|w| / ‖x - WithLp.toLp 2 v‖^2)}.encard}) →
      k ≤ C * (m + s + 1)^16

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2.H2 := by
  rintro ⟨B,e,transfer⟩ ⟨C,count⟩
  refine ⟨C * B^16 * 2^(e*16), e*16, ?_⟩
  intro n hn p b hb hp hmorse hspan
  let M := C * B^16 * 2^(e*16) * n^(e*16)
  by_contra! hlarge
  have hsample : ((M + 1 : ℕ) : ℕ∞) ≤ (equilibria p b).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨m,s,w,q,a,hm,hw,hq,ha,hcube,hcost,hvol⟩ :=
    transfer n hn p b hb hp hmorse hspan (M+1) hsample
  have hn2 : n + 1 ≤ 2*n := by omega
  have hbound : C * (m+s+1)^16 ≤ M := by
    calc
      _ ≤ C * (B * (n+1)^e)^16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcost _)
      _ = C * B^16 * (n+1)^(e*16) := by simp [mul_pow,pow_mul,Nat.mul_assoc]
      _ ≤ C * B^16 * (2*n)^(e*16) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2 _)
      _ = M := by simp [M,mul_pow,Nat.mul_assoc]
  exact Nat.not_succ_le_self M ((count m s hm w q a hw hq ha hcube (M+1) hvol).trans hbound)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R4
