import OMAStatements.S_mo_396237
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open ArithmeticFunction

private noncomputable def Lmul (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n * f n, by simp⟩

private lemma Lmul_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    Lmul f n = Real.log n * f n := rfl

private lemma Lmul_mul (f g : ArithmeticFunction ℝ) :
    Lmul (f * g) = Lmul f * g + f * Lmul g := by
  ext n
  simp only [Lmul_apply, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hmem := Nat.mem_divisorsAntidiagonal.mp hx
  have hx1 : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hmem.2 (by simp [← hmem.1, h]))
  have hx2 : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hmem.2 (by simp [← hmem.1, h]))
  have hlog : Real.log (n : ℝ) = Real.log (x.1 : ℝ) + Real.log (x.2 : ℝ) := by
    rw [← hmem.1, Nat.cast_mul, Real.log_mul hx1 hx2]
  rw [hlog]
  ring

private lemma Lmul_zeta : Lmul (zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp [Lmul_apply, ArithmeticFunction.log_apply, ArithmeticFunction.zeta_apply, hn]

theorem OMA.solution : type_of% @OMA.S_mo_396237.main := by
  intro n _
  have h1 : Lmul ArithmeticFunction.log = (Lmul Λ + Λ * Λ) * (zeta : ArithmeticFunction ℝ) := by
    calc Lmul ArithmeticFunction.log
        = Lmul (Λ * (zeta : ArithmeticFunction ℝ)) := by rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      _ = Lmul Λ * (zeta : ArithmeticFunction ℝ) + Λ * Lmul (zeta : ArithmeticFunction ℝ) := Lmul_mul _ _
      _ = Lmul Λ * (zeta : ArithmeticFunction ℝ) + Λ * (Λ * (zeta : ArithmeticFunction ℝ)) := by
          rw [Lmul_zeta, ← ArithmeticFunction.vonMangoldt_mul_zeta]
      _ = (Lmul Λ + Λ * Λ) * (zeta : ArithmeticFunction ℝ) := by rw [add_mul, mul_assoc]
  have h2 : Lmul ArithmeticFunction.log * (moebius : ArithmeticFunction ℝ) = Lmul Λ + Λ * Λ := by
    rw [h1, mul_assoc, mul_comm (zeta : ArithmeticFunction ℝ),
      ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  have h3 := congrArg (fun f : ArithmeticFunction ℝ => f n) h2.symm
  simp only [ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply, Lmul_apply,
    ArithmeticFunction.log_apply] at h3
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => Λ a * Λ b),
      Nat.sum_divisorsAntidiagonal (f := fun a b => (Real.log a * Real.log a) * (moebius : ArithmeticFunction ℝ) b)] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sq, ArithmeticFunction.intCoe_apply]
