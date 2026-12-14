import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1
import Mathlib

/-!
A geometric route to the large-range odd-partition bound. Ono and Swaminathan's
Theorem 1 bounds the first odd quadratic witness in terms of a class number.
The reduced-form bound for that class number gives H1. H2 counts the witnesses
for an arbitrary predicate by a squarefree-discriminant and reduced-form estimate.
See https://arxiv.org/abs/2509.09553. Credit: @romius
-/

open Real

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2

private lemma cutoff_scales {x : ℝ} (hx : exp (exp 24)/8 < x) :
    20000000000000 ≤ x ∧ 20449 ≤ log x := by
  have twoexp : (2:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have bound (k : ℕ) : (2:ℝ)^k ≤ exp (k:ℝ) := by
    calc _ ≤ (exp 1)^k := pow_le_pow_left₀ (by norm_num) twoexp k
         _ = _ := by rw [← exp_nat_mul]; simp
  have e24 := bound 24
  norm_num at e24
  constructor
  · calc (20000000000000:ℝ) ≤ (2:ℝ)^50/8 := by norm_num
         _ ≤ exp 50 / 8 := div_le_div_of_nonneg_right (by simpa using bound 50) (by norm_num)
         _ ≤ exp (exp 24) / 8 := by gcongr; linarith
         _ ≤ x := hx.le
  · have hh := log_le_log (show 0<exp (exp 24)/8 by positivity) hx.le
    rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hh
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)]

/-- An odd partition value at a quadratic index with a reduced-form bound on its multiplier. -/
def H1 : Prop :=
  ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 → ∃ m : ℕ, m.Coprime 6 ∧
    m ≤ 12 * {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard + 2 ∧
    Odd (Nat.partitionNumber ((D*m^2+1)/24))

/-- Effective counting principle for arbitrary predicates admitting the quadratic witnesses. -/
def H2 : Prop :=
  ∀ f : ℕ → Prop,
    (∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 → ∃ m : ℕ, m.Coprime 6 ∧
      m ≤ 12 * {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard + 2 ∧
      f ((D*m^2+1)/24)) →
    ∀ x : ℝ, 20000000000000 ≤ x →
      sqrt x ≤ 510 * ({n : ℕ | (n:ℝ) ≤ x ∧ f n}.ncard:ℝ)

theorem main : H1 → H2 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1.H2 := by
  intro hp hg x _hx hcut
  obtain ⟨hx,hL⟩ := cutoff_scales hcut
  let L := log x
  let N := ({n : ℕ | (n:ℝ) ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard:ℝ)
  let h := ⌈log L / 8⌉₊
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hll : 0 ≤ log L := log_nonneg (by dsimp [L]; linarith)
  have hlo : log L / 8 ≤ (h:ℝ) := Nat.le_ceil _
  have hhi : (h:ℝ) < log L / 8 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hroot : 143 ≤ sqrt L := (Real.le_sqrt (by norm_num) hL0.le).mpr (by dsimp [L]; linarith)
  have he : exp ((h:ℝ)-2) ≤ sqrt L := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hL0]
    exact exp_le_exp.mpr (by linarith)
  have hcount : sqrt x ≤ 510*N := hg (fun n => Odd (Nat.partitionNumber n)) hp x hx
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨h,by change log L ≤ _; linarith,?_⟩
  change 0.28 * exp ((h:ℝ)-2) * sqrt x / L ≤ N
  rw [div_le_iff₀ hL0]
  calc _ ≤ 0.28 * sqrt L * (510*N) := by gcongr
       _ = (0.28*510)*sqrt L*N := by ring
       _ ≤ sqrt L*sqrt L*N := mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)) hN0
       _ = N*L := by rw [← sq,Real.sq_sqrt hL0.le]; ring

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2
