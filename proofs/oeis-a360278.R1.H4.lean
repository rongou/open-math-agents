import OMAReductions.R_oeis_a360278_R1
import Mathlib

-- Step oeis-a360278.R1.H4: hypothesis H4 of reduction oeis-a360278.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a360278


namespace OMA.AuxStep

def f (i : ℕ) : ℤ := Nat.fib i

lemma recF (i : ℕ) : f (i + 2) = f i + f (i + 1) := by
  simp [f, Nat.fib_add_two]

lemma sums (n : ℕ) :
    f (n+1)^2 - f n * f (n+1) - f n^2 = 1 - 2 * (↑(n % 2) : ℤ) ∧
    (∑ i : Fin n, f i * f i) = f n * f (n+1) - f n^2 ∧
    (∑ i : Fin n, f i * f (i.val+1)) = f n^2 - (↑(n % 2) : ℤ) ∧
    (∑ i : Fin n, f (i.val+1) * f (i.val+1)) = f n * f (n+1) := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    obtain ⟨hc, hx, hz, hy⟩ := ih
    have hp : (↑((n+1) % 2) : ℤ) = 1 - (↑(n % 2) : ℤ) := by omega
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, hx, hz, hy,
      recF n, hp]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_oeis_a360278_R1.H4 := by
  intro n _
  let A : Matrix (Fin n) (Fin 2) ℤ := Matrix.of fun i => ![f i, f (i.val+1)]
  let B : Matrix (Fin 2) (Fin n) ℤ := Matrix.of fun j i => ![f (i.val+1), f (i.val+2)] j
  have he : OMA.S_oeis_a360278.D (fun m => (Nat.fib m : ℤ)) n = (A * B + 1).det := by
    unfold OMA.S_oeis_a360278.D
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two, A, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show i.val + 1 + (j.val + 1) = i.val + (j.val + 1) + 1 by omega, Nat.fib_add]
    simp [f]
  rw [he, Matrix.det_mul_add_one_comm, Matrix.det_fin_two]
  obtain ⟨hc, hx, hz, hy⟩ := sums n
  have hr : (∑ i : Fin n, f (i.val+1) * f i) = f n^2 - (↑(n % 2) : ℤ) := by
    simpa only [mul_comm] using hz
  have hp : (↑(n % 2) : ℤ)^2 = (↑(n % 2) : ℤ) := by
    rcases show n % 2 = 0 ∨ n % 2 = 1 by omega with h | h <;> simp [h]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, A, B, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, recF, add_mul, Finset.sum_add_distrib,
    hx, hy, hz, hr, ↓reduceIte, zero_ne_one, one_ne_zero]
  change _ = f (n+1)^2 + (↑(n % 2) : ℤ)
  linear_combination -(1 + f n^2) * hc + hp
