import OMAReductions.R_oeis_a360278_R1

/-!
# Proof of oeis-a360278.R1.H2
Reduction oeis-a360278.R1 by @eltociear.
The Hankel part f(j+k) is a rank-2 product U * V (addition formula), so
det (1 + U V) = det (1 + V U) is a 2 x 2 determinant of sums of Fibonacci-type products,
whose closed forms follow by induction from Cassini's identity.
-/

namespace OMA.R_oeis_a360278_R1.ProofHX
open OMA.S_oeis_a360278 Finset

/-- Fibonacci numbers in `ℤ`. -/
def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma F_zero : F 0 = 0 := by simp [F]
lemma F_one : F 1 = 1 := by simp [F]
lemma F_two : F 2 = 1 := by simp [F]
lemma F_add_two (n : ℕ) : F (n + 2) = F (n + 1) + F n := by
  simp only [F, Nat.fib_add_two]; push_cast; ring

/-- Parity of `n` as an integer. -/
def e (n : ℕ) : ℤ := ((n % 2 : ℕ) : ℤ)

lemma e_zero : e 0 = 0 := by simp [e]
lemma e_succ (n : ℕ) : e (n + 1) = 1 - e n := by
  have h : (n + 1) % 2 + n % 2 = 1 := by omega
  have h' : (((n + 1) % 2 : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ) = 1 := by exact_mod_cast h
  unfold e; linarith
lemma e_sq (n : ℕ) : e n ^ 2 = e n := by
  unfold e
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> norm_num

/-- Cassini's identity, in the form used below. -/
lemma cassini (n : ℕ) : F (n + 1) ^ 2 - F n * F (n + 1) - F n ^ 2 = 1 - 2 * e n := by
  induction n with
  | zero => simp [F_zero, F_one, e_zero]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by ring, F_add_two, e_succ]
    linear_combination -ih

/-- Addition formula for any sequence with the Fibonacci recurrence. -/
lemma gen_add (f : ℕ → ℤ) (hf : ∀ n, f (n + 2) = f (n + 1) + f n) (m n : ℕ) :
    f (m + n + 1) = f m * F n + f (m + 1) * F (n + 1) := by
  have key : ∀ n, f (m + n + 1) = f m * F n + f (m + 1) * F (n + 1) ∧
      f (m + n + 2) = f m * F (n + 1) + f (m + 1) * F (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [F_zero, F_one], ?_⟩
      have h1 := hf m
      simp only [add_zero, zero_add, F_one, F_two]
      rw [h1]; ring
    | succ n ih =>
      refine ⟨by rw [show m + (n + 1) + 1 = m + n + 2 by ring]; exact ih.2, ?_⟩
      have h1 := hf (m + n + 1)
      have h3 := F_add_two (n + 1)
      rw [show m + (n + 1) + 2 = m + n + 1 + 2 by ring, h1,
        show m + n + 1 + 1 = m + n + 2 by ring, ih.1, ih.2,
        h3, show n + 1 + 1 = n + 2 by ring, F_add_two n]
      ring
  exact (key n).1

/-- The determinant as a `2 × 2` determinant of sums. -/
lemma D_eq (u : ℕ → ℤ) (hu : ∀ n, u (n + 2) = u (n + 1) + u n) (n : ℕ) :
    D u n = (1 + ∑ i ∈ range n, F (i + 1) * u i) * (1 + ∑ i ∈ range n, F (i + 2) * u (i + 1)) -
      (∑ i ∈ range n, F (i + 1) * u (i + 1)) * (∑ i ∈ range n, F (i + 2) * u i) := by
  let U : Matrix (Fin n) (Fin 2) ℤ := Matrix.of fun j b => if b = 0 then u j else u (j + 1)
  let V : Matrix (Fin 2) (Fin n) ℤ := Matrix.of fun b k => if b = 0 then F (k + 1) else F (k + 2)
  have hM : (Matrix.of fun (j k : Fin n) =>
      u (((j : ℕ) + 1) + ((k : ℕ) + 1)) + if j = k then 1 else 0) = 1 + U * V := by
    ext j k
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, U, V,
      Matrix.of_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [show (j : ℕ) + 1 + ((k : ℕ) + 1) = (j : ℕ) + ((k : ℕ) + 1) + 1 by ring, gen_add u hu]
    ring
  unfold D
  rw [hM, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.mul_apply, U, V, Matrix.of_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, Matrix.one_apply_eq, Matrix.one_apply_ne (one_ne_zero (α := Fin 2)),
    Matrix.one_apply_ne (zero_ne_one (α := Fin 2)), zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) * u i) n,
    Fin.sum_univ_eq_sum_range (fun i => F (i + 2) * u (i + 1)) n,
    Fin.sum_univ_eq_sum_range (fun i => F (i + 1) * u (i + 1)) n,
    Fin.sum_univ_eq_sum_range (fun i => F (i + 2) * u i) n]


/-! Closed forms of the four sums for `u = F`. -/

lemma sFA (n : ℕ) : ∑ i ∈ range n, F (i + 1) * F i = F n ^ 2 - e n := by
  induction n with
  | zero => simp [F_zero, e_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, e_succ]
    linear_combination -cassini n

lemma sFB (n : ℕ) : ∑ i ∈ range n, F (i + 1) * F (i + 1) = F n * F (n + 1) := by
  induction n with
  | zero => simp [F_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, show n + 1 + 1 = n + 2 by ring, F_add_two]
    ring

lemma sFC (n : ℕ) : ∑ i ∈ range n, F (i + 2) * F i = F n * F (n + 1) - e n := by
  induction n with
  | zero => simp [F_zero, e_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, e_succ, show n + 1 + 1 = n + 2 by ring, F_add_two]
    linear_combination -cassini n

lemma sFD (n : ℕ) :
    ∑ i ∈ range n, F (i + 2) * F (i + 1) = F n ^ 2 + F n * F (n + 1) - e n := by
  induction n with
  | zero => simp [F_zero, e_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, e_succ, show n + 1 + 1 = n + 2 by ring, F_add_two]
    linear_combination -cassini n

end OMA.R_oeis_a360278_R1.ProofHX

namespace OMA.R_oeis_a360278_R1.ProofHX
open OMA.S_oeis_a360278 Finset

lemma L_rec (n : ℕ) : vP 1 (n + 2) = vP 1 (n + 1) + vP 1 n := by
  simp only [vP, one_mul]

/-- Lucas numbers in terms of Fibonacci numbers. -/
lemma L_eq (n : ℕ) : vP 1 n = 2 * F (n + 1) - F n := by
  have key : ∀ n, vP 1 n = 2 * F (n + 1) - F n ∧ vP 1 (n + 1) = 2 * F (n + 2) - F (n + 1) := by
    intro n
    induction n with
    | zero => refine ⟨?_, ?_⟩ <;> simp [vP, F_zero, F_one, F_two]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by ring, L_rec, ih.1, ih.2,
        show n + 2 + 1 = (n + 1) + 2 by ring, F_add_two (n + 1),
        show n + 1 + 1 = n + 2 by ring, F_add_two n]
      ring
  exact (key n).1

/-! Closed forms of the four sums for `u = vP 1`. -/

lemma sLA (n : ℕ) :
    ∑ i ∈ range n, F (i + 1) * vP 1 i = -F n ^ 2 + 2 * F n * F (n + 1) + e n := by
  induction n with
  | zero => simp [F_zero, e_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, e_succ, L_eq, show n + 1 + 1 = n + 2 by ring, F_add_two]
    linear_combination cassini n

lemma sLB (n : ℕ) :
    ∑ i ∈ range n, F (i + 1) * vP 1 (i + 1) = 2 * F n ^ 2 + F n * F (n + 1) - 2 * e n := by
  induction n with
  | zero => simp [F_zero, e_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, e_succ, L_eq, show n + 1 + 1 = n + 2 by ring, F_add_two]
    linear_combination (-2) * cassini n

lemma sLC (n : ℕ) :
    ∑ i ∈ range n, F (i + 2) * vP 1 i = 2 * F n ^ 2 + F n * F (n + 1) - e n := by
  induction n with
  | zero => simp [F_zero, e_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, e_succ, L_eq, show n + 1 + 1 = n + 2 by ring, F_add_two]
    linear_combination -cassini n

lemma sLD (n : ℕ) :
    ∑ i ∈ range n, F (i + 2) * vP 1 (i + 1) = F n ^ 2 + 3 * F n * F (n + 1) - 3 * e n := by
  induction n with
  | zero => simp [F_zero, e_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, e_succ, L_eq, show n + 1 + 1 = n + 2 by ring, F_add_two]
    linear_combination (-3) * cassini n

theorem solutionH2 : H2 := by
  intro n _
  show D (vP 1) n = vP 1 (n + 1) ^ 2 - 5 * e n
  rw [D_eq (vP 1) L_rec n, sLA, sLB, sLC, sLD, L_eq, show n + 1 + 1 = n + 2 by ring, F_add_two]
  linear_combination (5 * F n ^ 2 - 1) * cassini n + (-5) * e_sq n

end OMA.R_oeis_a360278_R1.ProofHX

theorem OMA.solution : OMA.R_oeis_a360278_R1.H2 := OMA.R_oeis_a360278_R1.ProofHX.solutionH2
