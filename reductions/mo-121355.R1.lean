import OMAStatements.S_mo_121355
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Continued fractions with two shifts

Credit: @gearashi

The matrix of a digit d sends a tail x to 1/(d+x). Splitting the final digit
and reversing the word give explicit matrices for both fixed words in the
source formulas. Their determinant identity conjugates the entire shifted
block to two ordinary digits. The remaining questions concern Lambert's
continued fraction and the passage from the block endpoints to all convergents.
-/

namespace OMA.R_mo_121355_R1

open OMA.S_mo_121355
private theorem block_identity {w : List ℕ} {p q a b : ℕ} (ho : Odd w.length)
    (hp : ∀ x ∈ w, 0 < x) (hc : continuant w = (p,q)) (ha : 0 < a) (hb : 0 < b) :
    let digit (d : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := !![0, 1; 1, (d : ℤ)]
    let shift (p q : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := !![1, (p : ℤ); 0, (q : ℤ)]
    let mat (w : List ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := (w.map digit).prod
    mat (splitLast w ++ [a-1] ++ splitLast w.reverse ++ [b-1]) * shift p q =
      shift p q * mat [q*a,q*b] := by
  let digit (d : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := !![0, 1; 1, (d : ℤ)]
  let shift (p q : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := !![1, (p : ℤ); 0, (q : ℤ)]
  let mat (w : List ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := (w.map digit).prod
  let reflection : (Matrix (Fin 2) (Fin 2) ℤ) := !![-1, 0; 1, 1]
  change mat (splitLast w ++ [a-1] ++ splitLast w.reverse ++ [b-1]) * shift p q = shift p q * mat [q*a,q*b]
  have digit_split {d : ℕ} (h : 0 < d) :
      digit (d-1) * digit 1 = digit d * reflection := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [digit, reflection, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_sub h]
    ring

  have reflection_sq : reflection * reflection = 1 := by
    decide

  have mat_reverse (w : List ℕ) : mat w.reverse = (mat w).transpose := by
    have symm_d (d : ℕ) : (digit d).transpose = digit d := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp [mat, Matrix.transpose_list_prod, List.map_reverse, List.map_map, Function.comp_def, symm_d]

  have split_mat {w : List ℕ} (hne : w ≠ []) (hpos : ∀ x ∈ w, 0 < x) :
      mat (splitLast w) = mat w * reflection := by
    induction w using List.reverseRecOn with
    | nil => contradiction
    | append_singleton w d ih =>
      have hd := hpos d (by simp)
      simp [splitLast, mat, List.map_append, List.prod_append, Matrix.mul_assoc, ← digit_split hd]

  have mat_column (w : List ℕ) :
      (mat w 0 1, mat w 1 1) = (((continuant w).1 : ℤ), ((continuant w).2 : ℤ)) := by
    induction w with
    | nil => simp [mat, continuant]
    | cons a w ih =>
      have h0 := congrArg Prod.fst ih
      have h1 := congrArg Prod.snd ih
      simp [mat, continuant, Matrix.mul_apply, digit, Fin.sum_univ_two] at h0 h1 ⊢
      exact ⟨h1, by rw [h1,h0]; ring⟩

  have mat_det (w : List ℕ) : (mat w).det = (-1 : ℤ)^w.length := by
    induction w with
    | nil => simp [mat]
    | cons a w ih =>
      change (digit a * mat w).det = (-1 : ℤ) ^ (w.length+1)
      rw [Matrix.det_mul, ih, pow_succ]
      simp [digit,Matrix.det_fin_two_of]

  have block_algebra {p q a b : ℕ} (ha : 0 < a) (hb : 0 < b)
      (u v : ℤ) (det : u * q - (p : ℤ) * v = 1) :
      let m : (Matrix (Fin 2) (Fin 2) ℤ) := !![u, (p : ℤ); v, (q : ℤ)]
      m * digit (a-1) * (reflection.transpose * m.transpose * reflection) *
        digit (b-1) * shift p q = shift p q * (digit (q*a) * digit (q*b)) := by
    dsimp only
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [digit, reflection, shift, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_mul, Nat.cast_one] <;>
      simp
    · linear_combination det
    · linear_combination ((p : ℤ) + (q : ℤ) * b) * det
    · ring
    · linear_combination (q : ℤ) * det

  have hne : w ≠ [] := by rintro rfl; simp at ho
  have posR : ∀ x ∈ w.reverse, 0 < x := by simpa using hp
  let m := mat (splitLast w)
  have m_def : m = mat w * reflection := split_mat hne hp
  have mr : mat w = m * reflection := by rw [m_def, Matrix.mul_assoc, reflection_sq, mul_one]
  have hrev : mat (splitLast w.reverse) = reflection.transpose * m.transpose * reflection := by
    rw [split_mat (by simpa using hne) posR, mat_reverse, mr, Matrix.transpose_mul]
  have hcol := mat_column w
  rw [hc] at hcol
  have h0 : m 0 1 = p := by simpa [m_def,reflection,Matrix.mul_apply,Fin.sum_univ_two] using congrArg Prod.fst hcol
  have h1 : m 1 1 = q := by simpa [m_def,reflection,Matrix.mul_apply,Fin.sum_univ_two] using congrArg Prod.snd hcol
  have hdet : m.det = 1 := by
    rw [m_def, Matrix.det_mul, mat_det, ho.neg_one_pow]
    norm_num [reflection, Matrix.det_fin_two_of]
  rw [Matrix.det_fin_two, h0, h1] at hdet
  have entries : m = !![m 0 0, (p : ℤ); m 1 0, (q : ℤ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | rfl
  have hu := block_algebra ha hb (m 0 0) (m 1 0) hdet
  dsimp only at hu
  rw [← entries, ← hrev] at hu
  change mat _ * _ = _ * mat _
  simpa only [m,mat,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one] using hu


/-- The two tails of Lambert's continued fraction, with no intervening word. -/
def H1 : Prop :=
  ∀ q s t : ℕ, 0 < q → 0 < s → 0 < t →
    let z : ℝ := 1 / (q * Real.sqrt ((s : ℝ) * t))
    let r : ℝ := Real.sqrt ((t : ℝ) / s)
    Filter.Tendsto (convergent 0 (fun j =>
      [q * (s * (4*j+1)), q * (t * (4*j+3))]))
      Filter.atTop (nhds (r * Real.tanh z)) ∧
    Filter.Tendsto (convergent 0 (fun j =>
      [q * (s * (4*j+3)), q * (t * (4*j+5))]))
      Filter.atTop (nhds (r / Real.tanh z - q * t))

/-- Transfer convergence through an affine change of variable that intertwines
each pair of digits. Finite blocks may contain zeros. -/
def H2 : Prop :=
  let digit (d : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := !![0, 1; 1, (d : ℤ)]
  let shift (p q : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := !![1, (p : ℤ); 0, (q : ℤ)]
  let mat (w : List ℕ) : (Matrix (Fin 2) (Fin 2) ℤ) := (w.map digit).prod
  ∀ (p q b : ℕ), 0 < p → p < q →
  ∀ (a c : ℕ → ℕ) (w : ℕ → List ℕ),
    (∀ j, 0 < a j) → (∀ j, 0 < c j) →
    (∀ j, w j ≠ []) →
    (∀ j, mat (w j) * shift p q = shift p q * mat [q * a j, q * c j]) →
  ∀ L : ℝ,
    Filter.Tendsto (convergent 0 (fun j => [q * a j, q * c j])) Filter.atTop (nhds L) →
    Filter.Tendsto (convergent b w) Filter.atTop (nhds ((b : ℝ) + p / q + L / q))

theorem main : H1 → H2 → type_of% @OMA.S_mo_121355.main := by
  intro lambert transfer p q s t word hp hpq _ hs ht hw hd hc
  have hq : 0 < q := lt_trans hp hpq
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  obtain ⟨first,second⟩ := lambert q s t hq hs ht
  constructor
  · have result := transfer p q 0 hp hpq (fun j => s * (4*j+1)) (fun j => t * (4*j+3))
        (fun j => splitLast word ++ [s*(4*j+1)-1] ++ splitLast word.reverse ++ [t*(4*j+3)-1])
        (fun j => Nat.mul_pos hs (by omega)) (fun j => Nat.mul_pos ht (by omega))
        (fun j => by simp) (fun j => block_identity hw hd hc
          (Nat.mul_pos hs (by omega)) (Nat.mul_pos ht (by omega))) _ first
    convert result using 2
    push_cast
    ring
  · have result := transfer p q t hp hpq (fun j => s * (4*j+3)) (fun j => t * (4*j+5))
        (fun j => splitLast word ++ [s*(4*j+3)-1] ++ splitLast word.reverse ++ [t*(4*j+5)-1])
        (fun j => Nat.mul_pos hs (by omega)) (fun j => Nat.mul_pos ht (by omega))
        (fun j => by simp) (fun j => block_identity hw hd hc
          (Nat.mul_pos hs (by omega)) (Nat.mul_pos ht (by omega))) _ second
    convert result using 2
    field_simp [hqr]
    ring

end OMA.R_mo_121355_R1