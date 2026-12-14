import OMAStatements.S_arxiv_2111_11903
import Mathlib
open PowerSeries

private lemma baseA (p : ℕ) : coeff 0 (catalanSeries^p) = 1 := by simp [coeff_zero_eq_constantCoeff, catalanSeries]

private lemma catEq : catalanSeries = 1 + X * catalanSeries^2 := by
  ext n
  cases n with
  | zero => simp [catalanSeries, coeff_zero_eq_constantCoeff]
  | succ n => rw [map_add, coeff_succ_X_mul]; simp [pow_two, coeff_mul, catalanSeries, catalan_succ', coeff_one]

private lemma recA (d p : ℕ) : coeff (d+1) (catalanSeries^(p+1)) = coeff (d+1) (catalanSeries^p) + coeff d (catalanSeries^(p+2)) := by
  have h : catalanSeries^(p+1) = catalanSeries^p + X * catalanSeries^(p+2) := by
    conv_lhs => rw [pow_succ]; rhs; rw [catEq]
    ring
  rw [h, map_add, coeff_succ_X_mul]

private lemma ballot (d p : ℕ) : coeff (d+1) (catalanSeries^p) + (2*d+p+1).choose d = (2*d+p+1).choose (d+1) := by
  induction d generalizing p with
  | zero =>
    induction p with
    | zero => simp [coeff_one]
    | succ p ih => rw [recA, baseA]; simp_all
  | succ d ih =>
    induction p with
    | zero =>
      simp only [pow_zero, coeff_one, Nat.succ_ne_zero, if_false, zero_add, Nat.add_zero]
      convert Nat.choose_symm (n := 2*(d+1)+1) (k := d+1+1) (by omega) using 2 <;> omega
    | succ p hp =>
      rw [recA]
      have h := ih (p+2)
      rw [show 2*(d+1)+(p+1)+1 = (2*(d+1)+p+1)+1 by omega, Nat.choose_succ_succ (2*(d+1)+p+1) d, Nat.choose_succ_succ (2*(d+1)+p+1) (d+1)]
      rw [show 2*d+(p+2)+1 = 2*(d+1)+p+1 by omega] at h
      grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903.main := by
  intro n l hl
  cases hd : n-l with
  | zero => have : n=l := by omega
            simp [this, baseA]
  | succ d =>
    have h := ballot d (2*l)
    have e : 2*n = (2*d+2*l+1)+1 := by omega
    rw [e, Nat.choose_succ_succ]
    have g := Nat.choose_succ_right_eq (2*d+2*l+1) d
    rw [show 2*d+2*l+1-d = d+2*l+1 by omega] at g
    nlinarith [congrArg (fun x : ℕ => x*(2*d+2*l+2)) h]
