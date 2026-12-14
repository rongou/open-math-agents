import OMAStatements.S_arxiv_2507_22011
import Mathlib
open Finset OMA.S_arxiv_2507_22011

private lemma ps (q : ℝ) (n : ℕ) : qPoch q (n+1) = qPoch q n * (1-q^(n+1)) := by simp [qPoch, prod_range_succ]

private def w (q x : ℝ) (b : ℕ) := (-x)^b * q^(b*(b-1)/2)

private lemma pn {q : ℝ} (h : 0 < q) (u : q < 1) (n : ℕ) : qPoch q n ≠ 0 := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih => rw [ps]; exact mul_ne_zero ih (sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ h.le u (Nat.succ_ne_zero n))))

private lemma termE (a b : ℕ) : (((a:ℤ)-b)^2+a+b)/2 = ((a:ℤ)^2+a)/2 + (1-(a:ℤ))*b + (b*(b-1)/2:ℕ) := by
  cases b with
  | zero => simp
  | succ b =>
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]; rw [Int.natCast_ediv]; push_cast
    obtain ⟨k,hk⟩ := Int.even_mul_succ_self (a:ℤ)
    obtain ⟨l,hl⟩ := Int.even_mul_succ_self (b:ℤ)
    have e : (a:ℤ)^2+a = k+k := by linarith only [hk]
    have d : ((b:ℤ)+1)*b = l+l := by linarith only [hl]
    have t : ((a:ℤ)-(b+1))^2+a+(b+1) = k+k+2*((1-(a:ℤ))*(b+1))+l+l := by linarith only [hk,hl]
    rw [e,d,t]; omega

private lemma ws (q x : ℝ) (b : ℕ) : w q x (b+1) = -x * q^b * w q x b := by
  have h : (b+1)*((b+1)-1)/2 = b + b*(b-1)/2 := by
    cases b with
    | zero => decide
    | succ b =>
      simp only [Nat.add_sub_cancel]
      have H : (b+1+1)*(b+1) = 2*(b+1)+(b+1)*b := by ring
      omega
  rw [w,h,pow_add,pow_succ]; unfold w; ring

private noncomputable def f (q x : ℝ) (n b : ℕ) := w q x b / (qPoch q (n-b)*qPoch q b)

private lemma gen {q : ℝ} (h : 0 < q) (u : q < 1) (x : ℝ) (n : ℕ) :
    (∑ b ∈ range (n+1), f q x n b) * qPoch q n = ∏ k ∈ range n, (1-x*q^k) := by
  induction n with
  | zero => simp [f,w,qPoch]
  | succ n ih =>
    have mid (b : ℕ) (hb : b < n) : f q x (n+1) (b+1) * (1-q^(n+1)) = f q x n (b+1) + (-x*q^n)*f q x n b := by
      have e : n-b = (n-(b+1))+1 := by omega
      have p : q^(n+1) = q^(n-b)*q^(b+1) := by rw [←pow_add]; congr 1; omega
      have r : q^n = q^(n-b)*q^b := by rw [←pow_add]; congr 1; omega
      unfold f; rw [Nat.add_sub_add_right,ws,p,r,ps q b,e, ps q (n-(b+1))]; field_simp [pn h u, sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ h.le u (Nat.succ_ne_zero _)))]; ring
    let A := f q x n
    let B := fun b => (-x*q^n)*f q x n b
    let C := fun b => f q x (n+1) b * (1-q^(n+1))
    have ends : C 0 = A 0 ∧ C (n+1) = B n := by
      dsimp [C,A,B,f]; simp only [Nat.sub_zero,Nat.sub_self,ps,ws]; constructor <;> field_simp [pn h u, sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ h.le u (Nat.succ_ne_zero _)))] <;> ring
    have H : ∑ b ∈ range (n+1+1), C b = (∑ b ∈ range (n+1), A b) + ∑ b ∈ range (n+1), B b := by
      rw [sum_range_succ C, sum_range_succ' C, sum_range_succ' A, sum_range_succ B, ends.1, ends.2]
      have M : (∑ k ∈ range n, C (k+1)) = ∑ k ∈ range n, (A (k+1)+B k) := sum_congr rfl (fun k hk => mid k (mem_range.mp hk))
      rw [M,sum_add_distrib]; ring
    dsimp [A,B,C] at H
    rw [←sum_mul, ←mul_sum] at H
    rw [prod_range_succ, ←ih, ps]; linear_combination (qPoch q n)*H

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22011.main := by
  intro n q h u
  let x := fun a : ℕ => q^(1-(a:ℤ))
  let c := fun a : ℕ => (-1:ℝ)^a*q^(((a:ℤ)^2+a)/2)/(qPoch q (n-a)*qPoch q a)
  have T (a b : ℕ) : (-1:ℝ)^(a+b)*q^((((a:ℤ)-b)^2+a+b)/2)/(qPoch q (n-a)*qPoch q a*qPoch q (n-b)*qPoch q b) = c a * f q (x a) n b := by
    dsimp [c,f,x,w]; rw [termE,pow_add,zpow_add₀ h.ne',zpow_add₀ h.ne',zpow_mul]; simp only [zpow_natCast]; rw [show -(q^(1-(a:ℤ))) = (-1:ℝ)*q^(1-(a:ℤ)) by ring, mul_pow]; ring
  simp_rw [T, ←mul_sum]
  rw [sum_eq_single 0]
  · have G := gen h u (x 0) n
    have E : (∏ k ∈ range n, (1-x 0*q^k)) = qPoch q n := by simp [x,qPoch,pow_succ,mul_comm]
    rw [E] at G
    have S := (mul_right_cancel₀ (pn h u n) (G.trans (one_mul _).symm))
    rw [S]; simp [c,qPoch]
  · intro a ha ha0
    have G := gen h u (x a) n
    have Z : (∏ k ∈ range n, (1-x a*q^k)) = 0 := by
      apply prod_eq_zero (mem_range.mpr (show a-1<n by have := mem_range.mp ha; omega))
      dsimp [x]; rw [←zpow_natCast q (a-1), ←zpow_add₀ h.ne']; have E : 1-(a:ℤ)+((a-1:ℕ):ℤ)=0 := by omega
      rw [E]; simp
    rw [Z] at G; rw [(mul_eq_zero.mp G).resolve_right (pn h u n),mul_zero]
  · simp
