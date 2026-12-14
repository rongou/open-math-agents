import OMAStatements.S_mo_214368
import Mathlib
open OMA.S_mo_214368
private lemma gap (n : ℕ) (k : ℤ) (h : k ≠ n) (j : k ≠ -(n:ℤ)) : 1 ≤ |(n:ℝ)^2-(k:ℝ)^2| := by
  have h' : (n:ℤ)^2-k^2 ≠ 0 := by intro e; apply h; rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : k^2=(n:ℤ)^2) with e|e <;> tauto
  exact_mod_cast (Int.one_le_abs h')
theorem OMA.solution : type_of% @OMA.S_mo_214368.main := by
  intro s n q a hs hq ha hm
  obtain ⟨c, symm', bd, ⟨m,hm⟩, eqn⟩ := hm
  let N : ℤ := n
  have small (k : ℤ) (h : k ≠ N) (j : k ≠ -N) : |c k| ≤ 4*|q| := by
    have g := gap n k h j
    have t := abs_sub_le ((n:ℝ)^2) a ((k:ℝ)^2)
    rw [abs_sub_comm ((n:ℝ)^2) a] at t
    have b := congrArg abs (eqn k)
    rw [abs_mul, abs_mul] at b
    have v := abs_add_le (c (k-2)) (c (k+2))
    nlinarith [bd (k-2), bd (k+2), mul_nonneg (abs_nonneg q) (show 0 ≤ 2-|c (k-2)+c (k+2)| by linarith [bd (k-2),bd (k+2)]), mul_nonneg (show 0 ≤ |a-(k:ℝ)^2|-1/2 by linarith) (abs_nonneg (c k))]
  have cn : |c N| = 1 := by
    by_cases e : m=N
    · rwa [← e]
    by_cases f : m= -N
    · rcases hs with rfl|rfl <;> simpa [f,symm'] using hm
    linarith [small m e f]
  have near := congrArg abs (eqn N)
  rw [abs_mul, cn, mul_one, abs_mul] at near
  have an : |a-(n:ℝ)^2| ≤ 2*|q| := by
    change |a-(N:ℝ)^2| ≤ _
    rw [near]; nlinarith [mul_nonneg (abs_nonneg q) (show 0 ≤ 2-|c (N-2)+c (N+2)| by linarith [abs_add_le (c (N-2)) (c (N+2)), bd (N-2), bd (N+2)])]
  have err (k : ℤ) (b : ℝ) (hk : k ≠ N) (hj : k ≠ -N) (hb : |c (k-2)+c (k+2)-b| ≤ 4*|q|) : |c k - q*b/((n:ℝ)^2-(k:ℝ)^2)| ≤ 12*|q|^2 := by
    let d := (n:ℝ)^2-(k:ℝ)^2
    have gd : 1 ≤ |d| := gap n k hk hj
    have hd : d ≠ 0 := by intro e; norm_num [e] at gd
    change |c k-q*b/d| ≤ _
    have id : (c k-q*b/d)*d = q*(c (k-2)+c (k+2)-b) - (a-(n:ℝ)^2)*c k := by rw [sub_mul, div_mul_cancel₀ _ hd]; dsimp [d]; linear_combination eqn k
    have t := abs_sub_le (q*(c (k-2)+c (k+2)-b)) 0 ((a-(n:ℝ)^2)*c k)
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at t
    rw [← id,abs_mul] at t
    nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg q), mul_le_mul an (small k hk hj) (abs_nonneg _) (by positivity), mul_nonneg (abs_nonneg (c k-q*b/d)) (sub_nonneg.mpr gd)]
  have base := eqn N
  change (a-(n:ℝ)^2)*c N = _ at base
  by_cases one : n=1
  · subst n
    have u := small (N+2) (by dsimp [N]; decide) (by dsimp [N]; decide)
    have e : c (N-2)=s*c N := symm' N
    rw [e] at base
    have id : (a-((1:ℝ)^2+s*q))*c N=q*c (N+2) := by push_cast at base; linear_combination base
    have v := congrArg abs id
    rw [abs_mul,cn,mul_one,abs_mul] at v
    simp only [correction, if_true, Nat.cast_one]; rw [v]; nlinarith [mul_le_mul_of_nonneg_left u (abs_nonneg q)]
  · let w : ℝ := if n=2 then 1+s else 1
    have plus := err (N+2) (c N) (by omega) (by dsimp [N]; omega) (by simp only [add_sub_cancel_right]; convert small (N+2+2) (by omega) (by dsimp [N]; omega) using 2 <;> ring)
    have minus := err (N-2) (w*c N) (by omega) (by dsimp [N]; omega) (by
      by_cases hn : n=2
      · have e : N-2-2= -N := by dsimp [N]; omega
        rw [e,symm',sub_add_cancel]; simp only [w,if_pos hn]; rw [show s*c N+c N-(1+s)*c N=0 by ring,abs_zero]; positivity
      · simp only [w,if_neg hn,one_mul,sub_add_cancel,add_sub_cancel_right]; exact small _ (by omega) (by dsimp [N]; omega))
    push_cast at plus minus
    change |c (N+2)-q*c N/((n:ℝ)^2-((n:ℝ)+2)^2)| ≤ _ at plus
    change |c (N-2)-q*(w*c N)/((n:ℝ)^2-((n:ℝ)-2)^2)| ≤ _ at minus
    let x := c (N-2)-q*(w*c N)/((n:ℝ)^2-((n:ℝ)-2)^2)
    let y := c (N+2)-q*c N/((n:ℝ)^2-((n:ℝ)+2)^2)
    have id : (a-((n:ℝ)^2+correction s n q))*c N=q*(x+y) := by simp only [correction,if_neg one,x,y]; dsimp [w]; linear_combination base
    have v := congrArg abs id
    rw [abs_mul,cn,mul_one,abs_mul] at v
    rw [if_neg one,v]
    have e : |x+y| ≤ 24*|q|^2 := by linarith [abs_add_le x y,show |x| ≤ _ from minus,show |y| ≤ _ from plus]
    nlinarith [mul_le_mul_of_nonneg_left e (abs_nonneg q)]
