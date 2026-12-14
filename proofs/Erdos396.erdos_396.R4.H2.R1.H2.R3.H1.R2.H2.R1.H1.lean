import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H2_R1
import Mathlib

open Finset
open scoped Classical

/- Count strings with prescribed bounds on their low digits. The high
part is an unrestricted integer below m. -/
private def strings (p w t m : ℕ) : Finset ℕ :=
  (range (m*p^t)).filter (fun n => ∀ i < t, n/p^i%p < w)

private lemma strings_card (p w t m : ℕ) (hp : 0<p) :
    (strings p w t m).card ≤ m*w^t := by
  induction t with
  | zero => simp [strings]
  | succ t ih =>
    apply le_trans (b := (strings p w t m ×ˢ range w).card)
    · apply card_le_card_of_injOn (fun x : ℕ => (x/p,x%p))
      · intro x hx
        obtain ⟨h,low⟩ := mem_filter.mp hx
        have bd := mem_range.mp h
        rw [pow_succ,←mul_assoc] at bd
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
          ((Nat.div_lt_iff_lt_mul hp).mpr bd),?_⟩,
          mem_range.mpr (by simpa using low 0 (by omega))⟩
        intro j hj
        change x/p/p^j%p < w
        rw [Nat.div_div_eq_div_mul,←pow_succ']
        exact low (j+1) (by omega)
      · intro a _ b _ e
        obtain ⟨hd,hr⟩ := Prod.mk.inj e
        exact (Nat.div_add_mod a p).symm.trans
          ((congrArg₂ (· + ·) (congrArg (p * ·) hd) hr).trans (Nat.div_add_mod b p))
    · rw [card_product,card_range,pow_succ w,←mul_assoc]
      exact Nat.mul_le_mul_right _ ih

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H2_R1.H1 := by
  intro k p N hp hk pn S ok
  let t := Nat.log p N - 1
  let w := (p+1)/2
  let m := N/p^(t+1)+1
  have pp := hp.two_le
  have eq : Nat.log p N = t+1 := by
    have := Nat.le_log_of_pow_le hp.one_lt (by simpa using pn : p^1 ≤ N)
    dsimp [t]; omega
  have pow_le : p^(t+1) ≤ N := by rw [← eq]; exact Nat.pow_log_le_self p (by omega)
  have large : N < m*p^(t+1) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ N (pow_pos hp.pos _)
  have twice : m*p^(t+1) ≤ 2*N := by
    dsimp [m]
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self N (p^(t+1))
    omega
  have size : S.card ≤ m*w^t*(k+1) := by
    apply le_trans (b := (strings p w t m ×ˢ range (k+1)).card)
    · apply card_le_card_of_injOn (fun x : ℕ => (x/p,x%p))
      · intro x hx
        obtain ⟨lt,gt,⟨d,hd,dvd⟩,no⟩ := ok x hx
        have small : x%p=d := by
          obtain ⟨a,ha⟩ := dvd
          rw [show x=d+p*a by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
        have div : x/p < m*p^t := by
          rw [Nat.div_lt_iff_lt_mul hp.pos,mul_assoc,←pow_succ]
          exact lt.trans large
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr div,?_⟩,
          mem_range.mpr (show x%p < k+1 by omega)⟩
        intro j _
        have rem : 2*(x%p^(j+2)) < p^(j+2) := by
          by_cases le : p^(j+2) ≤ 2*x
          · exact no _ (by omega) (Nat.le_log_of_pow_le hp.one_lt le)
          · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mod_le ..)) (by omega)
        rw [pow_succ p (j+1),Nat.mod_mul] at rem
        have dig : 2*(x/p^(j+1)%p) < p := by
          apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^(j+1)))
          rw [mul_left_comm]
          exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_add_left ..)) rem
        change x/p/p^j%p < (p+1)/2
        rw [Nat.div_div_eq_div_mul,←pow_succ']
        omega
      · intro a _ b _ e
        obtain ⟨hd,hr⟩ := Prod.mk.inj e
        exact (Nat.div_add_mod a p).symm.trans
          ((congrArg₂ (· + ·) (congrArg (p * ·) hd) hr).trans (Nat.div_add_mod b p))
    · rw [card_product,card_range]
      exact Nat.mul_le_mul_right _ (strings_card p w t m hp.pos)
  have pos : (0:ℝ) < p := by positivity
  have a : (S.card:ℝ) ≤ m*(w:ℝ)^t*(k+1:ℝ) := by exact_mod_cast size
  have b : (m:ℝ)*(p:ℝ)^(t+1) ≤ 2*(N:ℝ) := by exact_mod_cast twice
  have h : (w:ℝ) ≤ (3/4:ℝ)*p := by
    have d : 4*(w:ℝ) ≤ 3*p := by exact_mod_cast (by dsimp [w];omega : 4*w ≤ 3*p)
    linarith
  change (S.card:ℝ) ≤ N*(2*(k+1:ℝ))*((3/4:ℝ)^t/p)
  rw [← mul_div_assoc,le_div_iff₀ pos]
  calc
    _ ≤ m*(w:ℝ)^t*(k+1:ℝ)*p := mul_le_mul_of_nonneg_right a pos.le
    _ ≤ m*((3/4:ℝ)*p)^t*(k+1:ℝ)*p := by gcongr
    _ = (m*(p:ℝ)^(t+1))*((k+1:ℝ)*(3/4:ℝ)^t) := by ring
    _ ≤ 2*(N:ℝ)*((k+1:ℝ)*(3/4:ℝ)^t) := mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by ring
