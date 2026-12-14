import OMAReductions.R_mo_511219_R1_H3_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e22adb86b8c5631f6d6e5aac6fe9b3eee5677c72/proofs/mo-511219.R1.H3.lean (author @connoranderson)
-- The merged parent proof is copied below; its final theorem is replaced by the step, and lemmas the step
-- does not use (the finite check for polygons with at most 24 vertices) are left out.

/-! Log-concavity of the distance-shell coefficients of a fan and its single-flip neighbors.
The original question is https://mathoverflow.net/questions/511219 .
For the neighbor coefficients, moving the flipped vertex changes two shifted Catalan
ballot rows. The first-return identity expresses their full sum as another ballot
row. The virtual row obtained before removing the two tails interlaces every ear
profile, by the ordered adjacent ratios of the ballot rows and three explicit polynomial
inequalities. Endpoint indices use Catalan convolution bounds and the short edge case.
The finite check handles polygon sizes at most 24. -/

section

namespace AssocShell

def F (v k : ℕ) : ℤ :=
  if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
    (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0

def shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0

def P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)

def N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k

private theorem ballot_dvd (m k : ℕ) : m+1 ∣ (m+1-k) * (m+k).choose k := by
  rw [Nat.sub_mul]
  apply Nat.dvd_sub
  · exact dvd_mul_right _ _
  · cases k with
    | zero => simp
    | succ t =>
      rw [mul_comm, Nat.choose_succ_right_eq, show m+(t+1)-t = m+1 by omega]
      exact dvd_mul_left _ _

theorem uncancel (m k : ℕ) (hk : k ≤ m) :
    ((m+1 : ℕ) : ℤ) * F (m+3) k = ((m+1-k : ℕ) : ℤ) * ((m+k).choose k : ℤ) := by
  simp only [F, show ¬ m+3 ≤ 2 by omega, if_false,
    show m+3-3 = m by omega, hk, if_true, show m+3-2 = m+1 by omega]
  exact_mod_cast (mul_comm _ _).trans (Nat.div_mul_cancel (ballot_dvd m k))

private theorem choose_log (m t : ℕ) :
    (m+t).choose t * (m+(t+2)).choose (t+2) ≤ ((m+(t+1)).choose (t+1))^2 := by
  let a := (m+t).choose t
  let b := (m+(t+1)).choose (t+1)
  let c := (m+(t+2)).choose (t+2)
  change a*c ≤ b^2
  have ab : (m+t+1)*a = b*(t+1) := Nat.add_one_mul_choose_eq (m+t) t
  have bc : (m+t+2)*b = c*(t+2) := Nat.add_one_mul_choose_eq (m+(t+1)) (t+1)
  have h : (t+1)*(m+t+2) ≤ (t+2)*(m+t+1) := by nlinarith
  apply (Nat.le_of_mul_le_mul_left · (show 0 < (t+1)*(t+2) by positivity))
  calc
    (t+1)*(t+2)*(a*c) = (t+1)*a*(c*(t+2)) := by ring
    _ = (t+1)*(m+t+2)*(a*b) := by rw [←bc]; ring
    _ ≤ (t+2)*(m+t+1)*(a*b) := Nat.mul_le_mul_right _ h
    _ = (t+2)*b*((m+t+1)*a) := by ring
    _ = (t+1)*(t+2)*b^2 := by rw [ab]; ring

theorem fan_log (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    F n (k-1) * F n (k+1) ≤ F n k ^ 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3, by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases h : t+2 ≤ m
  · have ua := uncancel m t (by omega)
    have ub := uncancel m (t+1) (by omega)
    have uc := uncancel m (t+2) h
    have hc : ((m+t).choose t : ℤ)*((m+(t+2)).choose (t+2) : ℤ) ≤
        ((m+(t+1)).choose (t+1) : ℤ)^2 := by exact_mod_cast choose_log m t
    have hw : ((m+1-t : ℕ) : ℤ)*((m+1-(t+2) : ℕ) : ℤ) ≤
        ((m+1-(t+1) : ℕ) : ℤ)^2 := by
      rw [Nat.cast_sub (show t ≤ m+1 by omega),
        Nat.cast_sub (show t+2 ≤ m+1 by omega), Nat.cast_sub (show t+1 ≤ m+1 by omega)]
      push_cast
      nlinarith
    apply (le_of_mul_le_mul_left · (show 0 < ((m+1 : ℕ) : ℤ)^2 by positivity))
    calc
      ((m+1 : ℕ) : ℤ)^2 * (F (m+3) t * F (m+3) (t+2)) =
        (((m+1 : ℕ) : ℤ)*F (m+3) t)*(((m+1 : ℕ) : ℤ)*F (m+3) (t+2)) := by ring
      _ = _ := by rw [ua, uc]; exact mul_mul_mul_comm _ _ _ _
      _ ≤ _ := mul_le_mul hw hc (by positivity) (by positivity)
      _ = (((m+1 : ℕ) : ℤ)*F (m+3) (t+1))^2 := by rw [ub, mul_pow]
      _ = _ := mul_pow _ _ _
  · have z : F (m+3) (t+2)=0 := by simp [F, show ¬ m+3≤2 by omega, h]
    rw [show t+1+1=t+2 by omega,z,mul_zero]
    positivity

end AssocShell

end

section

open PowerSeries
open AssocShell
namespace AssocInterior

def binRow (m k : ℕ) : ℤ := (m+k).choose k
noncomputable def invSeries (d : ℕ) : PowerSeries ℤ := (invOneSubPow ℤ d).val
noncomputable def fs (v : ℕ) : PowerSeries ℤ := (1-2*X)*invSeries (v-1)

theorem coeff_inv (m k : ℕ) : coeff k (invSeries (m+1)) = binRow m k := by
  simp [invSeries, invOneSubPow_val_succ_eq_mk_add_choose, binRow]
  exact Nat.choose_symm_add

theorem inv_peel (r : ℕ) : (1-X)*invSeries (r+1) = invSeries r := by
  simpa [invSeries] using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ r 1

theorem coeff_shift (s : PowerSeries ℤ) (i k : ℕ) :
    coeff k (X^i*s)=shift (fun d => coeff d s) i k := coeff_X_pow_mul' s i k

theorem scalar_fan (m k : ℕ) (hk : k ≤ m+1) :
    ((m:ℤ)+1)*F (m+3) k = ((m:ℤ)+1-k)*binRow m k := by
  by_cases h : k ≤ m
  · simpa [Nat.cast_sub (show k ≤ m+1 by omega), binRow] using uncancel m k h
  · have eq : k=m+1 := by omega
    subst k
    simp [F, show ¬m+3≤2 by omega]

theorem coeff_fan {v k : ℕ} (hv : 3 ≤ v) (hk : k ≤ v-2) : coeff k (fs v)=F v k := by
  obtain ⟨m,rfl⟩ : ∃ m,v=m+3 := ⟨v-3,by omega⟩
  have f : fs (m+3) = invSeries (m+1) - X*invSeries ((m+1)+1) := by
    change (1-2*X)*invSeries ((m+1)+1)=_
    rw [←inv_peel (m+1)]
    ring
  rw [f, map_sub, coeff_inv]
  cases k with
  | zero =>
    have u := scalar_fan m 0 (by omega)
    simp [binRow] at u ⊢
    apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
    simpa using u.symm
  | succ t =>
    rw [coeff_succ_X_mul,coeff_inv]
    have h := scalar_fan m (t+1) (by omega)
    have raw := Nat.choose_succ_right_eq (m+(t+1)) t
    rw [show m+(t+1)-t=m+1 by omega] at raw
    have c : binRow m (t+1) * ((t:ℤ)+1) = binRow (m+1) t * ((m:ℤ)+1) := by
      simp only [binRow, show m+1+t=m+(t+1) by omega]
      exact_mod_cast raw
    push_cast at h
    apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
    linear_combination -h + c

theorem coeff_pair {n j s : ℕ} (hl : 3 ≤ j) (hr : j+3 ≤ n)
    (hj : s ≤ j-2) (hj' : s ≤ n-j-2) :
    coeff s (fs j*fs (n-j))=P n j s := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold P
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [coeff_fan hl (by omega),coeff_fan (v := n-j) (by omega) (by omega)]

theorem fan_step (m : ℕ) : fs (m+2)=(1-X)*fs (m+3) := by
  unfold fs
  rw [show m+2-1=m+1 by omega,show m+3-1=(m+1)+1 by omega, ←inv_peel (m+1)]
  ring

end AssocInterior

end

section

open PowerSeries AssocShell
namespace AssocOuter

theorem outer_pair (m s : ℕ) : P (m+3) 2 s = F (m+1) s := by
  unfold P
  rw [Finset.sum_eq_single 0]
  · simp [F, show m+3-2=m+1 by omega]
  · intro i hi hn
    simp [F,hn]
  · simp

theorem outer_closed {m s : ℕ} (hs : 2 ≤ s) (hh : s ≤ m) :
    N (m+3) 2 s = F (m+3) s - shift (F (m+2)) 3 s := by
  let a := AssocInterior.fs (m+3)
  let b := AssocInterior.fs (m+2)
  let c := AssocInterior.fs (m+1)
  have ca : ∀ u ≤ s, coeff u a=F (m+3) u :=
    fun u hu => AssocInterior.coeff_fan (by omega) (by omega)
  have cb : ∀ u ≤ s, coeff u b=F (m+2) u :=
    fun u hu => AssocInterior.coeff_fan (by omega) (by omega)
  have cc : ∀ u < s, coeff u c=P (m+3) 2 u := by
    intro u hu
    rw [outer_pair]
    exact AssocInterior.coeff_fan (by omega) (by omega)
  have x1 (y : PowerSeries ℤ) : coeff s (X*y)=coeff (s-1) y := by
    simpa [shift, show 1 ≤ s by omega] using AssocInterior.coeff_shift y 1 s
  have x2 (y : PowerSeries ℤ) : coeff s (X^2*y)=coeff (s-2) y := by
    simpa [shift,hs] using AssocInterior.coeff_shift y 2 s
  let y := X*a+b+X*b-(X^2*b+X^2*b)-X*c+X^2*c
  have cy : coeff s y = N (m+3) 2 s := by
    simp only [y,map_add,map_sub,x1,x2,N,shift,if_pos (show 1 ≤ s by omega),if_pos hs,
      show m+3-1=m+2 by omega,ca (s-1) (by omega), cb s le_rfl, cb (s-1) (by omega),
      cb (s-2) (by omega), cc (s-1) (by omega), cc (s-2) (by omega), two_mul]
  have ba : b=(1-X)*a := AssocInterior.fan_step m
  have cb' : c=(1-X)*b := by
    have h := AssocInterior.fan_step (m-1)
    simpa only [show m-1+2=m+1 by omega,show m-1+3=m+2 by omega] using h
  have yy : y=a-X^3*b := by dsimp only [y]; rw [cb',ba]; ring
  rw [←cy,yy,map_sub,ca s le_rfl,AssocInterior.coeff_shift]
  simp only [shift]
  split_ifs with h
  · rw [cb _ (by omega)]
  · rfl

end AssocOuter

end

section

namespace AssocInterior

def falling4 (x : ℤ) := x*(x-1)*(x-2)*(x-3)
def den (m k : ℤ) := (m+1)*falling4 (m+k)
def num (m k : ℤ) := (m+1-k)*falling4 (m+k) +
  (m+1)*k*(k-1)*((m+k-2)*(m+k-3) -4*(k-2)*(m+k-3) +4*(k-2)*(k-3))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem gap (q z : ℕ) :
  let k := (q:ℤ)+3
  let m := 2*k+1+z
  0 < (k+1)*(m+k)*num m k^2*den m (k-1)*den m (k+1) -
    k*(m+k+1)*num m (k-1)*num m (k+1)*den m k^2 := by
  dsimp only
  unfold num den falling4
  ring_nf
  positivity

end AssocInterior

end

section

open AssocShell
namespace AssocInterior

theorem bin_succ (m k : ℕ) : ((m:ℤ)+k+1)*binRow m k =
    binRow m (k+1)*((k:ℤ)+1) := by
  simpa only [binRow,←Nat.cast_add, ←Nat.cast_one (R:=ℤ),←Nat.cast_mul,
    Nat.cast_inj,Nat.add_assoc] using Nat.add_one_mul_choose_eq (m+k) k

theorem drop_binom (m s k : ℕ) :
    ((m:ℤ)+k-s) * shift (binRow m) (s+1) k =
    ((k:ℤ)-s) * shift (binRow m) s k := by
  unfold shift
  split_ifs with h hs hs
  · obtain ⟨t,rfl⟩ : ∃ t,k=s+1+t := ⟨k-(s+1),by omega⟩
    rw [show s+1+t-(s+1)=t by omega, show s+1+t-s=t+1 by omega]
    push_cast
    linear_combination bin_succ m t
  · omega
  · have eq : s=k := by omega
    subst s
    ring
  · ring

theorem den_pos {m k : ℕ} (h : 4 ≤ m+k) : 0 < den m k := by
  unfold den falling4
  have : (4:ℤ) ≤ (m:ℤ)+k := by exact_mod_cast h
  exact mul_pos (by positivity) (mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega))

end AssocInterior

end

section

open AssocShell AssocInterior
namespace AssocOuter

def numerator (m k : ℤ) := (m+1-k)*falling4 (m+k) -
   (m+1)*(m-k+3)*k*(k-1)*(k-2)

theorem prev_row (a i : ℕ) : (((a:ℤ)+1)+i)*binRow a i = ((a:ℤ)+1)*binRow (a+1) i := by
  have raw := Nat.add_one_mul_choose_eq (a+i) a
  rw [Nat.choose_symm_add,show a+i+1=a+1+i by omega,Nat.choose_symm_add] at raw
  unfold binRow
  rw [mul_comm ((a:ℤ)+1)]
  exact_mod_cast (show (a+1+i)*(a+i).choose i = (a+1+i).choose i*(a+1) by
    rw [show a+1+i=a+i+1 by omega] at raw ⊢; exact raw)

theorem crossing {m s : ℕ} (hs : 2 ≤ s) (hm : s ≤ m) :
    ((m:ℤ)+s-3)*shift (F (m+2)) 3 s =
    ((m:ℤ)-s+3)*shift (binRow m) 3 s := by
  by_cases h : s < 3
  · simp [shift, show ¬3 ≤ s by omega]
  · obtain ⟨a,rfl⟩ : ∃ a,m=a+1 := ⟨m-1,by omega⟩
    obtain ⟨u,rfl⟩ : ∃ u,s=u+3 := ⟨s-3,by omega⟩
    simp only [shift,if_pos (show 3 ≤ u+3 by omega),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have f := scalar_fan a u (by omega)
    have row := prev_row a u
    apply mul_left_cancel₀ (show (a:ℤ)+1 ≠ 0 by positivity)
    linear_combination ((a:ℤ)+1+u)*f + ((a:ℤ)+1-u)*row

theorem outer_scaled {m k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) :
    den m k*N (m+3) 2 k=numerator m k*binRow m k := by
  let x := (m:ℤ)+k
  let c := binRow m k
  let d (s : ℕ) := shift (binRow m) s k
  have e1 : x*d 1=(k:ℤ)*c := by simpa [d,x,c,shift] using drop_binom m 0 k
  have e2 : (x-1)*d 2=((k:ℤ)-1)*d 1 := drop_binom m 1 k
  have e3 : (x-2)*d 3=((k:ℤ)-2)*d 2 := drop_binom m 2 k
  have d2 : x*(x-1)*d 2=(k:ℤ)*(k-1)*c := by
    linear_combination x*e2 + ((k:ℤ)-1)*e1
  have d3 : x*(x-1)*(x-2)*d 3=(k:ℤ)*(k-1)*(k-2)*c := by
    linear_combination x*(x-1)*e3 + ((k:ℤ)-2)*d2
  have e := crossing hk hm
  change (x-3)*shift (F (m+2)) 3 k = ((m:ℤ)-k+3)*d 3 at e
  have f := scalar_fan m k (by omega)
  rw [outer_closed hk hm]
  change ((m:ℤ)+1)*falling4 x*(F (m+3) k - shift (F (m+2)) 3 k) =
    (((m:ℤ)+1-k)*falling4 x - ((m:ℤ)+1)*(m-k+3)*k*(k-1)*(k-2))*c
  change ((m:ℤ)+1)*F (m+3) k = ((m:ℤ)+1-k)*c at f
  unfold falling4
  linear_combination x*(x-1)*(x-2)*(x-3)*f - ((m:ℤ)+1)*x*(x-1)*(x-2)*e -
    ((m:ℤ)+1)*(m-k+3)*d3

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem gap (q z : ℕ) :
  let k := (q:ℤ)+3
  let m := k+1+z
  0 < (k+1)*(m+k)*numerator m k^2*den m (k-1)*den m (k+1) -
    k*(m+k+1)*numerator m (k-1)*numerator m (k+1)*den m k^2 := by
  dsimp only
  unfold numerator den falling4
  ring_nf
  positivity

end AssocOuter

end

section

open AssocInterior AssocOuter
namespace AssocBracket

def margin (m k : ℤ) := 2*numerator m k-num m k

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem upper_cert (q z : ℕ) :
    let k := (q:ℤ)+3
    let m := k+2+z
    0 ≤ num m k*numerator m (k-1)-num m (k-1)*numerator m k := by
  dsimp only
  unfold num numerator falling4
  ring_nf
  positivity

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem summand_cert (q z : ℕ) :
    let k := (q:ℤ)+3
    let m := k+2+z
    let x := m+k
    0 ≤ (m-k)*(x-5)*(k+1)*num m k-(m-k+1)*(k-2)*(x-3)*num m (k+1) := by
  dsimp only
  unfold num falling4
  ring_nf
  positivity

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem lower_cert (q z : ℕ) :
    let k := (q:ℤ)+3
    let m := k+2+z
    let x := m+k
    0 < (k+1)*(x-4)*margin m k*num m k-
       k*(x-3)*margin m (k-1)*num m (k+1) := by
  dsimp only
  unfold margin num numerator falling4
  ring_nf
  positivity

set_option maxHeartbeats 1000000 in
theorem positive_cert (q z : ℕ) :
    let k := (q:ℤ)+2
    let m := k+1+z
    0 < num m k := by
  dsimp only
  unfold num falling4
  ring_nf
  positivity

end AssocBracket

end

section

namespace AssocShell

theorem positive_F (n k : ℕ) : 0 ≤ F n k := by
  unfold F
  split_ifs <;> positivity

theorem positive_P (n j k : ℕ) : 0 ≤ P n j k :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (positive_F _ _) (positive_F _ _))

theorem fan_cap {v k : ℕ} (_h : 2 ≤ v) (hk : v-2 < k) : F v k=0 := by
  unfold F
  split_ifs <;> omega

theorem pair_cap {n j k : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ n) (hk : n-4 < k) :
    P n j k=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases small : i ≤ j-2
  · rw [fan_cap (v := n-j) (by omega) (by omega), mul_zero]
  · rw [fan_cap hj (by omega : j-2 < i), zero_mul]

theorem near_cap {n j k : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ n) (hk : n-2 < k) :
    N n j k=0 := by
  simp only [N, shift, if_pos (show 1 ≤ k by omega), if_pos (show 2 ≤ k by omega)]
  have kill {v u : ℕ} (hv : 3 ≤ v) (hu : v-3 < u) : F v u=0 := by
    simp [F, show ¬v ≤ 2 by omega, show ¬u ≤ v-3 by omega]
  rw [kill (by omega : 3≤n) (by omega), kill (by omega : 3≤n-1) (by omega : n-1-3<k),
    kill (by omega : 3≤n-1) (by omega : n-1-3<k-1),
    kill (by omega : 3≤n-1) (by omega : n-1-3<k-2),
    pair_cap hj hr (by omega : n-4<k-1), pair_cap hj hr (by omega : n-4<k-2)]
  norm_num

theorem pair_reflect (n j k : ℕ) (hj : j ≤ n) : P n j k = P n (n-j) k := by
  unfold P
  rw [show n-(n-j)=j by omega, ←Finset.sum_range_reflect (fun i => F j i * F (n-j) (k-i))]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel, show k-(k-i)=i by omega]
  ring

theorem near_reflect (n j k : ℕ) (hj : j ≤ n) : N n j k=N n (n-j) k := by
  unfold N
  rw [show P n j = P n (n-j) from funext (fun k => pair_reflect n j k hj)]

theorem F_zero (n : ℕ) : F n 0=1 := by
  by_cases h : n ≤ 2
  · simp [F,h]
  · have hdiv := Nat.div_self (show 0<n-2 by omega)
    simp only [F, h, if_false, Nat.zero_le, if_true, Nat.choose_zero_right, Nat.sub_zero,
      Nat.add_zero, mul_one, hdiv, Nat.cast_one]

theorem F_one (n : ℕ) : F n 1=(n-3 : ℕ) := by
  by_cases h : 4 ≤ n
  · simp only [F, show ¬n≤2 by omega, if_false, show 1≤n-3 by omega, if_true,
      Nat.choose_one_right, show n-3+1=n-2 by omega, show n-2-1=n-3 by omega,
      Nat.mul_div_cancel _ (show 0<n-2 by omega)]
  · interval_cases n <;> decide

theorem P_zero (n j : ℕ) : P n j 0=1 := by simp [P,F_zero]

theorem N_zero {n j : ℕ} : N n j 0=1 := by simp [N, shift, F_zero]

theorem N_one {n j : ℕ} (hn : 4 ≤ n) : N n j 1=(n-3 : ℕ) := by
  simp [N, shift, F_zero,F_one,P_zero]
  omega

end AssocShell

end

section

open PowerSeries AssocShell AssocInterior
namespace AssocTail

def cat (i : ℕ) : ℤ := catalan i

theorem cat_nonneg (i : ℕ) : 0 ≤ cat i := by unfold cat; positivity

theorem cat_product (a b : ℕ) : cat a * cat b ≤ cat (a+b) := by
  have vand : a.centralBinom*b.centralBinom ≤ (a+b).centralBinom := by
    unfold Nat.centralBinom
    rw [mul_add,Nat.add_choose_eq]
    exact Finset.single_le_sum (f := fun p : ℕ×ℕ => (2*a).choose p.1 * (2*b).choose p.2)
      (fun _ _ => Nat.zero_le _) (show (a,b)∈Finset.HasAntidiagonal.antidiagonal (a+b) from Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom,
    ←succ_mul_catalan_eq_centralBinom] at vand
  have h : a+b+1 ≤ (a+1)*(b+1) := by nlinarith
  have z := Nat.mul_le_mul_right (catalan a*catalan b) h
  have t : catalan a*catalan b ≤ catalan (a+b) := by
    apply (Nat.le_of_mul_le_mul_left · (show 0 < a+b+1 by omega))
    nlinarith only [z,vand]
  unfold cat
  exact_mod_cast t

theorem cat_rule (i : ℕ) : ((i:ℤ)+2)*cat (i+1)=2*(2*i+1)*cat i := by
  have r := Nat.succ_mul_centralBinom_succ i
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at r
  have h : ((i:ℤ)+1)*(((i:ℤ)+2)*cat (i+1)) = 2*(2*i+1)*(((i:ℤ)+1)*cat i) := by
    unfold cat
    exact_mod_cast r
  apply mul_left_cancel₀ (show (i:ℤ)+1 ≠ 0 by positivity)
  linear_combination h

theorem cat_ge_three {i : ℕ} (large : 4 ≤ i) : 3*cat i ≤ cat (i+1) := by
  have h : ((i:ℤ)+2)*3 ≤ 2*(2*i+1) := by omega
  have b := mul_le_mul_of_nonneg_right h (cat_nonneg i)
  apply (le_of_mul_le_mul_left · (show 0 < (i:ℤ)+2 by positivity))
  rw [←mul_assoc,cat_rule]
  exact b

theorem top_F (i : ℕ) : F (i+3) i=cat i := by
  have a := scalar_fan i i (by omega)
  have c := succ_mul_catalan_eq_centralBinom i
  apply mul_left_cancel₀ (show (i:ℤ)+1≠0 by positivity)
  simp only [add_sub_cancel_left,one_mul] at a
  rw [a]
  unfold binRow cat
  simpa [Nat.centralBinom,two_mul] using (show ((i:ℤ)+1)*(catalan i:ℤ)=(i.centralBinom:ℤ) by exact_mod_cast c).symm

theorem row_step (m t : ℕ) (h : t+1 ≤ m) :
    F (m+3) t=F (m+3) (t+1)-F (m+2) (t+1) := by
  have eq := congrArg (coeff (t+1)) (fan_step m)
  rw [sub_mul, one_mul,map_sub,coeff_succ_X_mul] at eq
  rw [coeff_fan (by omega) (by omega), coeff_fan (by omega) (by omega),
    coeff_fan (by omega) (by omega)] at eq
  omega

theorem dead {a t : ℕ} (h : a<t) : F (a+3) t=0 := by simp [F, show ¬a+3≤2 by omega, show ¬t≤a by omega]

theorem tail1 (i : ℕ) : F (i+4) i=cat (i+1) := by
  have e := row_step (i+1) i (by omega)
  rw [top_F (i+1), dead (a:=i) (by omega)] at e
  simpa using e

theorem tail2 (i : ℕ) : F (i+5) i=cat (i+2)-cat (i+1) := by
  have e := row_step (i+2) i (by omega)
  rw [tail1 (i+1),top_F (i+1)] at e
  exact e

theorem tail3 (i : ℕ) : F (i+6) i=cat (i+3)-2*cat (i+2) := by
  have e := row_step (i+3) i (by omega)
  rw [tail2 (i+1),tail1 (i+1)] at e
  linarith

end AssocTail

end

section

open PowerSeries AssocShell
namespace AssocEarRecurrence

noncomputable def full (v : ℕ) : PowerSeries ℤ := PowerSeries.mk (F v)

theorem coeff_full (v k : ℕ) : coeff k (full v)=F v k := coeff_mk _ _

theorem finite_step (a : ℕ) :
    full (a+2)=(1-X)*full (a+3)+(C (AssocTail.cat a))*X^(a+1) := by
  ext k
  cases k with
  | zero =>
    simp [sub_mul,coeff_full,F_zero]
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_full,F_zero]
  | succ s =>
    rw [sub_mul,one_mul,map_add,map_sub,coeff_succ_X_mul,coeff_C_mul,coeff_X_pow,
      coeff_full, coeff_full, coeff_full]
    by_cases h : s+1 ≤ a
    · rw [if_neg (by omega : s+1 ≠ a+1),mul_zero,add_zero]
      linarith [AssocTail.row_step a s h]
    · rw [fan_cap (by omega : 2 ≤ a+2) (by omega : a+2-2 < s+1),AssocTail.dead (a:=a) (by omega : a < s+1)]
      by_cases e : s=a
      · subst s
        rw [if_pos rfl,AssocTail.top_F]
        ring
      · rw [if_neg (by omega : s+1 ≠ a+1),AssocTail.dead (by omega : a < s)]
        ring

theorem coeff_pair (n j k : ℕ) : coeff k (full j*full (n-j))=P n j k := by
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_full,P]

theorem coeff_once (p : PowerSeries ℤ) (k : ℕ) :
    coeff k (X*p)=shift (fun s => coeff s p) 1 k := by simpa using AssocInterior.coeff_shift p 1 k

noncomputable def shell (n j : ℕ) : PowerSeries ℤ :=
    X*full n+full (n-1)+X*full (n-1)-
      (X^2*full (n-1)+X^2*full (n-1))-X*(full j*full (n-j))+X^2*(full j*full (n-j))

theorem coeff_shell (n j k : ℕ) : coeff k (shell n j)=N n j k := by
  simp only [shell,N,map_add,map_sub,coeff_once,AssocInterior.coeff_shift,coeff_full,coeff_pair,two_mul]

theorem step {n j : ℕ} (left : 2 ≤ j) (right : j+3 ≤ n) :
    shell n (j+1)-shell n j =
      C (AssocTail.cat (j-2))*(X^j*full (n-j-1))-
      C (AssocTail.cat (n-j-3))*(X^(n-j-1)*full j) := by
  obtain ⟨a,rfl⟩ : ∃a,j=a+2 := ⟨j-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃b,n=a+b+5 := ⟨n-(a+2)-3,by omega⟩
  simp only [shell,show a+b+5-(a+2+1)=b+2 by omega,
    show a+b+5-(a+2)=b+3 by omega,show b+3-1=b+2 by omega,
    show b+3-3=b by omega,Nat.add_sub_cancel]
  rw [finite_step a,finite_step b]
  rw [show a+2=(a+1)+1 by omega,pow_succ X (a+1),show b+2=(b+1)+1 by omega,pow_succ X (b+1)]
  ring

theorem coefficient_step {n j : ℕ} (left : 2 ≤ j) (right : j+3 ≤ n) (k : ℕ) :
    N n (j+1) k-N n j k =
      AssocTail.cat (j-2)*shift (F (n-j-1)) j k-
      AssocTail.cat (n-j-3)*shift (F j) (n-j-1) k := by
  have h := congrArg (coeff k) (step left right)
  simpa only [map_sub,coeff_shell,coeff_C_mul,AssocInterior.coeff_shift,coeff_full] using h

end AssocEarRecurrence

end

section

open AssocShell
namespace AssocBracket

def weight (m k : ℕ) : ℤ := F (m+1) (k-2)
def virtual (m k : ℕ) : ℤ := N (m+3) 2 k+weight m k
def term (m k a : ℕ) : ℤ := AssocTail.cat (a-2)*shift (F (m+2-a)) a k


end AssocBracket

end

section

open AssocShell AssocInterior AssocOuter
namespace AssocBracket

def common (m : ℕ) : ℤ := ((m:ℤ)+1)*falling4 m

theorem term_nn (m k a : ℕ) : 0 ≤ term m k a := by
  apply mul_nonneg (AssocTail.cat_nonneg _)
  unfold shift
  split_ifs
  · exact positive_F _ _
  · exact le_rfl

theorem weight_scaled {m k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) :
    den m k*weight m k=(num m k-numerator m k)*binRow m k := by
  obtain ⟨a,rfl⟩ : ∃a,m=a+2 := ⟨m-2,by omega⟩
  obtain ⟨u,rfl⟩ : ∃u,k=u+2 := ⟨k-2,by omega⟩
  let m:=a+2
  let k:=u+2
  let x:ℤ:=m+k
  have fan:=scalar_fan a u (by omega)
  have r0:=prev_row a u
  have r1:=prev_row (a+1) u
  push_cast at r1
  have first : (x-3)*(x-2)*weight m k=((m:ℤ)-k+1)*m*binRow m (k-2) := by
    dsimp only [x,m,k,weight,Nat.add_sub_cancel]
    push_cast
    apply mul_left_cancel₀ (show (a:ℤ)+1 ≠ 0 by positivity)
    linear_combination ((a:ℤ)+1+u)*(a+2+u)*fan + ((a:ℤ)+1-u)*(a+2+u)*r0+((a:ℤ)+1-u)*(a+1)*r1
  have e1:=drop_binom m 0 k
  have e2:=drop_binom m 1 k
  simp only [shift,if_pos (show 2 ≤ k by dsimp [k];omega),if_pos (show 1 ≤ k by dsimp [k];omega),if_pos (Nat.zero_le k),Nat.sub_zero] at e1 e2
  have two : x*(x-1)*binRow m (k-2)=(k:ℤ)*(k-1)*binRow m k := by
    dsimp only [x]
    linear_combination ((m:ℤ)+k)*e2+((k:ℤ)-1)*e1
  change den m k*weight m k=(num m k-numerator m k)*binRow m k
  unfold den num numerator falling4
  dsimp only [x] at first two
  linear_combination ((m:ℤ)+1)*((m:ℤ)+k)*((m:ℤ)+k-1)*first+((m:ℤ)+1)*((m:ℤ)-k+1)*m*two

theorem normalize {m k : ℕ} (hm : 4 ≤ m) {s u : ℤ}
    (scale : den m k*s=u*binRow m k) : common m*s=u*binRow (m-4) k := by
  obtain ⟨a,rfl⟩ : ∃a,m=a+4 := ⟨m-4,by omega⟩
  have r0:=prev_row a k
  have r1:=prev_row (a+1) k
  have r2:=prev_row (a+2) k
  have r3:=prev_row (a+3) k
  simp only [Nat.add_sub_cancel]
  unfold den falling4 at scale
  unfold common falling4
  push_cast at *
  let x:ℤ:=a+k
  have rows : ((x+1)*(x+2)*(x+3)*(x+4))*binRow a k=(((a:ℤ)+1)*(a+2)*(a+3)*(a+4))*binRow (a+4) k := by
    dsimp only [x]
    linear_combination ((a:ℤ)+k+2)*(a+k+3)*(a+k+4)*r0 + ((a:ℤ)+1)*(a+k+3)*(a+k+4)*r1+
      ((a:ℤ)+1)*(a+2)*(a+k+4)*r2 + ((a:ℤ)+1)*(a+2)*(a+3)*r3
  have xp : 0 ≤ x := by dsimp [x];positivity
  apply mul_left_cancel₀ (show (x+1)*(x+2)*(x+3)*(x+4) ≠ 0 by positivity)
  dsimp only [x] at *
  linear_combination ((a:ℤ)+1)*(a+2)*(a+3)*(a+4)*scale-u*rows

theorem norm_weight {m k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (large : 4 ≤ m) :
    common m*weight m k=(num m k-numerator m k)*binRow (m-4) k := normalize large (weight_scaled hk hm)

theorem norm_virtual {m k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (large : 4 ≤ m) :
    common m*virtual m k=num m k*binRow (m-4) k := by
  apply normalize large
  unfold virtual
  rw [mul_add,outer_scaled hk hm,weight_scaled hk hm]
  ring

theorem common_pos {m : ℕ} (hm : 4 ≤ m) : 0 < common m := by
  unfold common falling4
  repeat' apply mul_pos
  all_goals omega

theorem row_pos (m k : ℕ) : 0 < binRow m k := by
  unfold binRow
  exact_mod_cast Nat.choose_pos (Nat.le_add_left ..)

theorem virtual_pos {m k : ℕ} (hk : 2 ≤ k) (hm : k+1 ≤ m) (large : 4 ≤ m) : 0 < virtual m k := by
  obtain ⟨q,rfl⟩ : ∃q,k=q+2 := ⟨k-2,by omega⟩
  obtain ⟨z,rfl⟩ : ∃z,m=(q+2)+1+z := ⟨m-((q+2)+1),by omega⟩
  have cert := positive_cert q z
  have norm := norm_virtual (k:=q+2) (m:=(q+2)+1+z) (by omega) (by omega) large
  push_cast at norm
  have pos := mul_pos cert (row_pos ((q+2+1+z)-4) (q+2))
  exact (mul_pos_iff_of_pos_left (common_pos large)).mp (norm.symm ▸ pos)

end AssocBracket

end

section

open AssocShell AssocInterior AssocOuter
namespace AssocBracket

theorem scalar_brackets {m k : ℕ} (hk : 3 ≤ k) (hm : k+2 ≤ m) :
    weight m (k-1)*virtual m k ≤ weight m k*virtual m (k-1) ∧
    ((m:ℤ)-k+1)*(k-2)*virtual m (k+1) ≤ ((m:ℤ)-k)*(m+k-5)*virtual m k ∧
    2*(weight m k*virtual m k-weight m (k-1)*virtual m (k+1)) <
      virtual m k^2-virtual m (k-1)*virtual m (k+1) := by
  obtain ⟨q,rfl⟩ : ∃q,k=q+3 := ⟨k-3,by omega⟩
  obtain ⟨z,rfl⟩ : ∃z,m=(q+3)+2+z := ⟨m-((q+3)+2),by omega⟩
  let k:=q+3
  let m:=k+2+z
  let x:ℤ:=m+k
  let B:=binRow (m-4)
  let U (i:ℕ):=num m i
  let O (i:ℕ):=numerator m i
  let L (i:ℕ):=2*O i-U i
  let H:=common m
  let W:=weight m
  let V:=virtual m
  have large : 4 ≤ m := by dsimp [m,k];omega
  have hp : 0 < H := common_pos large
  have kpos : 0 < (k:ℤ) := by dsimp [k];positivity
  have xp : 0 < x-4 := by dsimp [x,m,k];omega
  have bpos (i : ℕ) : 0 < B i := row_pos .. 
  have v (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ m) : H*V i=U i*B i := norm_virtual lo hi large
  have w (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ m) : H*W i=(U i-O i)*B i := norm_weight lo hi large
  have v0:=v k (by dsimp [k];omega) (by dsimp [m];omega)
  have vl:=v (k-1) (by dsimp [k];omega) (by dsimp [m];omega)
  have vr:=v (k+1) (by dsimp [k];omega) (by dsimp [m];omega)
  have w0:=w k (by dsimp [k];omega) (by dsimp [m];omega)
  have wl:=w (k-1) (by dsimp [k];omega) (by dsimp [m];omega)
  have castk : (k:ℤ)=(q:ℤ)+3 := by simp [k]
  have castm : (m:ℤ)=((q:ℤ)+3)+2+z := by simp [m,k]
  have castp : ((k+1:ℕ):ℤ)=(k:ℤ)+1 := by push_cast;rfl
  have castl : ((k-1:ℕ):ℤ)=(k:ℤ)-1 := by omega
  have up : 0 ≤ U k*O (k-1)-U (k-1)*O k := by
    dsimp only [U,O];rw [castl,castk,castm];exact upper_cert q z
  have su : 0 ≤ ((m:ℤ)-k)*(x-5)*(k+1)*U k-((m:ℤ)-k+1)*(k-2)*(x-3)*U (k+1) := by
    dsimp only [x,U];rw [castp,castk,castm];exact summand_cert q z
  have low : 0 < ((k:ℤ)+1)*(x-4)*L k*U k-k*(x-3)*L (k-1)*U (k+1) := by
    dsimp only [x,L,U,O];rw [castp,castl,castk,castm];exact lower_cert q z
  have bp : (x-4)*B (k-1)=(k:ℤ)*B k := by
    have step:=bin_succ (m-4) (k-1)
    rw [show k-1+1=k by omega] at step
    rw [Nat.cast_sub (by omega : 4 ≤ m),castl] at step
    dsimp only [B,x]
    push_cast at step
    linear_combination step
  have bn : (x-3)*B k=((k:ℤ)+1)*B (k+1) := by
    have step:=bin_succ (m-4) k
    rw [Nat.cast_sub (by omega : 4 ≤ m)] at step
    dsimp only [B,x]
    push_cast at step
    linear_combination step
  change W (k-1)*V k ≤ W k*V (k-1) ∧
    ((m:ℤ)-k+1)*(k-2)*V (k+1) ≤ ((m:ℤ)-k)*(x-5)*V k ∧
    2*(W k*V k-W (k-1)*V (k+1)) < V k^2-V (k-1)*V (k+1)
  constructor
  · apply le_of_mul_le_mul_left (a:=H^2) _ (sq_pos_of_pos hp)
    calc
      _ = (H*W (k-1))*(H*V k) := by ring
      _ = ((U (k-1)-O (k-1))*B (k-1))*(U k*B k) := by rw [wl,v0]
      _ ≤ ((U k-O k)*B k)*(U (k-1)*B (k-1)) := by
        nlinarith only [mul_nonneg up (mul_nonneg (bpos k).le (bpos (k-1)).le)]
      _ = (H*W k)*(H*V (k-1)) := by rw [w0,vl]
      _ = _ := by ring
  constructor
  · apply le_of_mul_le_mul_left (a:=H*((k:ℤ)+1)) _ (mul_pos hp (by omega))
    calc
      _ = ((m:ℤ)-k+1)*(k-2)*((k:ℤ)+1)*(H*V (k+1)) := by ring
      _ = ((m:ℤ)-k+1)*(k-2)*U (k+1)*(((k:ℤ)+1)*B (k+1)) := by rw [vr];ring
      _ = ((m:ℤ)-k+1)*(k-2)*U (k+1)*((x-3)*B k) := by rw [bn]
      _ ≤ ((m:ℤ)-k)*(x-5)*((k:ℤ)+1)*(U k*B k) := by nlinarith only [mul_nonneg su (bpos k).le]
      _ = _ := by rw [←v0];ring
  · have l0 : H*(V k-2*W k)=L k*B k := by dsimp only [L];linear_combination v0-2*w0
    have ll : H*(V (k-1)-2*W (k-1))=L (k-1)*B (k-1) := by dsimp only [L];linear_combination vl-2*wl
    have mult : (x-4)*((k:ℤ)+1)*(B (k-1)*B (k+1))=(k:ℤ)*(x-3)*B k^2 := by
      calc
        _=((x-4)*B (k-1))*(((k:ℤ)+1)*B (k+1)) := by ring
        _=_ := by rw [bp,←bn];ring
    have g : ((x-4)*((k:ℤ)+1)*H^2)*((V (k-1)-2*W (k-1))*V (k+1)) <
        ((x-4)*((k:ℤ)+1)*H^2)*((V k-2*W k)*V k) := by
      calc
        _ = ((x-4)*((k:ℤ)+1))*(H*(V (k-1)-2*W (k-1)))*(H*V (k+1)) := by ring
        _ = (L (k-1)*U (k+1))*((x-4)*((k:ℤ)+1)*(B (k-1)*B (k+1))) := by rw [ll,vr];ring
        _ = (L (k-1)*U (k+1))*((k:ℤ)*(x-3)*B k^2) := by rw [mult]
        _ < ((x-4)*((k:ℤ)+1))*(L k*B k)*(U k*B k) := by nlinarith only [mul_pos low (sq_pos_of_pos (bpos k))]
        _ = _ := by rw [←l0,←v0];ring
    have := lt_of_mul_lt_mul_left g (mul_nonneg (mul_nonneg xp.le (by omega)) (sq_nonneg H))
    nlinarith only [show (V (k-1)-2*W (k-1))*V (k+1)<(V k-2*W k)*V k from this] 
end AssocBracket

end

section

/-! Successive shifted fan coefficients are ordered by their shift index. -/
open AssocShell AssocInterior
namespace AssocBracket

theorem term_ratio {m k a : ℕ} (ha : 2≤ a) (hak : a<k) (hm : k+2≤ m) :
    ((m:ℤ)-k+1)*((k:ℤ)-a)*term m k a =
    ((m:ℤ)-k)*((m:ℤ)+k-2*a-1)*term m (k-1) a := by
  obtain ⟨s,rfl⟩ : ∃s,m=a+s+1 := ⟨m-a-1,by omega⟩
  obtain ⟨t,rfl⟩ : ∃t,k=a+t+1 := ⟨k-a-1,by omega⟩
  have rc:=scalar_fan s (t+1) (by omega)
  have rp:=scalar_fan s t (by omega)
  have rb:=bin_succ s t
  simp only [term,shift,show a≤ a+t+1 by omega,if_true,show a+t+1-1=a+t by omega,
    show a≤ a+t by omega,show a+s+1+2-a=s+3 by omega,show a+t+1-a=t+1 by omega,
    show a+t-a=t by omega]
  push_cast at rc ⊢
  apply mul_left_cancel₀ (show (s:ℤ)+1≠0 by positivity)
  linear_combination (s-t+1:ℤ)*(t+1)*AssocTail.cat (a-2)*rc -
    (s-t:ℤ)*(s+t+1)*AssocTail.cat (a-2)*rp -
    (s-t+1:ℤ)*(s-t)*AssocTail.cat (a-2)*rb

private theorem nn (m k a : ℕ) : 0 ≤ term m k a := by
  apply mul_nonneg (AssocTail.cat_nonneg _)
  unfold shift
  split_ifs
  · exact positive_F _ _
  · exact le_rfl

private theorem cross_ratios {da db na nb wa wb va vb : ℤ} (pa : 0<da) (pb : 0<db)
    (pva : 0≤va) (pvb : 0≤vb) (a : da*wa=na*va) (b : db*wb=nb*vb)
    (step : na*db≤nb*da) : wa*vb≤va*wb := by
  apply le_of_mul_le_mul_left (a:=da*db) _ (mul_pos pa pb)
  calc (da*db)*(wa*vb) = (na*db)*(va*vb) := by linear_combination db*vb*a
       _ ≤ (nb*da)*(va*vb) := mul_le_mul_of_nonneg_right step (mul_nonneg pva pvb)
       _ = (da*db)*(va*wb) := by linear_combination -(da*va)*b

theorem term_ordered {m k a b : ℕ} (hk : 3≤ k) (hm : k+2≤ m) (ha : 2≤ a)
    (hab : a≤ b) (_hb : b≤ m) :
    term m k a * term m (k-1) b ≤ term m (k-1) a * term m k b := by
  by_cases inside : b<k
  · let M : ℤ:=m
    let K : ℤ:=k
    let A : ℤ:=a
    let B : ℤ:=b
    have p : 0<M-K+1 := by dsimp [M,K];omega
    have pa : 0<K-A := by dsimp [K,A];omega
    have pb : 0<K-B := by dsimp [K,B];omega
    have q : 0≤M-K := by dsimp [M,K];omega
    have r : 0≤M-K-1 := by dsimp [M,K];omega
    have t : 0≤B-A := by dsimp [B,A];omega
    refine cross_ratios (mul_pos p pa) (mul_pos p pb) (nn m (k-1) a) (nn m (k-1) b)
      (term_ratio ha (by omega) hm) (term_ratio (by omega) inside hm) ?_
    change (M-K)*(M+K-2*A-1)*((M-K+1)*(K-B))≤(M-K)*(M+K-2*B-1)*((M-K+1)*(K-A))
    have h:=mul_nonneg (mul_nonneg q p.le) (mul_nonneg r t)
    linarith only [show 0≤(M-K)*(M-K+1)*(M-K-1)*(B-A) by simpa only [mul_assoc] using h]
  · have z : term m (k-1) b=0 := by simp [term,shift,show ¬b≤ k-1 by omega]
    rw [z,mul_zero]
    exact mul_nonneg (nn ..) (nn ..)

theorem prev_term_two_pos {m k : ℕ} (hk : 3≤ k) (hm : k+2≤ m) : 0<term m (k-1) 2 := by
  obtain ⟨s,rfl⟩ : ∃s,m=s+3 := ⟨m-3,by omega⟩
  obtain ⟨t,rfl⟩ : ∃t,k=t+3 := ⟨k-3,by omega⟩
  have raw:=scalar_fan s t (by omega)
  have p : 0<binRow s t := by
    unfold binRow
    exact_mod_cast (Nat.choose_pos (show t ≤ s+t by omega))
  have f : (0:ℤ)<s+1-t := by omega
  have prod : 0<((s:ℤ)+1)*F (s+3) t := raw ▸ mul_pos f p
  have h : 0<F (s+3) t := pos_of_mul_pos_right prod (by positivity)
  simpa [term,shift,AssocTail.cat,show t+3-1=t+2 by omega,show 2≤t+2 by omega] using h

end AssocBracket

end

section

/-! The first-return convolution and the ballot triangle have the same Pascal
recurrence and agree on the Catalan diagonal. -/
open Finset AssocShell AssocTail
namespace AssocFirstReturn

private def conv (v u : ℕ) : ℤ := ∑ s∈range (u+1), cat s*F (v-s-1) (u-s)

private theorem pascal {v u : ℕ} (bound : u+3≤v) :
    F (v+1) (u+1)=F v (u+1)+F (v+1) u := by
  let m := v-2
  have e := row_step m u (by dsimp [m]; omega)
  rw [show m+3=v+1 by dsimp [m];omega,show m+2=v by dsimp [m];omega] at e
  linarith

private theorem diagonal (u : ℕ) : conv (u+3) u=F (u+3) u := by
  unfold conv
  rw [top_F,sum_range_succ]
  have rest : (∑ s∈range u,cat s*F (u+3-s-1) (u-s))=0 := by
    apply sum_eq_zero
    intro s hs
    have lt := mem_range.mp hs
    rw [show u+3-s-1=(u-s-1)+3 by omega,dead (by omega : u-s-1<u-s),mul_zero]
  rw [rest,Nat.sub_self,F_zero]
  ring

private theorem conv_pascal {v u : ℕ} (bound : u+4≤v) :
    conv (v+1) (u+1)=conv v (u+1)+conv (v+1) u := by
  unfold conv
  rw [sum_range_succ (n:=u+1),sum_range_succ (n:=u+1)]
  simp only [Nat.sub_self,F_zero,mul_one]
  have main : (∑ s∈range (u+1),cat s*F (v+1-s-1) (u+1-s)) =
      (∑ s∈range (u+1),cat s*F (v-s-1) (u+1-s))+
      (∑ s∈range (u+1),cat s*F (v+1-s-1) (u-s)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    have small := mem_range.mp hs
    have step := pascal (v:=v-s-1) (u:=u-s) (by omega)
    rw [show v-s-1+1=v+1-s-1 by omega,show u-s+1=u+1-s by omega] at step
    rw [step,mul_add]
  rw [main]
  ring

theorem first_return {v u : ℕ} (bound : u+3≤v) :
    ∑ s∈range (u+1),cat s*F (v-s-1) (u-s) = F v u := by
  change conv v u=F v u
  induction u generalizing v with
  | zero => simp [conv,cat,F_zero]
  | succ u outer =>
    induction v, bound using Nat.le_induction with
    | base => exact diagonal _
    | succ v bound inner =>
      rw [conv_pascal (by omega),inner,outer (by omega),pascal (by omega)]

end AssocFirstReturn

end

section

/-! The two ear tails are suffixes of the same first-return mass on a fixed support. -/
open Finset AssocShell
namespace AssocBracket

theorem term_sum {m k : ℕ} (lower : 2 ≤ k) (upper : k ≤ m-2) :
    ∑ a∈Icc 2 m,term m k a=weight m k := by
  have km : k ≤ m := by omega
  have restricted : ∑ a∈Icc 2 k,term m k a = ∑ a∈Icc 2 m,term m k a := by
    apply sum_subset (Icc_subset_Icc_right km)
    intro a ha h
    have low := (mem_Icc.mp ha).1
    have lt : ¬a ≤ k := fun ok => h (mem_Icc.mpr ⟨low,ok⟩)
    simp [term,shift,lt]
  rw [←restricted]
  calc
    _ = ∑ s∈range (k-2+1),AssocTail.cat s*F ((m+1)-s-1) (k-2-s) := by
      refine sum_bij' (fun a _ => a-2) (fun s _ => s+2) ?_ ?_ ?_ ?_ ?_
      · intro a ha; have hh := mem_Icc.mp ha; exact mem_range.mpr (by omega)
      · intro s hs; have hh := mem_range.mp hs; exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro a ha; have hh := mem_Icc.mp ha; omega
      · intro s _; omega
      · intro a ha
        obtain ⟨low,high⟩:=mem_Icc.mp ha
        simp only [term,shift,if_pos high]
        rw [show m+2-a=m+1-(a-2)-1 by omega,show k-a=k-2-(a-2) by omega]
    _ = _ := AssocFirstReturn.first_return (by omega)

private def tail (m k j : ℕ) : ℤ := ∑ a∈(Icc 2 m).filter (j ≤ ·),term m k a

private theorem tail_step {m j : ℕ} (k : ℕ) (lo : 2 ≤ j) (hi : j ≤ m) :
    tail m k j = term m k j + tail m k (j+1) := by
  have same : (Icc 2 m).filter (j ≤ ·) = insert j ((Icc 2 m).filter (j+1 ≤ ·)) := by
    ext a
    simp only [mem_filter,mem_insert,mem_Icc]
    omega
  have nn : j∉(Icc 2 m).filter (j+1 ≤ ·) := fun h => by have hh := (mem_filter.mp h).2;omega
  exact (congrArg (fun S : Finset ℕ => ∑a∈S,term m k a) same).trans (sum_insert nn)

theorem tail_representation {m k j : ℕ} (lower : 2 ≤ k) (upper : k ≤ m-2)
    (left : 2 ≤ j) (middle : 2*j ≤ m+3) :
    N (m+3) j k=virtual m k-
      (∑ a∈(Icc 2 m).filter (j ≤ ·),term m k a)-
      (∑ a∈(Icc 2 m).filter (m+3-j ≤ ·),term m k a) := by
  change N (m+3) j k = virtual m k-tail m k j-tail m k (m+3-j)
  induction j, left using Nat.le_induction with
  | base =>
    have all : (Icc 2 m).filter (2 ≤ ·)=Icc 2 m := filter_true_of_mem (fun a ha => (mem_Icc.mp ha).1)
    have none : (Icc 2 m).filter (m+3-2 ≤ ·)=∅ := filter_eq_empty_iff.mpr (by
      intro a ha; have h := (mem_Icc.mp ha).2;omega)
    simp only [tail,all,none,term_sum lower upper,virtual,sum_empty,sub_zero,add_sub_cancel_right]
  | succ j left ih =>
    have ear :=  AssocEarRecurrence.coefficient_step (n:=m+3) (j:=j) left (by omega) k
    have eq : N (m+3) (j+1) k-N (m+3) j k = term m k j-term m k (m+2-j) := by
      simpa only [term,show m+3-j-1=m+2-j by omega,show m+3-j-3=m+2-j-2 by omega,
        show m+2-(m+2-j)=j by omega] using ear
    have t1 := tail_step (m:=m) k left (by omega)
    have t2 := tail_step (m:=m) (j:=m+2-j) k (by omega) (by omega)
    rw [show m+2-j+1=m+3-j by omega] at t2
    rw [show m+3-(j+1)=m+2-j by omega]
    linarith [ih (by omega)]

end AssocBracket

end

section

open AssocShell AssocInterior AssocOuter
namespace AssocBracket

set_option maxHeartbeats 1000000 in
theorem margin_pos (q z : ℕ) :
    let k := (q:ℤ)+2
    let m := k+2+z
    0 < margin m k := by
  dsimp only
  unfold margin numerator num falling4
  ring_nf
  positivity

theorem near_pos {m j k : ℕ} (hk : 2 ≤ k) (hm : k+2 ≤ m) (hj : 2 ≤ j) (hh : 2*j ≤ m+3) :
    0 < N (m+3) j k := by
  obtain ⟨q,rfl⟩ : ∃q,k=q+2 := ⟨k-2,by omega⟩
  obtain ⟨z,rfl⟩ : ∃z,m=(q+2)+2+z := ⟨m-((q+2)+2),by omega⟩
  let k:=q+2
  let m:=k+2+z
  let S:=Finset.Icc 2 m
  have large : 4 ≤ m := by dsimp [m,k];omega
  have sum : ∑a∈S,term m k a=weight m k := term_sum hk (by dsimp [m,k];omega)
  have b (i : ℕ) : ∑a∈S.filter (i≤·),term m k a ≤ weight m k := by
    rw [←sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    exact fun a _ _ => term_nn .. 
  have v := norm_virtual (m:=m) (k:=k) hk (by dsimp [m];omega) large
  have w := norm_weight (m:=m) (k:=k) hk (by dsimp [m];omega) large
  have id : common m*(virtual m k-2*weight m k)=margin m k*binRow (m-4) k := by
    unfold margin
    linear_combination v-2*w
  have p : 0 < margin m k := by
    dsimp only [m,k];push_cast;exact margin_pos q z
  have pos : 0 < virtual m k-2*weight m k := (mul_pos_iff_of_pos_left (common_pos large)).mp
    (id.symm ▸ mul_pos p (row_pos ..))
  have rep := tail_representation (m:=m) (k:=k) (j:=j) hk (by dsimp [m];omega) hj hh
  change 0 < N (m+3) j k
  rw [rep]
  linarith only [pos,b j,b (m+3-j)]

end AssocBracket

end

section

/-! A ratio bound on two nonnegative integer sums passes to every upper interval
when the termwise ratios are nondecreasing, including at zero denominators. -/
open Finset
namespace AssocSuffix

theorem suffix_ratio (S : Finset ℕ) (w v : ℕ → ℤ) (cut : ℕ) (Vprev Vcur : ℤ)
    (hw : ∀ a∈S, 0≤w a) (hv : ∀ a∈S, 0≤v a) (hp : 0<Vprev)
    (mono : ∀ a∈S, ∀ b∈S, a≤b → w a*v b≤v a*w b)
    (total : (∑ a∈S,v a)*Vcur ≤ (∑ a∈S,w a)*Vprev) :
    (∑ a∈S.filter (cut≤·),v a)*Vcur ≤ (∑ a∈S.filter (cut≤·),w a)*Vprev := by
  let L := S.filter (·<cut)
  let H := S.filter (cut≤·)
  have part (f : ℕ → ℤ) : (∑ a∈L,f a)+(∑ a∈H,f a) = ∑ a∈S,f a := by
    simpa only [L,H,not_lt] using sum_filter_add_sum_filter_not S (fun a=>a<cut) f
  have cross : (∑ a∈L,w a)*(∑ b∈H,v b) ≤ (∑ a∈L,v a)*(∑ b∈H,w b) := by
    rw [sum_mul,sum_mul]
    simp only [mul_sum]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    obtain ⟨as,ac⟩ := mem_filter.mp ha
    obtain ⟨bs,cb⟩ := mem_filter.mp hb
    exact mono a as b bs (le_trans (le_of_lt ac) cb)
  have mix : (∑ a∈S,w a)*(∑ b∈H,v b) ≤ (∑ a∈S,v a)*(∑ b∈H,w b) := by
    rw [←part w,←part v]
    linarith only [cross]
  have hH : 0 ≤ ∑ a∈H,v a := sum_nonneg (fun a ha => hv a (mem_filter.mp ha).1)
  by_cases pos : 0 < ∑ a∈S,v a
  · have h := mul_le_mul_of_nonneg_right total hH
    have h' := mul_le_mul_of_nonneg_right mix hp.le
    apply le_of_mul_le_mul_left (a:=∑ a∈S,v a) _ pos
    change _ * ((∑ a∈H,v a)*Vcur) ≤ _ * ((∑ a∈H,w a)*Vprev)
    linarith only [h,h']
  · have hL : 0≤∑ a∈L,v a := sum_nonneg (fun a ha => hv a (mem_filter.mp ha).1)
    have z : (∑ a∈H,v a)=0 := by linarith [part v]
    change (∑ a∈H,v a)*Vcur ≤ (∑ a∈H,w a)*Vprev
    rw [z,zero_mul]
    exact mul_nonneg (sum_nonneg (fun a ha => hw a (mem_filter.mp ha).1)) hp.le

end AssocSuffix

end

section

open AssocShell
namespace AssocBracket

theorem assemble {S : Finset ℕ} {w v : ℕ → ℤ} {p q : ℕ} {Vprev Vcur Vnext Nprev Ncur : ℤ}
    (hw : ∀ a∈S, 0 ≤ w a) (hv : ∀ a∈S, 0 ≤ v a)
    (hp : 0 < Vprev)
    (mono : ∀ a∈S, ∀ b∈S, a≤b → w a*v b≤v a*w b)
    (wtotal : (∑ a∈S,v a)*Vcur ≤ (∑ a∈S,w a)*Vprev)
    (good : ∀ a∈S, 0 ≤ w a*Vcur-v a*Vnext)
    (low : 2*((∑ a∈S,w a)*Vcur-(∑ a∈S,v a)*Vnext) < Vcur^2-Vprev*Vnext)
    (rprev : Nprev=Vprev-(∑ a∈S.filter (p≤·),v a)-(∑ a∈S.filter (q≤·),v a))
    (rcur : Ncur=Vcur-(∑ a∈S.filter (p≤·),w a)-(∑ a∈S.filter (q≤·),w a)) :
    Ncur*Vprev ≤ Nprev*Vcur ∧ Nprev*Vnext < Ncur*Vcur := by
  have u := AssocSuffix.suffix_ratio S w v p Vprev Vcur hw hv hp mono wtotal
  have t := AssocSuffix.suffix_ratio S w v q Vprev Vcur hw hv hp mono wtotal
  have b (i : ℕ) : (∑a∈S.filter (i≤·),w a)*Vcur-(∑a∈S.filter (i≤·),v a)*Vnext ≤
      (∑a∈S,w a)*Vcur-(∑a∈S,v a)*Vnext := by
    simp only [Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    exact fun a ha _ => good a ha
  rw [rprev,rcur]
  constructor
  · linarith only [u,t]
  · nlinarith only [b p,b q,low]

theorem interlace {a b c A B : ℤ}
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (B0 : 0 < B)
    (lo : a*B < b*A) (hi : c*A ≤ b*B) (A0 : 0 < A) :
    a*c < b^2 := by
  have bp : 0 < b := by
    by_contra h
    have eq : b=0 := by omega
    rw [eq,zero_mul] at lo
    exact (not_lt_of_ge (mul_nonneg a0 B0.le)) lo
  apply lt_of_mul_lt_mul_left (a:=A) _ A0.le
  calc
    A*(a*c) ≤ a*(b*B) := by nlinarith only [mul_le_mul_of_nonneg_left hi a0]
    _ < b*(b*A) := by nlinarith only [mul_lt_mul_of_pos_left lo bp]
    _ = A*b^2 := by ring

end AssocBracket

end

section

open AssocShell AssocInterior
namespace AssocBracket

theorem row_brackets {m j k : ℕ} (hk : 3 ≤ k) (hm : k+2 ≤ m) (hj : 2 ≤ j) (hh : 2*j ≤ m+3) :
    N (m+3) j k*virtual m (k-1) ≤ N (m+3) j (k-1)*virtual m k ∧
    N (m+3) j (k-1)*virtual m (k+1) < N (m+3) j k*virtual m k := by
  let S:=Finset.Icc 2 m
  let v:=term m (k-1)
  let w:=term m k
  let V:=virtual m
  have large : 4 ≤ m := by omega
  have pos:=virtual_pos (m:=m) (k:=k) (by omega) (by omega) large
  have prevp:=virtual_pos (m:=m) (k:=k-1) (by omega) (by omega) large
  have nv : ∀a∈S,0 ≤ v a := fun _ _ => term_nn ..
  have nw : ∀a∈S,0 ≤ w a := fun _ _ => term_nn ..
  have ordered : ∀a∈S,∀b∈S,a≤b → w a*v b≤v a*w b := by
    intro a ha b hb hab
    exact term_ordered hk hm (Finset.mem_Icc.mp ha).1 hab (Finset.mem_Icc.mp hb).2
  have vtotal : ∑a∈S,v a=weight m (k-1) := term_sum (by omega) (by omega)
  have wtotal : ∑a∈S,w a=weight m k := term_sum (by omega) (by omega)
  have sc:=scalar_brackets hk hm
  let D:=((m:ℤ)-k+1)*(k-2)
  let A:=((m:ℤ)-k)*(m+k-5)
  have scale : D*w 2=A*v 2 := by
    have h := term_ratio (m:=m) (k:=k) (a:=2) (by omega) (by omega) hm
    dsimp only [D,A,w,v]
    convert h using 1 <;> ring
  have Dp : 0 < D := mul_pos (by omega) (by omega)
  have minv : 0 < v 2 := prev_term_two_pos hk hm
  have s0 : v 2*V (k+1) ≤ w 2*V k := by
    apply le_of_mul_le_mul_left (a:=D) _ Dp
    calc
      _ = v 2*(D*V (k+1)) := by ring
      _ ≤ v 2*(A*V k) := mul_le_mul_of_nonneg_left sc.2.1 minv.le
      _ = (A*v 2)*V k := by ring
      _ = _ := by rw [←scale];ring
  have two : 2∈S := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have good : ∀a∈S,0 ≤ w a*V k-v a*V (k+1) := by
    intro a ha
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left (a:=v 2) _ minv
    calc
      _ = v a*(v 2*V (k+1)) := by ring
      _ ≤ v a*(w 2*V k) := mul_le_mul_of_nonneg_left s0 (nv a ha)
      _ = (w 2*v a)*V k := by ring
      _ ≤ (v 2*w a)*V k := mul_le_mul_of_nonneg_right (ordered 2 two a ha (Finset.mem_Icc.mp ha).1) pos.le
      _ = _ := by ring
  apply assemble nw nv prevp ordered _ good _ (tail_representation (by omega) (by omega) hj hh)
     (tail_representation (by omega) (by omega) hj hh)
  · rw [vtotal,wtotal];exact sc.1
  · rw [vtotal,wtotal];exact sc.2.2

theorem regular {m j k : ℕ} (_large : 22 ≤ m) (hj : 2 ≤ j) (hh : 2*j ≤ m+3)
    (hk : 3 ≤ k) (hm : k+3 ≤ m) :
    N (m+3) j (k-1)*N (m+3) j (k+1) < N (m+3) j k^2 := by
  have current:=row_brackets (m:=m) (k:=k) hk (by omega) hj hh
  have next:=row_brackets (m:=m) (k:=k+1) (by omega) (by omega) hj hh
  rw [Nat.add_sub_cancel] at next
  apply interlace (near_pos (by omega) (by omega) hj hh).le (near_pos (by omega) (by omega) hj hh).le
    (virtual_pos (by omega) (by omega) (by omega)) current.2 next.1 (virtual_pos (by omega) (by omega) (by omega))

end AssocBracket

end

section

namespace AssocShell

theorem ballot_two (m : ℕ) (hm : 2 ≤ m) :
    2*F (m+3) 2 = ((m:ℤ)-1)*(m+2) := by
  have ua := uncancel m 2 hm
  rw [Nat.cast_sub (show 2 ≤ m+1 by omega)] at ua
  push_cast at ua
  have raw := Nat.choose_succ_right_eq (m+2) 1
  rw [Nat.choose_one_right, show m+2-1=m+1 by omega] at raw
  have comb : ((m+2).choose 2 : ℤ)*2=((m:ℤ)+2)*(m+1) := by exact_mod_cast raw
  apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
  linear_combination 2*ua + ((m:ℤ)-1)*comb

theorem ballot_three (m : ℕ) (hm : 3 ≤ m) :
    6*F (m+3) 3 = ((m:ℤ)-2)*(m+2)*(m+3) := by
  have ua := uncancel m 3 hm
  rw [Nat.cast_sub (show 3 ≤ m+1 by omega)] at ua
  push_cast at ua
  have raw := Nat.choose_succ_right_eq (m+3) 1
  rw [Nat.choose_one_right, show m+3-1=m+2 by omega] at raw
  have comb : ((m+3).choose 2 : ℤ)*2=((m:ℤ)+3)*(m+2) := by exact_mod_cast raw
  have raw' := Nat.choose_succ_right_eq (m+3) 2
  rw [show m+3-2=m+1 by omega] at raw'
  have comb' : ((m+3).choose 3 : ℤ)*3=((m+3).choose 2 : ℤ)*(m+1) := by exact_mod_cast raw'
  apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
  linear_combination 6*ua + 2*((m:ℤ)-2)*comb' + ((m:ℤ)-2)*(m+1)*comb

theorem pair_one (n j : ℕ) : P n j 1 = (j-3 : ℕ) + ((n-j-3 : ℕ) : ℤ) := by
  simp [P, Finset.sum_range_succ, F_zero, F_one, add_comm]

theorem pair_one_bound {m j : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ m+4) :
    P (m+4) j 1 ≤ (m : ℤ) := by rw [pair_one]; omega

theorem near_two {m j : ℕ} (hm : 2 ≤ m) :
    2*N (m+4) j 2 = ((m:ℤ)-1)*(m+2)+4*m-2*P (m+4) j 1 := by
  have h := ballot_two m hm
  simp only [N, shift, if_pos (by decide : 1≤2), if_pos le_rfl, Nat.reduceSub,
    show m+4-1=m+3 by omega, F_one, F_zero, P_zero,
    show m+4-3=m+1 by omega, show m+3-3=m by omega]
  push_cast
  linarith

theorem first_shell {m j : ℕ} (hm : 2 ≤ m) :
    N (m+4) j 0*N (m+4) j 2 ≤ N (m+4) j 1 ^ 2 := by
  rw [N_zero, N_one (by omega : 4 ≤ m+4), one_mul, show m+4-3=m+1 by omega]
  push_cast
  nlinarith [near_two (j:=j) hm, positive_P (m+4) j 1, sq_nonneg ((m:ℤ)-1)]

theorem second_shell {m j : ℕ} (hm : 12 ≤ m) (hj : 2 ≤ j) (hr : j+2 ≤ m+4) :
    N (m+4) j 1*N (m+4) j 3 ≤ N (m+4) j 2 ^ 2 := by
  have h2 := near_two (j:=j) (show 2 ≤ m by omega)
  have hp := pair_one_bound hj hr
  have base : ((m:ℤ)^2+3*m-2) ≤ 2*N (m+4) j 2 := by nlinarith
  have hm' : (12:ℤ) ≤ m := by exact_mod_cast hm
  have ba : 0 ≤ (m:ℤ)^2+3*m-2 := by nlinarith [sq_nonneg (m:ℤ)]
  have square := mul_self_le_mul_self ba base
  have q := ballot_two (m+1) (by omega)
  have q' := ballot_two m (by omega)
  have c := ballot_three m (by omega)
  have upper : 6*N (m+4) j 3 ≤ ((m:ℤ)-2)*(m+2)*(m+3) +
        3*(m*(m+3 : ℤ))+3*(((m:ℤ)-1)*(m+2))-6*m := by
    simp only [N, shift, if_pos (by decide : 1≤3), if_pos (by decide : 2≤3),
      Nat.reduceSub, show m+4-1=m+3 by omega, F_one, show m+3-3=m by omega]
    push_cast at q
    nlinarith [positive_P (m+4) j 2]
  rw [N_one (by omega : 4 ≤ m+4), show m+4-3=m+1 by omega]
  push_cast
  have upper' := mul_le_mul_of_nonneg_left upper (show 0≤(m:ℤ)+1 by positivity)
  have nonneg : 0 ≤ (m:ℤ)^3*(m-8) := mul_nonneg (by positivity) (by omega)
  nlinarith [sq_nonneg ((m:ℤ)-3), sq_nonneg (m:ℤ)]

end AssocShell

end

section

namespace AssocShellTransfer

/-- The finite near-fan coefficient tests after reflection of the ear and removal of the zero tail. -/
def H1 : Prop := ∀ n j k : ℕ, n ≤ 24 → 2 ≤ j → 2*j ≤ n → 1 ≤ k → k < n-2 →
  AssocShell.N n j (k-1)*AssocShell.N n j (k+1) ≤ AssocShell.N n j k ^ 2

/-- Large polygons, with the ear in the first half, only at shells beyond the first two. -/
def H2 : Prop := ∀ n j k : ℕ, 24 < n → 2 ≤ j → 2*j ≤ n → 3 ≤ k → k < n-2 →
  AssocShell.N n j (k-1)*AssocShell.N n j (k+1) ≤ AssocShell.N n j k ^ 2

theorem main : H1 → H2 → OMA.R_mo_511219_R1.H3 := by
  intro small large n hn k hk
  refine ⟨AssocShell.fan_log n k hn hk, ?_⟩
  intro j hj hr
  change AssocShell.N n j (k-1)*AssocShell.N n j (k+1) ≤ AssocShell.N n j k ^ 2
  by_cases he : k < n-2
  · have half (i : ℕ) (hi : 2 ≤ i) (hb : 2*i ≤ n) :
        AssocShell.N n i (k-1)*AssocShell.N n i (k+1) ≤ AssocShell.N n i k ^ 2 := by
      by_cases hsmall : n ≤ 24
      · exact small n i k hsmall hi hb hk he
      · by_cases hlate : 3 ≤ k
        · exact large n i k (by omega) hi hb hlate he
        · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
          rcases (by omega : k=1 ∨ k=2) with rfl | rfl
          · exact AssocShell.first_shell (by omega)
          · exact AssocShell.second_shell (by omega) hi (by omega)
    by_cases side : 2*j ≤ n
    · exact half j hj side
    · simpa only [←AssocShell.near_reflect n j _ (by omega)] using half (n-j) (by omega) (by omega)
  · rw [AssocShell.near_cap hj hr (by omega : n-2 < k+1), mul_zero]
    positivity

end AssocShellTransfer

end

section

namespace AssocShell

private def quickF (v k : ℕ) : ℤ :=
  if v ≤ 2 then (if k=0 then 1 else 0) else if k ≤ v-3 then
    (((v-2-k) * ((v-3+k).factorial / (k.factorial*(v-3).factorial)) / (v-2) : ℕ) : ℤ) else 0

private def quickP (v j k : ℕ) :=
  ((List.range (k+1)).map (fun i => quickF j i * quickF (v-j) (k-i))).sum

private def quickN (v j k : ℕ) := shift (quickF v) 1 k + quickF (v-1) k +
  shift (quickF (v-1)) 1 k -2*shift (quickF (v-1)) 2 k -
  shift (quickP v j) 1 k + shift (quickP v j) 2 k

private def checkRow (n : ℕ) : Bool := (List.range (n/2+1)).all fun j =>
  2 > j || (List.range (n-2)).all fun k =>
    1 > k || decide (quickN n j (k-1) * quickN n j (k+1) ≤ quickN n j k ^ 2)

end AssocShell

end

section

open AssocShell AssocInterior
namespace AssocOuter

theorem endpoint {m : ℕ} (hm : 3 ≤ m) :
    ((2*(m:ℤ)-1)*(2*m+1))*N (m+3) 2 (m+1)=((m:ℤ)-2)*binRow m (m+1) := by
  obtain ⟨a,rfl⟩ : ∃ a,m=a+1 := ⟨m-1,by omega⟩
  let m := a+1
  change ((2*(m:ℤ)-1)*(2*m+1))*N (m+3) 2 (m+1)=((m:ℤ)-2)*binRow m (m+1)
  have dead {v k : ℕ} (hv : 3 ≤ v) (hk : v-3 < k) : F v k=0 := by
    simp [F,show ¬ v≤2 by omega, show ¬ k≤v-3 by omega]
  have top : N (m+3) 2 (m+1) = F (m+3) m - 2*F (a+3) a := by
    simp only [N,shift,if_pos (show 1 ≤ m+1 by omega),
      if_pos (show 2 ≤ m+1 by dsimp [m]; omega), Nat.add_sub_cancel,
      show m+1-2=a by dsimp [m]; omega, show m+3-1=a+3 by rfl,
      outer_pair, dead (by omega : 3 ≤ a+3) (by dsimp [m]; omega : a+3-3 < m+1),
      dead (by omega : 3 ≤ a+3) (by dsimp [m]; omega : a+3-3 < m),
      dead (by dsimp [m]; omega : 3 ≤ m+1) (by dsimp [m]; omega : m+1-3 < m),
      dead (by dsimp [m]; omega : 3 ≤ m+1) (by dsimp [m]; omega : m+1-3 < a)]
    ring
  have fs : ((m:ℤ)+1)*F (m+3) m=binRow m m := by simpa using scalar_fan m m (by omega)
  have prev : (m:ℤ)*F (a+3) a=binRow a a := by
    simpa [m] using scalar_fan a a (by omega)
  have row := prev_row a a
  have step := bin_succ m a
  have step' := bin_succ m m
  have twice : 2*(2*(m:ℤ)-1)*F (a+3) a=binRow m m := by
    apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by dsimp [m]; positivity)
    dsimp [m] at *
    push_cast at *
    linear_combination 2*(2*((a:ℤ)+1)-1)*prev + 2*row + step
  rw [top]
  apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
  linear_combination (2*(m:ℤ)-1)*(2*m+1)*fs-((m:ℤ)+1)*(2*m+1)*twice+((m:ℤ)-2)*step'

set_option maxHeartbeats 1000000 in
theorem final_gap (q : ℕ) :
    let m := (q:ℤ)+3
    0 < (m+1)*(m+m)*numerator m m^2*den m (m-1)*((2*m-1)*(2*m+1)) -
      m*(m+m+1)*numerator m (m-1)*(m-2)*den m m^2 := by
  dsimp only
  unfold numerator den falling4
  ring_nf
  positivity

end AssocOuter

end

section

open AssocShell AssocInterior
namespace AssocOuter

private theorem diagonal {a b c d ul u ur dl D dr bl B br sl s sr : ℤ}
    (gap : 0 < a*b*u^2*dl*dr-c*d*ul*ur*D^2)
    (eu : D*s=u*B) (el : dl*sl=ul*bl) (er : dr*sr=ur*br)
    (left : b*bl=c*B) (right : a*br=d*B) (hc : 0 < B)
    (hp : 0 < a*b*dl*dr*D^2) : sl*sr<s^2 := by
  have neighbors : c*d*B^2 = a*b*bl*br := by
    calc
      _ = (c*B)*(d*B) := by ring
      _ = _ := by rw [←left,←right]; ring
  have e : (a*b*u^2*dl*dr-c*d*ul*ur*D^2)*B^2 =
      (a*b*dl*dr*D^2)*(s^2-sl*sr) := by
    calc
      _ = a*b*dl*dr*(u*B)^2 - (c*d*B^2)*ul*ur*D^2 := by ring
      _ = a*b*dl*dr*(D*s)^2 - a*b*D^2*((ul*bl)*(ur*br)) := by rw [neighbors,eu]; ring
      _ = _ := by rw [←el,←er]; ring
  have pos := e ▸ mul_pos gap (sq_pos_of_pos hc)
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hp).mp pos)

private theorem stable {m k : ℕ} (hk : 3 ≤ k) (hm : k < m) :
    N (m+3) 2 (k-1)*N (m+3) 2 (k+1)<N (m+3) 2 k^2 := by
  obtain ⟨t,rfl⟩ : ∃ t,k=t+3 := ⟨k-3,by omega⟩
  obtain ⟨z,rfl⟩ : ∃ z,m=(t+3)+1+z := ⟨m-((t+3)+1),by omega⟩
  let m := (t+3)+1+z
  change N (m+3) 2 (t+2)*N (m+3) 2 (t+4)<N (m+3) 2 (t+3)^2
  have h0 := outer_scaled (m:=m) (k:=t+3) (by omega) (by dsimp [m]; omega)
  have hl := outer_scaled (m:=m) (k:=t+2) (by omega) (by dsimp [m]; omega)
  have hr' := outer_scaled (m:=m) (k:=t+4) (by omega) (by dsimp [m]; omega)
  have bp := bin_succ m (t+2)
  have bn := bin_succ m (t+3)
  have upper := AssocOuter.gap t z
  dsimp only at upper
  have model : (m:ℤ)=((t:ℤ)+3)+1+z := by simp [m]
  have pos {i : ℕ} : 0 < binRow m i := by
    unfold binRow
    exact_mod_cast Nat.choose_pos (Nat.le_add_left i m)
  have gp : 0 < ((t:ℤ)+4)*(m+(t+3):ℤ)*numerator m (t+3)^2*den m (t+2)*den m (t+4) -
      (t+3)*((m:ℤ)+(t+3)+1)*numerator m (t+2)*numerator m (t+4)*den m (t+3)^2 := by
    rw [model]
    convert upper using 1; ring_nf
  refine diagonal (bl:=binRow m (t+2)) (B:=binRow m (t+3)) (br:=binRow m (t+4))
    (sl:=N (m+3) 2 (t+2)) (s:=N (m+3) 2 (t+3)) (sr:=N (m+3) 2 (t+4)) gp ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using h0
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using hl
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using hr'
  · push_cast at bp
    linear_combination bp
  · push_cast at bn
    linear_combination -bn
  · exact pos
  · have get (i : ℕ) (h : 4 ≤ m+i) : 0<den m i := den_pos h
    have dl := get (t+2) (by dsimp [m]; omega)
    have dr := get (t+4) (by dsimp [m]; omega)
    have d0 := get (t+3) (by dsimp [m]; omega)
    push_cast at dl dr d0
    positivity

private theorem terminal {m : ℕ} (hm : 3 ≤ m) :
    N (m+3) 2 (m-1)*N (m+3) 2 (m+1)<N (m+3) 2 m^2 := by
  obtain ⟨t,rfl⟩ : ∃ t,m=t+3 := ⟨m-3,by omega⟩
  let m := t+3
  have h0 := outer_scaled (m:=m) (k:=m) (by dsimp [m]; omega) le_rfl
  have hl := outer_scaled (m:=m) (k:=t+2) (by omega) (by dsimp [m]; omega)
  have hr := endpoint (m:=m) (by dsimp [m]; omega)
  have bp := bin_succ m (t+2)
  have bn := bin_succ m m
  have cpos : 0 < binRow m m := by unfold binRow; exact_mod_cast Nat.choose_pos (Nat.le_add_left m m)
  have dl := den_pos (m:=m) (k:=t+2) (by dsimp [m]; omega)
  have d0 := den_pos (m:=m) (k:=m) (by dsimp [m]; omega)
  have mp : (m:ℤ)=(t:ℤ)+3 := by simp [m]
  have gp := final_gap t
  dsimp only at gp
  have g : 0 < ((m:ℤ)+1)*(m+m:ℤ)*numerator m m^2*den m (t+2)*((2*m-1)*(2*m+1)) -
      m*((m:ℤ)+m+1)*numerator m (t+2)*(m-2)*den m m^2 := by
    rw [mp]
    convert gp using 1; ring_nf
  change N (m+3) 2 (t+2)*N (m+3) 2 (m+1)<N (m+3) 2 m^2
  refine diagonal (bl:=binRow m (t+2)) (B:=binRow m m) (br:=binRow m (m+1))
    (sl:=N (m+3) 2 (t+2)) (s:=N (m+3) 2 m) (sr:=N (m+3) 2 (m+1)) g ?_ ?_ ?_ ?_ ?_ cpos ?_
  · exact h0
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using hl
  · exact hr
  · push_cast at bp
    change ((m:ℤ)+m)*binRow m (t+2)=m*binRow m (t+3)
    rw [mp]
    rw [mp] at bp
    linear_combination bp
  · linear_combination -bn
  · push_cast at dl
    have pos1 : 0 < 2*(m:ℤ)-1 := by omega
    have pos2 : 0 < (m:ℤ)+m := by omega
    positivity

theorem adjacent {m k : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) :
    N (m+3) 2 (k-1)*N (m+3) 2 (k+1)<N (m+3) 2 k^2 := by
  rcases hm.eq_or_lt with rfl | h
  · exact terminal hk
  · exact stable hk h

end AssocOuter

end

section

open AssocShell
namespace AssocTail

theorem row_bound (a k : ℕ) : F (a+3) k ≤ cat a := by
  by_cases h : k ≤ a
  · have go (e k : ℕ) (hk : k+e=a) : F (a+3) k ≤ cat a := by
      induction e generalizing k with
      | zero =>
        have eq : k=a := by omega
        rw [eq,top_F]
      | succ e ih =>
        have hi := ih (k+1) (by omega)
        have step := row_step a k (by omega)
        linarith [positive_F (a+2) (k+1)]
    exact go (a-k) k (by omega)
  · rw [dead (by omega)]
    exact cat_nonneg _

def Q (a b k : ℕ) := ∑ i ∈ Finset.range (k+1), F (a+3) i * F (b+3) (k-i)

theorem Q_eq (a b k : ℕ) : P (a+b+6) (a+3) k=Q a b k := by
  simp only [P,Q,show a+b+6-(a+3)=b+3 by omega]

theorem Q_zero {a b k : ℕ} (h : a+b < k) : Q a b k=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases ai : a < i
  · rw [dead ai,zero_mul]
  · rw [dead (by omega : b < k-i),mul_zero]

theorem Q_top (a b : ℕ) : Q a b (a+b)=cat a*cat b := by
  unfold Q
  rw [Finset.sum_eq_single a]
  · simp [top_F]
  · intro i hi hn
    by_cases ai : a < i
    · rw [dead ai,zero_mul]
    · rw [dead (by omega : b < a+b-i),mul_zero]
  · simp

theorem Q_upper {a b k r : ℕ} (shifted : k+r=a+b) :
    Q a b k ≤ ((r:ℤ)+1)*(cat a*cat b) := by
  let s := (Finset.range (k+1)).filter (fun i => k-b ≤ i ∧ i ≤ a)
  have sub : s ⊆ Finset.Icc (k-b) a := fun i hi => Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
  have cn := Finset.card_le_card sub
  rw [Nat.card_Icc] at cn
  have bound : s.card ≤ r+1 := by omega
  have restricted : Q a b k = ∑ i ∈ s, F (a+3) i * F (b+3) (k-i) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro i hi om
    by_cases ai : a < i
    · rw [dead ai,zero_mul]
    · have low : i < k-b := by
        by_contra h
        exact om (Finset.mem_filter.mpr ⟨hi,by omega,by omega⟩)
      rw [dead (by omega : b < k-i),mul_zero]
  calc
    _ = _ := restricted
    _ ≤ ∑ _i ∈ s, cat a*cat b := Finset.sum_le_sum fun i _ =>
      mul_le_mul (row_bound a i) (row_bound b (k-i)) (positive_F _ _) (cat_nonneg a)
    _ = (s.card:ℤ)*(cat a*cat b) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (mul_nonneg (cat_nonneg _) (cat_nonneg _))

theorem Q_lower_last {a b k : ℕ} (shifted : k+1=a+b) :
    cat a*cat b ≤ Q a b k := by
  have term (i : ℕ) (hi : i≤k) : F (a+3) i*F (b+3) (k-i) ≤ Q a b k :=
    Finset.single_le_sum (f:=fun i => F (a+3) i*F (b+3) (k-i))
    (fun _ _ => mul_nonneg (positive_F _ _) (positive_F _ _)) (Finset.mem_range.mpr (by omega))
  cases a with
  | zero =>
    have z : b=k+1 := by omega
    subst b
    simpa [top_F,tail1] using term 0 (by omega)
  | succ x =>
    have h := term x (by omega)
    rw [show k-x=b by omega,top_F b,tail1 x] at h
    exact h

end AssocTail

end

section

open AssocShell
namespace AssocTail

theorem cat_pos (i : ℕ) : 0 < cat i := by
  have h := Nat.centralBinom_pos i
  rw [←succ_mul_catalan_eq_centralBinom] at h
  unfold cat
  exact_mod_cast (Nat.pos_of_mul_pos_left h)

theorem cat_le_four (i : ℕ) : cat (i+1) ≤ 4*cat i := by
  have h : 2*(2*(i:ℤ)+1) ≤ ((i:ℤ)+2)*4 := by omega
  have b := mul_le_mul_of_nonneg_right h (cat_nonneg i)
  apply (le_of_mul_le_mul_left · (show 0 < (i:ℤ)+2 by positivity))
  rw [cat_rule,←mul_assoc]
  exact b

theorem tail4 (i : ℕ) : F (i+7) i = cat (i+4)-3*cat (i+3)+cat (i+2) := by
  have e := row_step (i+4) i (by omega)
  rw [tail3 (i+1),tail2 (i+1)] at e
  linarith

theorem data12 (q a b : ℕ) (h : a+b=q+8) :
    N (q+14) (a+3) (q+12)=cat (q+11)-2*cat (q+10) := by
  have p (k : ℕ) : P (q+14) (a+3) k = Q a b k := by simpa only [h] using Q_eq a b k
  simp only [N,shift,if_pos (show 1 ≤ q+12 by omega),if_pos (show 2 ≤ q+12 by omega),
    show q+14-1=q+13 by omega,show q+12-1=q+11 by omega,show q+12-2=q+10 by omega,p]
  rw [show F (q+14) (q+11) = cat (q+11) from top_F (q+11)]
  rw [show F (q+13) (q+12) = 0 from dead (a:=q+10) (by omega)]
  rw [show F (q+13) (q+11) = 0 from dead (a:=q+10) (by omega)]
  rw [show F (q+13) (q+10) = cat (q+10) from top_F (q+10)]
  rw [Q_zero (a:=a) (b:=b) (by omega : a+b<q+11)]
  rw [Q_zero (a:=a) (b:=b) (by omega : a+b<q+10)]
  ring

theorem data11 (q a b : ℕ) (h : a+b=q+8) :
    N (q+14) (a+3) (q+11)=cat (q+11)-cat (q+10) := by
  have p (k : ℕ) : P (q+14) (a+3) k = Q a b k := by simpa only [h] using Q_eq a b k
  simp only [N,shift,if_pos (show 1 ≤ q+11 by omega),if_pos (show 2 ≤ q+11 by omega),
    show q+14-1=q+13 by omega,show q+11-1=q+10 by omega,show q+11-2=q+9 by omega,p]
  rw [show F (q+14) (q+10) = cat (q+11) from tail1 (q+10)]
  rw [show F (q+13) (q+11) = 0 from dead (a:=q+10) (by omega)]
  rw [show F (q+13) (q+10) = cat (q+10) from top_F (q+10)]
  rw [show F (q+13) (q+9) = cat (q+10) from tail1 (q+9)]
  rw [Q_zero (a:=a) (b:=b) (by omega : a+b<q+10)]
  rw [Q_zero (a:=a) (b:=b) (by omega : a+b<q+9)]
  ring

theorem data10 (q a b : ℕ) (h : a+b=q+8) :
    N (q+14) (a+3) (q+10)=cat (q+11)-cat (q+10)+2*cat (q+9)+cat a*cat b := by
  have p (k : ℕ) : P (q+14) (a+3) k = Q a b k := by simpa only [h] using Q_eq a b k
  have qt : Q a b (q+8)=cat a*cat b := by simpa only [h] using Q_top a b
  simp only [N,shift,if_pos (show 1 ≤ q+10 by omega),if_pos (show 2 ≤ q+10 by omega),
    show q+14-1=q+13 by omega,show q+10-1=q+9 by omega,show q+10-2=q+8 by omega,p]
  rw [show F (q+14) (q+9) = cat (q+11)-cat (q+10) from tail2 (q+9)]
  rw [show F (q+13) (q+10) = cat (q+10) from top_F (q+10)]
  rw [show F (q+13) (q+9) = cat (q+10) from tail1 (q+9)]
  rw [show F (q+13) (q+8) = cat (q+10)-cat (q+9) from tail2 (q+8)]
  rw [Q_zero (a:=a) (b:=b) (by omega : a+b<q+9)]
  rw [qt]
  ring

theorem data9 (q a b : ℕ) (h : a+b=q+8) :
    N (q+14) (a+3) (q+9)=cat (q+11)-2*cat (q+10)+3*cat (q+9)-cat a*cat b+Q a b (q+7) := by
  have p (k : ℕ) : P (q+14) (a+3) k = Q a b k := by simpa only [h] using Q_eq a b k
  have qt : Q a b (q+8)=cat a*cat b := by simpa only [h] using Q_top a b
  simp only [N,shift,if_pos (show 1 ≤ q+9 by omega),if_pos (show 2 ≤ q+9 by omega),
    show q+14-1=q+13 by omega,show q+9-1=q+8 by omega,show q+9-2=q+7 by omega,p]
  rw [show F (q+14) (q+8) = cat (q+11)-2*cat (q+10) from tail3 (q+8)]
  rw [show F (q+13) (q+9) = cat (q+10) from tail1 (q+9)]
  rw [show F (q+13) (q+8) = cat (q+10)-cat (q+9) from tail2 (q+8)]
  rw [show F (q+13) (q+7) = cat (q+10)-2*cat (q+9) from tail3 (q+7)]
  rw [qt]
  ring

theorem data8 (q a b : ℕ) (h : a+b=q+8) :
    N (q+14) (a+3) (q+8)=cat (q+11)-3*cat (q+10)+4*cat (q+9)-2*cat (q+8)-Q a b (q+7)+Q a b (q+6) := by
  have p (k : ℕ) : P (q+14) (a+3) k = Q a b k := by simpa only [h] using Q_eq a b k
  simp only [N,shift,if_pos (show 1 ≤ q+8 by omega),if_pos (show 2 ≤ q+8 by omega),
    show q+14-1=q+13 by omega,show q+8-1=q+7 by omega,show q+8-2=q+6 by omega,p]
  rw [show F (q+14) (q+7) = cat (q+11)-3*cat (q+10)+cat (q+9) from tail4 (q+7)]
  rw [show F (q+13) (q+8) = cat (q+10)-cat (q+9) from tail2 (q+8)]
  rw [show F (q+13) (q+7) = cat (q+10)-2*cat (q+9) from tail3 (q+7)]
  rw [show F (q+13) (q+6) = cat (q+10)-3*cat (q+9)+cat (q+8) from tail4 (q+6)]
  ring

end AssocTail

end

section

open AssocShell
namespace AssocTail

theorem endpoint_gaps {A B C D T P S : ℤ}
    (a3 : 3*B ≤ A) (a4 : A ≤ 4*B) (b3 : 3*C ≤ B) (b4 : B ≤ 4*C)
    (c3 : 3*D ≤ C) (cp : 0 < C) (dp : 0 < D)
    (t0 : 0 ≤ T) (td : T ≤ D) (pl : T ≤ P) (pu : P ≤ 2*T) (su : S ≤ 3*T) :
    (A-B+2*C+T)*(A-2*B) < (A-B)^2 ∧
    (A-2*B+3*C-T+P)*(A-B) < (A-B+2*C+T)^2 ∧
    (A-3*B+4*C-2*D-P+S)*(A-B+2*C+T) < (A-2*B+3*C-T+P)^2 := by
  constructor
  · have h := mul_le_mul_of_nonneg_right (show A-B+2*C+T ≤ A by omega) (show 0 ≤ A-2*B by omega)
    nlinarith [sq_pos_of_pos (show 0 < B by omega)]
  constructor
  · have h := mul_le_mul_of_nonneg_right (show A-2*B+3*C-T+P ≤ A-B+C by omega) (show 0 ≤ A-B by omega)
    have q := sq_le_sq' (show -(A-B+2*C+T) ≤ A-B+2*C by omega) (show A-B+2*C ≤ A-B+2*C+T by omega)
    nlinarith [mul_nonneg (show 0 ≤ A-B by omega) cp.le,sq_pos_of_pos cp]
  · have h := mul_le_mul (show A-3*B+4*C-2*D-P+S ≤ A-3*B+4*C by omega)
       (show A-B+2*C+T ≤ A-B+2*C+D by omega) (show 0 ≤ A-B+2*C+T by omega)
       (show 0 ≤ A-3*B+4*C by omega)
    have q := sq_le_sq' (show -(A-2*B+3*C-T+P) ≤ A-2*B+3*C by omega)
       (show A-2*B+3*C ≤ A-2*B+3*C-T+P by omega)
    have gap := sq_le_sq' (show -(B-C) ≤ 2*C by omega) (show 2*C ≤ B-C by omega)
    have upper := mul_le_mul_of_nonneg_right (show A-3*B+4*C ≤ 8*C by omega) dp.le
    have small := mul_lt_mul_of_pos_left (show 2*D < C by omega) (show 0 < 4*C by omega)
    nlinarith

theorem last_three (q a b : ℕ) (h : a+b=q+8) :
    let v := N (q+14) (a+3)
    v (q+10)*v (q+12) < v (q+11)^2 ∧
    v (q+9)*v (q+11) < v (q+10)^2 ∧
    v (q+8)*v (q+10) < v (q+9)^2 := by
  dsimp only
  rw [data12 q a b h,data11 q a b h,data10 q a b h,data9 q a b h,data8 q a b h]
  apply endpoint_gaps (cat_ge_three (i:=q+10) (by omega)) (cat_le_four _) (cat_ge_three (i:=q+9) (by omega)) (cat_le_four _)
    (cat_ge_three (i:=q+8) (by omega)) (cat_pos _) (cat_pos _) (mul_nonneg (cat_nonneg _) (cat_nonneg _))
  · simpa only [h] using cat_product a b
  · exact Q_lower_last (by omega)
  · exact Q_upper (r:=1) (by omega)
  · exact Q_upper (r:=2) (by omega)

end AssocTail

end

section

/-! Complete the official fan and one-flip coefficient assertion from strict
log-concavity on the regular interior of the physical shell range. -/
open AssocShell
namespace AssocRootTransfer

end AssocRootTransfer

end

/-- The step: large polygons at shells beyond the first two, exactly the cases of the parent's
`AssocRootTransfer.coefficients` that do not use its finite check `small_gons`. -/
theorem OMA.solution : OMA.R_mo_511219_R1_H3_R1.H2 := by
  intro n j k big left mid low high
  change AssocShell.N n j (k-1) * AssocShell.N n j (k+1) ≤ AssocShell.N n j k ^ 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  by_cases interior : k + 3 ≤ m
  · exact (AssocBracket.regular (by omega) left mid low interior).le
  by_cases edge : j = 2
  · subst j
    exact (AssocOuter.adjacent low (by omega)).le
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 11 := ⟨m - 11, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by omega⟩
  have tail := AssocTail.last_three q a (q + 8 - a) (by omega)
  dsimp only at tail
  rcases (show k = q + 11 ∨ k = q + 10 ∨ k = q + 9 by omega) with rfl | rfl | rfl
  · exact tail.1.le
  · exact tail.2.1.le
  · exact tail.2.2.le

