import OMAReductions.R_mse_4815847_R1_H2_R2_H2_R1
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod


namespace PascalTaylor2

def A (j q : ℚ) : ℚ := 25*j^2/4 + 5*j*q - j/4 + q^2

def B (j q : ℚ) : ℚ := 625*j^4/32 + 125*j^3*q/4 - 75*j^3/16 + 75*j^2*q^2/4 - 15*j^2*q/4 + 103*j^2/32 + 5*j*q^3 - 3*j*q^2/4 + 5*j*q/2 - j/16 + q^4/2 + q^2/2

def D (m j q : ℚ) : ℚ := (2*m-j)*(m+2*j+q+1)*(m+2*j+q+2)
def U (m j q : ℚ) : ℚ := 2*(m-3*j-q)*(m-3*j-q-1)*(m-3*j-q-2)
def P (m j q : ℚ) : ℚ := 1-A j q/m+B j q/m^2

def L (j q : ℚ) : ℚ := (15625*j^5 + 31250*j^4*q + 31250*j^4 + 25000*j^3*q^2 + 52500*j^3*q + 43875*j^3 + 10000*j^2*q^3 + 33000*j^2*q^2 + 55950*j^2*q + 33730*j^2 + 2000*j*q^4 + 9200*j*q^3 + 23760*j*q^2 + 29260*j*q + 14536*j + 160*q^5 + 960*q^4 + 3360*q^3 + 6336*q^2 + 6400*q + 2688)/32

def Q (j q : ℚ) : ℚ := -(31250*j^6 + 68750*j^5*q + 9375*j^5 + 62500*j^4*q^2 + 11250*j^4*q - 27000*j^4 + 30000*j^3*q^3 + 2000*j^3*q^2 - 58250*j^3*q - 47595*j^3 + 8000*j^2*q^4 - 2400*j^2*q^3 - 45180*j^2*q^2 - 72090*j^2*q - 37894*j^2 + 1120*j*q^5 - 1200*j*q^4 - 15120*j*q^3 - 35672*j*q^2 - 37612*j*q - 14592*j + 64*q^6 - 160*q^5 - 1856*q^4 - 5792*q^3 - 9216*q^2 - 7296*q - 2304)/32

def R (j q : ℚ) : ℚ := (31250*j^7 + 81250*j^6*q + 12500*j^6 + 90625*j^5*q^2 + 33125*j^5*q - 24000*j^5 + 56250*j^4*q^3 + 36500*j^4*q^2 - 38800*j^4*q - 30480*j^4 + 21000*j^3*q^4 + 21500*j^3*q^3 - 22305*j^3*q^2 - 39985*j^3*q - 21506*j^3 + 4720*j^2*q^5 + 7160*j^2*q^4 - 4770*j^2*q^3 - 16960*j^2*q^2 - 19206*j^2*q - 7988*j^2 + 592*j*q^6 + 1280*j*q^5 + 32*j*q^4 - 2100*j*q^3 - 4140*j*q^2 - 3656*j*q - 1152*j + 32*q^7 + 96*q^6 + 96*q^5 + 96*q^4 + 64*q^3)/32

def E (j : ℚ) : ℚ := 64*(j+3)^6

abbrev residual (m j q : ℚ) (hm : m ≠ 0) :
    m^2*(D m j q*P m (j+1) q-U m j q*P m j q)=m^2*L j q+m*Q j q+R j q := by
  unfold D U P A B L Q R
  field_simp (disch := first | assumption | positivity | norm_num only)
  <;> ring

private abbrev q_cases (q : ℤ) (hq : -2 ≤ q ∧ q ≤ 2) :
    q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by omega

abbrev denominator_bounds (m j : ℕ) (hj : 1 ≤ j) (hm : 16*(j+3) ≤ m)
    (q : ℤ) (hq : -2 ≤ q ∧ q ≤ 2) :
    (m:ℚ)^3 ≤ D m j q ∧ 0 ≤ U m j q ∧ U m j q ≤ D m j q := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases q_cases q hq with rfl|rfl|rfl|rfl|rfl
  all_goals
    norm_num only [Int.cast_neg,Int.cast_one,Int.cast_zero,Int.cast_ofNat]
    unfold D U
    push_cast
    constructor
    · apply sub_nonneg.mp
      ring_nf
      positivity
    · constructor
      · ring_nf; positivity
      · apply sub_nonneg.mp
        ring_nf
        positivity

abbrev residual_budget (m j : ℕ) (hj : 1 ≤ j) (hm : 16*(j+3) ≤ m)
    (q : ℤ) (hq : -2 ≤ q ∧ q ≤ 2) :
    -(D m j q*(E ((j:ℚ)+1)-E j)) ≤ (m:ℚ)^3*L j q+(m:ℚ)^2*Q j q+m*R j q ∧
      (m:ℚ)^3*L j q+(m:ℚ)^2*Q j q+m*R j q ≤ D m j q*(E ((j:ℚ)+1)-E j) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases q_cases q hq with rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> apply sub_nonneg.mp <;>
    (norm_num only [Int.cast_neg,Int.cast_one,Int.cast_zero,Int.cast_ofNat]
     unfold D E L Q R
     push_cast
     ring_nf
     positivity)

abbrev step_error (m j : ℕ) (hj : 1 ≤ j) (hm : 16*(j+3) ≤ m)
    (q : ℤ) (hq : -2 ≤ q ∧ q ≤ 2) (x y : ℚ)
    (hrec : D m j q*y=U m j q*x)
    (hx : -E j ≤ (m:ℚ)^3*(x-P m j q) ∧
      (m:ℚ)^3*(x-P m j q) ≤ E j) :
    -E ((j:ℚ)+1) ≤ (m:ℚ)^3*(y-P m ((j:ℚ)+1) q) ∧
      (m:ℚ)^3*(y-P m ((j:ℚ)+1) q) ≤ E ((j:ℚ)+1) := by
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hd,hu,hud⟩ := denominator_bounds m j hj hm q hq
  have hdp : 0 < D m j q := lt_of_lt_of_le (pow_pos hmp 3) hd
  have he : 0 ≤ E (j:ℚ) := by unfold E; positivity
  have hb := residual_budget m j hj hm q hq
  have hr := residual (m:ℚ) j q (ne_of_gt hmp)
  have hid : D m j q*((m:ℚ)^3*(y-P m ((j:ℚ)+1) q))=
      U m j q*((m:ℚ)^3*(x-P m j q))-((m:ℚ)^3*L j q+(m:ℚ)^2*Q j q+m*R j q) := by
    linear_combination (m:ℚ)^3*hrec-(m:ℚ)*hr
  have hxl := mul_le_mul_of_nonneg_left hx.1 hu
  have hxu := mul_le_mul_of_nonneg_left hx.2 hu
  have hbound := mul_le_mul_of_nonneg_right hud he
  constructor
  · apply (mul_le_mul_iff_of_pos_left hdp).mp
    rw [hid]
    linear_combination hxl+hbound+hb.2
  · apply (mul_le_mul_iff_of_pos_left hdp).mp
    rw [hid]
    linear_combination hxu+hbound+hb.1

end PascalTaylor2

namespace PascalTaylor2

def coef (m j w : ℕ) : ℚ := (2*m-j).choose (m+2*j+w-2)
def center (m : ℕ) : ℚ := (2*m).choose m
def normalized (m j w : ℕ) : ℚ := 2^j*coef m j w/center m

abbrev center_pos (m : ℕ) : 0 < center m := by
  unfold center
  exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)

abbrev choose_down_one (r k : ℕ) (hk : k ≤ r) :
    (r.choose (k+1):ℚ)*((r:ℚ)+1)*((k:ℚ)+1)=
      ((r+1).choose k:ℚ)*((r:ℚ)+1-k)*((r:ℚ)-k) := by
  have h0 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq r k)
  have h1 := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_succ_right_eq r k)
  push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at h0
  push_cast [Nat.cast_sub hk] at h1
  push_cast
  linear_combination ((r:ℚ)+1)*h1+((r:ℚ)-k)*h0

abbrev choose_down_two (r k : ℕ) (hk : k+1 ≤ r) :
    (r.choose (k+2):ℚ)*((r:ℚ)+1)*((k:ℚ)+1)*((k:ℚ)+2)=
      ((r+1).choose k:ℚ)*((r:ℚ)+1-k)*((r:ℚ)-k)*((r:ℚ)-k-1) := by
  have h := choose_down_one r k (by omega)
  have g := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_succ_right_eq r (k+1))
  push_cast [Nat.cast_sub hk] at g
  push_cast
  linear_combination ((r:ℚ)-k-1)*h+((r:ℚ)+1)*((k:ℚ)+1)*g

abbrev normalized_recurrence (m j w : ℕ) (hj : 1 ≤ j)
    (hm : 3*j+w+2 ≤ m) :
    D m j ((w:ℚ)-2)*normalized m (j+1) w=
      U m j ((w:ℚ)-2)*normalized m j w := by
  let r := 2*m-j-1
  let k := m+2*j+w-2
  have hk : k+1 ≤ r := by dsimp [r,k]; omega
  have hh := choose_down_two r k hk
  have hr : r+1=2*m-j := by dsimp [r]; omega
  have hrow : 2*m-(j+1)=r := by dsimp [r]; omega
  have hcol : m+2*(j+1)+w-2=k+2 := by dsimp [k]; omega
  have hc0 : ((r+1).choose k:ℚ)=coef m j w := by simp only [coef,hr,k]
  have hc1 : (r.choose (k+2):ℚ)=coef m (j+1) w := by rw [coef,hrow,hcol]
  have hri : (r:ℚ)=2*(m:ℚ)-j-1 := by
    exact_mod_cast (show (r:ℤ)=2*(m:ℤ)-j-1 by dsimp [r]; omega)
  have hki : (k:ℚ)=(m:ℚ)+2*j+w-2 := by
    exact_mod_cast (show (k:ℤ)=(m:ℤ)+2*j+w-2 by dsimp [k]; omega)
  rw [hc0,hc1,hri,hki] at hh
  unfold D U normalized
  rw [pow_succ]
  linear_combination (2:ℚ)^j*2/center m*hh

abbrev normalized_base_zero (m : ℕ) (hm : 1 ≤ m) : normalized m 1 0=1 := by
  have hr : 2*m-1+1=2*m := by omega
  have hk : m-1+1=m := by omega
  have h := Nat.choose_succ_succ (2*m-1) (m-1)
  simp only [Nat.succ_eq_add_one] at h
  rw [hr,hk] at h
  have hs := Nat.choose_symm (show m-1 ≤ 2*m-1 by omega)
  rw [show 2*m-1-(m-1)=m by omega] at hs
  have hc : center m=2*coef m 1 0 := by
    unfold center coef
    rw [show m+2*1+0-2=m by omega]
    rw [h,← hs]
    push_cast
    ring
  unfold normalized
  norm_num only []
  rw [← hc]
  exact div_self (ne_of_gt (center_pos m))

abbrev normalized_base_adjacent (m w : ℕ) (hm : 1 ≤ m) (hw : w+1 ≤ m) :
    ((m:ℚ)+w+1)*normalized m 1 (w+1)=
      ((m:ℚ)-w-1)*normalized m 1 w := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_succ_right_eq (2*m-1) (m+w))
  push_cast [Nat.cast_sub (by omega : m+w ≤ 2*m-1)] at h
  have h0 : m+2*1+w-2=m+w := by omega
  have h1 : m+2*1+(w+1)-2=m+w+1 := by omega
  unfold normalized coef
  rw [h0,h1]
  norm_num only []
  have hr : ((2*m-1:ℕ):ℚ)=2*(m:ℚ)-1 := by
    exact_mod_cast (show ((2*m-1:ℕ):ℤ)=2*(m:ℤ)-1 by omega)
  rw [hr] at h
  linear_combination 2/center m*h

end PascalTaylor2

namespace PascalTaylor2

def baseNum (m : ℚ) : ℕ → ℚ
  | 0 => 1
  | w+1 => baseNum m w*(m-w-1)

def baseDen (m : ℚ) : ℕ → ℚ
  | 0 => 1
  | w+1 => baseDen m w*(m+w+1)

abbrev baseDen_pos (m w : ℕ) : 0 < baseDen m w := by
  induction w with
  | zero => norm_num only [baseDen]
  | succ w ih => rw [baseDen]; exact mul_pos ih (by positivity)

abbrev base_equation (m w : ℕ) (hm : 1 ≤ m) (hw : w+1 ≤ m) :
    baseDen m w*normalized m 1 w=baseNum m w := by
  induction w with
  | zero =>
    simp only [baseDen,baseNum,one_mul]
    exact normalized_base_zero m hm
  | succ w ih =>
    have hi := ih (by omega)
    have ha := normalized_base_adjacent m w hm (by omega)
    rw [baseDen,baseNum]
    linear_combination baseDen (m:ℚ) w*ha+((m:ℚ)-w-1)*hi

def baseResidual (m : ℚ) (w : ℕ) : ℚ :=
  m^2*baseNum m w-(m^2-A 1 ((w:ℚ)-2)*m+B 1 ((w:ℚ)-2))*baseDen m w

private abbrev w_cases (w : ℕ) (hw : w ≤ 4) :
    w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 := by omega

abbrev base_budget (m w : ℕ) (hw : w ≤ 4) :
    -(baseDen m w*E 1) ≤ (m:ℚ)*baseResidual m w ∧
      (m:ℚ)*baseResidual m w ≤ baseDen m w*E 1 := by
  rcases w_cases w hw with rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> apply sub_nonneg.mp <;>
    (norm_num only [baseResidual,baseNum,baseDen,A,B,E,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
     <;> ring_nf <;> positivity)

abbrev P_scaled (m j q : ℚ) (hm : m ≠ 0) :
    m^2*P m j q=m^2-A j q*m+B j q := by
  unfold P
  field_simp (disch := first | assumption | positivity | norm_num only)
  <;> ring

abbrev normalized_base_error (m w : ℕ) (hm : 64 ≤ m) (hw : w ≤ 4) :
    -E 1 ≤ (m:ℚ)^3*(normalized m 1 w-P m 1 ((w:ℚ)-2)) ∧
      (m:ℚ)^3*(normalized m 1 w-P m 1 ((w:ℚ)-2)) ≤ E 1 := by
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have he := base_equation m w (by omega) (by omega)
  have hp := P_scaled (m:ℚ) 1 ((w:ℚ)-2) (ne_of_gt hmp)
  have hd := baseDen_pos m w
  have hb := base_budget m w hw
  have hid : baseDen m w*((m:ℚ)^3*(normalized m 1 w-P m 1 ((w:ℚ)-2)))=
      (m:ℚ)*baseResidual m w := by
    unfold baseResidual
    linear_combination (m:ℚ)^3*he-(m:ℚ)*baseDen m w*hp
  constructor
  · apply (mul_le_mul_iff_of_pos_left hd).mp
    rw [hid]
    simpa only [mul_neg] using hb.1
  · apply (mul_le_mul_iff_of_pos_left hd).mp
    rw [hid]
    exact hb.2

abbrev normalized_error (m j w : ℕ) (hj : 1 ≤ j) (hm : 16*(j+3) ≤ m)
    (hw : w ≤ 4) :
    -E j ≤ (m:ℚ)^3*(normalized m j w-P m j ((w:ℚ)-2)) ∧
      (m:ℚ)^3*(normalized m j w-P m j ((w:ℚ)-2)) ≤ E j := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction s with
  | zero =>
    simpa only [Nat.add_zero,Nat.cast_one] using normalized_base_error m w (by omega) hw
  | succ s ih =>
    have hi := ih (by omega)
    let q : ℤ := (w:ℤ)-2
    have hq : -2 ≤ q ∧ q ≤ 2 := by dsimp [q]; omega
    have hqc : (q:ℚ)=(w:ℚ)-2 := by
      norm_num only [q,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    have hr0 := normalized_recurrence m (1+s) w (by omega) (by omega)
    have hr : D m ((1+s:ℕ):ℚ) q*normalized m ((1+s)+1) w=
        U m ((1+s:ℕ):ℚ) q*normalized m (1+s) w := by
      simpa only [hqc] using hr0
    have hx : -E ((1+s:ℕ):ℚ) ≤ (m:ℚ)^3*(normalized m (1+s) w-P m ((1+s:ℕ):ℚ) q) ∧
        (m:ℚ)^3*(normalized m (1+s) w-P m ((1+s:ℕ):ℚ) q) ≤ E ((1+s:ℕ):ℚ) := by
      simpa only [hqc] using hi
    have hh := step_error m (1+s) (by omega) (by omega) q hq
      (normalized m (1+s) w) (normalized m ((1+s)+1) w) hr hx
    rw [show 1+(s+1)=(1+s)+1 by omega]
    simpa only [hqc,Nat.cast_add,Nat.cast_one] using hh

end PascalTaylor2

namespace PascalTaylor2
open Finset

abbrev choose_mono_half (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction s with
  | zero => simp only [add_zero, Std.le_refl]
  | succ s ih =>
    have hi := ih (by omega)
    have hn := Nat.choose_le_succ_of_lt_half_left (show a+s < n/2 by omega)
    simpa only [Nat.add_assoc] using hi.trans hn

abbrev choose_interval (n a b : ℕ) (hab : a ≤ b) (hasum : a+b ≤ n) :
    n.choose a ≤ n.choose b := by
  by_cases hb : b ≤ n/2
  · exact choose_mono_half n a b hab hb
  · have hbn : b ≤ n := by omega
    rw [← Nat.choose_symm hbn]
    exact choose_mono_half n a (n-b) (by omega) (by omega)

abbrev global_choose_bound (m j q : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    2^j*(2*m-j).choose (m+2*j+q-2) ≤ (2*m).choose m := by
  by_cases hk : m+2*j+q-2 ≤ 2*m-j
  · let r := 2*m-j
    let k := m+2*j+q-2
    have hjm : j ≤ m := by omega
    have hkr : k ≤ r := hk
    have h1 : (∑ s ∈ range (j+1), j.choose s*r.choose k) ≤
        ∑ s ∈ range (j+1), j.choose s*r.choose (m-s) := by
      apply sum_le_sum
      intro s hs
      have hsj : s ≤ j := by have := mem_range.mp hs; omega
      have hc : r.choose k ≤ r.choose (m-s) := by
        rw [← Nat.choose_symm hkr]
        apply choose_interval
        · dsimp [r,k] at *; omega
        · dsimp [r,k] at *; omega
      exact Nat.mul_le_mul_left (j.choose s) hc
    have h2 : (∑ s ∈ range (j+1), j.choose s*r.choose (m-s)) ≤
        ∑ s ∈ range (m+1), j.choose s*r.choose (m-s) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i hi hnot
      exact Nat.zero_le _
    have hv := Nat.add_choose_eq j r m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    rw [show j+r=2*m by dsimp [r]; omega] at hv
    rw [← sum_mul,Nat.sum_range_choose] at h1
    exact h1.trans (h2.trans_eq hv.symm)
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.mul_zero]
    exact Nat.zero_le _

abbrev normalized_le_one (m j q : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    normalized m j q ≤ 1 := by
  have hn := global_choose_bound m j q hm hj
  have hq : (2:ℚ)^j*coef m j q ≤ center m := by
    unfold coef center
    exact_mod_cast hn
  unfold normalized
  exact (div_le_one (center_pos m)).mpr hq

end PascalTaylor2

namespace PascalTaylor2
abbrev choose_up (r k : ℕ) (hk : k ≤ r) :
    ((r+2).choose (k+1):ℚ)*((k:ℚ)+1)*((r:ℚ)-k+1)=
      (r.choose k:ℚ)*((r:ℚ)+1)*((r:ℚ)+2) := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.add_one_mul_choose_eq r k)
  have g := congrArg (fun n : ℕ => (n:ℚ)) (Nat.choose_mul_succ_eq (r+1) (k+1))
  push_cast [Nat.cast_sub (by omega : k+1 ≤ r+1+1)] at g
  push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at g
  push_cast at h
  push_cast
  linear_combination -((r:ℚ)+2)*h-((k:ℚ)+1)*g

abbrev denominator_comparison (m j q : ℕ) (hj : 1 ≤ j) :
    ((2*(m:ℚ)+1)*(2*m+2))*((m+2*j+q-1)*(m-3*j-q+3)) ≤
      (m+1)^2*((2*m-j+1)*(2*m-j+2)) := by
  let v : ℚ := 5*j+2*q-4
  have hjq : (1:ℚ) ≤ j := by exact_mod_cast hj
  have hq : (0:ℚ) ≤ q := by positivity
  have hv : (j:ℚ) ≤ v := by dsimp [v]; linarith
  have hs1 := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v+j by linarith)
  have hs2 := mul_nonneg (show (0:ℚ) ≤ j by positivity) (sub_nonneg.mpr hjq)
  have hsq : 0 ≤ v^2-j := by nlinarith only [hs1,hs2]
  have hp := mul_nonneg (show (0:ℚ) ≤ 2*m+1 by positivity) hsq
  have he : (m+1)^2*((2*(m:ℚ)-j+1)*(2*m-j+2))-
      ((2*m+1)*(2*m+2))*((m+2*j+q-1)*(m-3*j-q+3))=
      ((m+1)/2)*((2*m+1)*(v^2-j)+j*(j-1)) := by
    dsimp [v]
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (by positivity) (add_nonneg hp hs2)

abbrev coef_boost (m j q : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hk : m+2*j+q-2 ≤ 2*m-j) :
    coef (m+1) j q*((m:ℚ)+2*j+q-1)*((m:ℚ)-3*j-q+3)=
      coef m j q*(2*(m:ℚ)-j+1)*(2*m-j+2) := by
  let r := 2*m-j
  let k := m+2*j+q-2
  have hk0 : k ≤ r := hk
  have hh := choose_up r k hk0
  have hri : (r:ℚ)=2*(m:ℚ)-j := by
    exact_mod_cast (show (r:ℤ)=2*(m:ℤ)-j by dsimp [r,k] at *; omega)
  have hki : (k:ℚ)=(m:ℚ)+2*j+q-2 := by
    exact_mod_cast (show (k:ℤ)=(m:ℤ)+2*j+q-2 by dsimp [k]; omega)
  have hrnext : 2*(m+1)-j=r+2 := by dsimp [r,k] at *; omega
  have hknext : (m+1)+2*j+q-2=k+1 := by dsimp [k]; omega
  have hc0 : (r.choose k:ℚ)=coef m j q := by rfl
  have hc1 : ((r+2).choose (k+1):ℚ)=coef (m+1) j q := by
    rw [coef,hrnext,hknext]
  rw [hc0,hc1,hri,hki] at hh
  linear_combination hh

abbrev center_boost (m : ℕ) :
    center (m+1)*(m+1)^2=center m*(2*(m:ℚ)+1)*(2*m+2) := by
  have hh := choose_up (2*m) m (by omega)
  have hc : 2*(m+1)=2*m+2 := by omega
  unfold center
  rw [hc]
  push_cast at hh ⊢
  linear_combination hh

abbrev normalized_mono (m j q : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    normalized m j q ≤ normalized (m+1) j q := by
  by_cases hk : m+2*j+q-2 ≤ 2*m-j
  · have hb := coef_boost m j q hm hj hk
    have hc := center_boost m
    have hd := denominator_comparison m j q hj
    have hfac : 0 < ((m:ℚ)+1)^2*((m+2*j+q-1)*(m-3*j-q+3)) := by
      have h1 : 0 < (m:ℚ)+2*j+q-1 := by
        have hjQ : (1:ℚ) ≤ j := by exact_mod_cast hj
        have hqQ : (0:ℚ) ≤ q := by positivity
        have hmQ : (1:ℚ) ≤ m := by exact_mod_cast hm
        linarith
      have h2 : 0 < (m:ℚ)-3*j-q+3 := by
        have hi : 3*j+q ≤ m+2 := by omega
        have hi' : 3*(j:ℚ)+q ≤ m+2 := by exact_mod_cast hi
        linarith
      exact mul_pos (sq_pos_of_pos (by positivity)) (mul_pos h1 h2)
    have hcoef : 0 ≤ coef m j q := by unfold coef; positivity
    have hcen := center_pos m
    have hcen' := center_pos (m+1)
    have hp := mul_nonneg (mul_nonneg hcoef hcen.le) (sub_nonneg.mpr hd)
    have hcross : coef m j q*center (m+1) ≤ coef (m+1) j q*center m := by
      apply (mul_le_mul_iff_of_pos_right hfac).mp
      linear_combination hp+coef m j q*((m+2*j+q-1)*(m-3*j-q+3))*hc-
        center m*((m:ℚ)+1)^2*hb
    have hratio := (div_le_div_iff₀ hcen hcen').mpr hcross
    unfold normalized
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hratio (show (0:ℚ) ≤ 2^j by positivity)
  · have hz : coef m j q=0 := by
      unfold coef
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      rfl
    unfold normalized
    rw [hz]
    simp only [mul_zero,zero_div]
    apply div_nonneg _ (center_pos (m+1)).le
    unfold coef
    positivity

end PascalTaylor2

namespace PascalTaylor2
abbrev normalized_nonneg (m j w : ℕ) : 0 ≤ normalized m j w := by
  unfold normalized coef center
  positivity
end PascalTaylor2

namespace PascalTaylor2
open Finset

def baseProduct (m q : ℕ) : ℚ :=
  ∏ i ∈ range q, ((m:ℚ)-i-1)/(m+i+1)

def evalNormalized (m j q : ℕ) : ℚ :=
  baseProduct m q*∏ i ∈ range (j-1), U m ((i+1:ℕ):ℚ) ((q:ℚ)-2)/D m ((i+1:ℕ):ℚ) ((q:ℚ)-2)

abbrev base_product (m q : ℕ) (hm : 1 ≤ m) (hq : q+1 ≤ m) :
    normalized m 1 q=baseProduct m q := by
  induction q with
  | zero =>
    rw [normalized_base_zero m hm]
    simp only [baseProduct, range_zero, prod_div_distrib, prod_empty, ne_eq, one_ne_zero, not_false_eq_true, div_self]
  | succ q ih =>
    have hi := ih (by omega)
    have ha := normalized_base_adjacent m q hm (by omega)
    have hd : 0 < (m:ℚ)+q+1 := by positivity
    have he : normalized m 1 (q+1)=normalized m 1 q*(((m:ℚ)-q-1)/(m+q+1)) := by
      apply (mul_left_cancel₀ (ne_of_gt hd))
      field_simp (disch := first | assumption | positivity | norm_num only)
      <;> linear_combination ha
    rw [he,hi]
    simp only [baseProduct,prod_range_succ]

abbrev normalized_evaluation (m j q : ℕ) (hj : 1 ≤ j) (hm : 3*j+q+2 ≤ m) :
    normalized m j q=evalNormalized m j q := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction s with
  | zero =>
    rw [base_product m q (by omega) (by omega)]
    simp only [evalNormalized, add_zero, tsub_self, range_zero, Nat.cast_add, Nat.cast_one, prod_div_distrib, prod_empty, ne_eq, one_ne_zero, not_false_eq_true, div_self, mul_one]
  | succ s ih =>
    have hi := ih (by omega)
    have hr := normalized_recurrence m (1+s) q (by omega) (by omega)
    have hd : 0 < D m ((1+s:ℕ):ℚ) ((q:ℚ)-2) := by
      unfold D
      have hmQ : 3*(1+(s:ℚ))+q+2 ≤ m := by exact_mod_cast (show 3*(1+s)+q+2 ≤ m by omega)
      push_cast
      apply mul_pos
      · apply mul_pos <;> linarith
      · linarith
    have he : normalized m ((1+s)+1) q=normalized m (1+s) q*
        (U m ((1+s:ℕ):ℚ) ((q:ℚ)-2)/D m ((1+s:ℕ):ℚ) ((q:ℚ)-2)) := by
      apply (mul_left_cancel₀ (ne_of_gt hd))
      field_simp (disch := first | assumption | positivity | norm_num only)
      <;> linear_combination hr
    have hidx : 1+(s+1)=(1+s)+1 := by omega
    rw [hidx,he,hi]
    simp only [evalNormalized,show 1+s-1=s by omega,show 1+s+1-1=s+1 by omega,prod_range_succ]
    rw [show s+1=1+s by omega]
    ring

end PascalTaylor2

namespace PascalTaylor2
open Finset

def avgA (j q : ℚ) : ℚ := 25*j^2/4 + 5*j*q + 49*j/4 + q^2 + 5*q + 37/2

def avgB (j q : ℚ) : ℚ := 625*j^4/32 + 125*j^3*q/4 + 1175*j^3/16 + 75*j^2*q^2/4 + 90*j^2*q + 10903*j^2/32 + 5*j*q^3 + 147*j*q^2/4 + 1105*j*q/4 + 15677*j/16 + q^4/2 + 5*q^3 + 56*q^2 + 795*q/2 + 2827/2

def avgError (j : ℚ) : ℚ :=
  64*((j+3)^6+6*(j+3)^5+45*(j+3)^4+260*(j+3)^3+
    1125*(j+3)^2+3246*(j+3)+4683)

def approxPotential (m q : ℚ) (j : ℕ) : ℚ :=
  2*(1-avgA j q/m+avgB j q/m^2)*(1/2)^j

def errorPotential (j : ℕ) : ℚ := 2*avgError j*(1/2)^j

abbrev approx_diff (m q : ℚ) (j : ℕ) :
    approxPotential m q j-approxPotential m q (j+1)=(1/2:ℚ)^j*P m j q := by
  unfold approxPotential avgA avgB P A B
  push_cast
  rw [pow_succ]
  ring

abbrev error_diff (j : ℕ) :
    errorPotential j-errorPotential (j+1)=(1/2:ℚ)^j*E j := by
  unfold errorPotential avgError E
  push_cast
  rw [pow_succ]
  ring

abbrev approx_sum (m q : ℚ) (J L : ℕ) :
    (∑ i ∈ range L, (1/2:ℚ)^(J+i)*P m (J+i) q)=
      approxPotential m q J-approxPotential m q (J+L) := by
  induction L with
  | zero => simp only [range_zero, one_div, inv_pow, sum_empty, add_zero, sub_self]
  | succ L ih =>
    have hs := approx_diff m q (J+L)
    simp only [Nat.cast_add] at hs
    rw [sum_range_succ,ih,← hs]
    simp only [Nat.add_assoc]
    ring

abbrev error_sum (J L : ℕ) :
    (∑ i ∈ range L, (1/2:ℚ)^(J+i)*E (J+i)) ≤ errorPotential J := by
  have he : (∑ i ∈ range L, (1/2:ℚ)^(J+i)*E (J+i))=
      errorPotential J-errorPotential (J+L) := by
    induction L with
    | zero => simp only [range_zero, one_div, inv_pow, sum_empty, add_zero, sub_self]
    | succ L ih =>
      have hs := error_diff (J+L)
      simp only [Nat.cast_add] at hs
      rw [sum_range_succ,ih,← hs]
      simp only [Nat.add_assoc]
      ring
  have hp : 0 ≤ errorPotential (J+L) := by unfold errorPotential avgError; positivity
  rw [he]
  linarith only [hp]

abbrev finite_tail_error (m J L q : ℕ) (hJ : 1 ≤ J)
    (hm : 16*(J+L+3) ≤ m) (hq : q ≤ 4) :
    -errorPotential J ≤
      (m:ℚ)^3*(∑ i ∈ range L, (1/2:ℚ)^(J+i)*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-2))) ∧
    (m:ℚ)^3*(∑ i ∈ range L, (1/2:ℚ)^(J+i)*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-2))) ≤ errorPotential J := by
  have he : (m:ℚ)^3*(∑ i ∈ range L, (1/2:ℚ)^(J+i)*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-2)))=
      ∑ i ∈ range L, (1/2:ℚ)^(J+i)*((m:ℚ)^3*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-2))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  have hlo : (∑ i ∈ range L, (1/2:ℚ)^(J+i)*(-E (J+i))) ≤
      ∑ i ∈ range L, (1/2:ℚ)^(J+i)*((m:ℚ)^3*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-2))) := by
    apply sum_le_sum
    intro i hi
    have h := normalized_error m (J+i) q (by omega)
      (by have := mem_range.mp hi; omega) hq
    simp only [Nat.cast_add] at h
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  have hhi : (∑ i ∈ range L, (1/2:ℚ)^(J+i)*((m:ℚ)^3*
        (normalized m (J+i) q-P m (J+i) ((q:ℚ)-2)))) ≤
      ∑ i ∈ range L, (1/2:ℚ)^(J+i)*E (J+i) := by
    apply sum_le_sum
    intro i hi
    have h := normalized_error m (J+i) q (by omega)
      (by have := mem_range.mp hi; omega) hq
    simp only [Nat.cast_add] at h
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  have herr := error_sum J L
  simp only [mul_neg,sum_neg_distrib] at hlo
  rw [he]
  constructor
  · linarith only [hlo,herr]
  · exact hhi.trans herr

abbrev first_moment (J : ℚ) : avgA J 1=(25*J^2+69*J+98)/4 := by unfold avgA; ring

end PascalTaylor2

namespace PascalTaylor2

abbrev A_bound (j w : ℕ) (hj : 1 ≤ j) (hw : w ≤ 4) :
    A j ((w:ℚ)-2) ≤ 8*((j:ℚ)+3)^2 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj
  rcases w_cases w hw with rfl|rfl|rfl|rfl|rfl
  all_goals
    apply sub_nonneg.mp
    norm_num only [A,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring_nf
    positivity

abbrev B_nonneg (j w : ℕ) (hj : 1 ≤ j) (hw : w ≤ 4) :
    0 ≤ B j ((w:ℚ)-2) := by
  by_cases hj2 : 2 ≤ j
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj2
    rcases w_cases w hw with rfl|rfl|rfl|rfl|rfl
    all_goals
      norm_num only [B,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring_nf
      positivity
  · have hj1 : j=1 := by omega
    subst j
    rcases w_cases w hw with rfl|rfl|rfl|rfl|rfl <;>
      norm_num only [B,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

abbrev normalized_coarse_scaled (m j w : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hw : w ≤ 4) :
    (m:ℚ)*(1-normalized m j w) ≤ 9*((j:ℚ)+3)^2 := by
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  by_cases hsmall : m ≤ 9*(j+3)^2
  · have hc : (m:ℚ) ≤ 9*((j:ℚ)+3)^2 := by exact_mod_cast hsmall
    have hn := mul_nonneg hmp.le (normalized_nonneg m j w)
    nlinarith only [hc,hn]
  · have hgrid : 16*(j+3) ≤ m := by nlinarith only [hsmall,hj,Nat.zero_le j]
    have ht := normalized_error m j w hj hgrid hw
    have hp := P_scaled (m:ℚ) j ((w:ℚ)-2) (ne_of_gt hmp)
    have ha := mul_le_mul_of_nonneg_right (A_bound j w hj hw) (sq_nonneg (m:ℚ))
    have hb := mul_nonneg (B_nonneg j w hj hw) hmp.le
    have h8 : 8*((j:ℚ)+3)^2 ≤ m := by
      exact_mod_cast (show 8*(j+3)^2 ≤ m by omega)
    have hs := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 8*((j:ℚ)+3)^2) h8 2
    have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg ((j:ℚ)+3))
    have herr : 64*((j:ℚ)+3)^6 ≤ ((j:ℚ)+3)^2*(m:ℚ)^2 := by
      linear_combination hs'
    have hid : (m:ℚ)^3*(normalized m j w-P m j ((w:ℚ)-2))=
        (m:ℚ)^3*normalized m j w-(m:ℚ)^3+
          A j ((w:ℚ)-2)*(m:ℚ)^2-B j ((w:ℚ)-2)*m := by
      linear_combination -(m:ℚ)*hp
    rw [hid] at ht
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hmp)).mp
    unfold E at ht
    linarith only [ht.1,ha,hb,herr]

abbrev first_lower (m j : ℕ) (hj : 1 ≤ j) (hm : 18*(j+3)^2 ≤ m) :
    (1/2:ℚ) ≤ normalized m j 3 := by
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by nlinarith only [hm,Nat.zero_le j])
  have hc := normalized_coarse_scaled m j 3 (by nlinarith only [hm,Nat.zero_le j]) hj (by omega)
  have hmQ : 18*((j:ℚ)+3)^2 ≤ m := by exact_mod_cast hm
  nlinarith only [hc,hmQ,hmp]

end PascalTaylor2

namespace PascalTaylor2
open Finset

def smallAtom (m : ℚ) : ℕ → ℕ → ℚ
  | 1, 0 => 1
  | 1, 1 => (m - 1)/(m + 1)
  | 1, 2 => (m - 2)*(m - 1)/((m + 1)*(m + 2))
  | 2, 0 => 2*(m - 3)*(m - 2)*(m - 1)/((m + 1)*(m + 2)*(2*m - 1))
  | 2, 1 => 2*(m - 4)*(m - 3)*(m - 2)*(m - 1)/((m + 1)*(m + 2)*(m + 3)*(2*m - 1))
  | 2, 2 => 2*(m - 5)*(m - 4)*(m - 3)*(m - 2)*(m - 1)/((m + 1)*(m + 2)*(m + 3)*(m + 4)*(2*m - 1))
  | 3, 0 => 2*(m - 6)*(m - 5)*(m - 4)*(m - 3)*(m - 2)/((m + 1)*(m + 2)*(m + 3)*(m + 4)*(2*m - 1))
  | 3, 1 => 2*(m - 7)*(m - 6)*(m - 5)*(m - 4)*(m - 3)*(m - 2)/((m + 1)*(m + 2)*(m + 3)*(m + 4)*(m + 5)*(2*m - 1))
  | 3, 2 => 2*(m - 8)*(m - 7)*(m - 6)*(m - 5)*(m - 4)*(m - 3)*(m - 2)/((m + 1)*(m + 2)*(m + 3)*(m + 4)*(m + 5)*(m + 6)*(2*m - 1))
  | _, _ => 0


abbrev small_atom_value (m j w : ℕ) (hm : 150 ≤ m)
    (hj : 1 ≤ j ∧ j ≤ 3) (hw : w ≤ 2) :
    normalized m j w=smallAtom m j w := by
  have hv := normalized_evaluation m j w hj.1 (by omega)
  rw [hv]
  have hjc : j=1 ∨ j=2 ∨ j=3 := by omega
  have hwc : w=0 ∨ w=1 ∨ w=2 := by omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases hjc with rfl|rfl|rfl <;> rcases hwc with rfl|rfl|rfl
  all_goals
    norm_num only [smallAtom,evalNormalized,baseProduct,prod_range_succ,
      prod_range_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,zero_add,add_zero,
      mul_one,one_mul,zero_mul,mul_zero,one_pow,pow_one,pow_zero,div_one,
      sub_zero,neg_zero,D,U]
    <;> ring_nf
    <;> field_simp (disch := positivity)
    <;> ring

def recH (m : ℕ) : ℕ → ℚ
  | 0 => 1/2
  | j+1 => recH m j/2+(1/2:ℚ)^(j+1)*
      (normalized m (j+1) 0/2+normalized m (j+1) 1+normalized m (j+1) 2)

def lastGap (m : ℚ) : ℚ :=
  -(2*m+1)*(3*m^2+7*m+6)/((m+1)*(m+2)*(m+3))

def terminalBase (m L : ℕ) : ℚ := lastGap m+∑ j ∈ range L, recH m j

def fourBase (m : ℚ) : ℚ := -(13*m^7 + 415*m^6 + 1825*m^5 + 9325*m^4 - 8798*m^3 + 39580*m^2 - 54600*m + 27360)/(4*(m + 1)*(m + 2)*(m + 3)*(m + 4)*(m + 5)*(m + 6)*(2*m - 1))


abbrev fourBase_step (m : ℚ) (hm : 150 ≤ m) : fourBase m < fourBase (m+1) := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℚ, 0 ≤ x ∧ m=150+x :=
    ⟨m-150,sub_nonneg.mpr hm,by ring⟩
  have _hsub0 : (0:ℚ) < 2*(150+x)-1 := by linarith only [hx]
  have _hsub1 : (0:ℚ) < 2*(150+x+1)-1 := by linarith only [hx]
  have hD0 : (0:ℚ) < 4*((150+x)+1)*((150+x)+2)*((150+x)+3)*((150+x)+4)*((150+x)+5)*((150+x)+6)*(2*(150+x)-1) := by positivity
  have hD1 : (0:ℚ) < 4*((150+x+1)+1)*((150+x+1)+2)*((150+x+1)+3)*((150+x+1)+4)*((150+x+1)+5)*((150+x+1)+6)*(2*(150+x+1)-1) := by positivity
  unfold fourBase
  apply (div_lt_div_iff₀ hD0 hD1).mpr
  apply lt_of_sub_pos
  ring_nf
  positivity

abbrev recH_mono_step (m j : ℕ) (hm : 1 ≤ m) : recH m j ≤ recH (m+1) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h0 := normalized_mono m (j+1) 0 hm (by omega)
    have h1 := normalized_mono m (j+1) 1 hm (by omega)
    have h2 := normalized_mono m (j+1) 2 hm (by omega)
    have h0' := div_le_div_of_nonneg_right h0 (by norm_num only : (0:ℚ) ≤ 2)
    have hi := div_le_div_of_nonneg_right ih (by norm_num only : (0:ℚ) ≤ 2)
    exact add_le_add hi (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0' h1) h2) (by positivity))

set_option maxHeartbeats 0 in
abbrev terminalBase_four (m : ℕ) (hm : 150 ≤ m) : terminalBase m 4=fourBase m := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm

  have h10 := small_atom_value (150+s) 1 0 (by omega) (by omega) (by omega)
  have h11 := small_atom_value (150+s) 1 1 (by omega) (by omega) (by omega)
  have h12 := small_atom_value (150+s) 1 2 (by omega) (by omega) (by omega)
  have h20 := small_atom_value (150+s) 2 0 (by omega) (by omega) (by omega)
  have h21 := small_atom_value (150+s) 2 1 (by omega) (by omega) (by omega)
  have h22 := small_atom_value (150+s) 2 2 (by omega) (by omega) (by omega)
  have h30 := small_atom_value (150+s) 3 0 (by omega) (by omega) (by omega)
  have h31 := small_atom_value (150+s) 3 1 (by omega) (by omega) (by omega)
  have h32 := small_atom_value (150+s) 3 2 (by omega) (by omega) (by omega)
  unfold terminalBase
  norm_num only [sum_range_succ,sum_range_zero,recH,Nat.cast_ofNat]
  rw [h10,h11,h12,h20,h21,h22,h30,h31,h32]
  norm_num only [smallAtom,lastGap,fourBase,Nat.cast_add,Nat.cast_ofNat]
  ring_nf
  field_simp (disch := positivity)
  <;> ring

abbrev terminalBase_step (m L : ℕ) (hm : 150 ≤ m) (hL : 4 ≤ L) :
    terminalBase m L ≤ terminalBase (m+1) L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hL
  have h4 := (fourBase_step (m:ℚ) (by exact_mod_cast hm)).le
  have h4' : terminalBase m 4 ≤ terminalBase (m+1) 4 := by
    rw [terminalBase_four m hm,terminalBase_four (m+1) (by omega)]
    simpa only [Nat.cast_add,Nat.cast_one] using h4
  have hs : (∑ i ∈ range s, recH m (4+i)) ≤ ∑ i ∈ range s, recH (m+1) (4+i) := by
    apply sum_le_sum
    intro i hi
    exact recH_mono_step m (4+i) (by omega)
  unfold terminalBase at h4' ⊢
  rw [sum_range_add,sum_range_add]
  linarith only [h4',hs]

abbrev terminalBase_mono (m n L : ℕ) (hm : 150 ≤ m) (hmn : m ≤ n) (hL : 4 ≤ L) :
    terminalBase m L ≤ terminalBase n L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction s with
  | zero => simp only [add_zero, Std.le_refl]
  | succ s ih =>
    exact ih.trans (by simpa only [Nat.add_assoc] using terminalBase_step (m+s) L (by omega) hL)

end PascalTaylor2

namespace PascalTaylor2
open Finset

def normalizedTail (m J L w : ℕ) : ℚ :=
  ∑ i ∈ range (L-J), (1/2:ℚ)^(J+i)*normalized m (J+i) w

abbrev recH_nonneg (m j : ℕ) : 0 ≤ recH m j := by
  induction j with
  | zero => norm_num only [recH]
  | succ j ih =>
    have h0 := normalized_nonneg m (j+1) 0
    have h1 := normalized_nonneg m (j+1) 1
    have h2 := normalized_nonneg m (j+1) 2
    simp only [recH]
    positivity

abbrev recH_upper (m j : ℕ) (hm : 1 ≤ m) :
    recH m j ≤ (5*(j:ℚ)+1)/2*(1/2:ℚ)^j := by
  induction j with
  | zero => norm_num only [recH,Nat.cast_zero,pow_zero,zero_mul,zero_add,mul_one]
  | succ j ih =>
    have h0 := normalized_le_one m (j+1) 0 hm (by omega)
    have h1 := normalized_le_one m (j+1) 1 hm (by omega)
    have h2 := normalized_le_one m (j+1) 2 hm (by omega)
    have hb : normalized m (j+1) 0/2+normalized m (j+1) 1+
        normalized m (j+1) 2 ≤ 5/2 := by linarith only [h0,h1,h2]
    have hi := div_le_div_of_nonneg_right ih (by norm_num only : (0:ℚ) ≤ 2)
    have ht := add_le_add hi (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ (1/2:ℚ)^(j+1) by positivity))
    rw [recH]
    simp only [Nat.cast_add,Nat.cast_one,pow_succ] at ht ⊢
    linear_combination ht

abbrev recH_tail_bound (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    recH m (L-1) ≤ 10*(L:ℚ)*(1/2:ℚ)^L := by
  have hu := recH_upper m (L-1) hm
  have hcast : ((L-1:ℕ):ℚ)=(L:ℚ)-1 := by rw [Nat.cast_sub hL,Nat.cast_one]
  have hp : (1/2:ℚ)^L=(1/2:ℚ)^(L-1)*(1/2) := by
    conv_lhs => rw [show L=(L-1)+1 by omega,pow_succ]
  have hLQ : (1:ℚ) ≤ L := by exact_mod_cast hL
  have hn : 0 ≤ (1/2:ℚ)^(L-1) := by positivity
  rw [hcast] at hu
  rw [hp]
  nlinarith only [hu,hn,hLQ,mul_nonneg hn (sub_nonneg.mpr hLQ)]

abbrev recH_sum (m S : ℕ) :
    (∑ j ∈ range (S+1),recH m j)=1-recH m S+
      ∑ i ∈ range S,(1/2:ℚ)^(i+1)*(normalized m (i+1) 0+
        2*normalized m (i+1) 1+2*normalized m (i+1) 2) := by
  induction S with
  | zero => norm_num only [sum_range_one,sum_range_zero,recH]
  | succ S ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    have he : recH m (S+1)=recH m S/2+(1/2:ℚ)^(S+1)*
      (normalized m (S+1) 0/2+normalized m (S+1) 1+normalized m (S+1) 2) := rfl
    linarith only [he]

abbrev terminalBase_identity (m L : ℕ) (hL : 1 ≤ L) :
    terminalBase m L=1+lastGap m+normalizedTail m 1 L 0+
      2*normalizedTail m 1 L 1+2*normalizedTail m 1 L 2-recH m (L-1) := by
  have hs := recH_sum m (L-1)
  rw [show L-1+1=L by omega] at hs
  have hw : (∑ i ∈ range (L-1),(1/2:ℚ)^(i+1)*
      (normalized m (i+1) 0+2*normalized m (i+1) 1+2*normalized m (i+1) 2))=
      normalizedTail m 1 L 0+2*normalizedTail m 1 L 1+2*normalizedTail m 1 L 2 := by
    unfold normalizedTail
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [show 1+i=i+1 by omega]
    ring
  rw [hw] at hs
  unfold terminalBase
  linarith only [hs]

abbrev lastGap_lower (m : ℚ) (hm : 0 ≤ m) : -6 ≤ lastGap m := by
  have he : lastGap m+6=(19*m^2+47*m+30)/((m+1)*(m+2)*(m+3)) := by
    unfold lastGap
    field_simp (disch := positivity)
    <;> ring
  have hp : 0 ≤ (19*m^2+47*m+30)/((m+1)*(m+2)*(m+3)) := by positivity
  linarith only [he,hp]

abbrev lastGap_taylor (m : ℚ) (hm : 0 < m) :
    0 ≤ lastGap m+6-19/m+67/m^2 ∧
      lastGap m+6-19/m+67/m^2 ≤ 223/m^3 := by
  have he : lastGap m+6-19/m+67/m^2=
      (223*m^2+623*m+402)/(m^2*(m+1)*(m+2)*(m+3)) := by
    unfold lastGap
    field_simp (disch := positivity)
    <;> ring
  rw [he]
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity : (0:ℚ) < m^2*(m+1)*(m+2)*(m+3))
      (pow_pos hm 3)).mpr
    apply sub_nonneg.mp
    ring_nf
    positivity

end PascalTaylor2

namespace PascalTaylor2
open Finset

def momentPotential (j : ℕ) : ℚ :=
  2*((j:ℚ)^2+8*j+18)*(1/2)^j

abbrev moment_diff (j : ℕ) :
    momentPotential j-momentPotential (j+1)=(1/2:ℚ)^j*((j:ℚ)+3)^2 := by
  unfold momentPotential
  push_cast
  rw [pow_succ]
  ring

abbrev moment_sum (J N : ℕ) :
    (∑ i ∈ range N,(1/2:ℚ)^(J+i)*(((J+i:ℕ):ℚ)+3)^2) ≤ momentPotential J := by
  have he : (∑ i ∈ range N,(1/2:ℚ)^(J+i)*(((J+i:ℕ):ℚ)+3)^2)=
      momentPotential J-momentPotential (J+N) := by
    induction N with
    | zero => simp only [range_zero,sum_empty,add_zero,sub_self]
    | succ N ih =>
      have hs := moment_diff (J+N)
      rw [sum_range_succ,ih,←hs]
      simp only [Nat.add_assoc]
      ring
  have hp : 0 ≤ momentPotential (J+N) := by unfold momentPotential; positivity
  rw [he]
  linarith only [hp]

abbrev shifted_geometric_sum (N : ℕ) :
    (∑ i ∈ range N,(1/2:ℚ)^(1+i))=1-(1/2:ℚ)^N := by
  induction N with
  | zero => norm_num only [sum_range_zero,pow_zero,sub_self]
  | succ N ih =>
    rw [sum_range_succ,ih,show 1+N=N+1 by omega,pow_succ]
    ring

abbrev tail_coarse_scaled (m L w : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (hw : w ≤ 4) :
    (m:ℚ)*(1-2*(1/2:ℚ)^L-normalizedTail m 1 L w) ≤ 243 := by
  have hs : (∑ i ∈ range (L-1),(1/2:ℚ)^(1+i)*
      ((m:ℚ)*(1-normalized m (1+i) w))) ≤
      9*∑ i ∈ range (L-1),(1/2:ℚ)^(1+i)*(((1+i:ℕ):ℚ)+3)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := normalized_coarse_scaled m (1+i) w hm (by omega) hw
    have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ (1/2:ℚ)^(1+i) by positivity)
    linear_combination ht
  have hmoment := moment_sum 1 (L-1)
  norm_num only [momentPotential,Nat.cast_one,pow_one] at hmoment
  have hgeo : (∑ i ∈ range (L-1),(1/2:ℚ)^(1+i))=1-2*(1/2:ℚ)^L := by
    have hp : (1/2:ℚ)^L=(1/2:ℚ)^(L-1)*(1/2) := by
      conv_lhs => rw [show L=(L-1)+1 by omega,pow_succ]
    rw [shifted_geometric_sum,hp]
    ring
  have he : (m:ℚ)*((∑ i ∈ range (L-1),(1/2:ℚ)^(1+i))-normalizedTail m 1 L w)=
      ∑ i ∈ range (L-1),(1/2:ℚ)^(1+i)*((m:ℚ)*(1-normalized m (1+i) w)) := by
    unfold normalizedTail
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hgeo] at he
  linarith only [hs,hmoment,he]

abbrev terminal_coarse_scaled (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    -(1215+(m:ℚ)*(10*(L:ℚ)+10)*(1/2:ℚ)^L) ≤ (m:ℚ)*terminalBase m L := by
  have h0 := tail_coarse_scaled m L 0 hm hL (by omega)
  have h1 := tail_coarse_scaled m L 1 hm hL (by omega)
  have h2 := tail_coarse_scaled m L 2 hm hL (by omega)
  have hl := mul_le_mul_of_nonneg_left (lastGap_lower (m:ℚ) (by positivity))
    (show 0 ≤ (m:ℚ) by positivity)
  have ht := mul_le_mul_of_nonneg_left (recH_tail_bound m L hm hL)
    (show 0 ≤ (m:ℚ) by positivity)
  have he := congrArg (fun z : ℚ => (m:ℚ)*z) (terminalBase_identity m L hL)
  linarith only [h0,h1,h2,hl,ht,he]

abbrev polynomial_two_pow (L : ℕ) (hL : 16 ≤ L) : 40*(L+1)^2 ≤ 2^L := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction s with
  | zero => norm_num only
  | succ s ih =>
    have hp : 40*(16+s+1+1)^2 ≤ 2*(40*(16+s+1)^2) := by nlinarith only [Nat.zero_le s]
    have hi := Nat.mul_le_mul_left 2 ih
    have he : (2:ℕ)^(16+(s+1))=2^(16+s)*2 := by
      rw [show 16+(s+1)=16+s+1 by omega,pow_succ]
    rw [he]
    nlinarith only [hp,hi]

abbrev coarse_tail_small (m L : ℕ) (hL : 16 ≤ L) (hml : m ≤ 4*(L+1)) :
    (m:ℚ)*(10*(L:ℚ)+10)*(1/2:ℚ)^L ≤ 1 := by
  have hp := polynomial_two_pow L hL
  have hmQ : (m:ℚ) ≤ 4*((L:ℚ)+1) := by exact_mod_cast hml
  have hpQ : 40*((L:ℚ)+1)^2 ≤ (2:ℚ)^L := by exact_mod_cast hp
  have hm := mul_le_mul_of_nonneg_right hmQ (show (0:ℚ) ≤ 10*(L:ℚ)+10 by positivity)
  rw [div_pow,one_pow,←mul_div_assoc,mul_one]
  apply (div_le_one (by positivity : (0:ℚ) < (2:ℚ)^L)).mpr
  nlinarith only [hm,hpQ]

abbrev terminal_coarse_lower (m : ℕ) (hm : 150 ≤ m) :
    -1216/(m:ℚ) ≤ terminalBase m (m/4) := by
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hb := terminal_coarse_scaled m (m/4) (by omega) (by omega)
  have ht := coarse_tail_small m (m/4) (by omega) (by omega)
  apply (div_le_iff₀ hmp).mpr
  linarith only [hb,ht]

end PascalTaylor2

namespace PascalTaylor2
open Finset

def diagonalTail (m L q k : ℕ) : ℚ :=
  ∑ j ∈ range L, if k ≤ j then (1/2:ℚ)^j*normalized m j q else 0

def profileExtras (m L : ℕ) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | q, k::ks => diagonalTail m L (q+3) k+profileExtras m L (q+1) ks

def profileMass (m L : ℕ) (ks : List ℕ) : ℚ := terminalBase m L+profileExtras m L 0 ks

abbrev normalized_mono_all (m n j q : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hj : 1 ≤ j) :
    normalized m j q ≤ normalized n j q := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction s with
  | zero => simp only [add_zero, Std.le_refl]
  | succ s ih =>
    exact ih.trans (by simpa only [Nat.add_assoc] using normalized_mono (m+s) j q (by omega) hj)

abbrev diagonalTail_mono (m n L q k : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k) :
    diagonalTail m L q k ≤ diagonalTail n L q k := by
  apply sum_le_sum
  intro j hj
  by_cases hkj : k ≤ j
  · simp only [hkj,if_true]
    exact mul_le_mul_of_nonneg_left (normalized_mono_all m n j q hm hmn (by omega)) (by positivity)
  · simp only [hkj,if_false,le_refl]

abbrev profileExtras_mono (m n L q : ℕ) (ks : List ℕ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk : ∀ k ∈ ks, 1 ≤ k) : profileExtras m L q ks ≤ profileExtras n L q ks := by
  induction ks generalizing q with
  | nil => rfl
  | cons k ks ih =>
    exact add_le_add (diagonalTail_mono m n L (q+3) k hm hmn (hk k (by simp only [List.mem_cons, true_or])))
      (ih (q+1) (by intro x hx; exact hk x (by simp only [hx, List.mem_cons, or_true])))

abbrev profileMass_mono (m n L : ℕ) (ks : List ℕ) (hm : 150 ≤ m) (hmn : m ≤ n)
    (hL : 4 ≤ L) (hk : ∀ k ∈ ks, 1 ≤ k) : profileMass m L ks ≤ profileMass n L ks :=
  add_le_add (terminalBase_mono m n L hm hmn hL) (profileExtras_mono m n L 0 ks (by omega) hmn hk)

end PascalTaylor2

namespace PascalTaylor2
open Finset
abbrev diagonalTail_identity (m L q J : ℕ) (hJL : J ≤ L) :
    diagonalTail m L q J=normalizedTail m J L q := by
  unfold diagonalTail
  conv_lhs => rw [show L=J+(L-J) by omega,sum_range_add]
  have hz : (∑ j ∈ range J,if J ≤ j then (1/2:ℚ)^j*normalized m j q else 0)=0 := by
    apply sum_eq_zero
    intro j hj
    have hnot : ¬J ≤ j := by have := mem_range.mp hj; omega
    simp only [hnot,if_false]
  rw [hz,zero_add]
  unfold normalizedTail
  apply sum_congr rfl
  intro i hi
  simp only [show J ≤ J+i by omega,if_true]

abbrev profile_two_identity (m L J K : ℕ) (hJL : J ≤ L) (hKL : K ≤ L) :
    profileMass m L [J,K]=terminalBase m L+normalizedTail m J L 3+normalizedTail m K L 4 := by
  unfold profileMass
  simp only [profileExtras,Nat.zero_add,Nat.reduceAdd,add_zero]
  rw [diagonalTail_identity m L 3 J hJL,diagonalTail_identity m L 4 K hKL]
  ring

end PascalTaylor2

namespace PascalDyadic2
open PascalTaylor2

def scale : ℕ := 2^60

def lowerBase (m : ℕ) : ℕ → ℕ
  | 0 => 2^59
  | q+1 => lowerBase m q*(m-q-1)/(m+q+1)

def upperBase (m : ℕ) : ℕ → ℕ
  | 0 => 2^59
  | q+1 => upperBase m q*(m-q-1)/(m+q+1)+1

def lowerAtom (m : ℕ) : ℕ → ℕ → ℕ
  | 0, q => lowerBase m q
  | j+1, q => lowerAtom m j q*((m-3*(j+1)-q+2)*(m-3*(j+1)-q+1)*(m-3*(j+1)-q))/
      ((2*m-(j+1))*(m+2*(j+1)+q-1)*(m+2*(j+1)+q))

def upperAtom (m : ℕ) : ℕ → ℕ → ℕ
  | 0, q => upperBase m q
  | j+1, q => upperAtom m j q*((m-3*(j+1)-q+2)*(m-3*(j+1)-q+1)*(m-3*(j+1)-q))/
      ((2*m-(j+1))*(m+2*(j+1)+q-1)*(m+2*(j+1)+q))+1

def scaledAtom (m j q : ℕ) : ℚ := (scale:ℚ)*(1/2:ℚ)^j*normalized m j q

abbrev rounded_ratio (lo hi v d : ℕ) (hd : 0 < d) (x y : ℚ)
    (hl : (lo:ℚ) ≤ x) (hu : x ≤ hi) (he : (d:ℚ)*y=(v:ℚ)*x) :
    ((lo*v/d:ℕ):ℚ) ≤ y ∧ y ≤ ((hi*v/d+1:ℕ):ℚ) := by
  have hln := Nat.div_mul_le_self (lo*v) d
  have hun : hi*v ≤ (hi*v/d+1)*d := by
    have he := Nat.div_add_mod (hi*v) d
    have hm := Nat.mod_lt (hi*v) hd
    nlinarith only [he,hm]
  have hlq : ((lo*v/d:ℕ):ℚ)*(d:ℚ) ≤ (lo:ℚ)*v := by exact_mod_cast hln
  have huq : (hi:ℚ)*v ≤ ((hi*v/d+1:ℕ):ℚ)*(d:ℚ) := by exact_mod_cast hun
  have hdp : (0:ℚ) < d := by exact_mod_cast hd
  have hvl := mul_le_mul_of_nonneg_right hl (show (0:ℚ) ≤ v by positivity)
  have hvu := mul_le_mul_of_nonneg_right hu (show (0:ℚ) ≤ v by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_right hdp).mp
    linear_combination hlq+hvl-he
  · apply (mul_le_mul_iff_of_pos_right hdp).mp
    linear_combination huq+hvu+he

abbrev scaled_initial (m : ℕ) (hm : 1 ≤ m) : scaledAtom m 1 0=((2^59:ℕ):ℚ) := by
  unfold scaledAtom
  rw [normalized_base_zero m hm]
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, mul_one, scale]

abbrev scaled_base_adjacent (m q : ℕ) (hm : 1 ≤ m) (hq : q+1 ≤ m) :
    ((m+q+1:ℕ):ℚ)*scaledAtom m 1 (q+1)=((m-q-1:ℕ):ℚ)*scaledAtom m 1 q := by
  have h := normalized_base_adjacent m q hm hq
  have hv : ((m-q-1:ℕ):ℚ)=(m:ℚ)-q-1 := by
    exact_mod_cast (show ((m-q-1:ℕ):ℤ)=(m:ℤ)-q-1 by omega)
  unfold scaledAtom
  rw [hv]
  push_cast
  norm_num only []
  linear_combination (scale:ℚ)/2*h

abbrev scaled_next (m j q : ℕ) (hj : 1 ≤ j) (hm : 3*j+q+2 ≤ m) :
    (((2*m-j)*(m+2*j+q-1)*(m+2*j+q):ℕ):ℚ)*scaledAtom m (j+1) q=
      (((m-3*j-q+2)*(m-3*j-q+1)*(m-3*j-q):ℕ):ℚ)*scaledAtom m j q := by
  have h := normalized_recurrence m j q hj hm
  have hr : ((2*m-j:ℕ):ℚ)=2*(m:ℚ)-j := by
    exact_mod_cast (show ((2*m-j:ℕ):ℤ)=2*(m:ℤ)-j by omega)
  have hv : ((m-3*j-q:ℕ):ℚ)=(m:ℚ)-3*j-q := by
    exact_mod_cast (show ((m-3*j-q:ℕ):ℤ)=(m:ℤ)-3*j-q by omega)
  have hk : ((m+2*j+q-1:ℕ):ℚ)=(m:ℚ)+2*j+q-1 := by
    exact_mod_cast (show ((m+2*j+q-1:ℕ):ℤ)=(m:ℤ)+2*j+q-1 by omega)
  unfold scaledAtom
  push_cast
  rw [hr,hv,hk,pow_succ]
  unfold D U at h
  linear_combination ((scale:ℚ)*(1/2:ℚ)^j/2)*h

abbrev base_bounds (m q : ℕ) (hm : 1 ≤ m) (hq : q+1 ≤ m) :
    (lowerBase m q:ℚ) ≤ scaledAtom m 1 q ∧ scaledAtom m 1 q ≤ (upperBase m q:ℚ) := by
  induction q with
  | zero => rw [scaled_initial m hm]; exact ⟨le_rfl,le_rfl⟩
  | succ q ih =>
    have hi := ih (by omega)
    have he := scaled_base_adjacent m q hm (by omega)
    exact rounded_ratio (lowerBase m q) (upperBase m q) (m-q-1) (m+q+1) (by omega)
      (scaledAtom m 1 q) (scaledAtom m 1 (q+1)) hi.1 hi.2 he

abbrev atom_bounds (m j q : ℕ) (hm : 3*(j+1)+q+2 ≤ m) :
    (lowerAtom m j q:ℚ) ≤ scaledAtom m (j+1) q ∧
      scaledAtom m (j+1) q ≤ (upperAtom m j q:ℚ) := by
  induction j with
  | zero => exact base_bounds m q (by omega) (by omega)
  | succ j ih =>
    have hi := ih (by omega)
    have he := scaled_next m (j+1) q (by omega) (by omega)
    have hd0 : 0 < 2*m-(j+1) := by omega
    have hd1 : 0 < m+2*(j+1)+q-1 := by omega
    have hd2 : 0 < m+2*(j+1)+q := by omega
    exact rounded_ratio (lowerAtom m j q) (upperAtom m j q)
      ((m-3*(j+1)-q+2)*(m-3*(j+1)-q+1)*(m-3*(j+1)-q)) ((2*m-(j+1))*(m+2*(j+1)+q-1)*(m+2*(j+1)+q))
      (Nat.mul_pos (Nat.mul_pos hd0 hd1) hd2) (scaledAtom m (j+1) q) (scaledAtom m ((j+1)+1) q) hi.1 hi.2 he

end PascalDyadic2

namespace PascalDyadic2
open PascalTaylor2 Finset

def lowerTail (m L q k : ℕ) : ℚ :=
  ((∑ j ∈ range L,if k ≤ j then lowerAtom m (j-1) q else 0 : ℕ):ℚ)

def upperTail (m L q k : ℕ) : ℚ :=
  ((∑ j ∈ range L,if k ≤ j then upperAtom m (j-1) q else 0 : ℕ):ℚ)

def lowerExtras (m L : ℕ) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | q, k::ks => lowerTail m L (q+3) k+lowerExtras m L (q+1) ks

def upperExtras (m L : ℕ) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | q, k::ks => upperTail m L (q+3) k+upperExtras m L (q+1) ks

def lowerBare (m L : ℕ) (ks : List ℕ) : ℚ :=
  1+lastGap m+(lowerTail m L 0 1+2*lowerTail m L 1 1+2*lowerTail m L 2 1+lowerExtras m L 0 ks)/(scale:ℚ)

def upperBare (m L : ℕ) (ks : List ℕ) : ℚ :=
  1+lastGap m+(upperTail m L 0 1+2*upperTail m L 1 1+2*upperTail m L 2 1+upperExtras m L 0 ks)/(scale:ℚ)

abbrev tail_bounds (m L q k : ℕ) (hk : 1 ≤ k) (hm : 3*L+q+2 ≤ m) :
    lowerTail m L q k ≤ (scale:ℚ)*diagonalTail m L q k ∧
      (scale:ℚ)*diagonalTail m L q k ≤ upperTail m L q k := by
  constructor
  · unfold lowerTail diagonalTail
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hjL := mem_range.mp hj
    by_cases hkj : k ≤ j
    · have hb := (atom_bounds m (j-1) q (by omega)).1
      rw [show j-1+1=j by omega] at hb
      simp only [hkj,if_true]
      simpa only [scaledAtom,mul_assoc] using hb
    · simp only [hkj,if_false,mul_zero,le_refl]
  · unfold upperTail diagonalTail
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hjL := mem_range.mp hj
    by_cases hkj : k ≤ j
    · have hb := (atom_bounds m (j-1) q (by omega)).2
      rw [show j-1+1=j by omega] at hb
      simp only [hkj,if_true]
      simpa only [scaledAtom,mul_assoc] using hb
    · simp only [hkj,if_false,mul_zero,le_refl]

abbrev extras_bounds (m L q : ℕ) (ks : List ℕ) (hk : ∀ k ∈ ks,1 ≤ k)
    (hm : 3*L+q+ks.length+4 ≤ m) :
    lowerExtras m L q ks ≤ (scale:ℚ)*profileExtras m L q ks ∧
      (scale:ℚ)*profileExtras m L q ks ≤ upperExtras m L q ks := by
  induction ks generalizing q with
  | nil => simp only [lowerExtras, upperExtras, profileExtras, mul_zero, Std.le_refl, and_self]
  | cons k ks ih =>
    simp only [List.length_cons] at hm
    have ht := tail_bounds m L (q+3) k (hk k (by simp only [List.mem_cons, true_or])) (by omega)
    have hi := ih (q+1) (by intro x hx; exact hk x (by simp only [hx, List.mem_cons, or_true])) (by omega)
    simp only [lowerExtras,upperExtras,profileExtras]
    constructor
    · linear_combination ht.1+hi.1
    · linear_combination ht.2+hi.2

abbrev profile_bounds (m L : ℕ) (ks : List ℕ) (hm : 150 ≤ m) (hL : 1 ≤ L)
    (hk : ∀ k ∈ ks,1 ≤ k) (hsize : 3*L+ks.length+5 ≤ m) :
    lowerBare m L ks-10*(L:ℚ)*(1/2:ℚ)^L ≤ profileMass m L ks ∧
      profileMass m L ks ≤ upperBare m L ks := by
  have hs : (0:ℚ) < scale := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, neg_zero, scale]
  have h0 := tail_bounds m L 0 1 (by decide) (by omega)
  have h1 := tail_bounds m L 1 1 (by decide) (by omega)
  have h2 := tail_bounds m L 2 1 (by decide) (by omega)
  have hex := extras_bounds m L 0 ks hk (by omega)
  have hid : profileMass m L ks+recH m (L-1)=
      1+lastGap m+(diagonalTail m L 0 1+2*diagonalTail m L 1 1+2*diagonalTail m L 2 1+profileExtras m L 0 ks) := by
    unfold profileMass
    rw [terminalBase_identity m L hL,
      ←diagonalTail_identity m L 0 1 hL,←diagonalTail_identity m L 1 1 hL,←diagonalTail_identity m L 2 1 hL]
    ring
  have hlo : lowerBare m L ks ≤ profileMass m L ks+recH m (L-1) := by
    apply (mul_le_mul_iff_of_pos_right hs).mp
    unfold lowerBare
    conv_lhs => rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hs)]
    linear_combination h0.1+2*h1.1+2*h2.1+hex.1-(scale:ℚ)*hid
  have hhi : profileMass m L ks+recH m (L-1) ≤ upperBare m L ks := by
    apply (mul_le_mul_iff_of_pos_right hs).mp
    unfold upperBare
    conv_rhs => rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hs)]
    linear_combination h0.2+2*h1.2+2*h2.2+hex.2+(scale:ℚ)*hid
  have hr0 := recH_nonneg m (L-1)
  have hr := recH_tail_bound m L (by omega) hL
  constructor
  · linear_combination hlo+hr
  · linear_combination hhi+hr0

end PascalDyadic2

namespace PascalLevels2

def Level (B C D : ℤ) (q J : ℕ) : Prop :=
    1 ≤ J ∧ C*((J:ℤ)-1)+D < q*B ∧ q*B ≤ C*J+D

abbrev exists_level (B C D : ℤ) (hC : 0 < C) (hD : 0 ≤ D) (hDC : D < C)
    (hB : C < B) (q : ℕ) (hq : 1 ≤ q) : ∃ J, Level B C D q J := by
  have hB0 : 0 < B := by omega
  have hqB : D < (q:ℤ)*B := by
    have hq1 : (1:ℤ) ≤ q := by exact_mod_cast hq
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq1) hB0.le,hB,hDC,hC]
  have ht0 : 0 ≤ (q:ℤ)*B := le_trans hD hqB.le
  have hex : ∃ j : ℕ, (q:ℤ)*B ≤ C*j+D := by
    refine ⟨((q:ℤ)*B).toNat,?_⟩
    have he : (((q:ℤ)*B).toNat:ℤ)=(q:ℤ)*B := Int.toNat_of_nonneg ht0
    rw [he]
    nlinarith only [mul_nonneg (show 0 ≤ C-1 by omega) ht0,hD]
  let J := Nat.find hex
  have hu : (q:ℤ)*B ≤ C*J+D := Nat.find_spec hex
  have hJ : 1 ≤ J := by
    by_contra h
    have he : J=0 := by omega
    rw [he] at hu
    norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, zero_mul, mul_zero, neg_zero] at hu
    omega
  have hl : C*((J:ℤ)-1)+D < (q:ℤ)*B := by
    have hlt : J-1 < Nat.find hex := by dsimp [J] at *; omega
    have hmin := Nat.find_min hex hlt
    have he : ((J-1:ℕ):ℤ)=(J:ℤ)-1 := by omega
    rw [he] at hmin
    omega
  exact ⟨J,hJ,hl,hu⟩

abbrev level_iff (B C D : ℤ) (hC : 0 < C) (q J j : ℕ)
    (hJ : Level B C D q J) : (q:ℤ)*B ≤ C*j+D ↔ J ≤ j := by
  rcases hJ with ⟨hJ,hl,hu⟩
  constructor
  · intro h
    by_contra hh
    have hj : (j:ℤ) ≤ (J:ℤ)-1 := by omega
    have hc := mul_le_mul_of_nonneg_left hj hC.le
    linarith only [h,hc,hl]
  · intro h
    have hj : (J:ℤ) ≤ j := by exact_mod_cast h
    have hc := mul_le_mul_of_nonneg_left hj hC.le
    linarith only [hu,hc]

abbrev second_level (B C D : ℤ) (hC : 0 < C) (hD : 0 ≤ D) (hDC : D < C)
    (hB : C < B) (J K : ℕ) (hJ : Level B C D 1 J)
    (hK : Level B C D 2 K) : 2*J-1 ≤ K ∧ K ≤ 2*J+1 := by
  have hJ1 := hJ.1
  have hlow : ¬((2:ℕ):ℤ)*B ≤ C*(2*J-2:ℕ)+D := by
    have he : ((2*J-2:ℕ):ℤ)=2*(J:ℤ)-2 := by omega
    rw [he]
    have hl := hJ.2.1
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, neg_zero] at hl ⊢
    nlinarith only [hl,hD]
  have hupp : ((2:ℕ):ℤ)*B ≤ C*(2*J+1:ℕ)+D := by
    have hu := hJ.2.2
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, neg_zero] at hu ⊢
    push_cast
    nlinarith only [hu,hDC]
  have h1 := (level_iff B C D hC 2 K (2*J-2) hK).not.mp hlow
  have h2 := (level_iff B C D hC 2 K (2*J+1) hK).mp hupp
  constructor <;> omega


abbrev all_later_start (B C D : ℤ) (hC : 0 < C) (hD : 0 ≤ D)
    (J q j : ℕ) (hJ : Level B C D 1 J) (hq : 1 ≤ q)
    (hcut : (q:ℤ)*B ≤ C*j+D) : q*(J-1)+1 ≤ j := by
  have hJ1 := hJ.1
  have hl := hJ.2.1
  norm_num only [Nat.cast_one,one_mul] at hl
  have hqz : (1:ℤ) ≤ q := by exact_mod_cast hq
  have hmul := mul_le_mul_of_nonneg_left (show C*((J:ℤ)-1)+D+1 ≤ B by omega)
    (show (0:ℤ) ≤ q by omega)
  have hDq := mul_nonneg (show 0 ≤ (q:ℤ)-1 by omega) hD
  have hJcast : ((J-1:ℕ):ℤ)=(J:ℤ)-1 := by omega
  have hjz : (q:ℤ)*((J:ℤ)-1) < j := by
    apply (mul_lt_mul_iff_of_pos_left hC).mp
    nlinarith only [hmul,hcut,hDq,hqz]
  exact_mod_cast (show (q:ℤ)*((J-1:ℕ):ℤ)+1 ≤ j by rw [hJcast]; omega)

end PascalLevels2

namespace PascalTaylor2
open Finset PascalLevels2

def extraMass (m : ℕ) (B C D : ℤ) (L P Q : ℕ) : ℚ :=
  ∑ i ∈ range Q, ∑ j ∈ range L,
    if ((P+i+1:ℕ):ℤ)*B ≤ C*j+D then
      (1/2:ℚ)^j*normalized m j (P+i+3) else 0

abbrev half_tail_identity (L K : ℕ) :
    (∑ j ∈ range L, if K ≤ j then (1/2:ℚ)^j else 0)=
      if K ≤ L then 2*((1/2:ℚ)^K-(1/2:ℚ)^L) else 0 := by
  induction L with
  | zero => by_cases h : K=0 <;> simp only [h, range_zero, zero_le, ↓reduceIte, one_div, inv_pow, sum_empty, Std.le_refl, pow_zero, sub_self, mul_zero, nonpos_iff_eq_zero]
  | succ L ih =>
    rw [sum_range_succ,ih]
    by_cases h : K ≤ L
    · simp only [h,if_true,show K ≤ L+1 by omega,pow_succ]
      ring
    · by_cases h' : K ≤ L+1
      · have he : K=L+1 := by omega
        simp only [he, ↓reduceIte, one_div, inv_pow, Std.le_refl, sub_self, mul_zero, nonpos_iff_eq_zero, add_le_iff_nonpos_right, one_ne_zero, add_zero]
      · simp only [h, h', ↓reduceIte, add_zero]

abbrev half_tail_upper (L K : ℕ) :
    (∑ j ∈ range L, if K ≤ j then (1/2:ℚ)^j else 0) ≤ 2*(1/2:ℚ)^K := by
  rw [half_tail_identity]
  split_ifs
  · have hp := pow_nonneg (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, neg_zero] : (0:ℚ) ≤ 1/2) L
    linarith only [hp]
  · positivity

abbrev geo_finite_upper (s : ℚ) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (Q : ℕ) :
    (∑ i ∈ range Q, s^i) ≤ 2 := by
  have hstrong : ∀ Q : ℕ, (∑ i ∈ range Q, s^i) ≤ 2-2*s^Q := by
    intro Q
    induction Q with
    | zero => norm_num only [Nat.cast_ofNat, Int.cast_ofNat, mul_one, zero_mul, mul_zero, one_pow, pow_zero, sub_self, neg_zero, Finset.sum_range_zero]
    | succ Q ih =>
      rw [sum_range_succ,pow_succ]
      have hh := mul_le_mul_of_nonneg_left hs' (pow_nonneg hs Q)
      linarith only [ih,hh]
  have hp := pow_nonneg hs Q
  linarith only [hstrong Q,hp]

abbrev extra_upper (m : ℕ) (hm : 1 ≤ m) (B C D : ℤ)
    (hC : 0 < C) (hD : 0 ≤ D)
    (J L P Q : ℕ) (hJ : Level B C D 1 J) (hJ2 : 2 ≤ J) :
    extraMass m B C D L P Q ≤ 2*(1/2:ℚ)^((P+1)*(J-1)) := by
  have hjbound (i : ℕ) :
      (∑ j ∈ range L, if ((P+i+1:ℕ):ℤ)*B ≤ C*j+D then
        (1/2:ℚ)^j*normalized m j (P+i+3) else 0) ≤
      2*(1/2:ℚ)^((P+i+1)*(J-1)+1) := by
    apply le_trans _ (half_tail_upper L ((P+i+1)*(J-1)+1))
    apply sum_le_sum
    intro j hj
    by_cases hc : ((P+i+1:ℕ):ℤ)*B ≤ C*j+D
    · have hstart := all_later_start B C D hC hD J (P+i+1) j hJ (by omega) hc
      simp only [hc,hstart,if_true]
      exact mul_le_of_le_one_right (by positivity) (normalized_le_one m j (P+i+3) hm (by omega))
    · simp only [hc,if_false]
      split_ifs <;> positivity
  have hs : (1/2:ℚ)^(J-1) ≤ 1/2 := by
    have h := pow_le_pow_of_le_one (a := (1/2:ℚ)) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_one, pow_zero, neg_zero]) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_one, pow_zero, neg_zero]) (show 1 ≤ J-1 by omega)
    simpa only [pow_one] using h
  have hg := geo_finite_upper ((1/2:ℚ)^(J-1)) (by positivity) hs Q
  have hsum := sum_le_sum (s := range Q) (fun i hi => hjbound i)
  have he : (∑ i ∈ range Q, 2*(1/2:ℚ)^((P+i+1)*(J-1)+1))=
      (1/2:ℚ)^((P+1)*(J-1))*(∑ i ∈ range Q, ((1/2:ℚ)^(J-1))^i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show (P+i+1)*(J-1)+1=(P+1)*(J-1)+i*(J-1)+1 by ring,pow_succ,pow_add,← pow_mul]
    ring
  rw [he] at hsum
  have hmul := mul_le_mul_of_nonneg_left hg (show 0 ≤ (1/2:ℚ)^((P+1)*(J-1)) by positivity)
  unfold extraMass
  linarith only [hsum,hmul]

abbrev extra_upper_first (m : ℕ) (hm : 1 ≤ m) (B C D : ℤ)
    (hC : 0 < C) (hD : 0 ≤ D)
    (J L Q : ℕ) (hJ : Level B C D 1 J) (hJ2 : 2 ≤ J) :
    extraMass m B C D L 0 Q ≤ 4*(1/2:ℚ)^J := by
  have h := extra_upper m hm B C D hC hD J L 0 Q hJ hJ2
  have hJ1 := hJ.1
  have he : 2*(1/2:ℚ)^((0+1)*(J-1))=4*(1/2:ℚ)^J := by
    simp only [zero_add,one_mul]
    have hp : (1/2:ℚ)^J=(1/2:ℚ)^(J-1)*(1/2) := by
      conv_lhs => rw [show J=(J-1)+1 by omega,pow_succ]
    rw [hp]
    ring
  rwa [he] at h

end PascalTaylor2

namespace PascalTaylor2
open Finset

def BelowLevels (b c delta : ℤ) : ℕ → List ℕ → Prop
  | _, [] => True
  | q, k::ks => (1 ≤ k ∧ c*((k:ℤ)-1)+delta < ((q+1:ℕ):ℤ)*b) ∧ BelowLevels b c delta (q+1) ks

def AboveLevels (b c delta : ℤ) : ℕ → List ℕ → Prop
  | _, [] => True
  | q, k::ks => (1 ≤ k ∧ ((q+1:ℕ):ℤ)*b ≤ c*k+delta) ∧ AboveLevels b c delta (q+1) ks

abbrev extraMass_cons (m L q Q : ℕ) (b c delta : ℤ) :
    extraMass m b c delta L q (Q+1)=
      (∑ j ∈ range L, if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        (1/2:ℚ)^j*normalized m j (q+3) else 0)+
      extraMass m b c delta L (q+1) Q := by
  unfold extraMass
  rw [sum_range_succ',add_comm]
  simp only [Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

abbrev cut_after_level (b c delta : ℤ) (hc : 0 < c) (q k j : ℕ)
    (hk : 1 ≤ k) (hl : c*((k:ℤ)-1)+delta < (q:ℤ)*b)
    (hcut : (q:ℤ)*b ≤ c*j+delta) : k ≤ j := by
  by_contra h
  have hj : (j:ℤ) ≤ (k:ℤ)-1 := by omega
  have hh := mul_le_mul_of_nonneg_left hj hc.le
  linarith only [hl,hcut,hh]

abbrev cut_from_level (b c delta : ℤ) (hc : 0 < c) (q k j : ℕ)
    (hu : (q:ℤ)*b ≤ c*k+delta) (hkj : k ≤ j) : (q:ℤ)*b ≤ c*j+delta := by
  have hj : (k:ℤ) ≤ j := by exact_mod_cast hkj
  have hh := mul_le_mul_of_nonneg_left hj hc.le
  linarith only [hu,hh]

abbrev selectedTail_upper (m L q k : ℕ) (b c delta : ℤ) (hc : 0 < c)
    (hk : 1 ≤ k) (hl : c*((k:ℤ)-1)+delta < ((q+1:ℕ):ℤ)*b) :
    (∑ j ∈ range L, if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
      (1/2:ℚ)^j*normalized m j (q+3) else 0) ≤ diagonalTail m L (q+3) k := by
  apply sum_le_sum
  intro j hj
  by_cases h : ((q+1:ℕ):ℤ)*b ≤ c*j+delta
  · have hkj := cut_after_level b c delta hc (q+1) k j hk hl h
    simp only [h,hkj,if_true,le_refl]
  · simp only [h,if_false]
    split_ifs <;> first | exact mul_nonneg (by positivity) (normalized_nonneg _ _ _) | rfl

abbrev selectedTail_lower (m L q k : ℕ) (b c delta : ℤ) (hc : 0 < c)
    (hu : ((q+1:ℕ):ℤ)*b ≤ c*k+delta) :
    diagonalTail m L (q+3) k ≤
    (∑ j ∈ range L, if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
      (1/2:ℚ)^j*normalized m j (q+3) else 0) := by
  apply sum_le_sum
  intro j hj
  by_cases hkj : k ≤ j
  · have h := cut_from_level b c delta hc (q+1) k j hu hkj
    simp only [h,hkj,if_true,le_refl]
  · simp only [hkj,if_false]
    split_ifs <;> first | exact mul_nonneg (by positivity) (normalized_nonneg _ _ _) | rfl

abbrev profileExtras_upper (m L q : ℕ) (ks : List ℕ) (b c delta : ℤ) (hc : 0 < c)
    (hl : BelowLevels b c delta q ks) :
    extraMass m b c delta L q ks.length ≤ profileExtras m L q ks := by
  induction ks generalizing q with
  | nil => simp only [extraMass, profileExtras, List.length_nil, range_zero, Nat.cast_add, Nat.cast_one, one_div, inv_pow, sum_empty, Std.le_refl]
  | cons k ks ih =>
    rw [List.length_cons,extraMass_cons]
    exact add_le_add (selectedTail_upper m L q k b c delta hc hl.1.1 hl.1.2)
      (ih (q+1) hl.2)

abbrev profileExtras_lower (m L q : ℕ) (ks : List ℕ) (b c delta : ℤ) (hc : 0 < c)
    (hu : AboveLevels b c delta q ks) :
    profileExtras m L q ks ≤ extraMass m b c delta L q ks.length := by
  induction ks generalizing q with
  | nil => simp only [extraMass, profileExtras, List.length_nil, range_zero, Nat.cast_add, Nat.cast_one, one_div, inv_pow, sum_empty, Std.le_refl]
  | cons k ks ih =>
    rw [List.length_cons,extraMass_cons]
    exact add_le_add (selectedTail_lower m L q k b c delta hc hu.1.2) (ih (q+1) hu.2)

abbrev below_levels_pos (b c delta : ℤ) (q : ℕ) (ks : List ℕ)
    (hl : BelowLevels b c delta q ks) : ∀ k ∈ ks, 1 ≤ k := by
  induction ks generalizing q with
  | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | cons k ks ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hl.1.1
    · exact ih (q+1) hl.2 x hx

abbrev above_levels_pos (b c delta : ℤ) (q : ℕ) (ks : List ℕ)
    (hl : AboveLevels b c delta q ks) : ∀ k ∈ ks, 1 ≤ k := by
  induction ks generalizing q with
  | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | cons k ks ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hl.1.1
    · exact ih (q+1) hl.2 x hx

end PascalTaylor2

namespace PascalTaylor2
open Finset
abbrev extraMass_split (m L P Q R : ℕ) (b c delta : ℤ) :
    extraMass m b c delta L P (Q+R)=
      extraMass m b c delta L P Q+extraMass m b c delta L (P+Q) R := by
  unfold extraMass
  rw [sum_range_add]
  simp only [Nat.add_assoc]

end PascalTaylor2

namespace PascalTaylor2
open Finset

abbrev averages_bounds (j : ℚ) (hj : 0 ≤ j) (q : ℤ) (hq : -2 ≤ q ∧ q ≤ 2) :
    (0 ≤ avgA j q ∧ avgA j q ≤ 8*(j+4)^2) ∧
    (0 ≤ avgB j q ∧ avgB j q ≤ 32*(j+4)^4) := by
  rcases q_cases q hq with rfl|rfl|rfl|rfl|rfl
  all_goals
    norm_num only [Int.cast_ofNat]
    constructor
    · constructor
      · unfold avgA
        ring_nf
        positivity
      · apply sub_nonneg.mp
        unfold avgA
        ring_nf
        positivity
    · constructor
      · unfold avgB
        ring_nf
        positivity
      · apply sub_nonneg.mp
        unfold avgB
        ring_nf
        positivity

abbrev error_potential_step (j : ℕ) : errorPotential (j+1) ≤ errorPotential j := by
  have h := error_diff j
  have hp : 0 ≤ (1/2:ℚ)^j*E j := by unfold E; positivity
  linarith only [h,hp]

abbrev error_potential_bound (J : ℕ) (hJ : 1 ≤ J) : errorPotential J ≤ 4740288 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hJ
  have he : errorPotential 1=(4740288:ℚ) := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, errorPotential, avgError]
  have hm : ∀ s : ℕ, errorPotential (1+s) ≤ errorPotential 1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => exact (error_potential_step (1+s)).trans ih
  simpa only [he] using hm s

abbrev normalized_tail_error (m J L q : ℕ) (hJ : 1 ≤ J) (hJL : J ≤ L)
    (hm : 16*(L+3) ≤ m) (hq : q ≤ 4) :
    -errorPotential J ≤ (m:ℚ)^3*(normalizedTail m J L q-
      (approxPotential m ((q:ℚ)-2) J-approxPotential m ((q:ℚ)-2) L)) ∧
    (m:ℚ)^3*(normalizedTail m J L q-
      (approxPotential m ((q:ℚ)-2) J-approxPotential m ((q:ℚ)-2) L)) ≤ errorPotential J := by
  have hh := finite_tail_error m J (L-J) q hJ (by omega) hq
  have hs := approx_sum (m:ℚ) ((q:ℚ)-2) J (L-J)
  rw [show J+(L-J)=L by omega] at hs
  have he : (∑ i ∈ range (L-J), (1/2:ℚ)^(J+i)*
      (normalized m (J+i) q-P m (J+i) ((q:ℚ)-2)))=
      normalizedTail m J L q-(approxPotential m ((q:ℚ)-2) J-approxPotential m ((q:ℚ)-2) L) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [hs]
    rfl
  rw [he] at hh
  exact hh

end PascalTaylor2

namespace PascalTaylor2
abbrev first_averages (J : ℕ) (hJ : 1 ≤ J) :
    (0 ≤ avgA J 1 ∧ avgA J 1 ≤ 7*((J:ℚ)+3)^2) ∧
    (0 ≤ avgB J 1 ∧ avgB J 1 ≤ 20*((J:ℚ)+3)^4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hJ
  constructor
  · constructor
    · unfold avgA
      push_cast
      ring_nf
      positivity
    · apply sub_nonneg.mp
      unfold avgA
      push_cast
      ring_nf
      positivity
  · constructor
    · unfold avgB
      push_cast
      ring_nf
      positivity
    · apply sub_nonneg.mp
      unfold avgB
      push_cast
      ring_nf
      positivity

abbrev first_potential (m J : ℕ) :
    approxPotential m 1 J=(2/(2:ℚ)^J)*(1-avgA J 1/(m:ℚ)+avgB J 1/(m:ℚ)^2) := by
  unfold approxPotential
  rw [div_pow,one_pow]
  ring

end PascalTaylor2

namespace PascalTaylor2
open Finset

def combinedRemainder (m L J K : ℕ) : ℚ :=
  (normalizedTail m 1 L 0-(approxPotential m (-2) 1-approxPotential m (-2) L))+
    2*(normalizedTail m 1 L 1-(approxPotential m (-1) 1-approxPotential m (-1) L))+
    2*(normalizedTail m 1 L 2-(approxPotential m 0 1-approxPotential m 0 L))+
    (normalizedTail m J L 3-(approxPotential m 1 J-approxPotential m 1 L))+
    (normalizedTail m K L 4-(approxPotential m 2 K-approxPotential m 2 L))

def idealMass (m J K : ℕ) : ℚ :=
  -132/(m:ℚ)+11466/(m:ℚ)^2+approxPotential m 1 J+approxPotential m 2 K

abbrev combined_remainder_bound (m L J K : ℕ) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (hK : 1 ≤ K) (hJL : J ≤ L) (hKL : K ≤ L) (hm : 16*(L+3) ≤ m) :
    |(m:ℚ)^3*combinedRemainder m L J K| ≤ 33182016 := by
  have h0 := normalized_tail_error m 1 L 0 (by omega) hL hm (by omega)
  have h1 := normalized_tail_error m 1 L 1 (by omega) hL hm (by omega)
  have h2 := normalized_tail_error m 1 L 2 (by omega) hL hm (by omega)
  have h3 := normalized_tail_error m J L 3 hJ hJL hm (by omega)
  have h4 := normalized_tail_error m K L 4 hK hKL hm (by omega)
  have hE1 : errorPotential 1=(4740288:ℚ) := by
    norm_num only [errorPotential,avgError,Nat.cast_ofNat]
  have hEJ := error_potential_bound J hJ
  have hEK := error_potential_bound K hK
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,hE1] at h0 h1 h2 h3 h4
  unfold combinedRemainder
  apply abs_le.mpr
  constructor <;> nlinarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,hEJ,hEK]

abbrev center_moment_identity (m : ℚ) :
    -5+19/m-67/m^2+approxPotential m (-2) 1+2*approxPotential m (-1) 1+
      2*approxPotential m 0 1=-132/m+11466/m^2 := by
  norm_num only [approxPotential,avgA,avgB,Nat.cast_ofNat]
  ring

abbrev profile_error_identity (m L J K : ℕ) (hL : 1 ≤ L) (hJL : J ≤ L) (hKL : K ≤ L) :
    profileMass m L [J,K]-idealMass m J K=
      combinedRemainder m L J K+(lastGap m+6-19/(m:ℚ)+67/(m:ℚ)^2)-recH m (L-1)-
      approxPotential m (-2) L-2*approxPotential m (-1) L-2*approxPotential m 0 L-
      approxPotential m 1 L-approxPotential m 2 L := by
  rw [profile_two_identity m L J K hJL hKL,terminalBase_identity m L hL]
  unfold idealMass combinedRemainder
  have h := center_moment_identity (m:ℚ)
  linear_combination h

abbrev endpoint_bound (m L : ℕ) (M x : ℚ) (hM : 1048576 ≤ M) (hx : 0 ≤ x)
    (hx2 : 2000*x^2 ≤ M) (hx4 : x^4 ≤ M) (hmlo : (3/4)*M ≤ m)
    (hL : (L:ℚ)+4 ≤ 10*x) (q : ℤ) (hq : -2 ≤ q ∧ q ≤ 2) :
    |approxPotential m q L| ≤ 4*(1/2:ℚ)^L := by
  have hM0 : 0 < M := by linarith only [hM]
  have hm0 : 0 < (m:ℚ) := by linarith only [hmlo,hM0]
  have havg := averages_bounds (L:ℚ) (by positivity) q hq
  have hA : avgA L q ≤ 800*x^2 := by
    calc
      _ ≤ 8*((L:ℚ)+4)^2 := havg.1.2
      _ ≤ 8*(10*x)^2 := by gcongr
      _ = _ := by ring
  have hB : avgB L q ≤ 320000*M := by
    calc
      _ ≤ 32*((L:ℚ)+4)^4 := havg.2.2
      _ ≤ 32*(10*x)^4 := by gcongr
      _ = 320000*x^4 := by ring
      _ ≤ 320000*M := mul_le_mul_of_nonneg_left hx4 (by norm_num only [and_self])
  have hAd : avgA L q/(m:ℚ) ≤ 3/5 := by
    apply (div_le_iff₀ hm0).mpr
    linarith only [hA,hx2,hmlo]
  have hm500 : (500000:ℚ) ≤ m := by linarith only [hmlo,hM]
  have hp := mul_nonneg hm0.le (show 0 ≤ (m:ℚ)-500000 by linarith only [hm500])
  have hBd : avgB L q/(m:ℚ)^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm0)).mpr
    nlinarith only [hB,hp,hmlo,hM0]
  have hAd0 := div_nonneg havg.1.1 hm0.le
  have hBd0 := div_nonneg havg.2.1 (sq_nonneg (m:ℚ))
  have hlo : 0 ≤ 1-avgA L q/(m:ℚ)+avgB L q/(m:ℚ)^2 := by linarith only [hAd,hBd0]
  have hhi : 1-avgA L q/(m:ℚ)+avgB L q/(m:ℚ)^2 ≤ 2 := by linarith only [hAd0,hBd]
  have hpos : 0 ≤ approxPotential m q L := by unfold approxPotential; positivity
  rw [abs_of_nonneg hpos]
  unfold approxPotential
  have hh := mul_le_mul_of_nonneg_right hhi (show 0 ≤ 2*(1/2:ℚ)^L by positivity)
  linear_combination hh

abbrev profile_error_bound (m L J K : ℕ) (M x : ℚ) (hm : 150 ≤ m) (hL : 1 ≤ L)
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (hJL : J ≤ L) (hKL : K ≤ L)
    (hmTaylor : 16*(L+3) ≤ m) (hM : 1048576 ≤ M) (hx : 0 ≤ x)
    (hx2 : 2000*x^2 ≤ M) (hx4 : x^4 ≤ M) (hmlo : (3/4)*M ≤ m)
    (hLx : (L:ℚ)+4 ≤ 10*x) :
    |profileMass m L [J,K]-idealMass m J K| ≤
      33182239/(m:ℚ)^3+(10*(L:ℚ)+28)*(1/2:ℚ)^L := by
  have hm0 : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hr := combined_remainder_bound m L J K hL hJ hK hJL hKL hmTaylor
  rw [abs_mul,abs_of_pos (pow_pos hm0 3)] at hr
  have hr' : |combinedRemainder m L J K| ≤ 33182016/(m:ℚ)^3 := by
    apply (le_div_iff₀ (pow_pos hm0 3)).mpr
    nlinarith only [hr]
  obtain ⟨hrlo,hrhi⟩ := abs_le.mp hr'
  have hs := lastGap_taylor (m:ℚ) hm0
  have hc0 := recH_nonneg m (L-1)
  have hc := recH_tail_bound m L (by omega) hL
  have h0 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx (-2) (by norm_num only [and_self])
  have h1 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx (-1) (by norm_num only [and_self])
  have h2 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx 0 (by norm_num only [and_self])
  have h3 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx 1 (by norm_num only [and_self])
  have h4 := endpoint_bound m L M x hM hx hx2 hx4 hmlo hLx 2 (by norm_num only [and_self])
  norm_num only [Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero] at h0 h1 h2 h3 h4
  obtain ⟨h0lo,h0hi⟩ := abs_le.mp h0
  obtain ⟨h1lo,h1hi⟩ := abs_le.mp h1
  obtain ⟨h2lo,h2hi⟩ := abs_le.mp h2
  obtain ⟨h3lo,h3hi⟩ := abs_le.mp h3
  obtain ⟨h4lo,h4hi⟩ := abs_le.mp h4
  have hid := profile_error_identity m L J K hL hJL hKL
  have hb : (0:ℚ) ≤ 223/(m:ℚ)^3 := by positivity
  have hz : (0:ℚ) ≤ 10*(L:ℚ)*(1/2:ℚ)^L := by positivity
  apply abs_le.mpr
  constructor
  · linear_combination hrlo+hb+hc+h0hi+2*h1hi+2*h2hi+h3hi+h4hi+hs.1-hid
  · linear_combination hrhi+hs.2+hc0+h0lo+2*h1lo+2*h2lo+h3lo+h4lo+hz+hid

end PascalTaylor2

namespace PascalTaylor2
open Finset

def lastAtom (m : ℚ) : ℚ := (2*m+1)*m*(m-1)/((m+1)*(m+2)*(m+3))

abbrev lastAtom_difference (m : ℚ) (hm : 0 ≤ m) :
    lastAtom (m+1)-lastAtom m=m*(13*m+7)/((m+1)*(m+2)*(m+3)*(m+4)) := by
  unfold lastAtom
  field_simp (disch := positivity)
  <;> ring

abbrev lastAtom_mono (m n : ℕ) (hmn : m ≤ n) : lastAtom m ≤ lastAtom n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction s with
  | zero => simp only [Nat.add_zero,le_refl]
  | succ s ih =>
    have hs : lastAtom ((m+s:ℕ):ℚ) ≤ lastAtom ((m+s:ℕ)+1) := by
      apply sub_nonneg.mp
      rw [lastAtom_difference (m+s:ℕ) (by positivity)]
      positivity
    simpa only [Nat.cast_add,Nat.cast_one,Nat.add_assoc,add_assoc] using ih.trans hs

abbrev four_with_atom_positive (m : ℕ) (hm : 150 ≤ m) :
    0 < terminalBase m 4+lastAtom m := by
  have h0 : 0 < terminalBase 150 4+lastAtom 150 := by
    rw [terminalBase_four 150 (by omega)]
    norm_num only [fourBase,lastAtom,Nat.cast_ofNat]
  have h1 := terminalBase_mono 150 m 4 (by omega) hm (by omega)
  have h2 := lastAtom_mono 150 m hm
  norm_num only [Nat.cast_ofNat] at h2
  linarith only [h0,h1,h2]

def upperScalar (m : ℚ) : ℚ :=
  -(89*m^4-442*m^3+367*m^2-782*m+408)/
    (4*(m+1)*(m+2)*(m+3)*(m+4)*(2*m-1))

abbrev upperScalar_identity (m : ℚ) (hm : 150 ≤ m) :
    1+lastGap m+5-(5-smallAtom m 1 0-2*smallAtom m 1 1-2*smallAtom m 1 2)/2-
      (5-smallAtom m 2 0-2*smallAtom m 2 1-2*smallAtom m 2 2)/4=upperScalar m := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℚ,0 ≤ x ∧ m=150+x :=
    ⟨m-150,sub_nonneg.mpr hm,by ring⟩
  have _hsub0 : (0:ℚ) < 2*(150+x)-1 := by linarith only [hx]
  norm_num only [lastGap,smallAtom,upperScalar]
  field_simp (disch := positivity)
  <;> ring

abbrev upperScalar_bound (m : ℚ) (hm : 150 ≤ m) : upperScalar m ≤ -4/m := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℚ,0 ≤ x ∧ m=150+x :=
    ⟨m-150,sub_nonneg.mpr hm,by ring⟩
  have _hsub0 : (0:ℚ) < 2*(150+x)-1 := by linarith only [hx]
  have hmp : (0:ℚ) < 150+x := by positivity
  have hD : (0:ℚ) < 4*(150+x+1)*(150+x+2)*(150+x+3)*(150+x+4)*(2*(150+x)-1) := by positivity
  unfold upperScalar
  apply (div_le_div_iff₀ hD hmp).mpr
  apply sub_nonneg.mp
  ring_nf
  positivity

abbrev normalizedTail_upper (m J L w : ℕ) (hm : 1 ≤ m) (hJ : 1 ≤ J) :
    normalizedTail m J L w ≤ 2*(1/2:ℚ)^J := by
  have hg := geo_finite_upper (1/2:ℚ) (by norm_num only) (by norm_num only) (L-J)
  calc
    normalizedTail m J L w ≤ ∑ i ∈ range (L-J),(1/2:ℚ)^(J+i) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_of_le_one_right (by positivity) (normalized_le_one m (J+i) w hm (by omega))
    _ = (1/2:ℚ)^J*(∑ i ∈ range (L-J),(1/2:ℚ)^i) := by rw [mul_sum]; simp only [pow_add]
    _ ≤ (1/2:ℚ)^J*2 := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

abbrev normalizedTail_split (m J L N w : ℕ) (h : J+N ≤ L) :
    normalizedTail m J L w=(∑ i ∈ range N,(1/2:ℚ)^(J+i)*normalized m (J+i) w)+
      normalizedTail m (J+N) L w := by
  unfold normalizedTail
  rw [show L-J=N+(L-(J+N)) by omega,sum_range_add]
  simp only [Nat.add_assoc]

abbrev tail_two_upper (m L w : ℕ) (hm : 1 ≤ m) (hL : 3 ≤ L) :
    normalizedTail m 1 L w ≤ normalized m 1 w/2+normalized m 2 w/4+1/4 := by
  have hs := normalizedTail_split m 1 L 2 w (by omega)
  have ht := normalizedTail_upper m 3 L w hm (by omega)
  norm_num only [sum_range_succ,sum_range_zero,Nat.add_zero] at hs ht
  linarith only [hs,ht]

abbrev terminal_upper_scalar (m L : ℕ) (hm : 150 ≤ m) (hL : 3 ≤ L) :
    terminalBase m L ≤ upperScalar m := by
  have h0 := tail_two_upper m L 0 (by omega) hL
  have h1 := tail_two_upper m L 1 (by omega) hL
  have h2 := tail_two_upper m L 2 (by omega) hL
  have h10 := small_atom_value m 1 0 hm (by omega) (by omega)
  have h11 := small_atom_value m 1 1 hm (by omega) (by omega)
  have h12 := small_atom_value m 1 2 hm (by omega) (by omega)
  have h20 := small_atom_value m 2 0 hm (by omega) (by omega)
  have h21 := small_atom_value m 2 1 hm (by omega) (by omega)
  have h22 := small_atom_value m 2 2 hm (by omega) (by omega)
  rw [h10,h20] at h0
  rw [h11,h21] at h1
  rw [h12,h22] at h2
  have hid := terminalBase_identity m L (by omega)
  have hr := recH_nonneg m (L-1)
  have hs := upperScalar_identity (m:ℚ) (by exact_mod_cast hm)
  linarith only [h0,h1,h2,hid,hr,hs]

end PascalTaylor2

namespace PascalLarge2

abbrev root_coarse (m M x A B A2 B2 t e : ℚ)
    (hM : 1048576 ≤ M) (hx : 23 ≤ x) (hx2 : 2000*x^2 ≤ M) (hx4 : x^4 ≤ M)
    (hmlo : (3/4)*M ≤ m) (hmhi : m ≤ 2500*M)
    (hA0 : 0 ≤ A) (hA : A ≤ 7*x^2) (hB0 : 0 ≤ B) (hB : B ≤ 20*x^4)
    (hA20 : 0 ≤ A2) (hA2 : A2 ≤ 32*x^2) (hB20 : 0 ≤ B2) (hB2 : B2 ≤ 512*x^4)
    (ht0 : 0 ≤ t) (ht : t ≤ 4/M^2)
    (he : |e| ≤ 40000000/m^3+16/M^3)
    (hz : -132/m+11466/m^2+(2/M)*(1-A/m+B/m^2)+t*(1-A2/m+B2/m^2)+e=0) :
    65*M ≤ m ∧ m ≤ 67*M := by
  have hM0 : 0 < M := by linarith only [hM]
  have hm0 : 0 < m := by linarith only [hmlo,hM0]
  have hM2 : (1000000:ℚ)^2 ≤ M^2 := by gcongr; linarith only [hM]
  have hm60 : 400 ≤ m := by linarith only [hmlo,hM]
  have hB' : B ≤ 20*M := by linarith only [hB,hx4]
  have hA2' : A2 ≤ M := by linarith only [hA2,hx2,sq_nonneg x]
  have hB2' : B2 ≤ 512*M := by linarith only [hB2,hx4]
  have hq0 : 0 ≤ 11466/m := by positivity
  have hq : 11466/m ≤ (1/10:ℚ) := by
    apply (div_le_iff₀ hm0).mpr
    linarith only [hmlo,hM]
  have hTA0 : 0 ≤ (2/M)*A := by positivity
  have hTA : (2/M)*A ≤ 1/10 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hM0).mpr
    linarith only [hA,hx2,sq_nonneg x]
  have hTB0 : 0 ≤ (2/M)*B/m := by positivity
  have hTB : (2/M)*B/m ≤ 1/10 := by
    rw [div_mul_eq_mul_div,div_div]
    apply (div_le_iff₀ (mul_pos hM0 hm0)).mpr
    have hp := mul_nonneg hM0.le (sub_nonneg.mpr hm60)
    nlinarith only [hB',hp]
  have hTm0 : 0 ≤ t*m := by positivity
  have hTm : t*m ≤ 1/10 := by
    calc
      _ ≤ (4/M^2)*(2500*M) := mul_le_mul ht hmhi hm0.le (by positivity)
      _ = 10000/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1/10 := (div_le_iff₀ hM0).mpr (by linarith only [hM])
  have hT20 : 0 ≤ t*A2 := by positivity
  have hT2 : t*A2 ≤ 1/10 := by
    calc
      _ ≤ (4/M^2)*M := mul_le_mul ht hA2' hA20 (by positivity)
      _ = 4/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1/10 := (div_le_iff₀ hM0).mpr (by linarith only [hM])
  have hT30 : 0 ≤ t*B2/m := by positivity
  have hT3 : t*B2/m ≤ 1/10 := by
    calc
      _ ≤ (4/M^2)*(512*M)/((3/4)*M) := by gcongr
      _ = (8192/3)/M^2 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1/10 := (div_le_iff₀ (sq_pos_of_pos hM0)).mpr (by nlinarith only [hM2])
  have hE : |m*e| ≤ 1/10 := by
    rw [abs_mul,abs_of_pos hm0]
    calc
      _ ≤ m*(40000000/m^3+16/M^3) := mul_le_mul_of_nonneg_left he hm0.le
      _ = 40000000/m^2+16*m/M^3 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 40000000/(((3/4)*M)^2)+16*(2500*M)/M^3 := by gcongr
      _ = (640000000/9+40000)/M^2 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1/10 := (div_le_iff₀ (sq_pos_of_pos hM0)).mpr (by nlinarith only [hM2])
  obtain ⟨hElo,hEhi⟩ := abs_le.mp hE
  have hbal : (2/M)*m-132=(2/M)*A-11466/m-(2/M)*B/m-t*m+t*A2-t*B2/m-m*e := by
    have hh := hz
    field_simp (disch := first | assumption | positivity | norm_num only) at hh ⊢
    linear_combination hh
  have hlo : (130:ℚ) ≤ (2/M)*m := by
    linarith only [hbal,hq0,hq,hTA0,hTA,hTB0,hTB,hTm0,hTm,hT20,hT2,hT30,hT3,hElo,hEhi]
  have hhi : (2/M)*m ≤ (134:ℚ) := by
    linarith only [hbal,hq0,hq,hTA0,hTA,hTB0,hTB,hTm0,hTm,hT20,hT2,hT30,hT3,hElo,hEhi]
  rw [div_mul_eq_mul_div] at hlo hhi
  have hlow := (le_div_iff₀ hM0).mp hlo
  have hupp := (div_le_iff₀ hM0).mp hhi
  constructor <;> linarith only [hlow,hupp]


abbrev abs_five (a b c d e : ℚ) : |a-b+c-d-e| ≤ |a|+|b|+|c|+|d|+|e| := by
  have h1 := abs_sub a b
  have h2 := abs_add_le (a-b) c
  have h3 := abs_sub (a-b+c) d
  have h4 := abs_sub (a-b+c-d) e
  linarith only [h1,h2,h3,h4]

abbrev root_fine (m M x A B A2 B2 t e : ℚ)
    (hM : 1048576 ≤ M) (hx : 23 ≤ x) (hx2 : 2000*x^2 ≤ M) (hx4 : x^4 ≤ M)
    (hmlo : 65*M ≤ m) (hmhi : m ≤ 67*M)
    (hA0 : 0 ≤ A) (hA : A ≤ 7*x^2) (hB0 : 0 ≤ B) (hB : B ≤ 20*x^4)
    (hA20 : 0 ≤ A2) (hA2 : A2 ≤ 32*x^2) (hB20 : 0 ≤ B2) (hB2 : B2 ≤ 512*x^4)
    (ht0 : 0 ≤ t) (ht : t ≤ 4/M^2)
    (he : |e| ≤ 40000000/m^3+16/M^3)
    (hz : -132/m+11466/m^2+(2/M)*(1-A/m+B/m^2)+t*(1-A2/m+B2/m^2)+e=0) :
    |m-(66*M+A-1911/22-33*M^2*t)| ≤ (x^4/3+100*x^2+6000)/M := by
  have hM0 : 0 < M := by linarith only [hM]
  have hm0 : 0 < m := by linarith only [hmlo,hM0]
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hx2lo : (529:ℚ) ≤ x^2 := by nlinarith only [hx,sq_nonneg (x-23)]
  have hB' : B ≤ 20*M := by linarith only [hB,hx4]
  have hB2' : B2 ≤ 512*M := by linarith only [hB2,hx4]
  have hQ0 : 0 ≤ 5733*M/m := by positivity
  have hQ : 5733*M/m ≤ 89 := by
    calc
      _ ≤ 5733*M/(65*M) := by gcongr
      _ = 5733/65 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 89 := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]
  have hU0 : 0 ≤ B/m := by positivity
  have hU : B/m ≤ x^4/(3*M) := by
    calc
      _ ≤ (20*x^4)/(65*M) := by gcongr
      _ ≤ x^4/(3*M) := by
        apply (div_le_div_iff₀ (by positivity : (0:ℚ) < 65*M) (by positivity : (0:ℚ) < 3*M)).mpr
        nlinarith only [mul_nonneg hM0.le (pow_nonneg hx0 4)]
  have hU1 : B/m ≤ 1 := by
    calc
      _ ≤ (20*M)/(65*M) := by gcongr
      _ = 20/65 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 1 := by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]
  have hV0 : 0 ≤ t*m*M/2 := by positivity
  have hV : t*m*M/2 ≤ 134 := by
    calc
      _ ≤ (4/M^2)*(67*M)*M/2 := by gcongr
      _ = 134 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hR0 : 0 ≤ t*A2*M/2 := by positivity
  have hR : t*A2*M/2 ≤ 64*x^2/M := by
    calc
      _ ≤ (4/M^2)*(32*x^2)*M/2 := by gcongr
      _ = 64*x^2/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hR1 : t*A2*M/2 ≤ 1 := by
    apply hR.trans
    apply (div_le_one hM0).mpr
    linarith only [hx2,sq_nonneg x]
  have hZ0 : 0 ≤ t*B2*M/(2*m) := by positivity
  have hZ : t*B2*M/(2*m) ≤ 16/M := by
    calc
      _ ≤ (4/M^2)*(512*M)*M/(2*(65*M)) := by gcongr
      _ = (1024/65)/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 16/M := div_le_div_of_nonneg_right (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]) hM0.le
  have hZ1 : t*B2*M/(2*m) ≤ 1 := by
    apply hZ.trans
    apply (div_le_one hM0).mpr
    linarith only [hM]
  have hE : |e*m*M/2| ≤ 5270/M := by
    have heq : |e*m*M/2|=(m*M/2)*|e| := by
      rw [abs_div,abs_mul,abs_mul,abs_of_pos hm0,abs_of_pos hM0]
      norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]
      ring
    rw [heq]
    calc
      _ ≤ (m*M/2)*(40000000/m^3+16/M^3) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 20000000*M/m^2+8*m/M^2 := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 20000000*M/((65*M)^2)+8*(67*M)/M^2 := by gcongr
      _ = (20000000/4225+536)/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ 5270/M := div_le_div_of_nonneg_right (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]) hM0.le
  have hE1 : |e*m*M/2| ≤ 1 := by
    apply hE.trans
    apply (div_le_one hM0).mpr
    linarith only [hM]
  obtain ⟨hElo,hEhi⟩ := abs_le.mp hE1
  have hw : m-66*M=A-5733*M/m-B/m-t*m*M/2+t*A2*M/2-t*B2*M/(2*m)-e*m*M/2 := by
    linear_combination (norm := (field_simp (disch := first | assumption | positivity | norm_num only) <;> ring)) (m*M/2)*hz
  have hwabs : |m-66*M| ≤ 8*x^2 := by
    apply abs_le.mpr
    constructor <;> linarith only [hw,hA0,hA,hQ0,hQ,hU0,hU1,hV0,hV,hR0,hR1,hZ0,hZ1,hElo,hEhi,hx2lo]
  have hF0 : 0 ≤ 11466/(132*m) := by positivity
  have hF : 11466/(132*m) ≤ (3/2)/M := by
    calc
      _ ≤ 11466/(132*(65*M)) := by gcongr
      _ = (1911/1430)/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
      _ ≤ (3/2)/M := div_le_div_of_nonneg_right (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, div_one, neg_zero]) hM0.le
  have hT0 : 0 ≤ t*M/2 := by positivity
  have hT : t*M/2 ≤ 2/M := by
    calc
      _ ≤ (4/M^2)*M/2 := by gcongr
      _ = 2/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
  have hFT : |11466/(132*m)-t*M/2| ≤ (7/2)/M := by
    have h := abs_sub (11466/(132*m)) (t*M/2)
    rw [abs_of_nonneg hF0,abs_of_nonneg hT0] at h
    apply h.trans
    calc
      _ ≤ (3/2)/M+2/M := add_le_add hF hT
      _ = _ := by ring
  have hWF : |(m-66*M)*(11466/(132*m)-t*M/2)| ≤ 28*x^2/M := by
    rw [abs_mul]
    calc
      _ ≤ (8*x^2)*((7/2)/M) := mul_le_mul hwabs hFT (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hroot : m-(66*M+A-1911/22-33*M^2*t)=
      (m-66*M)*(11466/(132*m)-t*M/2)-B/m+t*A2*M/2-t*B2*M/(2*m)-e*m*M/2 := by
    linear_combination (norm := (field_simp (disch := first | assumption | positivity | norm_num only) <;> ring)) (m*M/2)*hz
  rw [hroot]
  calc
    _ ≤ |(m-66*M)*(11466/(132*m)-t*M/2)|+|B/m|+|t*A2*M/2|+|t*B2*M/(2*m)|+|e*m*M/2| := abs_five _ _ _ _ _
    _ = |(m-66*M)*(11466/(132*m)-t*M/2)|+B/m+t*A2*M/2+t*B2*M/(2*m)+|e*m*M/2| := by
      rw [abs_of_nonneg hU0,abs_of_nonneg hR0,abs_of_nonneg hZ0]
    _ ≤ 28*x^2/M+x^4/(3*M)+64*x^2/M+16/M+5270/M :=
      add_le_add (add_le_add (add_le_add (add_le_add hWF hU) hR) hZ) hE
    _ = (x^4/3+92*x^2+5286)/M := by field_simp (disch := first | assumption | positivity | norm_num only) <;> ring
    _ ≤ (x^4/3+100*x^2+6000)/M := by
      apply div_le_div_of_nonneg_right _ hM0.le
      nlinarith only [sq_nonneg x]

end PascalLarge2

namespace PascalLarge2

abbrev arithmetic_gap (m k t : ℤ) :
    (3/22:ℚ) ≤ |(m:ℚ)-((k:ℚ)+(t:ℚ)/2-686/11)| := by
  by_contra hh
  have habs : |(m:ℚ)-((k:ℚ)+(t:ℚ)/2-686/11)| < (3/22:ℚ) := lt_of_not_ge hh
  obtain ⟨hl,hu⟩ := abs_lt.mp habs
  let X : ℤ := 2*m-2*k-t+124
  have hl' : (-11:ℚ) < 11*(X:ℚ) := by dsimp [X]; push_cast; linarith only [hl]
  have hu' : (11:ℚ)*(X:ℚ) < -5 := by dsimp [X]; push_cast; linarith only [hu]
  have hlz : (-11:ℤ) < 11*X := by exact_mod_cast hl'
  have huz : (11:ℤ)*X < -5 := by exact_mod_cast hu'
  omega

abbrev quadratic_half (J : ℕ) : ∃ u : ℤ, (25*(J:ℚ)^2+69*J)/4=(u:ℚ)/2 := by
  have hp : (25*J^2+69*J)%2=0 := by
    rcases Nat.mod_two_eq_zero_or_one J with h|h
    all_goals norm_num only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,h]
  let v := (25*J^2+69*J)/2
  have hd := Nat.mod_add_div (25*J^2+69*J) 2
  rw [hp,zero_add] at hd
  have he : 2*v=25*J^2+69*J := hd
  have heQ : 2*(v:ℚ)=25*(J:ℚ)^2+69*J := by exact_mod_cast he
  refine ⟨(v:ℤ),?_⟩
  push_cast
  linarith only [heQ]

abbrev second_shift (J K : ℕ) (hJ : 1 ≤ J) (hK : 2*J-1 ≤ K ∧ K ≤ 2*J+1) :
    33*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=132 ∨
    33*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=66 ∨
    33*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=33 := by
  have hM : ((2:ℚ)^J)^2=(2:ℚ)^(2*J) := by rw [←pow_mul,Nat.mul_comm]
  have hi : (1/2:ℚ)^K*(2:ℚ)^K=1 := by rw [←mul_pow]; norm_num only [one_pow]
  have hKs : K=2*J-1 ∨ K=2*J ∨ K=2*J+1 := by omega
  rcases hKs with hk|hk|hk
  · have he : (2:ℚ)^(2*J)=(2:ℚ)^K*2 := by rw [show 2*J=K+1 by omega,pow_succ]
    left
    rw [hM,he]
    linear_combination 132*hi
  · have he : (2:ℚ)^(2*J)=(2:ℚ)^K := by rw [hk]
    right; left
    rw [hM,he]
    linear_combination 66*hi
  · have he : (2:ℚ)^K=(2:ℚ)^(2*J)*2 := by rw [hk,pow_succ]
    right; right
    rw [hM]
    rw [he] at hi
    linear_combination 33*hi

abbrev root_grid (m J K : ℕ) (hJ : 1 ≤ J) (hK : 2*J-1 ≤ K ∧ K ≤ 2*J+1) :
    (3/22:ℚ) ≤ |(m:ℚ)-(66*(2:ℚ)^J+(25*(J:ℚ)^2+69*J+98)/4-1911/22-
      33*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K))| := by
  obtain ⟨u,hu⟩ := quadratic_half J
  obtain ⟨s,hs⟩ : ∃ s : ℤ,33*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=(s:ℚ) := by
    rcases second_shift J K hJ hK with h|h|h
    · exact ⟨132,by simpa only [Int.cast_ofNat] using h⟩
    · exact ⟨66,by simpa only [Int.cast_ofNat] using h⟩
    · exact ⟨33,by simpa only [Int.cast_ofNat] using h⟩
  have hr : 66*(2:ℚ)^J+(25*(J:ℚ)^2+69*J+98)/4-1911/22-
      33*((2:ℚ)^J)^2*(2*(1/2:ℚ)^K)=
      ((66*(2^J:ℤ)-s:ℤ):ℚ)+(u:ℚ)/2-686/11 := by
    push_cast
    rw [hs]
    linear_combination hu
  rw [hr]
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast]
    using arithmetic_gap (m:ℤ) (66*(2^J:ℤ)-s) u

abbrev large_powers (J : ℕ) (hJ : 21 ≤ J) :
    (2097152:ℚ) ≤ 2^J ∧
    2000*((J:ℚ)+3)^2 ≤ 2^J ∧
    ((J:ℚ)+3)^4+10*((J:ℚ)+3)^2 ≤ 2^J ∧
    22*(((J:ℚ)+3)^4+300*((J:ℚ)+3)^2+18000) < 9*2^J := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hJ
  clear hJ
  induction s with
  | zero => norm_num only [and_self,Nat.cast_add,Nat.cast_ofNat]
  | succ s ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    have hd1 : 2000*((s:ℚ)+25)^2 ≤ 2*(2000*((s:ℚ)+24)^2) := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    have hd2 : ((s:ℚ)+25)^4+10*((s:ℚ)+25)^2 ≤
        2*(((s:ℚ)+24)^4+10*((s:ℚ)+24)^2) := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    have hd3 : 22*(((s:ℚ)+25)^4+300*((s:ℚ)+25)^2+18000) ≤
        2*(22*(((s:ℚ)+24)^4+300*((s:ℚ)+24)^2+18000)) := by
      apply sub_nonneg.mp
      ring_nf
      positivity
    rw [show 21+(s+1)=(21+s)+1 by omega,pow_succ]
    push_cast at h1 h2 h3 ⊢
    constructor
    · linarith only [h0]
    constructor
    · nlinarith only [h1,hd1]
    constructor
    · nlinarith only [h2,hd2]
    · nlinarith only [h3,hd3]

abbrev final_margin (J : ℕ) (hJ : 21 ≤ J) :
    ((((J:ℚ)+3)^4/3+100*((J:ℚ)+3)^2+6000)/2^J) < 3/22 := by
  have h := (large_powers J hJ).2.2.2
  apply (div_lt_iff₀ (by positivity : (0:ℚ) < 2^J)).mpr
  linarith only [h]

end PascalLarge2

namespace DeepPascal
open Finset

def B (r k : ℕ) : ℚ := r.choose k

def M (r : ℕ) : ℚ := B r (r / 2)

abbrev B_nonneg (r k : ℕ) : 0  ≤  B r k := by unfold B; positivity

abbrev M_pos (r : ℕ) : 0  <  M r := by
  unfold M B
  exact_mod_cast Nat.choose_pos (Nat.div_le_self r 2)

abbrev B_le_M (r k : ℕ) : B r k  ≤  M r := by
  unfold M B
  exact_mod_cast Nat.choose_le_middle k r


def P (r t : ℕ) : ℚ := ∑ k ∈ range t, B r k

abbrev P_succ (r t : ℕ) : P r (t+1) = P r t + B r t := by
  exact Finset.sum_range_succ _ _

abbrev P_add (r t s : ℕ) : P r (t+s) = P r t + ∑ i ∈ range s, B r (t+i) := by
  exact Finset.sum_range_add _ _ _

abbrev P_pascal (r t : ℕ) : P (r+1) (t+1) = P r (t+1) + P r t := by
  induction t with
  | zero =>  simp only [P, B, zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, range_zero, sum_empty, add_zero]
  | succ t ih => 
    rw [P_succ,ih,P_succ r (t+1),P_succ r t]
    have h : B (r+1) (t+1) = B r t + B r (t+1) := by
      unfold B; rw [Nat.choose_succ_succ]; push_cast; rfl
    rw [h]
    ring

abbrev P_odd_half (q : ℕ) : P (2*q+1) (q+1) = 2^(2*q) := by
  unfold P B
  have h := congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.sum_range_choose_halfway q)
  push_cast at h
  convert h using 1 <;> norm_num only [Nat.cast_ofNat, Int.cast_ofNat, pow_mul]

abbrev P_even_half (q : ℕ) : 2*P (2*q) (q+1) = 2^(2*q)+M (2*q) := by
  have h := P_pascal (2*q) q
  rw [P_odd_half] at h
  have hp := P_succ (2*q) q
  have e : B (2*q) q = M (2*q) := by simp only [M, show (2*q)/2=q by omega]
  rw [e] at hp
  linarith only [h,hp]

abbrev P_even_window (q s : ℕ) :
    P (2*q) (q+s+1) - 2^(2*q)/2 =
      M (2*q)/2 + ∑ i ∈ range s, B (2*q) (q+1+i) := by
  have h := P_add (2*q) (q+1) s
  rw [show q+1+s=q+s+1 by omega] at h
  have hh := P_even_half q
  linarith

abbrev P_odd_window (q s : ℕ) :
    P (2*q+1) (q+s+1) - 2^(2*q+1)/2 =
      ∑ i ∈ range s, B (2*q+1) (q+1+i) := by
  have h := P_add (2*q+1) (q+1) s
  rw [show q+1+s=q+s+1 by omega,P_odd_half] at h
  rw [pow_succ]
  linarith


abbrev P_mono (r : ℕ) {t u : ℕ} (htu : t  ≤  u) : P r t  ≤  P r u := by
  unfold P
  exact sum_le_sum_of_subset_of_nonneg (range_mono htu) (fun _ _ _ =>  B_nonneg _ _)

abbrev P_full (r : ℕ) : P r (r+1)=2^r := by
  unfold P B
  exact_mod_cast Nat.sum_range_choose r

abbrev P_ge (r t : ℕ) (ht : r  <  t) : P r t=2^r := by
  have he : t=r+1+(t-(r+1)) := by omega
  rw [he,P_add,P_full]
  have hz : (∑ i ∈ range (t-(r+1)), B r (r+1+i))=0 := by
    apply sum_eq_zero
    intro i _
    unfold B
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  rw [hz,add_zero]

abbrev P_le_pow (r t : ℕ) : P r t  ≤  2^r := by
  rcases le_or_gt t (r+1) with h|h
  · simpa only [P_full] using P_mono r h
  · exact (P_ge r t (by omega)).le

abbrev P_window_nonneg (r t : ℕ) (ht : r/2+1  ≤  t) : 0  ≤  P r t-2^r/2 := by
  obtain ⟨q,hq⟩ : ∃ q, r=2*q ∨ r=2*q+1 := by refine ⟨r/2,?_⟩; omega
  rcases hq with rfl|rfl
  · have hq : q+1  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show q+1+s=q+s+1 by omega,P_even_window]
    exact add_nonneg (div_nonneg (M_pos _).le (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat])) (sum_nonneg (fun _ _ =>  B_nonneg _ _))
  · have hq : q+1  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show q+1+s=q+s+1 by omega,P_odd_window]
    exact sum_nonneg (fun _ _ =>  B_nonneg _ _)

-- Interior entries remove the two boundary ones from each nonzero row.
def rowTotal (r : ℕ) : ℚ := ∑ k ∈ Ioo 0 r, B r k

def rowPrefix (r t : ℕ) : ℚ := ∑ k ∈ (Ioo 0 r).filter (fun k =>  k < t), B r k

def rowGap (r t : ℕ) : ℚ := rowPrefix r t-rowTotal r/2

abbrev row_total (r : ℕ) (hr : 1  ≤  r) : rowTotal r+2=2^r := by
  have h := P_full r
  rw [P_succ] at h
  unfold P at h
  rw [range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r)] at h
  have he : Ico 1 r=Ioo 0 r := by ext k; simp only [mem_Ico,mem_Ioo]; omega
  rw [he] at h
  simp only [B,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one] at h
  unfold rowTotal B
  linarith only [h]

abbrev row_prefix (r t : ℕ) (ht0 : 1  ≤  t) (htr : t  ≤  r) :
    rowPrefix r t=P r t-1 := by
  have he : (Ioo 0 r).filter (fun k =>  k < t)=Ico 1 t := by
    ext k; simp only [mem_filter,mem_Ioo,mem_Ico]; omega
  unfold rowPrefix P
  rw [he,range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < t)]
  simp only [B, Nat.choose_zero_right, Nat.cast_one, zero_add, add_sub_cancel_left]

abbrev row_gap_eq (r t : ℕ) (ht0 : 1  ≤  t) (htr : t  ≤  r) :
    rowGap r t=P r t-2^r/2 := by
  have h := row_total r (by omega)
  unfold rowGap
  rw [row_prefix r t ht0 htr]
  linarith

abbrev row_gap_full (r t : ℕ) (hrt : r  <  t) : rowGap r t=rowTotal r/2 := by
  have he : (Ioo 0 r).filter (fun k =>  k < t)=Ioo 0 r := by
    ext k; simp only [mem_filter,mem_Ioo]; omega
  simp only [rowGap,rowPrefix,he]
  unfold rowTotal
  ring

abbrev row_gap_upper (r t : ℕ) (ht : 1  ≤  t) : rowGap r t  ≤  P r t-2^r/2 := by
  by_cases hr : r=0
  · subst r
    norm_num only [Finset.sum_empty, Finset.Ioo_self, Finset.filter_empty, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, sub_self, zero_div, neg_zero, rowGap, rowPrefix, rowTotal, P_ge 0 t (by omega), B]
  rcases le_or_gt t r with h|h
  · exact (row_gap_eq r t ht h).le
  · rw [row_gap_full r t h,P_ge r t h]
    have ht := row_total r (by omega)
    linarith

abbrev row_gap_nonneg (r t : ℕ) (ht : r/2+1  ≤  t) : 0  ≤  rowGap r t := by
  rcases le_or_gt t r with h|h
  · rw [row_gap_eq r t (by omega) h]
    exact P_window_nonneg r t ht
  · rw [row_gap_full r t h]
    exact div_nonneg (sum_nonneg (fun _ _ =>  B_nonneg _ _)) (by norm_num only [Nat.cast_ofNat, Int.cast_ofNat])


def triangle (N : ℕ) : Finset (ℕ×ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun p =>  1 ≤ p.2 ∧ p.2+1 ≤ p.1)

abbrev mem_triangle (N : ℕ) (p : ℕ×ℕ) :
    p∈triangle N ↔ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 < p.1 := by
  simp only [triangle,mem_filter,mem_product,mem_range]
  omega

abbrev triangle_rows (N : ℕ) (f : ℕ×ℕ→ℚ) :
    (∑ p ∈ triangle N, f p)=∑ r ∈ range (N+1), ∑ k ∈ Ioo 0 r, f (r,k) := by
  unfold triangle
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro r hr
  have hr' : r ≤ N := by have := mem_range.mp hr; omega
  have he : (range (N+1)).filter (fun k =>  1 ≤ k ∧ k+1 ≤ r)=Ioo 0 r := by
    ext k; simp only [mem_filter,mem_range,mem_Ioo]; omega
  rw [← sum_filter,he]

def gap (N : ℕ) (F : ℕ×ℕ→Prop) [DecidablePred F] : ℚ :=
  (∑ p ∈ triangle N, if F p then B p.1 p.2 else 0)-
    (∑ p ∈ triangle N, B p.1 p.2)/2


abbrev gap_mono (N : ℕ) (F G : ℕ×ℕ→Prop) [DecidablePred F] [DecidablePred G]
    (h : ∀ p∈triangle N, F p→G p) : gap N F ≤ gap N G := by
  unfold gap
  apply sub_le_sub_right
  apply sum_le_sum
  intro p hp
  by_cases hF : F p
  · simp only [hF, h p hp hF, ↓reduceIte, Std.le_refl]
  · by_cases hG : G p
    · simpa only [hF, hG, ↓reduceIte, Std.le_refl] using B_nonneg p.1 p.2
    · simp only [hF, hG, ↓reduceIte, Std.le_refl]

abbrev gap_single (N : ℕ) (F : ℕ×ℕ→Prop) [DecidablePred F] (q : ℕ×ℕ)
    (hq : q∈triangle N) (hF : ¬F q) :
    gap N (fun p =>  F p ∨ p=q)=gap N F+B q.1 q.2 := by
  have he : (∑ p ∈ triangle N, if F p ∨ p=q then B p.1 p.2 else 0)=
      (∑ p ∈ triangle N, if F p then B p.1 p.2 else 0)+
        (∑ p ∈ triangle N, if p=q then B p.1 p.2 else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hp : p=q
    · subst p; simp only [hF, or_true, ↓reduceIte, zero_add]
    · by_cases hf : F p <;> simp only [hp, hf, ↓reduceIte, or_false, add_zero, or_self]
  unfold gap
  rw [he]
  simp only [sum_ite_eq',hq,ite_true]
  ring


abbrev balanced_gap (N : ℕ) (f : ℕ×ℕ→ℤ) (d : ℤ)
    (h : (∑ p ∈ (triangle N).filter (fun p =>  d < f p), p.1.choose p.2)=
      ∑ p ∈ (triangle N).filter (fun p =>  f p ≤ d), p.1.choose p.2) :
    gap N (fun p =>  f p ≤ d)=0 := by
  have he : (∑ p ∈ triangle N, if d < f p then B p.1 p.2 else 0)=
      ∑ p ∈ triangle N, if f p ≤ d then B p.1 p.2 else 0 := by
    simp only [← sum_filter]
    unfold B
    exact_mod_cast h
  have hp : (∑ p ∈ triangle N, if d < f p then B p.1 p.2 else 0)+
      (∑ p ∈ triangle N, if f p ≤ d then B p.1 p.2 else 0)=
      ∑ p ∈ triangle N, B p.1 p.2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hh : f p ≤ d
    · simp only [hh, not_lt.mpr hh, ↓reduceIte, zero_add]
    · simp only [hh, lt_of_not_ge hh, ↓reduceIte, add_zero]
  unfold gap
  linarith only [he,hp]


end DeepPascal

namespace OddBaseline2
open DeepPascal Finset

def unitRow (m r : ℕ) : ℚ := rowGap r (5*m-2*r+1)

def excess (m : ℕ) : ℚ :=
  rowGap (2*m+1) (m-2)+∑ r ∈ range (2*m+1),unitRow m r

def H (m j : ℕ) : ℚ := P (2*m-j) (m+2*j+1)-2^(2*m-j)/2
def W0 (m j : ℕ) : ℚ := DeepPascal.B (2*m-j) (m+2*j-2)
def W1 (m j : ℕ) : ℚ := DeepPascal.B (2*m-j) (m+2*j-1)
def W2 (m j : ℕ) : ℚ := DeepPascal.B (2*m-j) (m+2*j)

abbrev H_zero (m : ℕ) : H m 0=M (2*m)/2 := by
  unfold H
  norm_num only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
  have hh := P_even_half m
  linarith only [hh]

abbrev H_step (m j : ℕ) (hj : j < 2*m) :
    H m (j+1)=H m j/2+W0 m (j+1)/2+W1 m (j+1)+W2 m (j+1) := by
  let r := 2*m-j-1
  let t := m+2*j
  have hp := P_pascal r t
  have h0 := P_succ r t
  have h1 := P_succ r (t+1)
  have h2 := P_succ r (t+2)
  have hr : 2*m-j=r+1 := by dsimp [r]; omega
  have hr' : 2*m-(j+1)=r := by dsimp [r]; omega
  have ht : m+2*(j+1)+1=t+3 := by dsimp [t]; omega
  have ht0 : m+2*(j+1)-2=t := by dsimp [t]; omega
  have ht1 : m+2*(j+1)-1=t+1 := by dsimp [t]; omega
  have ht2 : m+2*(j+1)=t+2 := by dsimp [t]; omega
  unfold H W0 W1 W2
  rw [hr,hr',ht,ht0,ht1,ht2]
  change P r (t+3)-2^r/2=(P (r+1) (t+1)-2^(r+1)/2)/2+
    DeepPascal.B r t/2+DeepPascal.B r (t+1)+DeepPascal.B r (t+2)
  rw [pow_succ]
  linarith only [hp,h0,h1,h2]

abbrev H_row (m j : ℕ) (hj : 3*j+1 ≤ m) : H m j=unitRow m (2*m-j) := by
  have ht : 5*m-2*(2*m-j)+1=m+2*j+1 := by omega
  have hg := row_gap_eq (2*m-j) (m+2*j+1) (by omega) (by omega)
  simpa only [H,unitRow,ht] using hg.symm

abbrev row_nonneg (m r : ℕ) (hr : r ≤ 2*m) : 0 ≤ unitRow m r := by
  apply row_gap_nonneg
  omega

abbrev center_bridge (m : ℕ) : PascalTaylor2.center m=M (2*m) := by
  unfold PascalTaylor2.center M DeepPascal.B
  rw [show 2*m/2=m by omega]

abbrev scaled_coefficient (m j w : ℕ) :
    (1/2:ℚ)^j*PascalTaylor2.normalized m j w*M (2*m)=
      DeepPascal.B (2*m-j) (m+2*j+w-2) := by
  have hp : (1/2:ℚ)^j*(2:ℚ)^j=1 := by rw [←mul_pow]; norm_num only [one_pow]
  have hc : M (2*m) ≠ 0 := ne_of_gt (M_pos _)
  unfold PascalTaylor2.normalized PascalTaylor2.coef
  rw [center_bridge]
  field_simp (disch := first | assumption | positivity | norm_num only)
  unfold DeepPascal.B
  linear_combination ((2*m-j).choose (m+2*j+w-2):ℚ)*hp

abbrev H_scaled (m j : ℕ) (hj : j ≤ 2*m) :
    H m j=PascalTaylor2.recH m j*M (2*m) := by
  induction j with
  | zero => rw [H_zero,PascalTaylor2.recH]; ring
  | succ j ih =>
    have hi := ih (by omega)
    have hs := H_step m j (by omega)
    have h0 := scaled_coefficient m (j+1) 0
    have h1 := scaled_coefficient m (j+1) 1
    have h2 := scaled_coefficient m (j+1) 2
    have hc0 : DeepPascal.B (2*m-(j+1)) (m+2*(j+1)+0-2)=W0 m (j+1) := by
      simp only [W0,Nat.add_zero]
    have hc1 : DeepPascal.B (2*m-(j+1)) (m+2*(j+1)+1-2)=W1 m (j+1) := by
      unfold W1
      congr 1 <;> omega
    have hc2 : DeepPascal.B (2*m-(j+1)) (m+2*(j+1)+2-2)=W2 m (j+1) := by
      simp only [W2,Nat.add_sub_cancel]
    rw [hc0] at h0
    rw [hc1] at h1
    rw [hc2] at h2
    rw [hs,hi,PascalTaylor2.recH]
    linear_combination -h0/2-h1-h2

abbrev last_gap_scaled (m : ℕ) (hm : 3 ≤ m) :
    rowGap (2*m+1) (m-2)=PascalTaylor2.lastGap m*M (2*m) := by
  have hC0 := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq (2*m) m)
  push_cast [Nat.cast_sub (by omega : m ≤ 2*m+1)] at hC0
  have hC1 := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq (2*m+1) (m-1))
  push_cast [Nat.cast_sub (by omega : m-1 ≤ 2*m+1)] at hC1
  have hC2 := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq (2*m+1) (m-2))
  push_cast [Nat.cast_sub (by omega : m-2 ≤ 2*m+1)] at hC2
  have hm1 : ((m-1:ℕ):ℚ)=(m:ℚ)-1 := by exact_mod_cast (show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega)
  have hm2 : ((m-2:ℕ):ℚ)=(m:ℚ)-2 := by exact_mod_cast (show ((m-2:ℕ):ℤ)=(m:ℤ)-2 by omega)
  rw [show m-1+1=m by omega] at hC1
  rw [show m-2+1=m-1 by omega] at hC2
  have h0 : ((m:ℚ)+1)*DeepPascal.B (2*m+1) m=(2*(m:ℚ)+1)*M (2*m) := by
    unfold M DeepPascal.B
    rw [show 2*m/2=m by omega]
    linear_combination -hC0
  have h1 : ((m:ℚ)+2)*DeepPascal.B (2*m+1) (m-1)=(m:ℚ)*DeepPascal.B (2*m+1) m := by
    unfold DeepPascal.B
    rw [hm1] at hC1
    linear_combination -hC1
  have h2 : ((m:ℚ)+3)*DeepPascal.B (2*m+1) (m-2)=((m:ℚ)-1)*DeepPascal.B (2*m+1) (m-1) := by
    unfold DeepPascal.B
    rw [hm2] at hC2
    linear_combination -hC2
  have hsum : ((m:ℚ)+1)*(m+2)*(m+3)*
      (DeepPascal.B (2*m+1) m+DeepPascal.B (2*m+1) (m-1)+DeepPascal.B (2*m+1) (m-2))=
      M (2*m)*(2*(m:ℚ)+1)*(3*(m:ℚ)^2+7*m+6) := by
    linear_combination (3*(m:ℚ)^2+7*m+6)*h0+2*((m:ℚ)+1)^2*h1+((m:ℚ)+1)*(m+2)*h2
  have hp0 := P_succ (2*m+1) (m-2)
  have hp1 := P_succ (2*m+1) (m-1)
  have hp2 := P_succ (2*m+1) m
  rw [show m-2+1=m-1 by omega] at hp0
  rw [show m-1+1=m by omega] at hp1
  rw [P_odd_half] at hp2
  rw [row_gap_eq (2*m+1) (m-2) (by omega) (by omega)]
  rw [pow_succ]
  have hgap : P (2*m+1) (m-2)-2^(2*m)*2/2=
      -(DeepPascal.B (2*m+1) m+DeepPascal.B (2*m+1) (m-1)+DeepPascal.B (2*m+1) (m-2)) := by
    linarith only [hp0,hp1,hp2]
  rw [hgap]
  unfold PascalTaylor2.lastGap
  field_simp (disch := positivity)
  <;> linear_combination -hsum

abbrev terminal_baseline (m L : ℕ) (hm : 3 ≤ m) (hL : 3*L+1 ≤ m) :
    rowGap (2*m+1) (m-2)+(∑ j ∈ range L,unitRow m (2*m-j))=
      PascalTaylor2.terminalBase m L*M (2*m) := by
  have hs : (∑ j ∈ range L,unitRow m (2*m-j))=
      (∑ j ∈ range L,PascalTaylor2.recH m j)*M (2*m) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [←H_row m j (by omega),H_scaled m j (by omega)]
  rw [hs,last_gap_scaled m hm]
  unfold PascalTaylor2.terminalBase
  ring

end OddBaseline2

namespace OddCut2
open DeepPascal OddBaseline2 Finset

def cutRow (a b d : ℤ) (r : ℕ) : ℚ :=
  (∑ k ∈ Ioo 0 r, if a*(r:ℤ)+b*k ≤ d then DeepPascal.B r k else 0)-rowTotal r/2

def actualExtra (m : ℕ) (b c delta : ℤ) (j : ℕ) : ℚ :=
  ∑ q ∈ range (2*m+1),
    if m+2*j+q+1 < 2*m-j ∧ ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
      DeepPascal.B (2*m-j) (m+2*j+q+1) else 0

abbrev row_cut_split (r t R : ℕ) (hR : r ≤ R) (F : ℕ → Prop) [DecidablePred F]
    (hbase : ∀ k ∈ Ioo 0 r, k ≤ t → F k) :
    (∑ k ∈ Ioo 0 r, if F k then DeepPascal.B r k else 0)=rowPrefix r (t+1)+
      ∑ q ∈ range R, if t+q+1 < r ∧ F (t+q+1) then DeepPascal.B r (t+q+1) else 0 := by
  have hs : (∑ k ∈ Ioo 0 r, if F k then DeepPascal.B r k else 0)=
      rowPrefix r (t+1)+(∑ k ∈ (Ioo 0 r).filter (fun k => t < k ∧ F k), DeepPascal.B r k) := by
    unfold rowPrefix
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hb := hbase k hk
    by_cases ht : k ≤ t
    · simp only [show k < t+1 by omega,if_true,hb ht,show ¬t < k by omega,false_and,if_false,add_zero]
    · simp only [show ¬k < t+1 by omega,if_false,show t < k by omega,true_and,zero_add]
  rw [hs]
  congr 1
  rw [←sum_filter]
  apply sum_nbij' (fun k => k-t-1) (fun q => t+q+1)
  · intro k hk
    simp only [mem_filter,mem_Ioo] at hk
    simp only [mem_filter,mem_range]
    have he : t+(k-t-1)+1=k := by omega
    rw [he]
    exact ⟨by omega,hk.1.2,hk.2.2⟩
  · intro q hq
    simp only [mem_filter,mem_range] at hq
    simp only [mem_filter,mem_Ioo]
    exact ⟨⟨by omega,hq.2.1⟩,by omega,hq.2.2⟩
  · intro k hk
    simp only [mem_filter,mem_Ioo] at hk
    omega
  · intro q hq
    omega
  · intro k hk
    simp only [mem_filter,mem_Ioo] at hk
    congr 1
    omega

abbrev base_included (m r k : ℕ) (a b delta : ℤ) (hb : 0 < b)
    (hab : 2*b < a) (hd : 0 ≤ delta) (hr : r ≤ 2*m) (hk : 2*r+k ≤ 5*m) :
    a*(r:ℤ)+b*k ≤ a*(2*(m:ℤ))+b*m+delta := by
  have hrz : (r:ℤ) ≤ 2*m := by exact_mod_cast hr
  have hkz : 2*(r:ℤ)+k ≤ 5*m := by exact_mod_cast hk
  have h1 := mul_nonneg (show 0 ≤ a-2*b by omega) (sub_nonneg.mpr hrz)
  have h2 := mul_le_mul_of_nonneg_left hkz hb.le
  nlinarith only [h1,h2,hd]

abbrev extra_cut_iff (m j q : ℕ) (hj : j ≤ 2*m) (a b delta : ℤ) :
    a*((2*m-j:ℕ):ℤ)+b*((m+2*j+q+1:ℕ):ℤ) ≤ a*(2*(m:ℤ))+b*m+delta ↔
      ((q+1:ℕ):ℤ)*b ≤ (a-2*b)*j+delta := by
  have hr : ((2*m-j:ℕ):ℤ)=2*(m:ℤ)-j := by omega
  rw [hr]
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

abbrev last_cut_iff (m k : ℕ) (hm : 3 ≤ m) (a b delta : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b) (hd : 0 ≤ delta) (hdu : delta < a-2*b) :
    a*((2*m+1:ℕ):ℤ)+b*k ≤ a*(2*(m:ℤ))+b*m+delta ↔ k ≤ m-3 := by
  push_cast
  constructor
  · intro h
    by_contra hk
    have hkz : (m:ℤ)-2 ≤ k := by omega
    have hh := mul_le_mul_of_nonneg_left hkz hb.le
    nlinarith only [hh,h,hdu]
  · intro h
    have hkz : (k:ℤ) ≤ (m:ℤ)-3 := by omega
    have hh := mul_le_mul_of_nonneg_left hkz hb.le
    nlinarith only [hh,ha,hd]

abbrev earlier_row (m j : ℕ) (hj : j ≤ 2*m) (a b delta : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (hd : 0 ≤ delta) :
    cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j)=
      unitRow m (2*m-j)+actualExtra m b (a-2*b) delta j := by
  have ht : 5*m-2*(2*m-j)=m+2*j := by omega
  have hs := row_cut_split (2*m-j) (m+2*j) (2*m+1) (by omega)
    (fun k => a*((2*m-j:ℕ):ℤ)+b*k ≤ a*(2*(m:ℤ))+b*m+delta) (by
      intro k hk hkt
      apply base_included m (2*m-j) k a b delta hb hab hd (by omega) (by omega))
  simp only [extra_cut_iff m j _ hj a b delta] at hs
  unfold cutRow unitRow rowGap actualExtra
  rw [ht,hs]
  ring

abbrev last_row (m : ℕ) (hm : 3 ≤ m) (a b delta : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b) (hd : 0 ≤ delta) (hdu : delta < a-2*b) :
    cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m+1)=rowGap (2*m+1) (m-2) := by
  unfold cutRow rowGap rowPrefix
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp only [last_cut_iff m k hm a b delta hb hab ha hd hdu]
  have he : k ≤ m-3 ↔ k < m-2 := by omega
  simp only [he]

abbrev gap_cut_rows (N : ℕ) (a b d : ℤ) :
    gap N (fun p => a*(p.1:ℤ)+b*p.2 ≤ d)=∑ r ∈ range (N+1),cutRow a b d r := by
  unfold gap cutRow rowTotal
  rw [triangle_rows,triangle_rows,sum_sub_distrib,sum_div]

abbrev gap_decomposition (m : ℕ) (hm : 3 ≤ m) (a b delta : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b) (hd : 0 ≤ delta) (hdu : delta < a-2*b) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta)=
      excess m+∑ j ∈ range (2*m+1),actualExtra m b (a-2*b) delta j := by
  rw [gap_cut_rows,sum_range_succ,last_row m hm a b delta hb hab ha hd hdu]
  have hrev : (∑ r ∈ range (2*m+1),cutRow a b (a*(2*(m:ℤ))+b*m+delta) r)=
      ∑ j ∈ range (2*m+1), (unitRow m (2*m-j)+actualExtra m b (a-2*b) delta j) := by
    rw [←sum_range_reflect (fun r => cutRow a b (a*(2*(m:ℤ))+b*m+delta) r) (2*m+1)]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ 2*m := by have := mem_range.mp hj; omega
    rw [show 2*m+1-1-j=2*m-j by omega]
    exact earlier_row m j hj' a b delta hb hab hd
  rw [hrev,sum_add_distrib]
  have hu : (∑ j ∈ range (2*m+1),unitRow m (2*m-j))=∑ r ∈ range (2*m+1),unitRow m r := by
    simpa only [add_tsub_cancel_right] using (sum_range_reflect (fun r => unitRow m r) (2*m+1))
  rw [hu]
  unfold excess
  ring

abbrev actual_nonneg (m : ℕ) (b c delta : ℤ) (j : ℕ) : 0 ≤ actualExtra m b c delta j := by
  apply sum_nonneg
  intro q hq
  split_ifs <;> first | exact B_nonneg _ _ | rfl

end OddCut2

namespace DeepPascal
open Finset
abbrev sum_two_pow (m : ℕ) : (∑ r ∈ range m, (2:ℚ)^r)=2^m-1 := by
  induction m with
  | zero =>  simp only [range_zero, sum_empty, pow_zero, sub_self]
  | succ m ih =>  rw [sum_range_succ,ih,pow_succ]; ring


end DeepPascal

namespace OddCut2
open DeepPascal OddBaseline2 PascalTaylor2 Finset

abbrev extra_coefficient (m j q : ℕ) :
    (1/2:ℚ)^j*normalized m j (q+3)*M (2*m)=DeepPascal.B (2*m-j) (m+2*j+q+1) := by
  have h := scaled_coefficient m j (q+3)
  rw [show m+2*j+(q+3)-2=m+2*j+q+1 by omega] at h
  exact h

abbrev actual_truncated (m L Q j : ℕ) (hsize : 3*L+Q+5 ≤ m) (hj : j < L)
    (b c delta : ℤ) (hb : 0 < b) (hc : 0 < c)
    (hend : c*((L-1:ℕ):ℤ)+delta < ((Q+1:ℕ):ℤ)*b) :
    actualExtra m b c delta j=
      ∑ q ∈ range Q, if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then DeepPascal.B (2*m-j) (m+2*j+q+1) else 0 := by
  have hQ : Q ≤ 2*m+1 := by omega
  have hlen : 2*m+1=Q+(2*m+1-Q) := by omega
  unfold actualExtra
  rw [hlen,sum_range_add]
  have hzero : (∑ i ∈ range (2*m+1-Q),
      if m+2*j+(Q+i)+1 < 2*m-j ∧ ((Q+i+1:ℕ):ℤ)*b ≤ c*j+delta then DeepPascal.B (2*m-j) (m+2*j+(Q+i)+1) else 0)=0 := by
    apply sum_eq_zero
    intro i hi
    have hq : ((Q+1:ℕ):ℤ) ≤ ((Q+i+1:ℕ):ℤ) := by omega
    have hr : (j:ℤ) ≤ ((L-1:ℕ):ℤ) := by omega
    have h1 := mul_le_mul_of_nonneg_right hq hb.le
    have h2 := mul_le_mul_of_nonneg_left hr hc.le
    have hnot : ¬((Q+i+1:ℕ):ℤ)*b ≤ c*j+delta := by linarith only [hend,h1,h2]
    simp only [hnot,and_false,if_false]
  rw [hzero,add_zero]
  apply sum_congr rfl
  intro q hq
  have hqQ := mem_range.mp hq
  have hcol : m+2*j+q+1 < 2*m-j := by omega
  simp only [hcol,true_and]

abbrev terminal_exact (m L Q : ℕ) (hm : 150 ≤ m) (hsize : 3*L+Q+5 ≤ m)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b)
    (hend : (a-2*b)*((L-1:ℕ):ℤ)+delta < ((Q+1:ℕ):ℤ)*b) :
    rowGap (2*m+1) (m-2)+
      (∑ j ∈ range L,cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j))=
      (PascalTaylor2.terminalBase m L+PascalTaylor2.extraMass m b (a-2*b) delta L 0 Q)*M (2*m) := by
  have he (j : ℕ) (hj : j ∈ range L) :
      cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j)=
        PascalTaylor2.recH m j*M (2*m)+
        ∑ q ∈ range Q, (if ((q+1:ℕ):ℤ)*b ≤ (a-2*b)*j+delta then
          (1/2:ℚ)^j*PascalTaylor2.normalized m j (q+3) else 0)*M (2*m) := by
    have hjL := mem_range.mp hj
    rw [earlier_row m j (by omega) a b delta hb hab hd,
      ←H_row m j (by omega),H_scaled m j (by omega),
      actual_truncated m L Q j hsize hjL b (a-2*b) delta hb (by omega) hend]
    congr 1
    apply sum_congr rfl
    intro q hq
    split_ifs
    · exact (extra_coefficient m j q).symm
    · simp only [zero_mul]
  have hs := sum_congr rfl he
  rw [sum_add_distrib,←sum_mul] at hs
  have hx : (∑ j ∈ range L,∑ q ∈ range Q,
      (if ((q+1:ℕ):ℤ)*b ≤ (a-2*b)*j+delta then
        (1/2:ℚ)^j*PascalTaylor2.normalized m j (q+3) else 0)*M (2*m))=
      PascalTaylor2.extraMass m b (a-2*b) delta L 0 Q*M (2*m) := by
    unfold PascalTaylor2.extraMass
    simp only [Nat.zero_add]
    rw [sum_comm,sum_mul]
    simp_rw [sum_mul]
  rw [hx] at hs
  have hl := OddBaseline2.last_gap_scaled m (by omega)
  rw [hs,hl]
  unfold PascalTaylor2.terminalBase
  ring


abbrev cutRow_nonneg (m r : ℕ) (hr : r ≤ 2*m) (a b delta : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (hd : 0 ≤ delta) :
    0 ≤ cutRow a b (a*(2*(m:ℤ))+b*m+delta) r := by
  have he := earlier_row m (2*m-r) (by omega) a b delta hb hab hd
  rw [show 2*m-(2*m-r)=r by omega] at he
  rw [he]
  exact add_nonneg (row_nonneg m r hr) (actual_nonneg _ _ _ _ _)

abbrev cutRow_upper (a b d : ℤ) (r : ℕ) : cutRow a b d r ≤ (2:ℚ)^r/2 := by
  have hs : (∑ k ∈ Ioo 0 r,if a*(r:ℤ)+b*k ≤ d then DeepPascal.B r k else 0) ≤ rowTotal r := by
    apply sum_le_sum
    intro k hk
    split_ifs <;> first | rfl | exact B_nonneg _ _
  have ht : rowTotal r ≤ (2:ℚ)^r := by
    by_cases hr : r=0
    · subst r; norm_num only [Finset.sum_empty, Finset.Ioo_self, Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, pow_zero, neg_zero, rowTotal]
    · have h := row_total r (by omega)
      linarith only [h]
  unfold cutRow
  linarith only [hs,ht]

abbrev center_average (m : ℕ) : (2:ℚ)^(2*m) ≤ (2*m+1)*M (2*m) := by
  have hsum : (∑ k ∈ range (2*m+1),DeepPascal.B (2*m) k) ≤ ∑ _k ∈ range (2*m+1),M (2*m) :=
    sum_le_sum (fun k hk => B_le_M _ _)
  unfold DeepPascal.B at hsum
  rw [←Nat.cast_sum,Nat.sum_range_choose] at hsum
  simpa only [ge_iff_le, Nat.cast_pow, Nat.cast_ofNat, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hsum

abbrev power_tail_upper (m L : ℕ) (hL : L ≤ 2*m) :
    (2:ℚ)^(2*m-L) ≤ (2*m+1)*(1/2:ℚ)^L*M (2*m) := by
  have h := center_average m
  have hp : (0:ℚ) < 2^L := by positivity
  apply (mul_le_mul_iff_of_pos_right hp).mp
  have he : (2:ℚ)^(2*m-L)*2^L=2^(2*m) := by rw [←pow_add,show 2*m-L+L=2*m by omega]
  have hi : (1/2:ℚ)^L*2^L=1 := by rw [←mul_pow]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]
  calc
    _ = 2^(2*m) := he
    _ ≤ (2*m+1)*M (2*m) := h
    _ = ((2*m+1)*(1/2:ℚ)^L*M (2*m))*2^L := by linear_combination -(2*m+1)*M (2*m)*hi

abbrev terminal_tail (m L : ℕ) (hm : 3 ≤ m) (hL : L ≤ 2*m)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b) :
    let T := rowGap (2*m+1) (m-2)+
      (∑ j ∈ range L,cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j))
    T ≤ gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ∧
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≤
      T+(2*m+1)*(1/2:ℚ)^L*M (2*m) := by
  dsimp only
  let f := cutRow a b (a*(2*(m:ℤ))+b*m+delta)
  have he : 2*m+1=(2*m+1-L)+L := by omega
  have hsplit : (∑ r ∈ range (2*m+1),f r)=
      (∑ r ∈ range (2*m+1-L),f r)+(∑ j ∈ range L,f (2*m-j)) := by
    conv_lhs => rw [he,sum_range_add]
    congr 1
    rw [←sum_range_reflect (fun i => f (2*m+1-L+i)) L]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1
    omega
  have hlo : 0 ≤ ∑ r ∈ range (2*m+1-L),f r := by
    apply sum_nonneg
    intro r hr
    have := mem_range.mp hr
    exact cutRow_nonneg m r (by omega) a b delta hb hab hd
  have hup : (∑ r ∈ range (2*m+1-L),f r) ≤ (2*m+1)*(1/2:ℚ)^L*M (2*m) := by
    have hsum := sum_le_sum (s := range (2*m+1-L)) (fun r hr => cutRow_upper a b (a*(2*(m:ℤ))+b*m+delta) r)
    rw [←sum_div,sum_two_pow,show 2*m+1-L=(2*m-L)+1 by omega,pow_succ] at hsum
    have hp := power_tail_upper m L hL
    dsimp [f]
    rw [show 2*m+1-L=2*m-L+1 by omega]
    linarith only [hsum,hp]
  rw [gap_cut_rows,sum_range_succ,last_row m hm a b delta hb hab ha hd hdu,hsplit]
  dsimp [f] at hlo hup ⊢
  constructor <;> linarith only [hlo,hup]

abbrev profile_cut_brackets (m L Q cap : ℕ) (kslo kshi : List ℕ)
    (hm : 150 ≤ m) (hcap : m ≤ cap) (hsize : 3*L+Q+5 ≤ m)
    (hlo_len : kslo.length=Q) (hhi_len : kshi.length=Q)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b)
    (hend : (a-2*b)*((L-1:ℕ):ℤ)+delta < ((Q+1:ℕ):ℤ)*b)
    (hbelow : BelowLevels b (a-2*b) delta 0 kslo) (habove : AboveLevels b (a-2*b) delta 0 kshi) :
    profileMass m L kshi*M (2*m) ≤
      gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ∧
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≤
      (profileMass m L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L)*M (2*m) := by
  have ht := terminal_tail m L (by omega) (by omega) a b delta hb hab ha hd hdu
  dsimp only at ht
  have he := terminal_exact m L Q hm hsize a b delta hb hab ha hd hdu hend
  rw [he] at ht
  have hl := profileExtras_lower m L 0 kshi b (a-2*b) delta (by omega) habove
  have hu := profileExtras_upper m L 0 kslo b (a-2*b) delta (by omega) hbelow
  rw [hlo_len] at hu
  rw [hhi_len] at hl
  have hC : 0 ≤ M (2*m) := (M_pos _).le
  have hlC := mul_le_mul_of_nonneg_right hl hC
  have huC := mul_le_mul_of_nonneg_right hu hC
  have hcapQ : (m:ℚ) ≤ cap := by exact_mod_cast hcap
  have htail := mul_le_mul_of_nonneg_right (show 2*(m:ℚ)+1 ≤ 2*(cap:ℚ)+1 by linarith only [hcapQ])
    (show 0 ≤ (1/2:ℚ)^L*M (2*m) by positivity)
  unfold profileMass
  constructor <;> nlinarith only [ht.1,ht.2,hlC,huC,htail]

abbrev terminal_selected (m L : ℕ) (hL : L ≤ 2*m+1)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (hd : 0 ≤ delta) :
    (∑ j ∈ range L,cutRow a b (a*(2*(m:ℤ))+b*m+delta) (2*m-j))=
      (∑ j ∈ range L,unitRow m (2*m-j))+(∑ j ∈ range L,actualExtra m b (a-2*b) delta j) := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjL := mem_range.mp hj
  exact earlier_row m j (by omega) a b delta hb hab hd

abbrev actual_upper_range (m L : ℕ) (b c delta : ℤ) :
    (∑ j ∈ range L,actualExtra m b c delta j) ≤
      extraMass m b c delta L 0 (2*m+1)*M (2*m) := by
  have hpoint (j q : ℕ) :
      (if m+2*j+q+1 < 2*m-j ∧ ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        DeepPascal.B (2*m-j) (m+2*j+q+1) else 0) ≤
      (if ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        (1/2:ℚ)^j*normalized m j (q+3) else 0)*M (2*m) := by
    by_cases hc : ((q+1:ℕ):ℤ)*b ≤ c*j+delta
    · simp only [hc,and_true,if_true]
      split_ifs
      · exact (extra_coefficient m j q).ge
      · exact mul_nonneg (mul_nonneg (by positivity) (normalized_nonneg _ _ _)) (M_pos _).le
    · simp only [hc,and_false,if_false,zero_mul,le_refl]
  unfold actualExtra extraMass
  simp only [Nat.zero_add]
  rw [sum_mul]
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro j hj
  exact sum_le_sum (fun q hq => hpoint j q)

abbrev actual_partial_lower (m L Q : ℕ) (hsize : 3*L+Q+5 ≤ m) (b c delta : ℤ) :
    extraMass m b c delta L 0 Q*M (2*m) ≤ ∑ j ∈ range L,actualExtra m b c delta j := by
  unfold extraMass actualExtra
  simp only [Nat.zero_add]
  rw [sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  have hjL := mem_range.mp hj
  calc
    _ = ∑ q ∈ range Q, if m+2*j+q+1 < 2*m-j ∧ ((q+1:ℕ):ℤ)*b ≤ c*j+delta then
        DeepPascal.B (2*m-j) (m+2*j+q+1) else 0 := by
      apply sum_congr rfl
      intro q hq
      have hqQ := mem_range.mp hq
      have hc : m+2*j+q+1 < 2*m-j := by omega
      simp only [hc,true_and]
      split_ifs
      · exact extra_coefficient m j q
      · simp only [zero_mul]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro q hq hnot
      split_ifs <;> first | exact B_nonneg _ _ | rfl

abbrev partial_brackets (m L Q : ℕ) (ks : List ℕ) (hm : 150 ≤ m)
    (hsize : 3*L+Q+5 ≤ m) (hlen : ks.length=Q)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b)
    (hbelow : BelowLevels b (a-2*b) delta 0 ks) (habove : AboveLevels b (a-2*b) delta 0 ks) :
    profileMass m L ks*M (2*m) ≤
      gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ∧
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≤
      (profileMass m L ks+extraMass m b (a-2*b) delta L Q (2*m+1-Q)+(2*m+1)*(1/2:ℚ)^L)*M (2*m) := by
  have hC : 0 ≤ M (2*m) := (M_pos _).le
  have hl := profileExtras_lower m L 0 ks b (a-2*b) delta (by omega) habove
  have hu := profileExtras_upper m L 0 ks b (a-2*b) delta (by omega) hbelow
  rw [hlen] at hl hu
  have hex : profileExtras m L 0 ks=extraMass m b (a-2*b) delta L 0 Q := le_antisymm hl hu
  have ht := terminal_tail m L (by omega) (by omega) a b delta hb hab ha hd hdu
  dsimp only at ht
  rw [terminal_selected m L (by omega) a b delta hb hab hd] at ht
  have hbline := terminal_baseline m L (by omega) (by omega)
  have hal := actual_partial_lower m L Q hsize b (a-2*b) delta
  have hau := actual_upper_range m L b (a-2*b) delta
  have hsplit := extraMass_split m L 0 Q (2*m+1-Q) b (a-2*b) delta
  rw [show Q+(2*m+1-Q)=2*m+1 by omega] at hsplit
  simp only [Nat.zero_add] at hsplit
  rw [hsplit] at hau
  unfold profileMass
  rw [hex]
  constructor <;> nlinarith only [ht.1,ht.2,hbline,hal,hau]

abbrev partial_lower (m L Q : ℕ) (ks : List ℕ) (hm : 150 ≤ m)
    (hsize : 3*L+Q+5 ≤ m) (hlen : ks.length=Q)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b) (habove : AboveLevels b (a-2*b) delta 0 ks) :
    profileMass m L ks*M (2*m) ≤
      gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) := by
  have hC : 0 ≤ M (2*m) := (M_pos _).le
  have hl := profileExtras_lower m L 0 ks b (a-2*b) delta (by omega) habove
  rw [hlen] at hl
  have hlC := mul_le_mul_of_nonneg_right hl hC
  have ht := (terminal_tail m L (by omega) (by omega) a b delta hb hab ha hd hdu).1
  rw [terminal_selected m L (by omega) a b delta hb hab hd] at ht
  have hbline := terminal_baseline m L (by omega) (by omega)
  have hal := actual_partial_lower m L Q hsize b (a-2*b) delta
  unfold profileMass
  nlinarith only [ht,hbline,hal,hlC]

end OddCut2

namespace OddBaseline2
open DeepPascal
abbrev last_atom_scaled (m : ℕ) (hm : 3 ≤ m) :
    DeepPascal.B (2*m+1) (m-2)=PascalTaylor2.lastAtom m*M (2*m) := by
  have hC0 := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq (2*m) m)
  push_cast [Nat.cast_sub (by omega : m ≤ 2*m+1)] at hC0
  have hC1 := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq (2*m+1) (m-1))
  push_cast [Nat.cast_sub (by omega : m-1 ≤ 2*m+1)] at hC1
  have hC2 := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq (2*m+1) (m-2))
  push_cast [Nat.cast_sub (by omega : m-2 ≤ 2*m+1)] at hC2
  have hm1 : ((m-1:ℕ):ℚ)=(m:ℚ)-1 := by exact_mod_cast (show ((m-1:ℕ):ℤ)=(m:ℤ)-1 by omega)
  have hm2 : ((m-2:ℕ):ℚ)=(m:ℚ)-2 := by exact_mod_cast (show ((m-2:ℕ):ℤ)=(m:ℤ)-2 by omega)
  rw [show m-1+1=m by omega] at hC1
  rw [show m-2+1=m-1 by omega] at hC2
  have h0 : ((m:ℚ)+1)*DeepPascal.B (2*m+1) m=(2*(m:ℚ)+1)*M (2*m) := by
    unfold M DeepPascal.B
    rw [show 2*m/2=m by omega]
    linear_combination -hC0
  have h1 : ((m:ℚ)+2)*DeepPascal.B (2*m+1) (m-1)=(m:ℚ)*DeepPascal.B (2*m+1) m := by
    unfold DeepPascal.B
    rw [hm1] at hC1
    linear_combination -hC1
  have h2 : ((m:ℚ)+3)*DeepPascal.B (2*m+1) (m-2)=((m:ℚ)-1)*DeepPascal.B (2*m+1) (m-1) := by
    unfold DeepPascal.B
    rw [hm2] at hC2
    linear_combination -hC2
  have hprod : ((m:ℚ)+1)*(m+2)*(m+3)*DeepPascal.B (2*m+1) (m-2)=
      M (2*m)*(2*(m:ℚ)+1)*m*(m-1) := by
    linear_combination (m:ℚ)*(m-1)*h0+((m:ℚ)+1)*(m-1)*h1+((m:ℚ)+1)*(m+2)*h2
  unfold PascalTaylor2.lastAtom
  field_simp (disch := positivity)
  <;> linear_combination hprod
end OddBaseline2

namespace OddBaseline2
open DeepPascal Finset

abbrev unitRow_upper (m r : ℕ) : unitRow m r ≤ (2:ℚ)^r/2 := by
  have h := row_gap_upper r (5*m-2*r+1) (by omega)
  have hp := P_le_pow r (5*m-2*r+1)
  unfold unitRow
  linarith only [h,hp]

abbrev baseline_brackets (m L : ℕ) (hm : 3 ≤ m) (hsize : 3*L+1 ≤ m) :
    PascalTaylor2.terminalBase m L*M (2*m) ≤ excess m ∧
      excess m ≤ (PascalTaylor2.terminalBase m L+(2*m+1)*(1/2:ℚ)^L)*M (2*m) := by
  have hL : L ≤ 2*m := by omega
  let f := unitRow m
  have he : 2*m+1=(2*m+1-L)+L := by omega
  have hsplit : (∑ r ∈ range (2*m+1),f r)=
      (∑ r ∈ range (2*m+1-L),f r)+(∑ j ∈ range L,f (2*m-j)) := by
    conv_lhs => rw [he,sum_range_add]
    congr 1
    rw [←sum_range_reflect (fun i => f (2*m+1-L+i)) L]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1
    omega
  have hlo : 0 ≤ ∑ r ∈ range (2*m+1-L),f r := by
    apply sum_nonneg
    intro r hr
    have := mem_range.mp hr
    exact row_nonneg m r (by omega)
  have hup : (∑ r ∈ range (2*m+1-L),f r) ≤ (2*m+1)*(1/2:ℚ)^L*M (2*m) := by
    have hsum := sum_le_sum (s := range (2*m+1-L)) (fun r hr => unitRow_upper m r)
    rw [←sum_div,sum_two_pow,show 2*m+1-L=(2*m-L)+1 by omega,pow_succ] at hsum
    have hp := OddCut2.power_tail_upper m L hL
    dsimp [f]
    rw [show 2*m+1-L=2*m-L+1 by omega]
    linarith only [hsum,hp]
  have ht := terminal_baseline m L hm hsize
  unfold excess
  rw [hsplit]
  dsimp [f] at hlo hup ⊢
  constructor <;> linarith only [hlo,hup,ht]

end OddBaseline2

namespace OddCut2
open DeepPascal OddBaseline2 PascalTaylor2 Finset

abbrev gap_below (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hbase : excess m < 0)
    (hextra : extraMass m b (a-2*b) 0 (2*m+1) 0 (2*m+1) ≤ 1)
    (hd : d < a*(2*(m:ℤ))+b*m) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) < 0 := by
  let v := a*(2*(m:ℤ))+b*m
  let F : ℕ×ℕ → Prop := fun p => a*(p.1:ℤ)+b*p.2 ≤ d
  let G : ℕ×ℕ → Prop := fun p => a*(p.1:ℤ)+b*p.2 ≤ v
  let q : ℕ×ℕ := (2*m,m)
  have hq : q ∈ triangle (2*m+1) := by rw [mem_triangle]; dsimp [q] <;> omega
  have hqcost : a*(q.1:ℤ)+b*q.2=v := by dsimp [q,v]
  have hn : ¬F q := by dsimp [F]; rw [hqcost]; exact not_le.mpr hd
  have hs := gap_single (2*m+1) F q hq hn
  have hg := gap_mono (2*m+1) (fun p => F p ∨ p=q) G (by
    intro p hp h
    rcases h with h|rfl
    · dsimp [F] at h
      exact h.trans hd.le
    · exact hqcost.le)
  rw [hs] at hg
  have hC : DeepPascal.B q.1 q.2=M (2*m) := by
    dsimp [q]
    simp only [M,show 2*m/2=m by omega]
  rw [hC] at hg
  have he := gap_decomposition m (by omega) a b 0 hb hab ha (by omega) (by omega)
  have he' : gap (2*m+1) G=excess m+∑ j ∈ range (2*m+1),actualExtra m b (a-2*b) 0 j := by
    simpa only [G,v,add_zero] using he
  have hu := actual_upper_range m (2*m+1) b (a-2*b) 0
  have hx := mul_le_mul_of_nonneg_right hextra (M_pos (2*m)).le
  change gap (2*m+1) F < 0
  linarith only [hg,he',hu,hx,hbase]

abbrev gap_above (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hpos : 0 < terminalBase m 4+lastAtom m)
    (hatom : DeepPascal.B (2*m+1) (m-2)=lastAtom m*M (2*m))
    (hd : a*(2*(m:ℤ))+b*m+(a-2*b) ≤ d) :
    0 < gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) := by
  let c := a-2*b
  let v := a*(2*(m:ℤ))+b*m
  let delta := c-1
  let F : ℕ×ℕ → Prop := fun p => a*(p.1:ℤ)+b*p.2 ≤ v+delta
  let q : ℕ×ℕ := (2*m+1,m-2)
  have hdel : 0 ≤ delta := by dsimp [delta,c]; omega
  have hdu : delta < a-2*b := by dsimp [delta,c]; omega
  have hl := partial_lower m 4 0 [] hm (by omega) (by rfl) a b delta hb hab ha hdel hdu (by trivial)
  simp only [profileMass,profileExtras,add_zero] at hl
  have hq : q ∈ triangle (2*m+1) := by rw [mem_triangle]; dsimp [q] <;> omega
  have hqcost : a*(q.1:ℤ)+b*q.2=v+c := by
    dsimp [q,v,c]
    push_cast [Nat.cast_sub (by omega : 2 ≤ m)]
    <;> ring
  have hn : ¬F q := by dsimp [F]; rw [hqcost]; dsimp [delta]; omega
  have hg := gap_mono (2*m+1) (fun p => F p ∨ p=q)
    (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) (by
      intro p hp h
      rcases h with h|rfl
      · dsimp [F] at h
        have hd' : v+delta ≤ d := by dsimp [v,delta,c]; omega
        exact h.trans hd'
      · rw [hqcost]
        exact hd)
  rw [gap_single (2*m+1) F q hq hn] at hg
  have hp := mul_pos hpos (M_pos (2*m))
  rw [add_mul,←hatom] at hp
  have hpos' : 0 < gap (2*m+1) F+DeepPascal.B q.1 q.2 := by
    dsimp [F,q,v]
    linarith only [hl,hp]
  exact hpos'.trans_le hg

end OddCut2

namespace PascalTaylor2
open PascalLevels2

abbrev zero_offset_mass (m : ℕ) (hm : 1 ≤ m) (b c : ℤ)
    (hc : 0 < c) (hcb : c < b) (L Q : ℕ) : extraMass m b c 0 L 0 Q ≤ 1 := by
  obtain ⟨J,hJ⟩ := exists_level b c 0 hc (by omega) hc hcb 1 (by omega)
  have hJ2 : 2 ≤ J := by
    by_contra h
    have hj : J=1 := by have := hJ.1; omega
    have hu := hJ.2.2
    rw [hj] at hu
    norm_num only [Nat.cast_one,one_mul,mul_one,add_zero] at hu
    omega
  have he := extra_upper_first m hm b c 0 hc (by omega) J L Q hJ hJ2
  have hp := pow_le_pow_of_le_one (a := (1/2:ℚ)) (by norm_num only) (by norm_num only) hJ2
  norm_num only at hp
  linarith only [he,hp]

end PascalTaylor2

namespace OddBaseline2
open DeepPascal PascalTaylor2

abbrev lower_bound (m : ℕ) (hm : 150 ≤ m) :
    (-1216/(m:ℚ))*M (2*m) ≤ excess m := by
  have ht := (baseline_brackets m (m/4) (by omega) (by omega)).1
  have hc := mul_le_mul_of_nonneg_right (terminal_coarse_lower m hm) (M_pos (2*m)).le
  exact hc.trans ht

abbrev upper_bound (m : ℕ) (hm : 150 ≤ m) :
    excess m ≤ (-3/(m:ℚ))*M (2*m) := by
  let L := m/4
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hbr := (baseline_brackets m L (by omega) (by dsimp [L]; omega)).2
  have ht := terminal_upper_scalar m L hm (by dsimp [L]; omega)
  have hs := upperScalar_bound (m:ℚ) (by exact_mod_cast hm)
  have htail := coarse_tail_small m L (by dsimp [L]; omega) (by dsimp [L]; omega)
  have hcoef : 2*(m:ℚ)+1 ≤ 10*(L:ℚ)+10 := by
    have hml : (m:ℚ) ≤ 4*((L:ℚ)+1) := by
      exact_mod_cast (show m ≤ 4*(L+1) by dsimp [L]; omega)
    have hL0 : (0:ℚ) ≤ L := by positivity
    linarith only [hml,hL0]
  have hc := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ (m:ℚ)*(1/2:ℚ)^L by positivity)
  have htail' : (2*(m:ℚ)+1)*(1/2:ℚ)^L ≤ 1/(m:ℚ) := by
    apply (le_div_iff₀ hmp).mpr
    nlinarith only [hc,htail]
  have hscalar : terminalBase m L+(2*(m:ℚ)+1)*(1/2:ℚ)^L ≤ -3/(m:ℚ) := by
    linear_combination ht+hs+htail'
  exact hbr.trans (mul_le_mul_of_nonneg_right hscalar (M_pos (2*m)).le)

abbrev strictly_negative (m : ℕ) (hm : 150 ≤ m) : excess m < 0 := by
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hneg : (-3/(m:ℚ))*M (2*m) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num only) hmp) (M_pos _)
  exact (upper_bound m hm).trans_lt hneg

end OddBaseline2

namespace OddCut2
open DeepPascal OddBaseline2 PascalTaylor2 PascalLevels2 Finset

abbrev actual_single (m J : ℕ) (hJ : J ≤ 2*m) (hcol : m+2*J+1 < 2*m-J)
    (b c delta : ℤ) (hcut : b ≤ c*J+delta) :
    DeepPascal.B (2*m-J) (m+2*J+1) ≤ ∑ j ∈ range (2*m+1),actualExtra m b c delta j := by
  have hjmem : J ∈ range (2*m+1) := by simp only [mem_range, Order.lt_add_one_iff]; omega
  apply le_trans _ (single_le_sum (fun j hj => actual_nonneg _ _ _ _ _) hjmem)
  unfold actualExtra
  have hqmem : 0 ∈ range (2*m+1) := by simp only [mem_range, Order.lt_add_one_iff, lt_add_iff_pos_left, zero_le]
  have h := single_le_sum (f := fun q => if m+2*J+q+1 < 2*m-J ∧ ((q+1:ℕ):ℤ)*b ≤ c*J+delta
    then DeepPascal.B (2*m-J) (m+2*J+q+1) else 0)
    (fun q hq => by split_ifs <;> first | exact B_nonneg _ _ | rfl) hqmem
  simpa only [Nat.add_zero,Nat.zero_add,Nat.cast_one,one_mul,hcol,hcut,and_self,if_true] using h

abbrev balance_size_lower (m J : ℕ) (hm : 150 ≤ m) (b c delta : ℤ)
    (hc : 0 < c) (hd : 0 ≤ delta) (hJtwo : 2 ≤ J)
    (hJ : Level b c delta 1 J)
    (hz : excess m+∑ j ∈ range (2*m+1),actualExtra m b c delta j=0) :
    3*2^J ≤ 4*m := by
  have hC := M_pos (2*m)
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hu := upper_bound m hm
  have ha := actual_upper_range m (2*m+1) b c delta
  have he := PascalTaylor2.extra_upper_first m (by omega) b c delta hc hd J (2*m+1) (2*m+1) hJ hJtwo
  have heC := mul_le_mul_of_nonneg_right he hC.le
  have hscaled : (3/(m:ℚ))*M (2*m) ≤ 4*(1/2:ℚ)^J*M (2*m) := by
    simp only [neg_div] at hu
    linarith only [hu,ha,heC,hz]
  have hscalar := (mul_le_mul_iff_of_pos_right hC).mp hscaled
  have hprod := (div_le_iff₀ hmp).mp hscalar
  have hh := mul_le_mul_of_nonneg_right hprod (show (0:ℚ) ≤ 2^J by positivity)
  have hi : (1/2:ℚ)^J*(2:ℚ)^J=1 := by rw [←mul_pow]; norm_num only [Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat, mul_one, zero_mul, mul_zero, one_pow, pow_zero, neg_zero]
  have hfin : (3:ℚ)*2^J ≤ 4*m := by
    calc
      _ ≤ (4*(1/2:ℚ)^J*m)*2^J := hh
      _ = 4*m*((1/2:ℚ)^J*2^J) := by ring
      _ = _ := by rw [hi,mul_one]
  exact_mod_cast hfin

abbrev balance_size_upper (m J : ℕ) (hm : 150 ≤ m) (b c delta : ℤ)
    (hJ : Level b c delta 1 J)
    (hz : excess m+∑ j ∈ range (2*m+1),actualExtra m b c delta j=0) :
    m ≤ 18*(J+3)^2+2432*2^J := by
  by_cases hsmall : m < 18*(J+3)^2
  · omega
  have hmJ : 18*(J+3)^2 ≤ m := by omega
  have hC := M_pos (2*m)
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hJsmall : 3*J+2 < m := by nlinarith only [hmJ,Nat.zero_le J,sq_nonneg (J:ℤ)]
  have hfirst := PascalTaylor2.first_lower m J hJ.1 hmJ
  have hcoef := mul_le_mul_of_nonneg_right hfirst (show 0 ≤ (1/2:ℚ)^J*M (2*m) by positivity)
  have hcoef' : (1/2:ℚ)*(1/2:ℚ)^J*M (2*m) ≤ DeepPascal.B (2*m-J) (m+2*J+1) := by
    have he := extra_coefficient m J 0
    simp only [Nat.zero_add,Nat.add_zero] at he
    linear_combination hcoef+he
  have hs := actual_single m J (by omega) (by omega) b c delta (by simpa only [Nat.cast_one, one_mul] using hJ.2.2)
  have hl := lower_bound m hm
  have hscaled : ((1/2:ℚ)*(1/2:ℚ)^J)*M (2*m) ≤ (1216/(m:ℚ))*M (2*m) := by
    simp only [neg_div] at hl
    linarith only [hcoef',hs,hl,hz]
  have hscalar := (mul_le_mul_iff_of_pos_right hC).mp hscaled
  have hprod := (le_div_iff₀ hmp).mp hscalar
  have hi : (1/2:ℚ)^J*(2:ℚ)^J=1 := by rw [←mul_pow]; norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, zero_add, one_mul, mul_one, zero_mul, mul_zero, one_pow, pow_one, pow_zero, neg_zero]
  have hh := mul_le_mul_of_nonneg_right hprod (show (0:ℚ) ≤ 2^J by positivity)
  have hfin : (m:ℚ) ≤ 2432*2^J := by
    have he : ((1/2:ℚ)*(1/2:ℚ)^J*m)*2^J=(m:ℚ)/2 := by
      calc
        _ = (m:ℚ)/2*((1/2:ℚ)^J*2^J) := by ring
        _ = _ := by rw [hi,mul_one]
    rw [he] at hh
    linarith only [hh]
  have hf : m ≤ 2432*2^J := by exact_mod_cast hfin
  omega

end OddCut2

namespace PascalLarge2

abbrev large_indices (m J : ℕ) (hJ : 21 ≤ J) (hmin : 3*2^J ≤ 4*m)
    (hmax : m ≤ 18*(J+3)^2+2432*2^J) :
    (3/4:ℚ)*(2:ℚ)^J ≤ m ∧ (m:ℚ) ≤ 2500*(2:ℚ)^J ∧
    16*(10*J+3) ≤ m ∧ 3*(10*J)+2+5 ≤ m ∧ ((10*J:ℕ):ℚ) ≤ (2:ℚ)^J := by
  have hp := large_powers J hJ
  have hJQ : (21:ℚ) ≤ J := by exact_mod_cast hJ
  have hminQ : (3:ℚ)*2^J ≤ 4*m := by exact_mod_cast hmin
  have hmaxQ : (m:ℚ) ≤ 18*((J:ℚ)+3)^2+2432*2^J := by exact_mod_cast hmax
  have hml : (3/4:ℚ)*(2:ℚ)^J ≤ m := by linarith only [hminQ]
  have hmu : (m:ℚ) ≤ 2500*(2:ℚ)^J := by linarith only [hmaxQ,hp.2.1,hp.1]
  have hmt : (16:ℚ)*(10*J+3) ≤ m := by
    nlinarith only [hml,hp.2.1,hJQ,sq_nonneg (J:ℚ)]
  have hmtN : 16*(10*J+3) ≤ m := by exact_mod_cast hmt
  have hLm : ((10*J:ℕ):ℚ) ≤ (2:ℚ)^J := by
    push_cast
    nlinarith only [hp.2.1,hJQ,sq_nonneg (J:ℚ)]
  exact ⟨hml,hmu,hmtN,by omega,hLm⟩

abbrev dyadic_decade (J : ℕ) : (1/2:ℚ)^(10*J)=1/((2:ℚ)^J)^10 := by
  rw [div_pow,one_pow,←pow_mul,Nat.mul_comm J 10]

abbrev dyadic_third (J : ℕ) (hJ : 1 ≤ J) :
    2*(1/2:ℚ)^(3*(J-1))=16/((2:ℚ)^J)^3 := by
  have hM : ((2:ℚ)^J)^3=(2:ℚ)^(3*J) := by rw [←pow_mul,Nat.mul_comm]
  have hi : (1/2:ℚ)^(3*(J-1))*(2:ℚ)^(3*(J-1))=1 := by rw [←mul_pow]; norm_num only [one_pow]
  apply (eq_div_iff (by positivity : ((2:ℚ)^J)^3 ≠ 0)).mpr
  rw [hM,show 3*J=3*(J-1)+3 by omega,pow_add]
  norm_num only
  linear_combination 16*hi

abbrev second_t_bound (J K : ℕ) (hJ : 1 ≤ J) (hK : 2*J-1 ≤ K ∧ K ≤ 2*J+1) :
    2*(1/2:ℚ)^K ≤ 4/((2:ℚ)^J)^2 := by
  have hs := second_shift J K hJ hK
  apply (le_div_iff₀ (by positivity : (0:ℚ) < ((2:ℚ)^J)^2)).mpr
  rcases hs with h|h|h <;> nlinarith only [h]

abbrev trunc_error (M m l : ℚ) (hM : 1000 ≤ M) (hm : 0 < m) (hmhi : m ≤ 2500*M)
    (hl0 : 0 ≤ l) (hl : l ≤ M) :
    m^3*((2*m+10*l+100)/M^10) ≤ 1 := by
  have hM0 : 0 < M := by linarith only [hM]
  have hcoef : 2*m+10*l+100 ≤ 5100*M := by linarith only [hmhi,hl,hM]
  have hprod : m^3*(2*m+10*l+100) ≤ (2500*M)^3*(5100*M) := by gcongr
  have hp : (1000:ℚ)^6 ≤ M^6 := by gcongr
  have hcap : (79687500000000:ℚ)*M^4 ≤ M^6*M^4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num only at hp
    linarith only [hp]
  rw [←mul_div_assoc]
  apply (div_le_one (pow_pos hM0 10)).mpr
  calc
    _ ≤ (2500*M)^3*(5100*M) := hprod
    _ = 79687500000000*M^4 := by ring
    _ ≤ M^6*M^4 := hcap
    _ = M^10 := by ring

end PascalLarge2

namespace PascalLarge2
open PascalTaylor2

abbrev large_root_contradiction (m J K : ℕ) (hJ : 21 ≤ J)
    (hK : 2*J-1 ≤ K ∧ K ≤ 2*J+1)
    (hmin : 3*2^J ≤ 4*m) (hmax : m ≤ 18*(J+3)^2+2432*2^J)
    (herror : |idealMass m J K| ≤ 40000000/(m:ℚ)^3+16/((2:ℚ)^J)^3) : False := by
  have hp := large_powers J hJ
  have hi := large_indices m J hJ hmin hmax
  have hJ1 : 1 ≤ J := by omega
  have hM : (1048576:ℚ) ≤ (2:ℚ)^J := by linarith only [hp.1]
  have hx : (23:ℚ) ≤ (J:ℚ)+3 := by exact_mod_cast (show 23 ≤ J+3 by omega)
  have hab1 := first_averages J hJ1
  have hab2 := averages_bounds (K:ℚ) (by positivity) 2 (by norm_num only [and_self])
  norm_num only [Int.cast_ofNat] at hab2
  have hKQ : (K:ℚ)+4 ≤ 2*((J:ℚ)+3) := by
    have hu : (K:ℚ) ≤ 2*J+1 := by exact_mod_cast hK.2
    linarith only [hu]
  have hA2 : avgA K 2 ≤ 32*((J:ℚ)+3)^2 := by
    calc
      _ ≤ 8*((K:ℚ)+4)^2 := hab2.1.2
      _ ≤ 8*(2*((J:ℚ)+3))^2 := by gcongr
      _ = _ := by ring
  have hB2 : avgB K 2 ≤ 512*((J:ℚ)+3)^4 := by
    calc
      _ ≤ 32*((K:ℚ)+4)^4 := hab2.2.2
      _ ≤ 32*(2*((J:ℚ)+3))^4 := by gcongr
      _ = _ := by ring
  have ht0 : 0 ≤ 2*(1/2:ℚ)^K := by positivity
  have ht := second_t_bound J K hJ1 hK
  have hx4 : ((J:ℚ)+3)^4 ≤ (2:ℚ)^J := by linarith only [hp.2.2.1,sq_nonneg ((J:ℚ)+3)]
  have he : |-idealMass m J K| ≤ 40000000/(m:ℚ)^3+16/((2:ℚ)^J)^3 := by
    simpa only [abs_neg] using herror
  have hz : -132/(m:ℚ)+11466/(m:ℚ)^2+
      (2/(2:ℚ)^J)*(1-avgA J 1/(m:ℚ)+avgB J 1/(m:ℚ)^2)+
      (2*(1/2:ℚ)^K)*(1-avgA K 2/(m:ℚ)+avgB K 2/(m:ℚ)^2)+(-idealMass m J K)=0 := by
    unfold idealMass
    rw [first_potential m J]
    unfold approxPotential
    ring
  have hcoarse := root_coarse (m:ℚ) ((2:ℚ)^J) ((J:ℚ)+3) (avgA J 1) (avgB J 1)
    (avgA K 2) (avgB K 2) (2*(1/2:ℚ)^K) (-idealMass m J K)
    hM hx hp.2.1 hx4 hi.1 hi.2.1 hab1.1.1 hab1.1.2 hab1.2.1 hab1.2.2
    hab2.1.1 hA2 hab2.2.1 hB2 ht0 ht he hz
  have hfine := root_fine (m:ℚ) ((2:ℚ)^J) ((J:ℚ)+3) (avgA J 1) (avgB J 1)
    (avgA K 2) (avgB K 2) (2*(1/2:ℚ)^K) (-idealMass m J K)
    hM hx hp.2.1 hx4 hcoarse.1 hcoarse.2 hab1.1.1 hab1.1.2 hab1.2.1 hab1.2.2
    hab2.1.1 hA2 hab2.2.1 hB2 ht0 ht he hz
  rw [first_moment] at hfine
  have hgrid := root_grid m J K hJ1 hK
  exact (not_lt_of_ge hgrid) (hfine.trans_lt (final_margin J hJ))

end PascalLarge2

namespace OddCut2
open DeepPascal OddBaseline2 PascalTaylor2 PascalLevels2 PascalLarge2 Finset

abbrev large_level (m J K : ℕ) (hm : 150 ≤ m) (hJlarge : 21 ≤ J)
    (hmin : 3*2^J ≤ 4*m) (hmax : m ≤ 18*(J+3)^2+2432*2^J)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b)
    (hJ : Level b (a-2*b) delta 1 J) (hK : Level b (a-2*b) delta 2 K) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  intro hz
  have hi := large_indices m J hJlarge hmin hmax
  have hp := large_powers J hJlarge
  have hKr := second_level b (a-2*b) delta (by omega) hd hdu (by omega) J K hJ hK
  have hJ1 : 1 ≤ J := by omega
  have hK1 : 1 ≤ K := by omega
  have hbl : BelowLevels b (a-2*b) delta 0 [J,K] := by
    refine ⟨⟨hJ.1,?_⟩,⟨⟨hK.1,?_⟩,True.intro⟩⟩
    · simpa only [zero_add,Nat.cast_one,one_mul,Nat.reduceAdd,Nat.cast_ofNat] using hJ.2.1
    · simpa only [zero_add,Nat.cast_one,one_mul,Nat.reduceAdd,Nat.cast_ofNat] using hK.2.1
  have habv : AboveLevels b (a-2*b) delta 0 [J,K] := by
    refine ⟨⟨hJ.1,?_⟩,⟨⟨hK.1,?_⟩,True.intro⟩⟩
    · simpa only [zero_add,Nat.cast_one,one_mul,Nat.reduceAdd,Nat.cast_ofNat] using hJ.2.2
    · simpa only [zero_add,Nat.cast_one,one_mul,Nat.reduceAdd,Nat.cast_ofNat] using hK.2.2
  have hbr := partial_brackets m (10*J) 2 [J,K] hm hi.2.2.2.1 (by rfl)
    a b delta hb hab ha hd hdu hbl habv
  rw [hz] at hbr
  have hC := M_pos (2*m)
  have hlo : profileMass m (10*J) [J,K] ≤ 0 := by
    apply (mul_le_mul_iff_of_pos_right hC).mp
    simpa only [zero_mul] using hbr.1
  have hhi : 0 ≤ profileMass m (10*J) [J,K]+
      extraMass m b (a-2*b) delta (10*J) 2 (2*m+1-2)+(2*m+1)*(1/2:ℚ)^(10*J) := by
    apply (mul_le_mul_iff_of_pos_right hC).mp
    simpa only [zero_mul] using hbr.2
  have hex := extra_upper m (by omega) b (a-2*b) delta (by omega) hd
    J (10*J) 2 (2*m+1-2) hJ (by omega)
  norm_num only [Nat.reduceAdd] at hex
  rw [dyadic_third J hJ1] at hex
  have hm0 : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have htr := trunc_error ((2:ℚ)^J) (m:ℚ) ((10*J:ℕ):ℚ) (by linarith only [hp.1])
    hm0 hi.2.1 (by positivity) hi.2.2.2.2
  have htail : (2*(m:ℚ)+10*((10*J:ℕ):ℚ)+100)*(1/2:ℚ)^(10*J) ≤ 1/(m:ℚ)^3 := by
    apply (le_div_iff₀ (pow_pos hm0 3)).mpr
    rw [dyadic_decade]
    linear_combination htr
  have hx4 : ((J:ℚ)+3)^4 ≤ (2:ℚ)^J := by linarith only [hp.2.2.1,sq_nonneg ((J:ℚ)+3)]
  have hLx : ((10*J:ℕ):ℚ)+4 ≤ 10*((J:ℚ)+3) := by push_cast; linarith
  have herr := profile_error_bound m (10*J) J K ((2:ℚ)^J) ((J:ℚ)+3) hm (by omega)
    hJ1 hK1 (by omega) (by omega) hi.2.2.1 (by linarith only [hp.1]) (by positivity) hp.2.1 hx4 hi.1 hLx
  obtain ⟨herrlo,herrhi⟩ := abs_le.mp herr
  have hslack : (0:ℚ) ≤ 6817760/(m:ℚ)^3 := by positivity
  have h71 : (0:ℚ) ≤ 71*(1/2:ℚ)^(10*J) := by positivity
  have hold0 : (0:ℚ) ≤ (2*(m:ℚ)+1)*(1/2:ℚ)^(10*J) := by positivity
  have htail1 : (2*(m:ℚ)+1)*(1/2:ℚ)^(10*J)+
      (10*((10*J:ℕ):ℚ)+28)*(1/2:ℚ)^(10*J) ≤ 1/(m:ℚ)^3 := by
    linarith only [htail,h71]
  have htail2 : (10*((10*J:ℕ):ℚ)+28)*(1/2:ℚ)^(10*J) ≤ 1/(m:ℚ)^3 := by
    linarith only [htail1,hold0]
  have hMtail : (0:ℚ) ≤ 16/((2:ℚ)^J)^3 := by positivity
  have herror : |idealMass m J K| ≤ 40000000/(m:ℚ)^3+16/((2:ℚ)^J)^3 := by
    apply abs_le.mpr
    constructor
    · linear_combination hhi+herrhi+hex+htail1+hslack
    · linear_combination hlo+herrlo+htail2+hslack+hMtail
  exact large_root_contradiction m J K hJlarge hKr hmin hmax herror

end OddCut2

namespace OddCut2
open DeepPascal PascalTaylor2 PascalDyadic2

abbrev finite_certificate_dyadic (m lo L cap : ℕ) (kslo kshi : List ℕ) (hm : 150 ≤ m)
    (hlo : 150 ≤ lo) (hL : 4 ≤ L)
    (hklo : ∀ k ∈ kslo,1 ≤ k) (hkhi : ∀ k ∈ kshi,1 ≤ k)
    (hsize_lo : 3*L+kslo.length+5 ≤ lo) (hsize_hi : 3*L+kshi.length+5 ≤ lo+1)
    (hcertlo : upperBare lo L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L < 0)
    (hcerthi : 0 < lowerBare (lo+1) L kshi-10*(L:ℚ)*(1/2:ℚ)^L)
    (g : ℚ) (hgl : profileMass m L kshi*M (2*m) ≤ g)
    (hgu : g ≤ (profileMass m L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L)*M (2*m)) : g ≠ 0 := by
  have hlb := (profile_bounds lo L kslo hlo (by omega) hklo hsize_lo).2
  have hub := (profile_bounds (lo+1) L kshi (by omega) (by omega) hkhi hsize_hi).1
  have hclo : profileMass lo L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L < 0 := by
    linarith only [hlb,hcertlo]
  have hchi : 0 < profileMass (lo+1) L kshi := hcerthi.trans_le hub
  by_cases h : m ≤ lo
  · have hmono := profileMass_mono m lo L kslo hm h hL hklo
    have hneg : profileMass m L kslo+(2*(cap:ℚ)+1)*(1/2:ℚ)^L < 0 := by
      linarith only [hmono,hclo]
    exact ne_of_lt (hgu.trans_lt (mul_neg_of_neg_of_pos hneg (M_pos _)))
  · have hmono := profileMass_mono (lo+1) m L kshi (by omega) (by omega) hL hkhi
    have hpos : 0 < profileMass m L kshi := hchi.trans_le hmono
    exact ne_of_gt ((mul_pos hpos (M_pos _)).trans_le hgl)

abbrev profile_positive_dyadic (m lo L : ℕ) (ks : List ℕ) (hlo : 150 ≤ lo)
    (hlom : lo ≤ m) (hL : 4 ≤ L) (hk : ∀ k ∈ ks,1 ≤ k)
    (hsize : 3*L+ks.length+5 ≤ lo)
    (hc : 0 < lowerBare lo L ks-10*(L:ℚ)*(1/2:ℚ)^L) : 0 < profileMass m L ks := by
  have hp := (profile_bounds lo L ks hlo (by omega) hk hsize).1
  have hm := profileMass_mono lo m L ks hlo hlom hL hk
  exact (hc.trans_le hp).trans_le hm


end OddCut2

namespace PascalFinite2
open PascalTaylor2 PascalDyadic2 DeepPascal PascalLevels2 OddCut2 Finset

structure Cell where
  J : ℕ
  lo : ℕ
  lowerLevels : List ℕ
  upperLevels : List ℕ

abbrev Cell.L (c : Cell) : ℕ := 3*c.J+25
abbrev Cell.cap (c : Cell) : ℕ := 18*(c.J+3)^2+2432*2^c.J

abbrev Cell.Certified (c : Cell) : Prop :=
  upperBare c.lo c.L c.lowerLevels+(2*(c.cap:ℚ)+1)*(1/2:ℚ)^c.L<0 ∧
    0<lowerBare (c.lo+1) c.L c.upperLevels-10*(c.L:ℚ)*(1/2:ℚ)^c.L

abbrev Cell.Ready (c : Cell) (J : ℕ) : Prop :=
  c.J=J ∧ 150 ≤ c.lo ∧ 4 ≤ c.L ∧
    3*c.L+c.lowerLevels.length+5 ≤ max 150 ((3*2^J+3)/4) ∧
    c.upperLevels.length=c.lowerLevels.length ∧
    3*c.L+c.lowerLevels.length+5 ≤ c.lo ∧
    3*c.L+c.upperLevels.length+5 ≤ c.lo+1

abbrev small_positive : 0<lowerBare 150 40 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39]-10*40*(1/2:ℚ)^40 := by decide +kernel

private def cells : List Cell := [
  ⟨2,182,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30],[2,3,4,5,6,7,9,10,11,12,13,15,16,17,18,19,21,22,23,24,25,27,28,29,30,31,33,34,35]⟩,
  ⟨2,183,[2,3,4,5,6,8,9,10,11,12,13,15,16,17,18,19,20,22,23,24,25,26,27,29,30,31,32,33,34],[2,3,4,5,6,8,9,10,11,13,14,15,16,18,19,20,21,23,24,25,26,28,29,30,31,33,34,35,36]⟩,
  ⟨2,183,[2,3,4,5,7,8,9,10,11,13,14,15,16,17,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35],[2,3,4,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,36,37,39]⟩,
  ⟨2,185,[2,3,4,6,7,8,9,11,12,13,14,16,17,18,19,21,22,23,24,26,27,28,29,31,32,33,34,36,37],[2,3,4,6,7,9,10,12,13,15,16,18,19,21,22,24,25,27,28,30,31,33,34,36,37,39,40,42,43]⟩,
  ⟨2,193,[2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39],[2,3,5,6,7,9,10,12,13,15,16,18,19,21,22,24,25,27,28,30,31,33,34,36,37,39,40,42,43]⟩,
  ⟨2,194,[2,3,5,6,8,9,10,12,13,15,16,17,19,20,22,23,24,26,27,29,30,31,33,34,36,37,38,40,41],[2,3,5,6,8,10,11,13,15,16,18,20,21,23,25,26,28,30,31,33,35,36,38,40,41,43,45,46,48]⟩,
  ⟨2,194,[2,3,5,7,8,10,11,13,14,16,17,19,20,22,23,25,26,28,29,31,32,34,35,37,38,40,41,43,44],[2,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57]⟩,
  ⟨2,226,[2,4,5,7,8,10,11,13,14,16,17,19,20,22,23,25,26,28,29,31,32,34,35,37,38,40,41,43,44],[2,4,5,7,8,10,12,13,15,17,18,20,22,23,25,27,28,30,32,33,35,37,38,40,42,43,45,47,48]⟩,
  ⟨2,227,[2,4,5,7,9,10,12,13,15,17,18,20,21,23,25,26,28,29,31,33,34,36,37,39,41,42,44,45,47],[2,4,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57]⟩,
  ⟨2,232,[2,4,6,7,9,11,12,14,16,17,19,21,22,24,26,27,29,31,32,34,36,37,39,41,42,44,46,47,49],[2,4,6,9,11,13,16,18,20,23,25,27,30,32,34,37,39,41,44,46,48,51,53,55,58,60,62,65,67]⟩,
  ⟨2,234,[2,4,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59],[2,4,7,9,12,14,17,19,22,24,27,29,32,34,37,39,42,44,47,49,52,54,57,59,62,64,67,69,72]⟩,
  ⟨2,253,[2,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59],[2,5,7,10,13,15,18,21,23,26,29,31,34,37,39,42,45,47,50,53,55,58,61,63,66,69,71,74,77]⟩,
  ⟨2,254,[2,5,8,10,13,15,18,20,23,25,28,30,33,35,38,40,43,45,48,50,53,55,58,60,63,65,68,70,73],[2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47,50,53,56,59,62,65,68,71,74,77,80,83,86]⟩,
  ⟨3,481,[3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33],[3,5,7,9,11,14,16,18,20,23,25,27,29,32,34,36]⟩,
  ⟨3,482,[3,5,7,9,12,14,16,18,20,23,25,27,29,31,34,36],[3,5,7,9,12,14,16,19,21,23,26,28,30,33,35,37]⟩,
  ⟨3,482,[3,5,7,10,12,14,16,19,21,23,25,28,30,32,34,37],[3,5,7,10,12,15,17,20,22,25,27,30,32,35,37,40]⟩,
  ⟨3,488,[3,5,8,10,12,15,17,19,22,24,26,29,31,33,36,38],[3,5,8,10,13,16,18,21,24,26,29,32,34,37,40,42]⟩,
  ⟨3,489,[3,5,8,11,13,16,18,21,23,26,28,31,33,36,38,41],[3,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47]⟩,
  ⟨3,530,[3,6,8,11,13,16,18,21,23,26,28,31,33,36,38,41],[3,6,8,11,14,17,20,23,26,29,32,35,38,41,44,47]⟩,
  ⟨3,533,[3,6,9,11,14,17,19,22,25,27,30,33,35,38,41,43],[3,6,9,13,16,19,23,26,29,33,36,39,43,46,49,53]⟩,
  ⟨3,534,[3,6,10,13,16,19,22,25,28,31,34,37,40,43,46,49],[3,6,10,13,17,20,24,27,31,34,38,41,45,48,52,55]⟩,
  ⟨3,556,[3,7,10,13,16,19,22,25,28,31,34,37,40,43,46,49],[3,7,11,15,19,23,27,31,35,39,43,47,51,55,59,63]⟩,
  ⟨4,1058,[4,7,10,13,16,19,22,25,28,31,34],[4,7,10,13,17,20,23,27,30,33,37]⟩,
  ⟨4,1059,[4,7,10,14,17,20,23,27,30,33,36],[4,7,10,14,17,21,24,28,31,35,38]⟩,
  ⟨4,1062,[4,7,11,14,17,21,24,27,31,34,37],[4,7,11,14,18,22,25,29,33,36,40]⟩,
  ⟨4,1063,[4,7,11,15,18,22,25,29,32,36,39],[4,7,11,15,19,23,27,31,35,39,43]⟩,
  ⟨4,1110,[4,8,11,15,18,22,25,29,32,36,39],[4,8,11,15,19,23,27,31,35,39,43]⟩,
  ⟨4,1112,[4,8,12,15,19,23,26,30,34,37,41],[4,8,12,17,21,25,30,34,38,43,47]⟩,
  ⟨4,1113,[4,8,13,17,21,25,29,33,37,41,45],[4,8,13,17,22,26,31,35,40,44,49]⟩,
  ⟨4,1136,[4,9,13,17,21,25,29,33,37,41,45],[4,9,13,18,23,27,32,37,41,46,51]⟩,
  ⟨4,1137,[4,9,14,18,23,27,32,36,41,45,50],[4,9,14,19,24,29,34,39,44,49,54]⟩,
  ⟨5,2178,[5,9,13,17,21,25,29,33,37],[5,9,13,18,22,27,31,36,40]⟩,
  ⟨5,2180,[5,9,14,18,22,27,31,35,40],[5,9,14,19,24,29,34,39,44]⟩,
  ⟨5,2233,[5,10,14,19,23,28,32,37,41],[5,10,14,19,24,29,34,39,44]⟩,
  ⟨5,2234,[5,10,15,19,24,29,33,38,43],[5,10,15,21,26,31,37,42,47]⟩,
  ⟨5,2234,[5,10,16,21,26,31,36,41,46],[5,10,16,21,27,32,38,43,49]⟩,
  ⟨5,2260,[5,11,16,21,26,31,36,41,46],[5,11,17,23,29,35,41,47,53]⟩,
  ⟨6,4368,[6,11,16,21,26,31,36,41],[6,11,16,22,27,33,38,44]⟩,
  ⟨6,4369,[6,11,17,22,27,33,38,43],[6,11,17,23,29,35,41,47]⟩,
  ⟨6,4426,[6,12,17,23,28,34,39,45],[6,12,17,23,29,35,41,47]⟩,
  ⟨6,4426,[6,12,18,23,29,35,40,46],[6,12,18,25,31,37,44,50]⟩,
  ⟨6,4427,[6,12,19,25,31,37,43,49],[6,12,19,25,32,38,45,51]⟩,
  ⟨6,4455,[6,13,19,25,31,37,43,49],[6,13,20,27,34,41,48,55]⟩,
  ⟨7,8685,[7,13,19,25,31,37,43],[7,13,19,26,32,39,45]⟩,
  ⟨7,8686,[7,13,20,26,32,39,45],[7,13,20,27,34,41,48]⟩,
  ⟨7,8745,[7,14,20,27,33,40,46],[7,14,20,27,34,41,48]⟩,
  ⟨7,8746,[7,14,21,27,34,41,47],[7,14,21,29,36,43,51]⟩,
  ⟨7,8746,[7,14,22,29,36,43,50],[7,14,22,29,37,44,52]⟩,
  ⟨7,8775,[7,15,22,29,36,43,50],[7,15,22,30,38,45,53]⟩,
  ⟨7,8776,[7,15,23,30,38,45,53],[7,15,23,31,39,47,55]⟩,
  ⟨8,17241,[8,15,22,29,36,43],[8,15,22,30,37,45]⟩,
  ⟨8,17242,[8,15,23,30,37,45],[8,15,23,31,39,47]⟩,
  ⟨8,17303,[8,16,23,31,38,46],[8,16,25,33,42,50]⟩,
  ⟨8,17334,[8,17,25,33,41,49],[8,17,26,35,44,53]⟩,
  ⟨9,34259,[9,17,25,33,41,49],[9,17,26,35,44,53]⟩,
  ⟨9,34322,[9,18,26,35,43,52],[9,18,28,37,47,56]⟩,
  ⟨9,34354,[9,19,28,37,46,55],[9,19,29,39,49,59]⟩,
  ⟨10,68186,[10,19,28,37,46],[10,19,29,39,49]⟩,
  ⟨10,68250,[10,20,29,39,48],[10,20,29,39,49]⟩,
  ⟨10,68251,[10,20,30,39,49],[10,20,30,41,51]⟩,
  ⟨10,68251,[10,20,31,41,51],[10,20,31,41,52]⟩,
  ⟨10,68283,[10,21,31,41,51],[10,21,32,43,54]⟩,
  ⟨11,135918,[11,21,31,41,51],[11,21,32,43,54]⟩,
  ⟨11,135983,[11,22,32,43,53],[11,22,34,45,57]⟩,
  ⟨11,136016,[11,23,34,45,56],[11,23,35,47,59]⟩,
  ⟨12,271247,[12,23,34,45,56],[12,23,35,47,59]⟩,
  ⟨12,271313,[12,24,35,47,58],[12,24,37,49,62]⟩,
  ⟨12,271345,[12,25,37,49,61],[12,25,38,51,64]⟩,
  ⟨13,541757,[13,25,37,49,61],[13,25,38,51,64]⟩,
  ⟨13,541823,[13,26,38,51,63],[13,26,40,53,67]⟩,
  ⟨13,541855,[13,27,40,53,66],[13,27,41,55,69]⟩,
  ⟨14,1082615,[14,27,40,53,66],[14,27,41,55,69]⟩,
  ⟨14,1082681,[14,28,41,55,68],[14,28,43,57,72]⟩,
  ⟨14,1082714,[14,29,43,57,71],[14,29,44,59,74]⟩,
  ⟨15,2164158,[15,29,43,57],[15,29,44,59]⟩,
  ⟨15,2164224,[15,30,44,59],[15,30,46,61]⟩,
  ⟨15,2164257,[15,31,46,61],[15,31,47,63]⟩,
  ⟨16,4327057,[16,31,46,61],[16,31,47,63]⟩,
  ⟨16,4327123,[16,32,47,63],[16,32,49,65]⟩,
  ⟨16,4327156,[16,33,49,65],[16,33,50,67]⟩,
  ⟨17,8652656,[17,33,49,65],[17,33,50,67]⟩,
  ⟨17,8652722,[17,34,50,67],[17,34,52,69]⟩,
  ⟨17,8652755,[17,35,52,69],[17,35,53,71]⟩,
  ⟨18,17303645,[18,35,52,69],[18,35,53,71]⟩,
  ⟨18,17303711,[18,36,53,71],[18,36,55,73]⟩,
  ⟨18,17303743,[18,37,55,73],[18,37,56,75]⟩,
  ⟨19,34605397,[19,37,55,73],[19,37,56,75]⟩,
  ⟨19,34605463,[19,38,56,75],[19,38,58,77]⟩,
  ⟨19,34605496,[19,39,58,77],[19,39,59,79]⟩,
  ⟨20,69208666,[20,39,58,77],[20,39,59,79]⟩,
  ⟨20,69208732,[20,40,59,79],[20,40,61,81]⟩,
  ⟨20,69208765,[20,41,61,81],[20,41,62,83]⟩
]

private abbrev Ineq := ℤ × ℤ × ℤ × Bool

private def Holds (b c delta : ℤ) (e : Ineq) : Prop :=
  if e.2.2.2 then e.1*b+e.2.1*delta < e.2.2.1*c else e.1*b+e.2.1*delta ≤ e.2.2.1*c

private def pairOk (e1 e2 : Ineq) (A B C : ℤ) (ts : Bool) : Bool :=
  let (a1,b1,c1,s1) := e1
  let (a2,b2,c2,s2) := e2
  let det := a1*b2-a2*b1
  if det == 0 then false else
  let l1 := A*b2-B*a2
  let l2 := a1*B-b1*A
  let (det,l1,l2) := if det < 0 then (-det,-l1,-l2) else (det,l1,l2)
  decide (0 ≤ l1 ∧ 0 ≤ l2 ∧ (0 < l1 ∨ 0 < l2)) &&
    let lhs := l1*c1+l2*c2
    let rhs := det*C
    decide (lhs < rhs) || (decide (lhs = rhs) && (!ts || (decide (0 < l1) && s1) || (decide (0 < l2) && s2)))

private theorem pairOk_sound (b c delta : ℤ) (hc : 0 < c) (e1 e2 : Ineq)
    (h1 : Holds b c delta e1) (h2 : Holds b c delta e2)
    (A B C : ℤ) (ts : Bool) (hok : pairOk e1 e2 A B C ts = true) :
    Holds b c delta (A,B,C,ts) := by
  rcases e1 with ⟨a1,b1,c1,s1⟩
  rcases e2 with ⟨a2,b2,c2,s2⟩
  unfold pairOk at hok
  dsimp only at hok
  split at hok
  · simp at hok
  next hdet0 =>
  have hdetne : a1*b2-a2*b1 ≠ 0 := by simpa using hdet0
  have h1le : a1*b+b1*delta ≤ c1*c := by
    unfold Holds at h1; cases s1 <;> simp at h1 <;> omega
  have h2le : a2*b+b2*delta ≤ c2*c := by
    unfold Holds at h2; cases s2 <;> simp at h2 <;> omega
  have h1lt : s1 = true → a1*b+b1*delta < c1*c := by
    intro hs; unfold Holds at h1; simpa [hs] using h1
  have h2lt : s2 = true → a2*b+b2*delta < c2*c := by
    intro hs; unfold Holds at h2; simpa [hs] using h2
  have hstep : ∀ (det l1 l2 : ℤ), 0 < det → 0 ≤ l1 → 0 ≤ l2 →
      l1*a1+l2*a2 = det*A → l1*b1+l2*b2 = det*B →
      (l1*c1+l2*c2 < det*C ∨ (l1*c1+l2*c2 = det*C ∧ (ts = false ∨ (0 < l1 ∧ s1 = true) ∨ (0 < l2 ∧ s2 = true)))) →
      Holds b c delta (A,B,C,ts) := by
    intro det l1 l2 hdp hl1 hl2 ha hb hcond
    have hid : det*(A*b+B*delta) = l1*(a1*b+b1*delta)+l2*(a2*b+b2*delta) := by
      linear_combination -(b*ha+delta*hb)
    have hmul1 : l1*(a1*b+b1*delta) ≤ l1*(c1*c) := mul_le_mul_of_nonneg_left h1le hl1
    have hmul2 : l2*(a2*b+b2*delta) ≤ l2*(c2*c) := mul_le_mul_of_nonneg_left h2le hl2
    unfold Holds; dsimp only
    rcases hcond with hlt | ⟨heq, hstr⟩
    · have hsc : (l1*c1+l2*c2)*c < (det*C)*c := mul_lt_mul_of_pos_right hlt hc
      have hmain : det*(A*b+B*delta) < det*(C*c) := by nlinarith
      cases ts <;> simp <;> nlinarith
    · cases ts
      · simp
        have hmain : det*(A*b+B*delta) ≤ det*(C*c) := by nlinarith
        nlinarith
      · simp
        rcases hstr with h | ⟨hl1p, hs1⟩ | ⟨hl2p, hs2⟩
        · cases h
        · have hlt1 : l1*(a1*b+b1*delta) < l1*(c1*c) := mul_lt_mul_of_pos_left (h1lt hs1) hl1p
          have hmain : det*(A*b+B*delta) < det*(C*c) := by nlinarith
          nlinarith
        · have hlt2 : l2*(a2*b+b2*delta) < l2*(c2*c) := mul_lt_mul_of_pos_left (h2lt hs2) hl2p
          have hmain : det*(A*b+B*delta) < det*(C*c) := by nlinarith
          nlinarith
  split at hok
  next hneg =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    exact hstep (-(a1*b2-a2*b1)) (-(A*b2-B*a2)) (-(a1*B-b1*A)) (by omega) hok.1.1 hok.1.2.1 (by ring) (by ring)
      (hok.2.imp id fun ⟨he, hs⟩ => ⟨he, by rcases hs with (h|h)|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩)
  next hnn =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
    exact hstep (a1*b2-a2*b1) (A*b2-B*a2) (a1*B-b1*A) (by omega) hok.1.1 hok.1.2.1 (by ring) (by ring)
      (hok.2.imp id fun ⟨he, hs⟩ => ⟨he, by rcases hs with (h|h)|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩)

private def farkasOk (cs : List Ineq) (A B C : ℤ) (ts : Bool) : Bool :=
  cs.any fun e1 => cs.any fun e2 => pairOk e1 e2 A B C ts

private theorem farkasOk_sound (b c delta : ℤ) (hc : 0 < c) (cs : List Ineq)
    (hcs : ∀ e ∈ cs, Holds b c delta e) (A B C : ℤ) (ts : Bool)
    (hok : farkasOk cs A B C ts = true) : Holds b c delta (A,B,C,ts) := by
  unfold farkasOk at hok
  simp only [List.any_eq_true] at hok
  rcases hok with ⟨e1, he1, e2, he2, hp⟩
  exact pairOk_sound b c delta hc e1 e2 (hcs e1 he1) (hcs e2 he2) A B C ts hp

private def checkBelow (cs : List Ineq) : ℕ → List ℕ → Bool
  | _, [] => true
  | q, k::ks => decide (1 ≤ k) && farkasOk cs (-((q+1:ℕ):ℤ)) 1 (-((k:ℤ)-1)) true && checkBelow cs (q+1) ks

private theorem checkBelow_sound (b c delta : ℤ) (hc : 0 < c) (cs : List Ineq)
    (hcs : ∀ e ∈ cs, Holds b c delta e) :
    ∀ q ks, checkBelow cs q ks = true → BelowLevels b c delta q ks
  | _, [], _ => trivial
  | q, k::ks, h => by
    simp only [checkBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨⟨h.1.1, ?_⟩, checkBelow_sound b c delta hc cs hcs (q+1) ks h.2⟩
    have hh := farkasOk_sound b c delta hc cs hcs (-((q+1:ℕ):ℤ)) 1 (-((k:ℤ)-1)) true h.1.2
    unfold Holds at hh; dsimp only at hh; simp only [↓reduceIte] at hh; linarith

private def checkAbove (cs : List Ineq) : ℕ → List ℕ → Bool
  | _, [] => true
  | q, k::ks => decide (1 ≤ k) && farkasOk cs ((q+1:ℕ):ℤ) (-1) (k:ℤ) false && checkAbove cs (q+1) ks

private theorem checkAbove_sound (b c delta : ℤ) (hc : 0 < c) (cs : List Ineq)
    (hcs : ∀ e ∈ cs, Holds b c delta e) :
    ∀ q ks, checkAbove cs q ks = true → AboveLevels b c delta q ks
  | _, [], _ => trivial
  | q, k::ks, h => by
    simp only [checkAbove, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨⟨h.1.1, ?_⟩, checkAbove_sound b c delta hc cs hcs (q+1) ks h.2⟩
    have hh := farkasOk_sound b c delta hc cs hcs ((q+1:ℕ):ℤ) (-1) (k:ℤ) false h.1.2
    unfold Holds at hh; dsimp only at hh; simp only [Bool.false_eq_true, ↓reduceIte] at hh; linarith

private inductive Tree
  | l (idx : ℕ)
  | s (q k : ℕ) (le_t gt_t : Tree)

private def checkLeaf (J : ℕ) (cs : List Ineq) (idx : ℕ) : Bool :=
  match cells[idx]? with
  | none => false
  | some c =>
    decide (c.Ready J) &&
    checkBelow cs 0 c.lowerLevels &&
    checkAbove cs 0 c.upperLevels &&
    farkasOk cs (-((c.lowerLevels.length+1:ℕ):ℤ)) 1 (-((c.L-1:ℕ):ℤ)) true

private def checkTree (J : ℕ) (cs : List Ineq) : Tree → Bool
  | .l idx => checkLeaf J cs idx
  | .s q k lt gt =>
    checkTree J (((q:ℤ),-1,(k:ℤ),false)::cs) lt &&
    checkTree J ((-((q:ℤ)),1,-(k:ℤ),true)::cs) gt

private def trees : List Tree := [
  (.s 2 3 (.s 3 4 (.s 4 5 (.s 5 6 (.s 6 7 (.l 0) (.l 1)) (.l 2)) (.l 3)) (.s 4 6 (.s 5 7 (.l 4) (.l 5)) (.l 6))) (.s 2 4 (.s 3 5 (.s 5 8 (.l 7) (.l 8)) (.s 3 6 (.l 9) (.l 10))) (.s 3 7 (.l 11) (.l 12)))),
  (.s 2 5 (.s 3 7 (.s 4 9 (.s 5 11 (.l 13) (.l 14)) (.l 15)) (.s 4 10 (.l 16) (.l 17))) (.s 2 6 (.s 3 8 (.l 18) (.s 3 9 (.l 19) (.l 20))) (.l 21))),
  (.s 2 7 (.s 3 10 (.s 4 13 (.l 22) (.l 23)) (.s 4 14 (.l 24) (.l 25))) (.s 2 8 (.s 3 11 (.l 26) (.s 3 12 (.l 27) (.l 28))) (.s 3 13 (.l 29) (.l 30)))),
  (.s 2 9 (.s 3 13 (.l 31) (.l 32)) (.s 2 10 (.s 3 14 (.l 33) (.s 3 15 (.l 34) (.l 35))) (.l 36))),
  (.s 2 11 (.s 3 16 (.l 37) (.l 38)) (.s 2 12 (.s 3 17 (.l 39) (.s 3 18 (.l 40) (.l 41))) (.l 42))),
  (.s 2 13 (.s 3 19 (.l 43) (.l 44)) (.s 2 14 (.s 3 20 (.l 45) (.s 3 21 (.l 46) (.l 47))) (.s 3 22 (.l 48) (.l 49)))),
  (.s 2 15 (.s 3 22 (.l 50) (.l 51)) (.s 2 16 (.l 52) (.l 53))),
  (.s 2 17 (.l 54) (.s 2 18 (.l 55) (.l 56))),
  (.s 2 19 (.l 57) (.s 2 20 (.s 3 29 (.l 58) (.s 3 30 (.l 59) (.l 60))) (.l 61))),
  (.s 2 21 (.l 62) (.s 2 22 (.l 63) (.l 64))),
  (.s 2 23 (.l 65) (.s 2 24 (.l 66) (.l 67))),
  (.s 2 25 (.l 68) (.s 2 26 (.l 69) (.l 70))),
  (.s 2 27 (.l 71) (.s 2 28 (.l 72) (.l 73))),
  (.s 2 29 (.l 74) (.s 2 30 (.l 75) (.l 76))),
  (.s 2 31 (.l 77) (.s 2 32 (.l 78) (.l 79))),
  (.s 2 33 (.l 80) (.s 2 34 (.l 81) (.l 82))),
  (.s 2 35 (.l 83) (.s 2 36 (.l 84) (.l 85))),
  (.s 2 37 (.l 86) (.s 2 38 (.l 87) (.l 88))),
  (.s 2 39 (.l 89) (.s 2 40 (.l 90) (.l 91)))
]

private def initIneqs (J : ℕ) : List Ineq :=
  [(0,-1,0,false),(0,1,1,true),(-1,0,-1,true),(-1,1,-((J:ℤ)-1),true),(1,-1,(J:ℤ),false)]

private theorem cells_len : cells.length = 92 := rfl
private theorem trees_len : trees.length = 19 := rfl

private theorem okCert0 : ∀ i : Fin 23, (cells[4*i.1]'(by rw [cells_len]; omega)).Certified := by
  intro i; fin_cases i <;> decide +kernel

private theorem okCert1 : ∀ i : Fin 23, (cells[4*i.1+1]'(by rw [cells_len]; omega)).Certified := by
  intro i; fin_cases i <;> decide +kernel

private theorem okCert2 : ∀ i : Fin 23, (cells[4*i.1+2]'(by rw [cells_len]; omega)).Certified := by
  intro i; fin_cases i <;> decide +kernel

private theorem okCert3 : ∀ i : Fin 23, (cells[4*i.1+3]'(by rw [cells_len]; omega)).Certified := by
  intro i; fin_cases i <;> decide +kernel

private theorem okCert (idx : ℕ) (hidx : idx < cells.length) : (cells[idx]'hidx).Certified := by
  have hlt : idx < 92 := cells_len ▸ hidx
  have hmod : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
  rcases hmod with h|h|h|h
  · simpa [show 4*(idx/4) = idx by omega] using okCert0 ⟨idx/4, by omega⟩
  · simpa [show 4*(idx/4)+1 = idx by omega] using okCert1 ⟨idx/4, by omega⟩
  · simpa [show 4*(idx/4)+2 = idx by omega] using okCert2 ⟨idx/4, by omega⟩
  · simpa [show 4*(idx/4)+3 = idx by omega] using okCert3 ⟨idx/4, by omega⟩

private theorem okTrees : ∀ i : Fin 19, checkTree (i.1+2) (initIneqs (i.1+2)) (trees[i.1]'(by rw [trees_len]; omega)) = true := by
  intro i; fin_cases i <;> decide +kernel

private theorem exclude_cell (m J : ℕ) (c : Cell) (hm : 150 ≤ m)
    (hmin : 3*2^J ≤ 4*m) (hmax : m ≤ 18*(J+3)^2+2432*2^J)
    (hready : c.Ready J) (hcert : c.Certified)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b)
    (hend : (a-2*b)*((c.L-1:ℕ):ℤ)+delta < ((c.lowerLevels.length+1:ℕ):ℤ)*b)
    (hbl : BelowLevels b (a-2*b) delta 0 c.lowerLevels)
    (habv : AboveLevels b (a-2*b) delta 0 c.upperLevels) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  rcases hready with ⟨hJeq,hlo,hL,hfit,hlen,hslo,hshi⟩
  have hrow : max 150 ((3*2^J+3)/4) ≤ m := max_le hm (by omega)
  have hcap : m ≤ c.cap := by simpa [Cell.cap, hJeq] using hmax
  have hbr := profile_cut_brackets m c.L c.lowerLevels.length c.cap c.lowerLevels c.upperLevels
    hm hcap (hfit.trans hrow) rfl hlen
    a b delta hb hab ha hd hdu hend hbl habv
  exact finite_certificate_dyadic m c.lo c.L c.cap c.lowerLevels c.upperLevels hm
    hlo hL (below_levels_pos _ _ _ _ _ hbl) (above_levels_pos _ _ _ _ _ habv)
    hslo hshi hcert.1 hcert.2 _ hbr.1 hbr.2

private theorem evalTree (m J : ℕ) (hm : 150 ≤ m)
    (hmin : 3*2^J ≤ 4*m) (hmax : m ≤ 18*(J+3)^2+2432*2^J)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b) :
    ∀ (t : Tree) (cs : List Ineq),
      (∀ e ∈ cs, Holds b (a-2*b) delta e) →
      checkTree J cs t = true →
      gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0
  | .l idx, cs, hcs, hok => by
    unfold checkTree checkLeaf at hok
    cases hget : cells[idx]? with
    | none => simp [hget] at hok
    | some c =>
      rw [hget] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hidx : idx < cells.length := (List.getElem?_eq_some_iff.mp hget).1
      have hceq : cells[idx]'hidx = c := (List.getElem?_eq_some_iff.mp hget).2
      have hcert : c.Certified := hceq ▸ okCert idx hidx
      have hc : 0 < a - 2*b := by omega
      have hbl := checkBelow_sound b (a-2*b) delta hc cs hcs 0 c.lowerLevels hok.1.1.2
      have habv := checkAbove_sound b (a-2*b) delta hc cs hcs 0 c.upperLevels hok.1.2
      have hend0 := farkasOk_sound b (a-2*b) delta hc cs hcs (-((c.lowerLevels.length+1:ℕ):ℤ)) 1 (-((c.L-1:ℕ):ℤ)) true hok.2
      have hend : (a-2*b)*((c.L-1:ℕ):ℤ)+delta < ((c.lowerLevels.length+1:ℕ):ℤ)*b := by
        unfold Holds at hend0; dsimp only at hend0; simp only [↓reduceIte] at hend0; linarith
      exact exclude_cell m J c hm hmin hmax hok.1.1.1 hcert a b delta hb hab ha hd hdu hend hbl habv
  | .s q k lt gt, cs, hcs, hok => by
    simp only [checkTree, Bool.and_eq_true] at hok
    rcases le_or_gt ((q:ℤ)*b) ((a-2*b)*(k:ℤ)+delta) with hle | hgt
    · refine evalTree m J hm hmin hmax a b delta hb hab ha hd hdu lt (((q:ℤ),-1,(k:ℤ),false)::cs) ?_ hok.1
      intro e he; rcases List.mem_cons.mp he with rfl | he
      · unfold Holds; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · exact hcs e he
    · refine evalTree m J hm hmin hmax a b delta hb hab ha hd hdu gt ((-((q:ℤ)),1,-(k:ℤ),true)::cs) ?_ hok.2
      intro e he; rcases List.mem_cons.mp he with rfl | he
      · unfold Holds; dsimp only; simp only [↓reduceIte]; linarith
      · exact hcs e he

abbrev finite_cover (m J : ℕ) (hm : 150 ≤ m) (hJlo : 2 ≤ J) (hJhi : J ≤ 20)
    (hmin : 3*2^J ≤ 4*m) (hmax : m ≤ 18*(J+3)^2+2432*2^J)
    (a b delta : ℤ) (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b) (hJ : Level b (a-2*b) delta 1 J) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) ≠ 0 := by
  have h1lo := hJ.2.1
  have h1hi := hJ.2.2
  norm_num only [Nat.cast_one,one_mul] at h1lo h1hi
  have hinit : ∀ e ∈ initIneqs J, Holds b (a-2*b) delta e := by
    intro e he
    simp only [initIneqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> (unfold Holds; dsimp only; simp; linarith)
  have hok := okTrees ⟨J-2, by omega⟩
  have hJeq : (J - 2) + 2 = J := by omega
  rw [hJeq] at hok
  exact evalTree m J hm hmin hmax a b delta hb hab ha hd hdu (trees[J-2]'(by rw [trees_len]; omega)) (initIneqs J) hinit hok

end PascalFinite2

namespace OddCut2
open DeepPascal OddBaseline2 PascalTaylor2 PascalLevels2 PascalDyadic2 Finset

abbrev first_level_positive (m : ℕ) (hm : 150 ≤ m) (a b delta : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b)
    (hd : 0 ≤ delta) (hdu : delta < a-2*b) (hJ : Level b (a-2*b) delta 1 1) :
    0 < gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta) := by
  have hJu := hJ.2.2
  norm_num only [Nat.cast_one,one_mul,mul_one] at hJu
  have habv : AboveLevels b (a-2*b) delta 0
      [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39] := by
    simp only [AboveLevels]
    repeat' constructor
    all_goals omega
  have hg := partial_lower m 40 20
    [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39]
    hm (by omega) (by rfl) a b delta hb hab ha hd hdu habv
  have hk := above_levels_pos b (a-2*b) delta 0 _ habv
  have hpos := profile_positive_dyadic m 150 40
    [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39]
    (by decide) hm (by decide) hk (by decide) PascalFinite2.small_positive
  exact (mul_pos hpos (M_pos _)).trans_le hg

abbrev no_bisect (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b) :
    gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ d) ≠ 0 := by
  intro hz
  let c := a-2*b
  let v := a*(2*(m:ℤ))+b*m
  have hc : 0 < c := by dsimp [c]; omega
  have hcb : c < b := by dsimp [c]; omega
  have hbase := strictly_negative m hm
  have hextra := zero_offset_mass m (by omega) b c hc hcb (2*m+1) (2*m+1)
  have hpos := four_with_atom_positive m hm
  have hatom := last_atom_scaled m (by omega)
  have hlo : v ≤ d := by
    by_contra h
    have hneg := gap_below m hm a b d hb hab ha hbase hextra (lt_of_not_ge h)
    rw [hz] at hneg
    exact (lt_irrefl (0:ℚ)) hneg
  have hhi : d < v+c := by
    by_contra h
    have hpositive := gap_above m hm a b d hb hab ha hpos hatom (le_of_not_gt h)
    rw [hz] at hpositive
    exact (lt_irrefl (0:ℚ)) hpositive
  let delta := d-v
  have hd : 0 ≤ delta := by dsimp [delta]; omega
  have hdu : delta < a-2*b := by
    change delta < c
    dsimp [delta]
    omega
  have hde : d=v+delta := by dsimp [delta]; ring
  have hz' : gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m+delta)=0 := by
    change gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2 ≤ v+delta)=0
    rw [←hde]
    exact hz
  have hdec := gap_decomposition m (by omega) a b delta hb hab ha hd hdu
  rw [hz'] at hdec
  have hsum : excess m+∑ j ∈ range (2*m+1),actualExtra m b (a-2*b) delta j=0 := hdec.symm
  obtain ⟨J,hJ⟩ := exists_level b (a-2*b) delta (by omega) hd hdu (by omega) 1 (by omega)
  by_cases hJtwo : 2 ≤ J
  · have hmin := balance_size_lower m J hm b (a-2*b) delta (by omega) hd hJtwo hJ hsum
    have hmax := balance_size_upper m J hm b (a-2*b) delta hJ hsum
    by_cases hJsmall : J ≤ 20
    · exact (PascalFinite2.finite_cover m J hm hJtwo hJsmall hmin hmax a b delta hb hab ha hd hdu hJ) hz'
    · obtain ⟨K,hK⟩ := exists_level b (a-2*b) delta (by omega) hd hdu (by omega) 2 (by omega)
      exact (large_level m J K hm (by omega) hmin hmax a b delta hb hab ha hd hdu hJ hK) hz'
  · have hJone : J=1 := by have := hJ.1; omega
    subst J
    have hpositive := first_level_positive m hm a b delta hb hab ha hd hdu hJ
    rw [hz'] at hpositive
    exact (lt_irrefl (0:ℚ)) hpositive

abbrev checked_no_bisect (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ)
    (hb : 0 < b) (hab : 2*b < a) (ha : a < 3*b) :
    (∑ p ∈ (triangle (2*m+1)).filter (fun p => d < a*(p.1:ℤ)+b*p.2),p.1.choose p.2) ≠
      ∑ p ∈ (triangle (2*m+1)).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d),p.1.choose p.2 := by
  intro h
  exact (no_bisect m hm a b d hb hab ha) (balanced_gap (2*m+1) (fun p => a*(p.1:ℤ)+b*p.2) d h)

end OddCut2

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H2_R1.H3 := by
  intro n hn hp a b d ha hb h_a h_b h_d h_neq h_gt h_quad h_z hband
  clear ha h_a h_b h_d h_neq h_gt h_quad h_z
  obtain ⟨m,he⟩ : ∃ m : ℕ,n=2*m+1 := ⟨n/2,by omega⟩
  subst n
  have hm : 150 ≤ m := by omega
  simpa only [DeepPascal.triangle,OMA.S_mse_4815847.entries] using
    OddCut2.checked_no_bisect m hm a b d hb hband.1 hband.2
