import OMAReductions.R_mse_4815847_R1_H2_R2_H2_R1

/-
Credit: @YOHSUKE-TAKAHASHI, reduction PR #60094, for the pivot and the endpoint
comparison strategy. The proof below supplies the remaining odd slope band.
It controls the slope-2 limit with finite geometric moments and explicit
losses in three off-center binomial windows. The opposite endpoint uses
seven terminal rows and row symmetry. All inequalities are uniform in N.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Finset
namespace DeepPascal

def B (r k : ℕ) : ℚ := r.choose k

def M (r : ℕ) : ℚ := B r (r / 2)

set_option maxHeartbeats 300000 in
theorem B_nonneg (r k : ℕ) : 0  ≤  B r k := by unfold B; positivity

set_option maxHeartbeats 300000 in
theorem M_pos (r : ℕ) : 0  <  M r := by
  unfold M B
  exact_mod_cast Nat.choose_pos (Nat.div_le_self r 2)

set_option maxHeartbeats 300000 in
theorem B_le_M (r k : ℕ) : B r k  ≤  M r := by
  unfold M B
  exact_mod_cast Nat.choose_le_middle k r

set_option maxHeartbeats 300000 in
theorem mid_even_odd (q : ℕ) :
    M (2*q+1) * (q+1) = M (2*q) * (2*q+1) := by
  have h := congrArg (fun x : ℕ =>  (x : ℚ)) (Nat.choose_mul_succ_eq (2*q) q)
  unfold M B
  norm_num only [show (2*q+1)/2=q by omega, show (2*q)/2=q by omega]
  push_cast [Nat.cast_sub (by omega : q  ≤  2*q+1)] at h
  push_cast
  push_cast at * <;> nlinarith only [h]

set_option maxHeartbeats 300000 in
theorem mid_odd_even (q : ℕ) : M (2*q+2) = 2*M (2*q+1) := by
  unfold M B
  rw [show (2*q+2)/2=q+1 by omega, show (2*q+1)/2=q by omega]
  rw [Nat.choose_succ_succ]
  have h : (2*q+1).choose (q+1) = (2*q+1).choose q := by
    simpa [show 2*q+1-q=q+1 by omega] using Nat.choose_symm (show q  ≤  2*q+1 by omega)
  rw [h]
  push_cast
  ring

set_option maxHeartbeats 300000 in
theorem central_step (r : ℕ) :
    M (r+1)  ≤  2*M r ∧ 2*(r+1)*M r  ≤  (r+2)*M (r+1) := by
  obtain ⟨q,hq⟩ : ∃ q, r=2*q ∨ r=2*q+1 := by
    refine ⟨r/2, ?_⟩; omega
  rcases hq with rfl|rfl
  · have h := mid_even_odd q
    have hM := (M_pos (2*q)).le
    push_cast at h ⊢
    constructor
    · have hd : (0:ℚ) < q+1 := by positivity
      apply le_of_mul_le_mul_right ?_ hd
      push_cast at * <;> nlinarith only [h,hM]
    · push_cast at * <;> nlinarith only [h]
  · rw [show 2*q+1+1=2*q+2 by omega, mid_odd_even]
    push_cast
    constructor
    · exact le_rfl
    · have hM := (M_pos (2*q+1)).le; push_cast at * <;> nlinarith

set_option maxHeartbeats 300000 in
theorem central_power_lower (r j : ℕ) : M (r+j)  ≤  2^j*M r := by
  induction j with
  | zero =>  simp
  | succ j ih => 
    calc
      M (r+(j+1)) = M ((r+j)+1) := by rfl
      _  ≤  2*M (r+j) := (central_step _).1
      _  ≤  2*(2^j*M r) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 2^(j+1)*M r := by rw [pow_succ]; ring

set_option maxHeartbeats 300000 in
theorem central_power_upper (r j : ℕ) :
    2^j*(r+1)*M r  ≤  (r+j+1)*M (r+j) := by
  induction j with
  | zero =>  simp
  | succ j ih => 
    have h := (central_step (r+j)).2
    have hi := mul_le_mul_of_nonneg_left ih (show (0:ℚ)  ≤  2 by norm_num)
    push_cast at h hi ⊢
    rw [pow_succ]
    simp only [← Nat.add_assoc] at h hi ⊢
    push_cast at * <;> nlinarith only [h,hi]

set_option maxHeartbeats 300000 in
theorem off_center_even (q s : ℕ) (hs : s  ≤  q) :
    B (2*q) (q+s) * ((q:ℚ)+s+s^2)  ≤  M (2*q) * (q+s) := by
  induction s with
  | zero =>  simp [M,show (2*q)/2=q by omega]
  | succ s ih => 
    have hs' : s  ≤  q := by omega
    have hi := ih hs'
    push_cast at hi ⊢
    have raw :=  congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*q) (q+s))
    push_cast [Nat.cast_sub (by omega : q+s  ≤  2*q)] at raw
    have adjacent : B (2*q) (q+s+1) * ((q:ℚ)+s+1) = B (2*q) (q+s)*((q:ℚ)-s) := by
      unfold B
      linear_combination raw
    have den : 0  <  (q:ℚ)+s+s^2 := by
      have : 1  ≤  q := by omega
      have : (1:ℚ)  ≤  q := by exact_mod_cast this
      positivity
    have hnext : 0  ≤  (q:ℚ)+s+1+(s+1)^2 := by positivity
    have hdiff : 0 ≤ (q:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hs')
    have fac : ((q:ℚ)-s)*(q+s)*(q+s+1+(s+1)^2)  ≤ 
        (q+s+1)^2*(q+s+s^2) := by
      have p : 0  ≤  2*(q:ℚ)*s^3+6*q*s^2+4*q*s+q+2*s^4+6*s^3+5*s^2+s := by positivity
      push_cast at * <;> nlinarith only [p]
    have hprod := mul_le_mul_of_nonneg_right hi (mul_nonneg hdiff hnext)
    have hpoly := mul_le_mul_of_nonneg_left fac (M_pos (2*q)).le
    have hrec := congrArg (fun x : ℚ =>  x*(q+s+s^2)*(q+s+1+(s+1)^2)) adjacent
    have hfin :
        B (2*q) (q+s+1)*(q+s+1+(s+1)^2) * ((q+s+1)*(q+s+s^2))  ≤ 
        (M (2*q)*(q+s+1))*((q+s+1)*(q+s+s^2)) := by
      push_cast at * <;> linear_combination hprod + hpoly + hrec
    have hd : 0  <  ((q:ℚ)+s+1)*(q+s+s^2) := by positivity
    have hh := (mul_le_mul_iff_of_pos_right hd).mp hfin
    convert hh using 1 <;> first | rfl | (push_cast <;> ring)

set_option maxHeartbeats 300000 in
theorem off_center_odd (q s : ℕ) (hs : s  ≤  q) :
    B (2*q+1) (q+1+s) * ((q:ℚ)+1+s+s*(s+1))  ≤ 
      M (2*q+1) * (q+1+s) := by
  induction s with
  | zero => 
    have h : B (2*q+1) (q+1) = M (2*q+1) := by
      unfold M B
      rw [show (2*q+1)/2=q by omega]
      simpa [show 2*q+1-q=q+1 by omega] using Nat.choose_symm (show q  ≤  2*q+1 by omega)
    simp [h]
  | succ s ih => 
    have hs' : s  ≤  q := by omega
    have hi := ih hs'
    push_cast at hi ⊢
    have raw :=  congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*q+1) (q+1+s))
    push_cast [Nat.cast_sub (by omega : q+1+s  ≤  2*q+1)] at raw
    have adjacent : B (2*q+1) (q+1+s+1) * ((q:ℚ)+s+2) = B (2*q+1) (q+1+s)*((q:ℚ)-s) := by
      unfold B
      linear_combination raw
    have den : 0  <  (q:ℚ)+1+s+s*(s+1) := by positivity
    have hnext : 0  ≤  (q:ℚ)+s+2+(s+1)*(s+2) := by positivity
    have hdiff : 0 ≤ (q:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hs')
    have fac : ((q:ℚ)-s)*(q+1+s)*(q+s+2+(s+1)*(s+2))  ≤ 
        (q+s+2)^2*(q+1+s+s*(s+1)) := by
      have p : 0  ≤  ((s:ℚ)+1)*(2*q*s^2+7*q*s+4*q+2*s^3+9*s^2+12*s+4) := by positivity
      push_cast at * <;> nlinarith only [p]
    have hprod := mul_le_mul_of_nonneg_right hi (mul_nonneg hdiff hnext)
    have hpoly := mul_le_mul_of_nonneg_left fac (M_pos (2*q+1)).le
    have hrec := congrArg (fun x : ℚ =>  x*(q+1+s+s*(s+1))*(q+s+2+(s+1)*(s+2))) adjacent
    have hfin :
        B (2*q+1) (q+1+s+1)*(q+s+2+(s+1)*(s+2)) * ((q+s+2)*(q+1+s+s*(s+1)))  ≤ 
        (M (2*q+1)*(q+s+2))*((q+s+2)*(q+1+s+s*(s+1))) := by
      push_cast at * <;> linear_combination hprod + hpoly + hrec
    have hd : 0  <  ((q:ℚ)+s+2)*(q+1+s+s*(s+1)) := by positivity
    have hh := (mul_le_mul_iff_of_pos_right hd).mp hfin
    convert hh using 1 <;> first | rfl | (push_cast <;> ring)



-- Extended binomial prefix: out-of-row terms automatically vanish.
def P (r t : ℕ) : ℚ := ∑ k ∈ range t, B r k

set_option maxHeartbeats 300000 in
theorem P_zero (r : ℕ) : P r 0 = 0 := by simp [P]
set_option maxHeartbeats 300000 in
theorem P_succ (r t : ℕ) : P r (t+1) = P r t + B r t := by
  exact Finset.sum_range_succ _ _

set_option maxHeartbeats 300000 in
theorem P_add (r t s : ℕ) : P r (t+s) = P r t + ∑ i ∈ range s, B r (t+i) := by
  exact Finset.sum_range_add _ _ _

set_option maxHeartbeats 300000 in
theorem P_pascal (r t : ℕ) : P (r+1) (t+1) = P r (t+1) + P r t := by
  induction t with
  | zero =>  simp [P,B]
  | succ t ih => 
    rw [P_succ,ih,P_succ r (t+1),P_succ r t]
    have h : B (r+1) (t+1) = B r t + B r (t+1) := by
      unfold B; rw [Nat.choose_succ_succ]; push_cast; rfl
    rw [h]
    ring

set_option maxHeartbeats 300000 in
theorem P_odd_half (q : ℕ) : P (2*q+1) (q+1) = 2^(2*q) := by
  unfold P B
  have h := congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.sum_range_choose_halfway q)
  push_cast at h
  convert h using 1 <;> norm_num [pow_mul]

set_option maxHeartbeats 300000 in
theorem P_even_half (q : ℕ) : 2*P (2*q) (q+1) = 2^(2*q)+M (2*q) := by
  have h := P_pascal (2*q) q
  rw [P_odd_half] at h
  have hp := P_succ (2*q) q
  have e : B (2*q) q = M (2*q) := by simp [M, show (2*q)/2=q by omega]
  rw [e] at hp
  linarith only [h,hp]

set_option maxHeartbeats 300000 in
theorem P_even_window (q s : ℕ) :
    P (2*q) (q+s+1) - 2^(2*q)/2 =
      M (2*q)/2 + ∑ i ∈ range s, B (2*q) (q+1+i) := by
  have h := P_add (2*q) (q+1) s
  rw [show q+1+s=q+s+1 by omega] at h
  have hh := P_even_half q
  linarith

set_option maxHeartbeats 300000 in
theorem P_odd_window (q s : ℕ) :
    P (2*q+1) (q+s+1) - 2^(2*q+1)/2 =
      ∑ i ∈ range s, B (2*q+1) (q+1+i) := by
  have h := P_add (2*q+1) (q+1) s
  rw [show q+1+s=q+s+1 by omega,P_odd_half] at h
  rw [pow_succ]
  linarith

set_option maxHeartbeats 300000 in
theorem P_window_bound (r t : ℕ) (ht : r/2  ≤  t) :
    P r (t+1)-2^r/2  ≤  ((t:ℚ)+1/2-(r:ℚ)/2)*M r := by
  obtain ⟨q,hq⟩ : ∃ q, r=2*q ∨ r=2*q+1 := by refine ⟨r/2,?_⟩; omega
  rcases hq with rfl|rfl
  · have hq : q  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [P_even_window]
    have hsum : (∑ i ∈ range s, B (2*q) (q+1+i))  ≤  s*M (2*q) := by
      calc _  ≤  ∑ _i ∈ range s, M (2*q) := sum_le_sum (fun i _ =>  B_le_M _ _)
           _ = _ := by simp
    push_cast
    linarith
  · have hq : q  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [P_odd_window]
    have hsum : (∑ i ∈ range s, B (2*q+1) (q+1+i))  ≤  s*M (2*q+1) := by
      calc _  ≤  ∑ _i ∈ range s, M (2*q+1) := sum_le_sum (fun i _ =>  B_le_M _ _)
           _ = _ := by simp
    push_cast
    linarith

-- Finite geometric moment bound, proved by an exact telescoping potential.
def geoTerm (A : ℚ) (j : ℕ) : ℚ :=
  ((5*(j:ℚ)-6)+(5*(j:ℚ)^2-11*j+6)*A)*(1/2)^j

def geoPotential (A : ℚ) (j : ℕ) : ℚ :=
  ((10*(j:ℚ)-2)+(10*(j:ℚ)^2-2*j+20)*A)*(1/2)^j

set_option maxHeartbeats 300000 in
theorem geo_diff (A : ℚ) (j : ℕ) :
    geoPotential A j-geoPotential A (j+1)=geoTerm A j := by
  unfold geoPotential geoTerm
  push_cast
  rw [pow_succ]
  ring

set_option maxHeartbeats 300000 in
theorem geo_sum (A : ℚ) (hA : 0  ≤  A) (l : ℕ) :
    (∑ i ∈ range l, geoTerm A (i+2))  ≤  9/2+14*A := by
  have eq : (∑ i ∈ range l, geoTerm A (i+2)) =
      geoPotential A 2-geoPotential A (l+2) := by
    induction l with
    | zero =>  simp
    | succ l ih => 
      rw [sum_range_succ,ih,← geo_diff]
      ring
  have hp : 0  ≤  geoPotential A (l+2) := by
    unfold geoPotential
    apply mul_nonneg _ (by positivity)
    have hl : (0:ℚ)  ≤  l := by positivity
    have hpoly : 0  ≤  10*((l:ℚ)+2)^2-2*(l+2)+20 := by push_cast at * <;> nlinarith only [hl,sq_nonneg (l:ℚ)]
    have hp := mul_nonneg hpoly hA
    push_cast
    linarith
  have hbase : geoPotential A 2=9/2+14*A := by norm_num [geoPotential] <;> ring
  rw [eq,hbase]
  linarith only [hp]

set_option maxHeartbeats 300000 in
theorem polynomial_exponential (m : ℕ) (hm : 7  ≤  m) :
    (2*m+1)*(m+1)  ≤  2^m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction l with
  | zero =>  norm_num
  | succ l ih =>
    have hi := ih (by omega)
    rw [show 7+(l+1)=7+l+1 by omega,pow_succ]
    push_cast at * <;> nlinarith only [hi,sq_nonneg (l:ℤ)]

set_option maxHeartbeats 300000 in
theorem small_rows_bound (m : ℕ) (hm : 7  ≤  m) :
    (m+1:ℚ)*2^m  ≤  M (2*m) := by
  have h1 := polynomial_exponential m hm
  have h2 := Nat.four_pow_le_two_mul_add_one_mul_central_binom m
  have h1' : ((2*m+1)*(m+1):ℚ)  ≤  2^m := by exact_mod_cast h1
  have h2' : (2:ℚ)^(2*m)  ≤  (2*m+1)*M (2*m) := by
    unfold M B
    rw [show (2*m)/2=m by omega]
    norm_num [pow_mul] at *
    exact_mod_cast h2
  have hp := mul_le_mul_of_nonneg_right h1' (show (0:ℚ)  ≤  2^m by positivity)
  rw [← pow_add] at hp
  have hd : (0:ℚ)  <  2*m+1 := by positivity
  have hscaled : (2*m+1:ℚ)*((m+1)*2^m) ≤ (2*m+1)*M (2*m) := by
    calc (2*m+1:ℚ)*((m+1)*2^m)=((2*m+1)*(m+1))*2^m := by ring
         _ ≤ 2^(2*m) := by simpa only [show m+m=2*m by omega] using hp
         _ ≤ (2*m+1)*M (2*m) := h2'
  exact (mul_le_mul_iff_of_pos_left hd).mp hscaled


set_option maxHeartbeats 300000 in
theorem off_center_even_lower (q s : ℕ) (hs : s  ≤  q) :
    (q+1:ℚ)*(M (2*q)-B (2*q) (q+s))  ≤  s^2*M (2*q) := by
  induction s with
  | zero =>  simp [M,show (2*q)/2=q by omega]
  | succ s ih => 
    have hs' : s  ≤  q := by omega
    have hi := ih hs'
    push_cast at hi ⊢
    have raw :=  congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*q) (q+s))
    push_cast [Nat.cast_sub (by omega : q+s  ≤  2*q)] at raw
    have adjacent : B (2*q) (q+s+1) * ((q:ℚ)+s+1) = B (2*q) (q+s)*((q:ℚ)-s) := by
      unfold B
      linear_combination raw
    have hdiff : 0 ≤ (q:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hs')
    have hp := mul_le_mul_of_nonneg_right hi hdiff
    have hr := congrArg (fun x : ℚ =>  x*(q+1)) adjacent
    have hpoly : 0 ≤ (s:ℚ)*(s+1)*(2*s+1)*M (2*q) := mul_nonneg (by positivity) (M_pos _).le
    have hf : ((q+1:ℚ)*(M (2*q)-B (2*q) (q+s+1)))*((q:ℚ)+s+1)  ≤ 
        ((s+1)^2*M (2*q))*((q:ℚ)+s+1) := by
      push_cast at * <;> linear_combination hp - hr + hpoly
    have hd : 0  <  (q:ℚ)+s+1 := by positivity
    have hh := (mul_le_mul_iff_of_pos_right hd).mp hf
    convert hh using 1 <;> first | rfl | (push_cast <;> ring)

set_option maxHeartbeats 300000 in
theorem off_center_odd_lower (q s : ℕ) (hs : s  ≤  q) :
    (q+1:ℚ)*(M (2*q+1)-B (2*q+1) (q+1+s))  ≤  s*(s+1)*M (2*q+1) := by
  induction s with
  | zero => 
    have h : B (2*q+1) (q+1) = M (2*q+1) := by
      unfold M B
      rw [show (2*q+1)/2=q by omega]
      simpa [show 2*q+1-q=q+1 by omega] using Nat.choose_symm (show q  ≤  2*q+1 by omega)
    simp [h]
  | succ s ih => 
    have hs' : s  ≤  q := by omega
    have hi := ih hs'
    push_cast at hi ⊢
    have raw :=  congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*q+1) (q+1+s))
    push_cast [Nat.cast_sub (by omega : q+1+s  ≤  2*q+1)] at raw
    have adjacent : B (2*q+1) (q+1+s+1) * ((q:ℚ)+s+2) = B (2*q+1) (q+1+s)*((q:ℚ)-s) := by
      unfold B
      linear_combination raw
    have hdiff : 0 ≤ (q:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hs')
    have hp := mul_le_mul_of_nonneg_right hi hdiff
    have hr := congrArg (fun x : ℚ =>  x*(q+1)) adjacent
    have hpoly : 0 ≤ 2*((s:ℚ)+1)^3*M (2*q+1) := mul_nonneg (by positivity) (M_pos _).le
    have hf : ((q+1:ℚ)*(M (2*q+1)-B (2*q+1) (q+1+s+1)))*((q:ℚ)+s+2)  ≤ 
        ((s+1)*(s+2)*M (2*q+1))*((q:ℚ)+s+2) := by
      push_cast at * <;> linear_combination hp - hr + hpoly
    have hd : 0  <  (q:ℚ)+s+2 := by positivity
    have hh := (mul_le_mul_iff_of_pos_right hd).mp hf
    convert hh using 1 <;> first | rfl | (push_cast <;> ring)

set_option maxHeartbeats 300000 in
theorem even_window_lower (q s : ℕ) (hs : s  ≤  q) (D : ℚ) (hD : 0  <  D)
    (hq : D  ≤  q+1) :
    ((s:ℚ)+1/2-(∑ i ∈ range s, ((i:ℚ)+1)^2)/D)*M (2*q)  ≤ 
      P (2*q) (q+s+1)-2^(2*q)/2 := by
  rw [P_even_window]
  have hsum : (∑ i ∈ range s, (1-((i:ℚ)+1)^2/D)*M (2*q))  ≤ 
      ∑ i ∈ range s, B (2*q) (q+1+i) := by
    apply sum_le_sum
    intro i hi
    have his : i+1  ≤  s := by simp only [mem_range] at hi; omega
    have h := off_center_even_lower q (i+1) (by omega)
    have hn := sub_nonneg.mpr (B_le_M (2*q) (q+(i+1)))
    have hmul := mul_le_mul_of_nonneg_right hq hn
    have he : B (2*q) (q+(i+1))=B (2*q) (q+1+i) := by congr 1; omega
    rw [he] at h hmul
    apply (le_of_mul_le_mul_right ?_ hD)
    push_cast at h
    field_simp
    push_cast at * <;> nlinarith only [h,hmul]
  simp only [← sum_mul,sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul] at hsum
  linarith

set_option maxHeartbeats 300000 in
theorem odd_window_lower (q s : ℕ) (hs : s  ≤  q+1) (D : ℚ) (hD : 0  <  D)
    (hq : D  ≤  q+1) :
    ((s:ℚ)-(∑ i ∈ range s, (i:ℚ)*(i+1))/D)*M (2*q+1)  ≤ 
      P (2*q+1) (q+s+1)-2^(2*q+1)/2 := by
  rw [P_odd_window]
  have hsum : (∑ i ∈ range s, (1-(i:ℚ)*(i+1)/D)*M (2*q+1))  ≤ 
      ∑ i ∈ range s, B (2*q+1) (q+1+i) := by
    apply sum_le_sum
    intro i hi
    have his : i  <  s := mem_range.mp hi
    have h := off_center_odd_lower q i (by omega)
    have hn := sub_nonneg.mpr (B_le_M (2*q+1) (q+1+i))
    have hmul := mul_le_mul_of_nonneg_right hq hn
    apply (le_of_mul_le_mul_right ?_ hD)
    field_simp
    push_cast at * <;> nlinarith only [h,hmul]
  simp only [← sum_mul,sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul] at hsum
  push_cast at * <;> nlinarith only [hsum]


set_option maxHeartbeats 300000 in
theorem even_coeff_loss (q s : ℕ) (hs : s  ≤  q) (D : ℚ)
    (hD : (q:ℚ)+s+s^2  ≤  D) :
    B (2*q) (q+s)*D  ≤  (D-s^2)*M (2*q) := by
  have h := off_center_even q s hs
  have hp := mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr (B_le_M (2*q) (q+s)))
  push_cast at * <;> linear_combination h + hp

set_option maxHeartbeats 300000 in
theorem odd_coeff_loss (q s : ℕ) (hs : s  ≤  q) (D : ℚ)
    (hD : (q:ℚ)+1+s+s*(s+1)  ≤  D) :
    B (2*q+1) (q+1+s)*D  ≤  (D-s*(s+1))*M (2*q+1) := by
  have h := off_center_odd q s hs
  have hp := mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr (B_le_M (2*q+1) (q+1+s)))
  push_cast at * <;> linear_combination h + hp

set_option maxHeartbeats 300000 in
theorem even_window_loss (q s : ℕ) (hs : s  ≤  q) (D : ℚ)
    (hD : (q:ℚ)+s+s^2  ≤  D) :
    (P (2*q) (q+s+1)-2^(2*q)/2-((s:ℚ)+1/2)*M (2*q))*D  ≤ 
      -(∑ i ∈ range s, ((i:ℚ)+1)^2)*M (2*q) := by
  rw [P_even_window]
  have hsum : (∑ i ∈ range s, B (2*q) (q+1+i)*D)  ≤ 
      ∑ i ∈ range s, (D-((i:ℚ)+1)^2)*M (2*q) := by
    apply sum_le_sum
    intro i hi
    have hi' : i+1  ≤  s := by simp only [mem_range] at hi; omega
    have hiq : (i:ℚ)+1  ≤  s := by exact_mod_cast hi'
    have hsq := mul_nonneg (sub_nonneg.mpr hiq) (show (0:ℚ)  ≤  s+(i+1) by positivity)
    have hh : (q:ℚ)+(i+1)+(i+1)^2  ≤  D := by push_cast at * <;> nlinarith only [hD,hiq,hsq]
    have h := even_coeff_loss q (i+1) (by omega) D (by simpa using hh)
    have he : q+(i+1)=q+1+i := by omega
    rw [he] at h
    push_cast at h
    exact h
  simp only [← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  push_cast at * <;> nlinarith only [hsum]

set_option maxHeartbeats 300000 in
theorem odd_window_loss (q s : ℕ) (hs : s  ≤  q+1) (D : ℚ)
    (hD : (q:ℚ)+s+((s:ℚ)-1)*s  ≤  D) :
    (P (2*q+1) (q+s+1)-2^(2*q+1)/2-(s:ℚ)*M (2*q+1))*D  ≤ 
      -(∑ i ∈ range s, (i:ℚ)*(i+1))*M (2*q+1) := by
  rw [P_odd_window]
  have hsum : (∑ i ∈ range s, B (2*q+1) (q+1+i)*D)  ≤ 
      ∑ i ∈ range s, (D-(i:ℚ)*(i+1))*M (2*q+1) := by
    apply sum_le_sum
    intro i hi
    have hi' : i+1  ≤  s := by simp only [mem_range] at hi; omega
    have hiq : (i:ℚ)+1  ≤  s := by exact_mod_cast hi'
    have hsq := mul_nonneg (sub_nonneg.mpr hiq) (show (0:ℚ)  ≤  s+i by positivity)
    have hh : (q:ℚ)+1+i+i*(i+1)  ≤  D := by push_cast at * <;> nlinarith only [hD,hiq,hsq]
    exact odd_coeff_loss q i (by omega) D hh
  simp only [← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  push_cast at * <;> nlinarith only [hsum]

set_option maxHeartbeats 300000 in
theorem rational_gap (m : ℚ) (hm : 150  ≤  m) :
    15/(m+1)+6/(m+2)  <  30/(4*(m+19))+112/(8*(m+47))+285/(16*(m+88)) := by
  have h1 : 0  <  m+1 := by linarith
  have h2 : 0  <  m+2 := by linarith
  have h19 : 0  <  m+19 := by linarith
  have h47 : 0  <  m+47 := by linarith
  have h88 : 0  <  m+88 := by linarith
  have hx : 0  ≤  m-150 := by linarith
  let num := 293*(m-150)^4+184345*(m-150)^3+42363555*(m-150)^2+
      4194509015*(m-150)+149786476072
  have hp : 0 < num := by dsimp [num]; positivity
  have he : 30/(4*(m+19))+112/(8*(m+47))+285/(16*(m+88))-(15/(m+1)+6/(m+2))=
      num/(16*(m+1)*(m+2)*(m+19)*(m+47)*(m+88)) := by
    dsimp [num]
    field_simp [ne_of_gt h1,ne_of_gt h2,ne_of_gt h19,ne_of_gt h47,ne_of_gt h88]
    ring
  apply sub_pos.mp
  rw [he]
  exact div_pos hp (by positivity)


set_option maxHeartbeats 300000 in
theorem P_mono (r : ℕ) {t u : ℕ} (htu : t  ≤  u) : P r t  ≤  P r u := by
  unfold P
  exact sum_le_sum_of_subset_of_nonneg (range_mono htu) (fun _ _ _ =>  B_nonneg _ _)

set_option maxHeartbeats 300000 in
theorem P_full (r : ℕ) : P r (r+1)=2^r := by
  unfold P B
  exact_mod_cast Nat.sum_range_choose r

set_option maxHeartbeats 300000 in
theorem P_ge (r t : ℕ) (ht : r  <  t) : P r t=2^r := by
  have he : t=r+1+(t-(r+1)) := by omega
  rw [he,P_add,P_full]
  have hz : (∑ i ∈ range (t-(r+1)), B r (r+1+i))=0 := by
    apply sum_eq_zero
    intro i _
    unfold B
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  rw [hz,add_zero]

set_option maxHeartbeats 300000 in
theorem P_le_pow (r t : ℕ) : P r t  ≤  2^r := by
  rcases le_or_gt t (r+1) with h|h
  · simpa [P_full] using P_mono r h
  · exact (P_ge r t (by omega)).le

set_option maxHeartbeats 300000 in
theorem P_window_nonneg (r t : ℕ) (ht : r/2+1  ≤  t) : 0  ≤  P r t-2^r/2 := by
  obtain ⟨q,hq⟩ : ∃ q, r=2*q ∨ r=2*q+1 := by refine ⟨r/2,?_⟩; omega
  rcases hq with rfl|rfl
  · have hq : q+1  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show q+1+s=q+s+1 by omega,P_even_window]
    exact add_nonneg (div_nonneg (M_pos _).le (by norm_num)) (sum_nonneg (fun _ _ =>  B_nonneg _ _))
  · have hq : q+1  ≤  t := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show q+1+s=q+s+1 by omega,P_odd_window]
    exact sum_nonneg (fun _ _ =>  B_nonneg _ _)

-- Interior entries remove the two boundary ones from each nonzero row.
def rowTotal (r : ℕ) : ℚ := ∑ k ∈ Ioo 0 r, B r k

def rowPrefix (r t : ℕ) : ℚ := ∑ k ∈ (Ioo 0 r).filter (fun k =>  k < t), B r k

def rowGap (r t : ℕ) : ℚ := rowPrefix r t-rowTotal r/2

set_option maxHeartbeats 300000 in
theorem row_total (r : ℕ) (hr : 1  ≤  r) : rowTotal r+2=2^r := by
  have h := P_full r
  rw [P_succ] at h
  unfold P at h
  rw [range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r)] at h
  have he : Ico 1 r=Ioo 0 r := by ext k; simp only [mem_Ico,mem_Ioo]; omega
  rw [he] at h
  simp only [B,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one] at h
  unfold rowTotal B
  linarith only [h]

set_option maxHeartbeats 300000 in
theorem row_prefix (r t : ℕ) (ht0 : 1  ≤  t) (htr : t  ≤  r) :
    rowPrefix r t=P r t-1 := by
  have he : (Ioo 0 r).filter (fun k =>  k < t)=Ico 1 t := by
    ext k; simp only [mem_filter,mem_Ioo,mem_Ico]; omega
  unfold rowPrefix P
  rw [he,range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < t)]
  simp [B]

set_option maxHeartbeats 300000 in
theorem row_gap_eq (r t : ℕ) (ht0 : 1  ≤  t) (htr : t  ≤  r) :
    rowGap r t=P r t-2^r/2 := by
  have h := row_total r (by omega)
  unfold rowGap
  rw [row_prefix r t ht0 htr]
  linarith

set_option maxHeartbeats 300000 in
theorem row_gap_full (r t : ℕ) (hrt : r  <  t) : rowGap r t=rowTotal r/2 := by
  have he : (Ioo 0 r).filter (fun k =>  k < t)=Ioo 0 r := by
    ext k; simp only [mem_filter,mem_Ioo]; omega
  simp only [rowGap,rowPrefix,he]
  unfold rowTotal
  ring

set_option maxHeartbeats 300000 in
theorem row_gap_upper (r t : ℕ) (ht : 1  ≤  t) : rowGap r t  ≤  P r t-2^r/2 := by
  by_cases hr : r=0
  · subst r
    norm_num [rowGap,rowPrefix,rowTotal,P_ge 0 t (by omega),B]
  rcases le_or_gt t r with h|h
  · exact (row_gap_eq r t ht h).le
  · rw [row_gap_full r t h,P_ge r t h]
    have ht := row_total r (by omega)
    linarith

set_option maxHeartbeats 300000 in
theorem row_gap_nonneg (r t : ℕ) (ht : r/2+1  ≤  t) : 0  ≤  rowGap r t := by
  rcases le_or_gt t r with h|h
  · rw [row_gap_eq r t (by omega) h]
    exact P_window_nonneg r t ht
  · rw [row_gap_full r t h]
    exact div_nonneg (sum_nonneg (fun _ _ =>  B_nonneg _ _)) (by norm_num)

set_option maxHeartbeats 300000 in
theorem central_lower_to (m r h : ℕ) (he : r+h=2*m) :
    M (2*m)  ≤  2^h*M r := by simpa [he] using central_power_lower r h

set_option maxHeartbeats 300000 in
theorem central_upper_to (m r h : ℕ) (hmr : m  ≤  r) (he : r+h=2*m) :
    M r  ≤  (1/2)^h*(1+(h:ℚ)/(m+1))*M (2*m) := by
  have hx := central_power_upper r h
  rw [he] at hx
  have hm1 : (0:ℚ) < m+1 := by positivity
  have hr1 : (0:ℚ) < r+1 := by positivity
  have hh : (0:ℚ) ≤ h := by positivity
  have hrm : (m:ℚ) ≤ r := by exact_mod_cast hmr
  have he' : (r:ℚ)+h=2*m := by exact_mod_cast he
  have fac : ((r:ℚ)+h+1) ≤ (r+1)*(1+(h:ℚ)/(m+1)) := by
    apply (le_of_mul_le_mul_right ?_ hm1)
    field_simp
    push_cast at * <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hrm) hh]
  have hp := mul_le_mul_of_nonneg_right fac (M_pos (2*m)).le
  have hfin : 2^h*M r  ≤  (1+(h:ℚ)/(m+1))*M (2*m) := by
    have hz : (2^h*M r)*(r+1)  ≤  ((1+(h:ℚ)/(m+1))*M (2*m))*(r+1) := by
      push_cast at hx
      push_cast at * <;> nlinarith only [hx,hp]
    exact (mul_le_mul_iff_of_pos_right hr1).mp hz
  have hpow : (0:ℚ) < 2^h := by positivity
  apply (le_of_mul_le_mul_left ?_ hpow)
  have heq : (2:ℚ)^h*(1/2)^h=1 := by rw [← mul_pow]; norm_num
  calc 2^h*M r  ≤  (1+(h:ℚ)/(m+1))*M (2*m) := hfin
       _ = 2^h*((1/2)^h*(1+(h:ℚ)/(m+1))*M (2*m)) := by rw [← mul_assoc,← mul_assoc,heq,one_mul]


def highRow (m r : ℕ) : ℚ := rowGap r (5*m-2*r)

set_option maxHeartbeats 300000 in
theorem upper_weight (m i : ℕ) (hi : i < m) :
    ((5*(i:ℚ)+4)/2)*M (2*m-1-i) ≤
      geoTerm (1/(m+1)) (i+2)*M (2*m) := by
  have he : (2*m-1-i)+(i+1)=2*m := by omega
  have hc := central_upper_to m (2*m-1-i) (i+1) (by omega) he
  have hn : 0 ≤ (5*(i:ℚ)+4)/2 := by positivity
  have h := mul_le_mul_of_nonneg_left hc hn
  push_cast at h
  calc ((5*(i:ℚ)+4)/2)*M (2*m-1-i) ≤
        ((5*(i:ℚ)+4)/2)*((1/2)^(i+1)*(1+((i:ℚ)+1)/(m+1))*M (2*m)) := h
       _=geoTerm (1/(m+1)) (i+2)*M (2*m) := by
         unfold geoTerm
         push_cast
         simp only [pow_succ,div_eq_mul_inv]
         ring

set_option maxHeartbeats 300000 in
theorem high_row_base (m i : ℕ) (hm : 150  ≤  m) (hi : i < m) :
    highRow m (2*m-1-i)  ≤  geoTerm (1/(m+1)) (i+2)*M (2*m) := by
  let r := 2*m-1-i
  have he : 5*m-2*r=m+2*i+2 := by dsimp [r] <;> omega
  have hg := row_gap_upper r (5*m-2*r) (by omega)
  rw [he] at hg
  have hw := P_window_bound r (m+2*i+1) (by dsimp [r] <;> omega)
  have hf : P r (m+2*i+2)-2^r/2  ≤  ((5*(i:ℚ)+4)/2)*M r := by
    have hr : (r:ℚ)=2*m-1-i := by
      have hz : (r:ℚ)+i+1=2*m := by
        exact_mod_cast (show r+i+1=2*m by dsimp [r] <;> omega)
      linarith only [hz]
    push_cast at hw
    rw [hr] at hw
    push_cast at * <;> nlinarith only [hw]
  change rowGap r (5*m-2*r) ≤ geoTerm (1/(m+1)) (i+2)*M (2*m)
  rw [he]
  exact hg.trans (hf.trans (upper_weight m i hi))

set_option maxHeartbeats 300000 in
theorem loss_to_bound (X C A w G D S p : ℚ) (hD : 0 < D) (hp : 0 < p) (hS : 0 ≤ S)
    (hs : (X-w*A)*D  ≤  -S*A) (hb : w*A ≤ G*C) (hc : C ≤ p*A) :
    X ≤ (G-S/(p*D))*C := by
  have h1 := mul_le_mul_of_nonneg_right hs hp.le
  have h2 := mul_le_mul_of_nonneg_right hb (mul_nonneg hp.le hD.le)
  have h3 := mul_le_mul_of_nonneg_left hc hS
  have h : X*(p*D) ≤ G*C*(p*D)-S*C := by push_cast at * <;> nlinarith only [h1,h2,h3]
  apply le_of_mul_le_mul_right ?_ (mul_pos hp hD)
  calc X*(p*D) ≤ G*C*(p*D)-S*C := h
       _=(G-S/(p*D))*C*(p*D) := by field_simp <;> ring

set_option maxHeartbeats 300000 in
theorem high_row_save3 (m : ℕ) (hm : 150 ≤ m) :
    highRow m (2*m-2)  ≤ 
      (geoTerm (1/(m+1)) 3-30/(4*(m+19)))*M (2*m) := by
  let q := m-1
  have he : 2*m-2=2*q := by dsimp [q] <;> omega
  have ht : 5*m-2*(2*q)=q+4+1 := by dsimp [q] <;> omega
  have hgap := row_gap_eq (2*q) (5*m-2*(2*q)) (by dsimp [q] <;> omega) (by dsimp [q] <;> omega)
  have hs := even_window_loss q 4 (by dsimp [q] <;> omega) (m+19) (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num <;> linarith)
  have hb := upper_weight m 1 (by omega)
  have hc := central_lower_to m (2*q) 2 (by dsimp [q] <;> omega)
  rw [ht] at hgap
  norm_num [Finset.sum_range_succ] at hs hb hc
  have hD : (0:ℚ) < m+19 := by positivity
  have hresult := loss_to_bound (P (2*q) (q+4+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) (9/2) (geoTerm (1/(m+1)) 3) (m+19) 30 4 hD (by norm_num) (by norm_num)
    (by simpa only [neg_mul] using hs) (by simpa [Nat.sub_sub,he] using hb) hc
  simpa only [highRow,he,ht,hgap] using hresult

set_option maxHeartbeats 300000 in
theorem high_row_save4 (m : ℕ) (hm : 150 ≤ m) :
    highRow m (2*m-3)  ≤ 
      (geoTerm (1/(m+1)) 4-112/(8*(m+47)))*M (2*m) := by
  let q := m-2
  have he : 2*m-3=2*q+1 := by dsimp [q] <;> omega
  have ht : 5*m-2*(2*q+1)=q+7+1 := by dsimp [q] <;> omega
  have hgap := row_gap_eq (2*q+1) (5*m-2*(2*q+1)) (by dsimp [q] <;> omega) (by dsimp [q] <;> omega)
  have hs := odd_window_loss q 7 (by dsimp [q] <;> omega) (m+47) (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num <;> linarith)
  have hb := upper_weight m 2 (by omega)
  have hc := central_lower_to m (2*q+1) 3 (by dsimp [q] <;> omega)
  rw [ht] at hgap
  norm_num [Finset.sum_range_succ] at hs hb hc
  have hD : (0:ℚ) < m+47 := by positivity
  have hresult := loss_to_bound (P (2*q+1) (q+7+1)-2^(2*q+1)/2) (M (2*m))
    (M (2*q+1)) 7 (geoTerm (1/(m+1)) 4) (m+47) 112 8 hD (by norm_num) (by norm_num)
    (by simpa only [neg_mul] using hs) (by simpa [Nat.sub_sub,he] using hb) hc
  simpa only [highRow,he,ht,hgap] using hresult

set_option maxHeartbeats 300000 in
theorem high_row_save5 (m : ℕ) (hm : 150 ≤ m) :
    highRow m (2*m-4)  ≤ 
      (geoTerm (1/(m+1)) 5-285/(16*(m+88)))*M (2*m) := by
  let q := m-2
  have he : 2*m-4=2*q := by dsimp [q] <;> omega
  have ht : 5*m-2*(2*q)=q+9+1 := by dsimp [q] <;> omega
  have hgap := row_gap_eq (2*q) (5*m-2*(2*q)) (by dsimp [q] <;> omega) (by dsimp [q] <;> omega)
  have hs := even_window_loss q 9 (by dsimp [q] <;> omega) (m+88) (by dsimp [q]; push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num <;> linarith)
  have hb := upper_weight m 3 (by omega)
  have hc := central_lower_to m (2*q) 4 (by dsimp [q] <;> omega)
  rw [ht] at hgap
  norm_num [Finset.sum_range_succ] at hs hb hc
  have hD : (0:ℚ) < m+88 := by positivity
  have hresult := loss_to_bound (P (2*q) (q+9+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) (19/2) (geoTerm (1/(m+1)) 5) (m+88) 285 16 hD (by norm_num) (by norm_num)
    (by simpa only [neg_mul] using hs) (by simpa [Nat.sub_sub,he] using hb) hc
  simpa only [highRow,he,ht,hgap] using hresult


set_option maxHeartbeats 300000 in
theorem sum_two_pow (m : ℕ) : (∑ r ∈ range m, (2:ℚ)^r)=2^m-1 := by
  induction m with
  | zero =>  simp
  | succ m ih =>  rw [sum_range_succ,ih,pow_succ]; ring

set_option maxHeartbeats 300000 in
theorem high_early (m : ℕ) (hm : 150 ≤ m) :
    (∑ r ∈ range m, highRow m r)  ≤  M (2*m)/(m+1) := by
  have hsum : (∑ r ∈ range m, highRow m r)  ≤  ∑ r ∈ range m, (2:ℚ)^r/2 := by
    apply sum_le_sum
    intro r hr
    have hrm : r < m := mem_range.mp hr
    have h := row_gap_upper r (5*m-2*r) (by omega)
    have hP := P_le_pow r (5*m-2*r)
    unfold highRow
    linarith only [h,hP]
  rw [← sum_div,sum_two_pow] at hsum
  have hsmall := small_rows_bound m (by omega)
  have hm1 : (0:ℚ) < m+1 := by positivity
  have hpow : (0:ℚ) < 2^m := by positivity
  have h2 : (2:ℚ)^m  ≤  M (2*m)/(m+1) := by
    apply (le_div_iff₀ hm1).mpr
    push_cast at * <;> nlinarith only [hsmall]
  linarith only [hsum,h2,hpow]

set_option maxHeartbeats 300000 in
theorem high_positive_rows (m : ℕ) (hm : 150 ≤ m) :
    (∑ i ∈ range m, highRow m (2*m-1-i))  ≤ 
      (9/2+14/(m+1)-30/(4*(m+19))-112/(8*(m+47))-285/(16*(m+88)))*M (2*m) := by
  let d3 : ℚ := 30/(4*(m+19))
  let d4 : ℚ := 112/(8*(m+47))
  let d5 : ℚ := 285/(16*(m+88))
  have hterm (i : ℕ) (hi : i∈range m) :
      highRow m (2*m-1-i)  ≤ 
        (geoTerm (1/(m+1)) (i+2)-(if i=1 then d3 else 0)-
          (if i=2 then d4 else 0)-(if i=3 then d5 else 0))*M (2*m) := by
    by_cases h1 : i=1
    · subst i
      simpa [d3,d4,d5,Nat.sub_sub] using high_row_save3 m hm
    by_cases h2 : i=2
    · subst i
      simpa [d3,d4,d5,Nat.sub_sub] using high_row_save4 m hm
    by_cases h3 : i=3
    · subst i
      simpa [d3,d4,d5,Nat.sub_sub] using high_row_save5 m hm
    simpa [h1,h2,h3] using high_row_base m i hm (mem_range.mp hi)
  have hsum := sum_le_sum hterm
  simp only [sub_mul,sum_sub_distrib,← sum_mul] at hsum
  have h3 : (∑ i ∈ range m, if i=1 then d3 else 0)=d3 := by simp [show 1 < m by omega]
  have h4 : (∑ i ∈ range m, if i=2 then d4 else 0)=d4 := by simp [show 2 < m by omega]
  have h5 : (∑ i ∈ range m, if i=3 then d5 else 0)=d5 := by simp [show 3 < m by omega]
  rw [h3,h4,h5] at hsum
  have hgeo := geo_sum (1/(m+1)) (by positivity) m
  have hg := mul_le_mul_of_nonneg_right hgeo (M_pos (2*m)).le
  dsimp [d3,d4,d5] at hsum
  simp only [div_eq_mul_inv] at hsum hg ⊢
  linear_combination hsum + hg

set_option maxHeartbeats 300000 in
theorem high_penultimate (m : ℕ) (hm : 150 ≤ m) : highRow m (2*m)=-M (2*m)/2 := by
  have ht : 5*m-2*(2*m)=m := by omega
  have hgap := row_gap_eq (2*m) (5*m-2*(2*m)) (by omega) (by omega)
  rw [ht] at hgap
  have hhalf := P_even_half m
  rw [P_succ] at hhalf
  have he : B (2*m) m=M (2*m) := by simp [M,show (2*m)/2=m by omega]
  rw [he] at hhalf
  unfold highRow
  rw [ht,hgap]
  linarith only [hhalf]

set_option maxHeartbeats 300000 in
theorem last_adjacent (m : ℕ) (hm : 1 ≤ m) :
    (B (2*m+1) (m-1)+B (2*m+1) m)*(m+2)=(4*m+2)*M (2*m) := by
  have h := congrArg (fun x : ℕ =>  (x:ℚ)) (Nat.choose_succ_right_eq (2*m+1) (m-1))
  have he : m-1+1=m := by omega
  rw [he] at h
  push_cast [Nat.cast_sub (by omega : m-1 ≤ 2*m+1)] at h
  have hmcast : ((m-1:ℕ):ℚ)=(m:ℚ)-1 := by
    have h : ((m-1:ℕ):ℚ)+1=m := by exact_mod_cast (Nat.sub_add_cancel hm)
    linarith only [h]
  rw [hmcast] at h
  have hg := mid_even_odd m
  have heM : B (2*m+1) m=M (2*m+1) := by simp [M,show (2*m+1)/2=m by omega]
  change B (2*m+1) m*(m:ℚ)=B (2*m+1) (m-1)*((2*(m:ℚ)+1)-((m:ℚ)-1)) at h
  rw [heM] at h ⊢
  push_cast at * <;> nlinarith only [h,hg]

set_option maxHeartbeats 300000 in
theorem high_last (m : ℕ) (hm : 150 ≤ m) :
    highRow m (2*m+1)+B (2*m+1) (m-2)=-(4-6/(m+2))*M (2*m) := by
  have ht : 5*m-2*(2*m+1)=m-2 := by omega
  have hgap := row_gap_eq (2*m+1) (5*m-2*(2*m+1)) (by omega) (by omega)
  rw [ht] at hgap
  have hhalf := P_odd_half m
  have he0 : m-2+1=m-1 := by omega
  have he1 : m-1+1=m := by omega
  have h0 := P_succ (2*m+1) (m-2)
  have h1 := P_succ (2*m+1) (m-1)
  have h2 := P_succ (2*m+1) m
  rw [he0] at h0
  rw [he1] at h1
  have hpair := last_adjacent m (by omega)
  have hpos : (0:ℚ) < m+2 := by positivity
  have hex : highRow m (2*m+1)+B (2*m+1) (m-2)=
      -(B (2*m+1) (m-1)+B (2*m+1) m) := by
    unfold highRow
    rw [ht,hgap,pow_succ]
    linarith only [h0,h1,h2,hhalf]
  rw [hex]
  apply (mul_right_cancel₀ (ne_of_gt hpos))
  calc -(B (2*m+1) (m-1)+B (2*m+1) m)*(m+2) = -(4*m+2)*M (2*m) := by push_cast at * <;> nlinarith only [hpair]
       _ = (-(4-6/(m+2))*M (2*m))*(m+2) := by field_simp <;> ring

set_option maxHeartbeats 300000 in
theorem sum_rows_split (f : ℕ→ℚ) (m : ℕ) :
    (∑ r ∈ range (2*m+2), f r) =
      (∑ r ∈ range m, f r)+(∑ i ∈ range m, f (2*m-1-i))+f (2*m)+f (2*m+1) := by
  rw [sum_range_succ,sum_range_succ,show 2*m=m+m by omega,sum_range_add]
  have he : (∑ i ∈ range m, f (m+i))=∑ i ∈ range m, f (2*m-1-i) := by
    rw [← sum_range_reflect (fun i =>  f (m+i)) m]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    congr 1
    omega
  rw [he] <;> simp only [two_mul]

set_option maxHeartbeats 300000 in
theorem upper_endpoint (m : ℕ) (hm : 150 ≤ m) :
    (∑ r ∈ range (2*m+2), highRow m r)+B (2*m+1) (m-2) < 0 := by
  have hearly := high_early m hm
  have hpositive := high_positive_rows m hm
  have hnext := high_penultimate m hm
  have hlast := high_last m hm
  have hgap := rational_gap (m:ℚ) (by exact_mod_cast hm)
  have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hgap) (M_pos (2*m))
  rw [sum_rows_split]
  simp only [div_eq_mul_inv] at hearly hpositive hnext hlast hneg ⊢
  linear_combination hearly + hpositive + hnext + hlast + hneg


def lowRow (m r : ℕ) : ℚ := rowGap r ((13*m-5*r)/3+1)

set_option maxHeartbeats 300000 in
theorem transport_low (X C A K p : ℚ) (hK : 0 ≤ K) (hp : 0 < p)
    (hw : K*A ≤ X) (hc : C ≤ p*A) : (K/p)*C ≤ X := by
  have h := mul_le_mul_of_nonneg_left hc (div_nonneg hK hp.le)
  have he : (K/p)*(p*A)=K*A := by field_simp <;> ring
  rw [he] at h
  exact h.trans hw


set_option maxHeartbeats 300000 in
theorem low_even_gen (m q s k : ℕ) (hm : 150 ≤ m) (b c : ℚ)
    (he : 2*m-k=2*q) (ht : (13*m-5*(2*q))/3+1=q+s+1) (hs : s+1  ≤  q)
    (h140 : (140:ℚ)  ≤  q+1) (hb0 : 0  ≤  b)
    (hK : (((s:ℕ):ℚ)+1/2-(∑ i ∈ range s, ((i:ℚ)+1)^2)/140)=b) (hb : b/(2:ℚ)^k=c) :
    c*M (2*m)  ≤  lowRow m (2*m-k) := by
  have hg := row_gap_eq (2*q) ((13*m-5*(2*q))/3+1) (by rw [ht]; omega) (by rw [ht]; omega)
  rw [ht] at hg
  have htarget : lowRow m (2*m-k)=P (2*q) (q+s+1)-2^(2*q)/2 := by
    simpa only [lowRow,he,ht] using hg
  have hw := even_window_lower q s (by omega) 140 (by norm_num) h140
  have hw' : b*M (2*q)  ≤  P (2*q) (q+s+1)-2^(2*q)/2 := by
    calc b*M (2*q)=(((s:ℕ):ℚ)+1/2-(∑ i ∈ range s, ((i:ℚ)+1)^2)/140)*M (2*q) :=
          congrArg (fun x : ℚ => x*M (2*q)) hK.symm
         _  ≤  P (2*q) (q+s+1)-2^(2*q)/2 := hw
  have hc := central_lower_to m (2*q) k (by omega)
  have hf := transport_low (P (2*q) (q+s+1)-2^(2*q)/2) (M (2*m))
    (M (2*q)) b ((2:ℚ)^k) hb0 (by positivity) hw' hc
  calc c*M (2*m)=(b/(2:ℚ)^k)*M (2*m) := congrArg (fun x : ℚ => x*M (2*m)) hb.symm
       _  ≤  P (2*q) (q+s+1)-2^(2*q)/2 := hf
       _=lowRow m (2*m-k) := htarget.symm

set_option maxHeartbeats 300000 in
theorem low_odd_gen (m q s k : ℕ) (hm : 150 ≤ m) (b c : ℚ)
    (he : 2*m-k=2*q+1) (ht : (13*m-5*(2*q+1))/3+1=q+s+1) (hs : s  ≤  q)
    (h140 : (140:ℚ)  ≤  q+1) (hb0 : 0  ≤  b)
    (hK : (((s:ℕ):ℚ)-(∑ i ∈ range s, (i:ℚ)*(i+1))/140)=b) (hb : b/(2:ℚ)^k=c) :
    c*M (2*m)  ≤  lowRow m (2*m-k) := by
  have hg := row_gap_eq (2*q+1) ((13*m-5*(2*q+1))/3+1) (by rw [ht]; omega) (by rw [ht]; omega)
  rw [ht] at hg
  have htarget : lowRow m (2*m-k)=P (2*q+1) (q+s+1)-2^(2*q+1)/2 := by
    simpa only [lowRow,he,ht] using hg
  have hw := odd_window_lower q s (by omega) 140 (by norm_num) h140
  have hw' : b*M (2*q+1)  ≤  P (2*q+1) (q+s+1)-2^(2*q+1)/2 := by
    calc b*M (2*q+1)=(((s:ℕ):ℚ)-(∑ i ∈ range s, (i:ℚ)*(i+1))/140)*M (2*q+1) :=
          congrArg (fun x : ℚ => x*M (2*q+1)) hK.symm
         _  ≤  P (2*q+1) (q+s+1)-2^(2*q+1)/2 := hw
  have hc := central_lower_to m (2*q+1) k (by omega)
  have hf := transport_low (P (2*q+1) (q+s+1)-2^(2*q+1)/2) (M (2*m))
    (M (2*q+1)) b ((2:ℚ)^k) hb0 (by positivity) hw' hc
  calc c*M (2*m)=(b/(2:ℚ)^k)*M (2*m) := congrArg (fun x : ℚ => x*M (2*m)) hb.symm
       _  ≤  P (2*q+1) (q+s+1)-2^(2*q+1)/2 := hf
       _=lowRow m (2*m-k) := htarget.symm

set_option maxHeartbeats 300000 in
theorem low_near0 (m : ℕ) (hm : 150 ≤ m) :
    ((1/2):ℚ)*M (2*m) ≤ lowRow m (2*m-0) :=
  low_even_gen m m 0 0 hm (1/2) (1/2) (by omega) (by omega) (by omega) (by exact_mod_cast (show 140 ≤ m+1 by omega))
    (by positivity) (by norm_num [Finset.sum_range_succ]) (by norm_num)
set_option maxHeartbeats 300000 in
theorem low_near1 (m : ℕ) (hm : 150 ≤ m) :
    ((139/140):ℚ)*M (2*m) ≤ lowRow m (2*m-1) :=
  low_odd_gen m (m-1) 2 1 hm (139/70) (139/140) (by omega) (by omega) (by omega) (by exact_mod_cast (show 140 ≤ (m-1)+1 by omega))
    (by positivity) (by norm_num [Finset.sum_range_succ]) (by norm_num)
set_option maxHeartbeats 300000 in
theorem low_near2 (m : ℕ) (hm : 150 ≤ m) :
    ((15/14):ℚ)*M (2*m) ≤ lowRow m (2*m-2) :=
  low_even_gen m (m-1) 4 2 hm (30/7) (15/14) (by omega) (by omega) (by omega) (by exact_mod_cast (show 140 ≤ (m-1)+1 by omega))
    (by positivity) (by norm_num [Finset.sum_range_succ]) (by norm_num)
set_option maxHeartbeats 300000 in
theorem low_near3 (m : ℕ) (hm : 150 ≤ m) :
    ((31/40):ℚ)*M (2*m) ≤ lowRow m (2*m-3) :=
  low_odd_gen m (m-2) 7 3 hm (31/5) (31/40) (by omega) (by omega) (by omega) (by exact_mod_cast (show 140 ≤ (m-2)+1 by omega))
    (by positivity) (by norm_num [Finset.sum_range_succ]) (by norm_num)
set_option maxHeartbeats 300000 in
theorem low_near4 (m : ℕ) (hm : 150 ≤ m) :
    ((493/1120):ℚ)*M (2*m) ≤ lowRow m (2*m-4) :=
  low_even_gen m (m-2) 8 4 hm (493/70) (493/1120) (by omega) (by omega) (by omega) (by exact_mod_cast (show 140 ≤ (m-2)+1 by omega))
    (by positivity) (by norm_num [Finset.sum_range_succ]) (by norm_num)
set_option maxHeartbeats 300000 in
theorem low_near5 (m : ℕ) (hm : 150 ≤ m) :
    ((55/224):ℚ)*M (2*m) ≤ lowRow m (2*m-5) :=
  low_odd_gen m (m-3) 11 5 hm (55/7) (55/224) (by omega) (by omega) (by omega) (by exact_mod_cast (show 140 ≤ (m-3)+1 by omega))
    (by positivity) (by norm_num [Finset.sum_range_succ]) (by norm_num)
set_option maxHeartbeats 300000 in
theorem low_near6 (m : ℕ) (hm : 150 ≤ m) :
    ((153/1280):ℚ)*M (2*m) ≤ lowRow m (2*m-6) :=
  low_even_gen m (m-3) 13 6 hm (153/20) (153/1280) (by omega) (by omega) (by omega) (by exact_mod_cast (show 140 ≤ (m-3)+1 by omega))
    (by positivity) (by norm_num [Finset.sum_range_succ]) (by norm_num)

set_option maxHeartbeats 300000 in
theorem low_nonneg (m r : ℕ) (hr : r ≤ 2*m) : 0 ≤ lowRow m r := by
  apply row_gap_nonneg
  omega

set_option maxHeartbeats 300000 in
theorem low_last (m : ℕ) (hm : 150 ≤ m) : -4*M (2*m) ≤ lowRow m (2*m+1) := by
  have ht : (13*m-5*(2*m+1))/3+1=m-1 := by omega
  have hu : 5*m-2*(2*m+1)=m-2 := by omega
  have hl := row_gap_eq (2*m+1) ((13*m-5*(2*m+1))/3+1) (by omega) (by omega)
  have hh := row_gap_eq (2*m+1) (5*m-2*(2*m+1)) (by omega) (by omega)
  rw [ht] at hl
  rw [hu] at hh
  have hp := P_succ (2*m+1) (m-2)
  rw [show m-2+1=m-1 by omega] at hp
  have he : lowRow m (2*m+1)=highRow m (2*m+1)+B (2*m+1) (m-2) := by
    unfold lowRow highRow
    rw [ht,hu,hl,hh]
    linarith only [hp]
  rw [he,high_last m hm]
  have h : 0 ≤ (6/(m+2):ℚ)*M (2*m) := mul_nonneg (by positivity) (M_pos _).le
  push_cast at * <;> nlinarith only [h]

set_option maxHeartbeats 300000 in
theorem sum_last_seven (f : ℕ→ℚ) (m : ℕ) (hm : 7 ≤ m) :
    (∑ r ∈ range (2*m+2), f r) =
      (∑ r ∈ range (2*m-6), f r)+(∑ i ∈ range 7, f (2*m-i))+f (2*m+1) := by
  rw [sum_range_succ,show 2*m+1=(2*m-6)+7 by omega,sum_range_add]
  have he : (∑ i ∈ range 7, f ((2*m-6)+i))=∑ i ∈ range 7, f (2*m-i) := by
    rw [← sum_range_reflect (fun i =>  f ((2*m-6)+i)) 7]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    congr 1
    omega
  rw [he]

set_option maxHeartbeats 300000 in
theorem lower_endpoint (m : ℕ) (hm : 150 ≤ m) :
    0 < (∑ r ∈ range (2*m+2), lowRow m r) := by
  have hearly : 0 ≤ ∑ r ∈ range (2*m-6), lowRow m r := by
    apply sum_nonneg
    intro r hr
    exact low_nonneg m r (by have := mem_range.mp hr; omega)
  have h0 := low_near0 m hm
  simp only [Nat.sub_zero] at h0
  have h1 := low_near1 m hm
  have h2 := low_near2 m hm
  have h3 := low_near3 m hm
  have h4 := low_near4 m hm
  have h5 := low_near5 m hm
  have h6 := low_near6 m hm
  have hl := low_last m hm
  have hM := M_pos (2*m)
  rw [sum_last_seven _ m (by omega)]
  norm_num [Finset.sum_range_succ]
  push_cast at * <;> nlinarith only [hearly,h0,h1,h2,h3,h4,h5,h6,hl,hM]



def triangle (N : ℕ) : Finset (ℕ×ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun p =>  1 ≤ p.2 ∧ p.2+1 ≤ p.1)

set_option maxHeartbeats 300000 in
theorem mem_triangle (N : ℕ) (p : ℕ×ℕ) :
    p∈triangle N ↔ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 < p.1 := by
  simp only [triangle,mem_filter,mem_product,mem_range]
  omega

set_option maxHeartbeats 300000 in
theorem triangle_rows (N : ℕ) (f : ℕ×ℕ→ℚ) :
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

set_option maxHeartbeats 300000 in
theorem gap_rows (N : ℕ) (T : ℕ→ℕ) :
    gap N (fun p =>  p.2 < T p.1)=∑ r ∈ range (N+1), rowGap r (T r) := by
  unfold gap
  rw [triangle_rows,triangle_rows]
  simp only [rowGap,rowPrefix,rowTotal,sum_filter,sum_sub_distrib,sum_div]

set_option maxHeartbeats 300000 in
theorem gap_congr (N : ℕ) (F G : ℕ×ℕ→Prop) [DecidablePred F] [DecidablePred G]
    (h : ∀ p∈triangle N, F p↔G p) : gap N F=gap N G := by
  unfold gap
  congr 1
  apply sum_congr rfl
  intro p hp
  simp only [h p hp]

set_option maxHeartbeats 300000 in
theorem gap_mono (N : ℕ) (F G : ℕ×ℕ→Prop) [DecidablePred F] [DecidablePred G]
    (h : ∀ p∈triangle N, F p→G p) : gap N F ≤ gap N G := by
  unfold gap
  apply sub_le_sub_right
  apply sum_le_sum
  intro p hp
  by_cases hF : F p
  · simp [hF,h p hp hF]
  · by_cases hG : G p
    · simpa [hF,hG] using B_nonneg p.1 p.2
    · simp [hF,hG]

set_option maxHeartbeats 300000 in
theorem gap_single (N : ℕ) (F : ℕ×ℕ→Prop) [DecidablePred F] (q : ℕ×ℕ)
    (hq : q∈triangle N) (hF : ¬F q) :
    gap N (fun p =>  F p ∨ p=q)=gap N F+B q.1 q.2 := by
  have he : (∑ p ∈ triangle N, if F p ∨ p=q then B p.1 p.2 else 0)=
      (∑ p ∈ triangle N, if F p then B p.1 p.2 else 0)+
        (∑ p ∈ triangle N, if p=q then B p.1 p.2 else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hp : p=q
    · subst p; simp [hF]
    · by_cases hf : F p <;> simp [hp,hf]
  unfold gap
  rw [he]
  simp only [sum_ite_eq',hq,ite_true]
  ring

set_option maxHeartbeats 300000 in
theorem gap_low (m : ℕ) (hm : 150 ≤ m) :
    0 < gap (2*m+1) (fun p =>  5*p.1+3*p.2 ≤ 13*m) := by
  have he : gap (2*m+1) (fun p =>  5*p.1+3*p.2 ≤ 13*m)=
      gap (2*m+1) (fun p =>  p.2 < (13*m-5*p.1)/3+1) := by
    apply gap_congr
    intro p hp
    have hr := (mem_triangle _ _).mp hp
    omega
  rw [he,gap_rows (2*m+1) (fun r => (13*m-5*r)/3+1)]
  exact lower_endpoint m hm

set_option maxHeartbeats 300000 in
theorem gap_high (m : ℕ) (hm : 150 ≤ m) :
    gap (2*m+1) (fun p =>  2*p.1+p.2 < 5*m ∨ p=(2*m+1,m-2)) < 0 := by
  have hq : (2*m+1,m-2)∈triangle (2*m+1) := by rw [mem_triangle]; simp only [Prod.fst,Prod.snd]; omega
  have hn : ¬(2*(2*m+1)+(m-2) < 5*m) := by omega
  rw [gap_single _ _ _ hq hn]
  have he : gap (2*m+1) (fun p =>  2*p.1+p.2 < 5*m)=
      gap (2*m+1) (fun p =>  p.2 < 5*m-2*p.1) := by
    apply gap_congr
    intro p hp
    have hr := (mem_triangle _ _).mp hp
    omega
  rw [he,gap_rows (2*m+1) (fun r => 5*m-2*r)]
  exact upper_endpoint m hm

set_option maxHeartbeats 300000 in
theorem low_to_pivot (m : ℕ) (a b : ℤ) (hb : 0 < b) (hs : 5*b < 3*a) (ha : a < 2*b)
    (p : ℕ×ℕ) (hp : p∈triangle (2*m+1)) (hc : 5*p.1+3*p.2 ≤ 13*m) :
    a*(p.1:ℤ)+b*p.2 ≤ a*(2*(m:ℤ))+b*m := by
  have hr := (mem_triangle _ _).mp hp
  have hri : (p.1:ℤ) ≤ 2*(m:ℤ)+1 := by exact_mod_cast hr.1
  have hci : 5*(p.1:ℤ)+3*p.2 ≤ 13*(m:ℤ) := by exact_mod_cast hc
  by_cases he : p.1=2*m+1
  · have he' : (p.1:ℤ)=2*(m:ℤ)+1 := by exact_mod_cast he
    have hk : (p.2:ℤ) ≤ (m:ℤ)-2 := by omega
    have hk' := mul_le_mul_of_nonneg_left hk hb.le
    rw [he']
    push_cast at * <;> nlinarith only [hk',ha]
  · have h0 : 0 ≤ 2*(m:ℤ)-p.1 := by omega
    have h1 := mul_nonneg (show 0 ≤ 3*a-5*b by omega) h0
    have h2 := mul_le_mul_of_nonneg_left hci hb.le
    push_cast at * <;> nlinarith only [h1,h2]

set_option maxHeartbeats 300000 in
theorem strict_to_high (m : ℕ) (hm : 150 ≤ m) (a b : ℤ) (hb : 0 < b)
    (hs : 5*b < 3*a) (ha : a < 2*b) (p : ℕ×ℕ) (hp : p∈triangle (2*m+1))
    (hc : a*(p.1:ℤ)+b*p.2 < a*(2*(m:ℤ))+b*m) :
    2*p.1+p.2 < 5*m ∨ p=(2*m+1,m-2) := by
  have hr := (mem_triangle _ _).mp hp
  by_cases he : p.1=2*m+1
  · have he' : (p.1:ℤ)=2*(m:ℤ)+1 := by exact_mod_cast he
    have hab : b < a := by omega
    rw [he'] at hc
    have h0 : b*(p.2:ℤ) < b*((m:ℤ)-1) := by push_cast at * <;> nlinarith only [hc,hab]
    have hk : (p.2:ℤ) < (m:ℤ)-1 := (mul_lt_mul_iff_of_pos_left hb).mp h0
    have hkn : p.2 ≤ m-2 := by omega
    rcases lt_or_eq_of_le hkn with h|h
    · left; omega
    · right; apply Prod.ext <;> assumption
  · have h0 : 0 ≤ 2*(m:ℤ)-p.1 := by omega
    have h1 := mul_nonneg (show 0 ≤ 2*b-a by omega) h0
    have h2 : b*(2*(p.1:ℤ)+p.2) < b*(5*(m:ℤ)) := by push_cast at * <;> nlinarith only [h1,hc]
    have h3 := (mul_lt_mul_iff_of_pos_left hb).mp h2
    left
    exact_mod_cast h3

set_option maxHeartbeats 300000 in
theorem balanced_gap (N : ℕ) (f : ℕ×ℕ→ℤ) (d : ℤ)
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
    · simp [hh,not_lt.mpr hh]
    · simp [hh,lt_of_not_ge hh]
  unfold gap
  linarith only [he,hp]

set_option maxHeartbeats 300000 in
theorem no_bisect (m : ℕ) (hm : 150 ≤ m) (a b d : ℤ) (hb : 0 < b)
    (hs : 5*b < 3*a) (ha : a < 2*b) :
    (∑ p ∈ (triangle (2*m+1)).filter (fun p =>  d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (triangle (2*m+1)).filter (fun p =>  a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 := by
  intro h
  have hz := balanced_gap (2*m+1) (fun p =>  a*(p.1:ℤ)+b*p.2) d h
  rcases le_or_gt (a*(2*(m:ℤ))+b*m) d with hd|hd
  · have hlo := gap_low m hm
    have hmono := gap_mono (2*m+1) (fun p =>  5*p.1+3*p.2 ≤ 13*m)
      (fun p =>  a*(p.1:ℤ)+b*p.2 ≤ d) (by
        intro p hp hc
        exact (low_to_pivot m a b hb hs ha p hp hc).trans hd)
    linarith only [hz,hlo,hmono]
  · have hhi := gap_high m hm
    have hmono := gap_mono (2*m+1) (fun p =>  a*(p.1:ℤ)+b*p.2 ≤ d)
      (fun p =>  2*p.1+p.2 < 5*m ∨ p=(2*m+1,m-2)) (by
        intro p hp hc
        exact strict_to_high m hm a b hb hs ha p hp (hc.trans_lt hd))
    linarith only [hz,hhi,hmono]

end DeepPascal

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H2_R1.H2 := by
  intro n hn hp a b d ha hb h_a h_b h_d h_neq h_gt h_quad h_z hband
  obtain ⟨m,he⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
  subst n
  have hm : 150 ≤ m := by omega
  simpa only [DeepPascal.triangle,OMA.S_mse_4815847.entries] using
    DeepPascal.no_bisect m hm a b d hb hband.1 hband.2
