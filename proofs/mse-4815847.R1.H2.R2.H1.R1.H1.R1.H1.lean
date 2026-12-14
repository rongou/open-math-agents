import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
Even Pascal triangles of height n > 300 have no balanced prefix in the order (r+k,r).
Source problem: https://math.stackexchange.com/questions/4815847
The upstream reduction and choice of order are due to @dotneet and the cited prior contributors.
Proof credit: @PythonProgrammer77.
-/

/-! Pascal telescoping and the central half-row. -/
open Finset

namespace PascalDiagonal

def pref (r k : ℕ) : ℤ := ∑ i ∈ range (k+1), (r.choose i : ℤ)

theorem pref_succ (r k : ℕ) : pref r (k+1)=pref r k+r.choose (k+1) := by
  simp only [pref,sum_range_succ]

theorem pascal_cumulative (r k : ℕ) :
    pref (r+1) (k+1)=pref r (k+1)+pref r k := by
  induction k with
  | zero => simp [pref,sum_range_succ,Nat.choose_succ_succ];omega
  | succ k ih =>
    rw [pref_succ (r+1),ih,pref_succ r (k+1),pref_succ r k,Nat.choose_succ_succ]
    push_cast;ring

theorem diagonal_step (r k : ℕ) :
    pref (r+1) (k+1)=2*pref r (k+2)-2*r.choose (k+2)-r.choose (k+1) := by
  rw [pascal_cumulative,pref_succ r (k+1),pref_succ r k];ring

theorem telescope (h N : ℕ) (hh : N+2≤h) :
    ∑ r∈range (N+1),pref r (h-r) =
       2*pref N (h-N)-pref 0 h +
       ∑ r∈range N,(2*(r.choose (h-r):ℤ)+r.choose (h-r-1)) := by
  induction N with
  | zero => simp;ring
  | succ N ih =>
    rw [sum_range_succ,ih (by omega),sum_range_succ]
    have hs := diagonal_step N (h-N-2)
    have e₁ : h-N-2+1=h-(N+1) := by omega
    have e₂ : h-N-2+2=h-N := by omega
    have e₃ : h-(N+1)=h-N-1 := by omega
    rw [e₁,e₂] at hs
    simp only [e₃] at hs ⊢
    linarith

theorem central_split (m : ℕ) :
    2*(∑ i ∈ range m, ((2*m).choose i:ℤ))+(2*m).choose m=2^(2*m) := by
  have hsum : (∑ i∈range (2*m+1), ((2*m).choose i:ℤ))=2^(2*m) := by
    exact_mod_cast Nat.sum_range_choose (2*m)
  have hd : 2*m+1 = (m+1)+m := by omega
  rw [hd,sum_range_add,sum_range_succ] at hsum
  have hrev : (∑ i∈range m, ((2*m).choose (m+1+i):ℤ))=∑ i∈range m, ((2*m).choose i:ℤ) := by
    rw [← Finset.sum_range_reflect (fun i => ((2*m).choose i:ℤ)) m]
    apply sum_congr rfl;intro i hi
    have lt := mem_range.mp hi
    rw [← Nat.choose_symm (show m+1+i≤2*m by omega)]
    congr 2;omega
  rw [hrev] at hsum
  linarith

theorem central_prefix (m : ℕ) (hm : 2 ≤ m) :
    2*pref (2*m) (m-2)=2^(2*m)-(2*m).choose m-2*(2*m).choose (m-1) := by
  have e := central_split m
  obtain ⟨k,rfl⟩ : ∃ k,m=k+2 := ⟨m-2,by omega⟩
  simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_right] at *
  rw [sum_range_succ] at e
  change 2*pref _ k = _
  unfold pref
  simp only [show k+2-1=k+1 by omega]
  linarith

end PascalDiagonal

/-! Consecutive binomial ratios. -/
open Finset

namespace PascalDiagonal

def central (m : ℕ) : ℕ := (2*m).choose m

def q (m c j : ℕ) : ℚ :=
  ((2*m-j).choose (m+j-c) : ℚ)/central m

def ratio (m c j : ℕ) : ℚ :=
  ((m+c-2*j:ℕ):ℚ)/(2*m-j:ℕ) * ((m+c-(2*j+1):ℕ):ℚ)/(m+j+1-c:ℕ)

theorem central_pos (m : ℕ) : 0 < central m := Nat.choose_pos (by omega)

theorem diagonal_binomial (r k : ℕ) :
    r.choose (k+1)*(k+1)*(r+1)=(r+1).choose k*(r+1-k)*(r-k) := by
  rw [Nat.choose_succ_right_eq,← Nat.choose_mul_succ_eq];ring

theorem q_step (m c j : ℕ) (hc : c ≤ m) (hm : 0 < m) :
    q m c (j+1) = q m c j * ratio m c j := by
  by_cases h : j<2*m
  · let r := 2*m-j-1
    let k := m+j-c
    have ht : r+1=2*m-j := by dsimp [r];omega
    have hu : 2*m-(j+1)=r := by dsimp [r];omega
    have hv : m+(j+1)-c=k+1 := by dsimp [k];omega
    have hw : m+j+1-c=k+1 := by dsimp [k];omega
    have h1 : r+1-k=m+c-2*j := by dsimp [r,k];omega
    have h2 : r-k=m+c-(2*j+1) := by dsimp [r,k];omega
    have eq := diagonal_binomial r k
    rw [h1,h2] at eq
    have eq' := congrArg (fun x:ℕ => (x:ℚ)) eq
    push_cast at eq'
    have hn : (central m:ℚ) ≠ 0 := by exact_mod_cast (central_pos m).ne'
    unfold q ratio
    rw [hu,hv,← ht,hw]
    change _ = ((r+1).choose k:ℚ)/_ * _
    push_cast
    field_simp
    linear_combination eq'
  · have he : 2*m-j=0 := by omega
    have hi : 2*m-(j+1)=0 := by omega
    have hv : 0 < m+j-c := by omega
    have hw : 0 < m+(j+1)-c := by omega
    simp [q,he,hi,Nat.choose_eq_zero_of_lt hv,Nat.choose_eq_zero_of_lt hw]

def starts (m c : ℕ) : ℚ :=
  ∏ i ∈ range c,((m-i:ℕ):ℚ)/(m+i+1:ℕ)

theorem q_start (m c : ℕ) (hc : c ≤ m) : q m c 0=starts m c := by
  induction c with
  | zero => simp [q,starts,central,(Nat.choose_ne_zero (by omega : m ≤ 2*m))]
  | succ c ih =>
    rw [starts,prod_range_succ]
    change _=starts m c*_
    rw [← ih (by omega)]
    unfold q
    simp only [Nat.sub_zero,Nat.add_zero]
    let k := m-c-1
    have h1 : k+1=m-c := by dsimp [k];omega
    have h2 : 2*m-k=m+c+1 := by dsimp [k];omega
    have h3 : m-(c+1)=k := by dsimp [k];omega
    have eq := Nat.choose_succ_right_eq (2*m) k
    rw [h1,h2] at eq
    have eq' := congrArg (fun x:ℕ => (x:ℚ)) eq
    push_cast at eq'
    have hn : (central m:ℚ) ≠ 0 := by exact_mod_cast (central_pos m).ne'
    rw [h3]
    push_cast
    field_simp
    linear_combination -eq'

end PascalDiagonal

/-! Contraction and monotonicity of the ratios. -/
open Finset
namespace PascalDiagonal

theorem q_nonneg (m c j : ℕ) : 0 ≤ q m c j := by unfold q; positivity
theorem ratio_nonneg (m c j : ℕ) : 0 ≤ ratio m c j := by unfold ratio; positivity

theorem ratio_inside (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ m) (hj : 2*j+1 ≤ m+c) :
    ratio m c j = ((m:ℚ)+c-2*j)/(2*m-j) * (((m:ℚ)+c-2*j-1)/(m+j+1-c)) := by
  have h₁ : 2*j ≤ m+c := by omega
  have h₂ : j ≤ 2*m := by omega
  have h₃ : c ≤ m+j+1 := by omega
  simp only [ratio,Nat.cast_sub h₁,Nat.cast_sub hj,Nat.cast_sub h₂,Nat.cast_sub h₃,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem ratio_outside (m c j : ℕ) (hj : m+c ≤ 2*j+1) : ratio m c j = 0 := by
  simp [ratio,Nat.sub_eq_zero_of_le hj]

theorem ratio_half (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ 3) (hj : 3 ≤ j) :
    ratio m c j ≤ 1/2 := by
  by_cases h : m+c ≤ 2*j+1
  · rw [ratio_outside _ _ _ h];norm_num
  rw [ratio_inside m c j hm (by omega) (by omega)]
  have h₁ : (0:ℚ) < 2*m-j := by apply sub_pos.mpr;exact_mod_cast (show j < 2*m by omega)
  have h₂ : (0:ℚ) < m+j+1-c := by apply sub_pos.mpr;exact_mod_cast (show c < m+j+1 by omega)
  have x : ((m:ℚ)+c-2*j)/(2*m-j) ≤ 1/2 := by
    apply (div_le_iff₀ h₁).mpr
    have : (2:ℚ)*c ≤ 3*j := by exact_mod_cast (show 2*c ≤ 3*j by omega)
    linarith
  have y : (((m:ℚ)+c-2*j-1)/(m+j+1-c)) ≤ 1 := by
    apply (div_le_iff₀ h₂).mpr
    have : (2:ℚ)*c ≤ 3*j+2 := by exact_mod_cast (show 2*c ≤ 3*j+2 by omega)
    linarith
  have yy : 0 ≤ ((m:ℚ)+c-2*j-1)/(m+j+1-c) := by
    apply div_nonneg _ h₂.le
    have : (2:ℚ)*j+1 ≤ m+c := by exact_mod_cast (show 2*j+1 ≤ m+c by omega)
    linarith
  simpa using mul_le_mul x y yy (by norm_num : (0:ℚ) ≤ 1/2)

theorem ratio_mono_step (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ m) (hj : 2*c ≤ 3*j) :
    ratio m c j ≤ ratio (m+1) c j := by
  by_cases h : m+c ≤ 2*j+1
  · rw [ratio_outside _ _ _ h];apply ratio_nonneg
  rw [ratio_inside m c j hm hc (by omega),ratio_inside (m+1) c j (by omega) (by omega) (by omega)]
  push_cast
  have h₁ : (0:ℚ) < 2*m-j := by
    apply sub_pos.mpr;exact_mod_cast (show j < 2*m by omega)
  have h₂ : (0:ℚ) < m+j+1-c := by
    apply sub_pos.mpr;exact_mod_cast (show c < m+j+1 by omega)
  have hh : (2:ℚ)*c ≤ 3*j := by exact_mod_cast hj
  have hx : (2:ℚ)*j+1 ≤ m+c := by exact_mod_cast (show 2*j+1 ≤ m+c by omega)
  apply mul_le_mul
  · apply (div_le_div_iff₀ h₁ (by linarith)).mpr
    nlinarith
  · apply (div_le_div_iff₀ h₂ (by linarith)).mpr
    nlinarith
  · apply div_nonneg _ h₂.le;linarith
  · apply div_nonneg  <;> linarith

end PascalDiagonal

/-! Finite diagonal tails. -/
open Finset
namespace PascalDiagonal

def tail (m c j : ℕ) : ℚ := ∑ i ∈ range (2*m+1), q m c (j+i)

def base (m : ℕ) : ℚ := 1+2*(m:ℚ)/(m+1)-2*tail m 2 1-tail m 3 1

theorem q_zero (m c j : ℕ) (hc : c ≤ m) (hj : 2*m < j) : q m c j = 0 := by
  have h : m+j-c > 0 := by omega
  simp [q,Nat.sub_eq_zero_of_le hj.le,Nat.choose_eq_zero_of_lt h]

theorem tail_zero (m c j : ℕ) (hc : c ≤ m) (hj : 2*m < j) : tail m c j = 0 := by
  apply sum_eq_zero;intro i hi;apply q_zero _ _ _ hc;omega

theorem tail_step (m c j : ℕ) (hc : c ≤ m) :
    tail m c j = q m c j + tail m c (j+1) := by
  unfold tail
  have h := sum_range_succ' (fun i => q m c (j+i)) (2*m)
  simp only [Nat.add_zero] at h
  rw [h,sum_range_succ]
  rw [q_zero m c (j+1+2*m) hc (by omega),add_zero,add_comm]
  apply congrArg (q m c j + ·)
  apply sum_congr rfl;intro i hi;congr 1;omega

theorem tail_nonneg (m c j : ℕ) : 0 ≤ tail m c j :=
  sum_nonneg (fun _ _ => q_nonneg _ _ _)

theorem tail_le_double (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ 3) (hj : 3 ≤ j) :
    tail m c j ≤ 2*q m c j := by
  have H (L a : ℕ) (ha : 3 ≤ a) : (∑ i ∈ range L,q m c (a+i)) ≤ 2*q m c a := by
    induction L generalizing a with
    | zero => simpa using (show (0:ℚ) ≤ 2*q m c a by exact mul_nonneg (by norm_num) (q_nonneg m c a))
    | succ L ih =>
      rw [sum_range_succ']
      simp only [Nat.add_zero]
      have e : (∑ i ∈ range L, q m c (a+(i+1))) = ∑ i ∈ range L,q m c ((a+1)+i) := by
        apply sum_congr rfl;intro i hi;congr 1;omega
      rw [e]
      have h := ih (a+1) (by omega)
      rw [q_step m c a (by omega) (by omega)] at h
      have h' := mul_le_mul_of_nonneg_left (ratio_half m c a hm hc ha) (q_nonneg m c a)
      linarith
  exact H _ _ hj

theorem tail_mono_in_j (m c : ℕ) (hc : c ≤ m) : Antitone (tail m c) := by
  apply antitone_nat_of_succ_le;intro j
  rw [tail_step m c j hc];linarith only [q_nonneg m c j]

theorem q_mono_from (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ m) (hj : 2*c ≤ 3*j)
    (hq : q m c j ≤ q (m+1) c j) (i : ℕ) :
    q m c (j+i) ≤ q (m+1) c (j+i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [← Nat.add_assoc,q_step m c (j+i) hc (by omega),q_step (m+1) c (j+i) (by omega) (by omega)]
    exact mul_le_mul ih (ratio_mono_step _ _ _ hm hc (by omega)) (ratio_nonneg _ _ _) (q_nonneg _ _ _)

theorem tail_mono_height (m c j : ℕ)
    (h : ∀ i, q m c (j+i) ≤ q (m+1) c (j+i)) : tail m c j ≤ tail (m+1) c j := by
  unfold tail
  apply le_trans (sum_le_sum (fun i _ => h i))
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  intro i _ _;apply q_nonneg

end PascalDiagonal

/-! Row sums for the actual project entries. -/
open Finset OMA.S_mse_4815847
namespace PascalDiagonal

def mass (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] : ℤ :=
  ∑ p ∈ (entries n).filter P, (p.1.choose p.2 : ℤ)

def low (u v : ℤ) (p : ℕ × ℕ) : Prop :=
  p.1+p.2 < u ∨ (p.1:ℤ)+p.2 = u ∧ (p.1:ℤ) ≤ v
instance (u v : ℤ) : DecidablePred (low u v) := fun p => by unfold low; infer_instance

def rowPref (r k : ℕ) : ℤ :=
  ∑ i ∈ (range (k+1)).filter (fun i => 1 ≤ i ∧ i+1 ≤ r), (r.choose i : ℤ)

theorem rowPref_eq (r k : ℕ) :
    rowPref r k = pref r k - 1 - (if 0 < r ∧ r ≤ k then 1 else 0) := by
  induction k with
  | zero => simp [rowPref,pref,sum_filter,show ¬(0 < r ∧ r = 0) by omega]
  | succ k ih =>
    simp only [rowPref,sum_filter,sum_range_succ] at ih ⊢
    rw [ih,pref_succ]
    by_cases hr : k+1 < r
    · simp [show 0 < r by omega,show ¬r ≤ k by omega,show ¬r ≤ k+1 by omega,
        show k+1+1 ≤ r by omega];ring
    · by_cases he : r = k+1
      · subst r;simp
      · have h : r < k+1 := by omega
        simp [Nat.choose_eq_zero_of_lt h, show ¬k+1+1 ≤ r by omega,
          show r ≤ k by omega, show r ≤ k+1 by omega]

theorem rowwise (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] (K : ℕ → ℕ)
    (h : ∀ r ≤ n, ∀ k ≤ n, P (r,k) ↔ k ≤ K r) :
    mass n P = ∑ r ∈ range (n+1),rowPref r (K r) := by
  unfold mass entries
  rw [filter_filter,sum_filter,sum_product]
  refine sum_congr rfl ?_
  intro r hr
  have hrn : r ≤ n := by simpa using hr
  rw [← sum_filter]
  unfold rowPref
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨hk,⟨hx,hy⟩,hp⟩
    exact ⟨by have := (h r hrn k (by omega)).mp hp;omega,hx,hy⟩
  · rintro ⟨hk,hx,hy⟩
    exact ⟨by omega,⟨hx,hy⟩,(h r hrn k (by omega)).mpr (by omega)⟩

def ends (n : ℕ) (K : ℕ → ℕ) : ℤ :=
  ∑ r ∈ range (n+1), if 0 < r ∧ r ≤ K r then 1 else 0

theorem ends_bounds (n : ℕ) (K : ℕ → ℕ) : 0 ≤ ends n K ∧ ends n K ≤ n+1 := by
  unfold ends
  constructor
  · apply sum_nonneg;intro r hr;split <;> norm_num
  · calc
      _ ≤ ∑ _r ∈ range (n+1),(1:ℤ) := by apply sum_le_sum;intro r hr;split <;> norm_num
      _ = _ := by simp

def boundRow (h : ℕ) (v : ℤ) (r : ℕ) := h-r + (if (r:ℤ) ≤ v then 1 else 0)

theorem diag_mass (n h : ℕ) (v : ℤ) (hh : n ≤ h) :
    mass n (low ((h:ℤ)+1) v) =
      (∑ r ∈ range (n+1),pref r (h-r)) +
      (∑ r ∈ range (n+1),if (r:ℤ) ≤ v then (r.choose (h-r+1):ℤ) else 0) -
        (n+1) - ends n (boundRow h v) := by
  rw [rowwise n _ (boundRow h v)]
  · unfold ends
    have hrow (r : ℕ) : rowPref r (boundRow h v r) =
        (pref r (h-r) + (if (r:ℤ) ≤ v then (r.choose (h-r+1):ℤ) else 0)) -
          1 - (if 0 < r ∧ r ≤ boundRow h v r then 1 else 0) := by
      rw [rowPref_eq]
      congr 2
      by_cases hv : (r:ℤ) ≤ v <;> simp [boundRow,hv,pref_succ]
    simp only [hrow,sum_sub_distrib,sum_add_distrib]
    simp
  · intro r hr k hk
    simp only [low,boundRow]
    split <;> omega

end PascalDiagonal

/-! Exact discrepancy for a diagonal prefix. -/
open Finset OMA.S_mse_4815847
namespace PascalDiagonal

theorem filter_tail (m c J : ℕ) (hc : c ≤ m) :
    (∑ i ∈ range (2*m+1), if J ≤ i then q m c i else 0) = tail m c J := by
  have h (L : ℕ) : (∑ i ∈ range L, if J ≤ i then q m c i else 0) +
      tail m c (max J L) = tail m c J := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ]
      by_cases hle : J ≤ L
      · rw [if_pos hle,max_eq_right (by omega : J ≤ L+1)]
        rw [max_eq_right hle,tail_step m c L hc] at ih
        linarith
      · rw [if_neg hle,max_eq_left (by omega : L+1 ≤ J),add_zero]
        simpa [max_eq_left (by omega : L ≤ J)] using ih
  have e := h (2*m+1)
  rw [tail_zero _ _ _ hc (by omega),add_zero] at e
  exact e

theorem tail_one (m c : ℕ) (hc : c ≤ m) :
    (∑ i ∈ range (2*m),q m c (i+1)) = tail m c 1 := by
  rw [← filter_tail _ _ _ hc,sum_range_succ']
  simp

theorem total_mass (n : ℕ) : mass n (fun _ => True) = 2^(n+1)-2*n-2 := by
  have h := rowwise n (fun _ => True) (fun r => max r n) (by intro r hr k hk;simp [le_trans hk (le_max_right r n)])
  rw [h]
  have hr (r : ℕ) : pref r (max r n) = 2^r := by
    unfold pref
    rw [show max r n + 1 = (r+1) + (max r n-r) by omega,sum_range_add]
    have he : (∑ i ∈ range (max r n-r), (r.choose (r+1+i):ℤ))=0 := by
      apply sum_eq_zero;intro i hi;rw [Nat.choose_eq_zero_of_lt (by omega)];rfl
    rw [he,add_zero];exact_mod_cast Nat.sum_range_choose r
  simp only [rowPref_eq,hr,le_max_left,and_true,sum_sub_distrib]
  have geo (k : ℕ) : (∑ r ∈ range k,(2:ℤ)^r)=2^k-1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,pow_succ];ring
  rw [geo,sum_range_succ' (fun r => if 0 < r then (1:ℤ) else 0)]
  simp;ring

theorem balanced_mass (n : ℕ) (u v : ℤ)
    (he : (∑ p ∈ (entries n).filter (fun p => ¬ low u v p),p.1.choose p.2) =
      ∑ p ∈ (entries n).filter (low u v),p.1.choose p.2) :
    mass n (low u v) = 2^n-n-1 := by
  have hh : mass n (fun p => ¬low u v p) = mass n (low u v) := by
    unfold mass;exact_mod_cast he
  have hs := sum_filter_add_sum_filter_not (entries n) (low u v) (fun p => (p.1.choose p.2:ℤ))
  change mass n (low u v) + mass n (fun p => ¬low u v p) = _ at hs
  have h := total_mass n
  simp [mass] at h
  rw [hh,h,pow_succ] at hs
  linarith

theorem diag_deficit (m J : ℕ) (hm : 4 ≤ m) :
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ 3*m+4 ∧
      (((2:ℤ)^(2*m) - 2*m - 1 - mass (2*m) (low (3*(m:ℤ)-1) (2*(m:ℤ)-J)) : ℤ) : ℚ) /
        central m = base m - tail m 1 J + e / central m := by
  let N := 2*m
  let h := 3*m-2
  let v : ℤ := 2*(m:ℤ)-J
  let E := ends N (boundRow h v)
  have hE := ends_bounds N (boundRow h v)
  refine ⟨1+E,by dsimp [E];omega,by change 1+ends N _ ≤ _;dsimp [N] at *;omega,?_⟩
  have hu : (h:ℤ)+1=3*(m:ℤ)-1 := by dsimp [h];omega
  have hn : N+2 ≤ h := by dsimp [N,h];omega
  have hd := diag_mass N h v (by omega)
  rw [hu,telescope h N hn] at hd
  have hh : h-N=m-2 := by dsimp [h,N];omega
  rw [hh,central_prefix m (by omega)] at hd
  have hp : pref 0 h = 1 := by simp [pref,sum_range_succ',Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ _)]
  rw [hp] at hd
  have cen : (central m:ℚ) ≠ 0 := by exact_mod_cast (central_pos m).ne'
  have qmul (c j : ℕ) : (((2*m-j).choose (m+j-c):ℕ):ℚ) = q m c j * central m := by
    unfold q;field_simp
  have sum_ref (c : ℕ) (hc : c ≤ 3) (hp : 1 ≤ c) :
      (∑ r ∈ range N,(r.choose (3*m-r-c):ℚ)) = tail m c 1 * central m := by
    rw [← tail_one m c (by omega),sum_mul,← sum_range_reflect (fun r => (r.choose (3*m-r-c):ℚ)) N]
    apply sum_congr rfl;intro i hi
    have hi' := mem_range.mp hi
    have ht : 3*m-(N-1-i)-c=m+(i+1)-c := by dsimp [N] at *;omega
    have hN : N-1-i=2*m-(i+1) := by dsimp [N];omega
    rw [ht,hN,qmul]
  have sum_bd : (∑ r ∈ range (N+1), if (r:ℤ) ≤ v then (r.choose (h-r+1):ℚ) else 0) =
      tail m 1 J * central m := by
    rw [← filter_tail _ _ _ (by omega),sum_mul,← sum_range_reflect
      (fun r => if (r:ℤ) ≤ v then (r.choose (h-r+1):ℚ) else 0) (N+1)]
    apply sum_congr rfl;intro i hi
    have hi' := mem_range.mp hi
    have hv : ((N+1-1-i:ℕ):ℤ) ≤ v ↔ J ≤ i := by dsimp [v,N] at *;omega
    rw [if_congr hv rfl rfl]
    by_cases he : J ≤ i
    · simp only [if_pos he]
      have ht : h-(N+1-1-i)+1=m+i-1 := by dsimp [h,N] at *;omega
      rw [ht];apply qmul
    · simp [he]
  have q0 := qmul 1 0
  have hs := q_start m 1 (by omega)
  simp [starts,prod_range_succ] at hs
  simp only [Nat.sub_zero,Nat.add_zero,hs] at q0
  have hd' := congrArg (fun z:ℤ => (z:ℚ)) hd
  push_cast at hd'
  rw [sum_add_distrib,← mul_sum] at hd'
  have hx (r : ℕ) : h-r=3*m-r-2 := by dsimp [h];omega
  have hy (r : ℕ) : h-r-1=3*m-r-3 := by dsimp [h];omega
  rw [sum_bd] at hd'
  have hx3 (r : ℕ) : 3*m-r-2-1 = 3*m-r-3 := by omega
  simp only [hx,hx3] at hd'
  rw [sum_ref 2 (by omega) (by omega),sum_ref 3 (by omega) (by omega)] at hd'
  change _ = _ - (E:ℚ) at hd'
  dsimp only [N,v] at hd'
  unfold base
  push_cast
  rw [div_eq_iff cen]
  rw [q0] at hd'
  change (↑(mass _ _) : ℚ) = _ at hd'
  dsimp only [central,N] at *
  push_cast at hd'
  field_simp at hd' ⊢
  linear_combination -hd'
end PascalDiagonal

/-! Comparison with the half-mass value. -/
open Finset OMA.S_mse_4815847
namespace PascalDiagonal

set_option maxRecDepth 12000 in
theorem central_double (m : ℕ) : 2*central m ≤ central (m+1) := by
  have h := Nat.succ_mul_centralBinom_succ m
  change (m+1)*central (m+1) = 2*(2*m+1)*central m at h
  apply Nat.le_of_mul_le_mul_left (c:=m+1) _ (by omega)
  rw [h,show (m+1)*(2*central m)=2*(m+1)*central m by ring]
  apply Nat.mul_le_mul_right;omega

set_option maxRecDepth 12000 in
theorem central_lower (m : ℕ) : 2^m ≤ central m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ'];exact le_trans (Nat.mul_le_mul_left _ ih) (central_double m)

set_option maxRecDepth 12000 in
theorem end_small (m : ℕ) (hm : 151 ≤ m) (e : ℤ) (he : e ≤ 3*m+4) :
    (e:ℚ)/central m ≤ 1/(m:ℚ)^5 := by
  have h (k : ℕ) : (3*(k+151)+4)*(k+151)^5 ≤ 2^(k+151) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+151=(k+151)+1 by omega,pow_succ 2 (k+151)]
      calc
        _ ≤ ((3*(k+151)+4)*(k+151)^5)*2 := by
          ring_nf;omega
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  have hh := h (m-151)
  rw [Nat.sub_add_cancel hm] at hh
  have hle := le_trans hh (central_lower m)
  have hc : 0 < (central m:ℚ) := by exact_mod_cast central_pos m
  have hmp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_div_iff₀ hc (pow_pos hmp 5)).mpr
  have hh' : ((3:ℚ)*m+4)*m^5 ≤ central m := by exact_mod_cast hle
  have he' : (e:ℚ) ≤ 3*m+4 := by exact_mod_cast he
  simpa using (mul_le_mul_of_nonneg_right he' (pow_nonneg hmp.le 5)).trans hh'

set_option maxRecDepth 12000 in
theorem mass_mono (n : ℕ) (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ p ∈ entries n, P p → Q p) : mass n P ≤ mass n Q := by
  apply sum_le_sum_of_subset_of_nonneg (by intro p hp;exact mem_filter.mpr ⟨(mem_filter.mp hp).1,h p (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩)
  intro i _ _;positivity

set_option maxRecDepth 12000 in
theorem excluded_at (m J : ℕ) (hm : 151 ≤ m)
    (hlo : tail m 1 (J+1) < base m) (hhi : base m+1/(m:ℚ)^5 < tail m 1 J)
    (u v : ℤ) : (∑ p ∈ (entries (2*m)).filter (fun p => ¬low u v p),p.1.choose p.2) ≠
      ∑ p ∈ (entries (2*m)).filter (low u v),p.1.choose p.2 := by
  intro heq
  have he := balanced_mass (2*m) u v heq
  push_cast at he
  have hc : 0 < (central m:ℚ) := by exact_mod_cast central_pos m
  let d : ℤ := 3*(m:ℤ)-1
  let t : ℤ := 2*(m:ℤ)-J
  obtain ⟨e,he0,he1,heq1⟩ := diag_deficit m J (by omega)
  obtain ⟨f,hf0,hf1,heq2⟩ := diag_deficit m (J+1) (by omega)
  have neg : ((2:ℤ)^(2*m) - 2*m - 1 - mass (2*m) (low d t):ℤ) < 0 := by
    have hs : _ < (0:ℚ) := heq1.trans_lt (by linarith [end_small m hm e he1])
    dsimp only [d,t]
    exact_mod_cast neg_of_div_neg_left hs hc.le
  have pos : 0 < ((2:ℤ)^(2*m) - 2*m - 1 - mass (2*m) (low d (t-1)):ℤ) := by
    have hff : 0 ≤ (f:ℚ)/central m := div_nonneg (by exact_mod_cast hf0) hc.le
    have hs : 0 < (((2:ℤ)^(2*m)-2*m-1-mass (2*m) (low (3*(m:ℤ)-1) (2*(m:ℤ)-(J+1:ℕ))):ℤ):ℚ) /
        central m := by rw [heq2];linarith
    have hz := (div_pos_iff_of_pos_right hc).mp hs
    rw [←Int.cast_zero,Int.cast_lt] at hz
    have ht : t-1=2*(m:ℤ)-(J+1:ℕ) := by dsimp [t];omega
    rw [ht];exact hz
  by_cases small : u < d ∨ u=d ∧ v < t
  · have ht := mass_mono (2*m) (low u v) (low d (t-1)) (by intro p hp;unfold low;omega)
    omega
  · have ht := mass_mono (2*m) (low d t) (low u v) (by intro p hp;unfold low;omega)
    omega

set_option maxRecDepth 12000 in
theorem of_brackets (h : ∀ m, 151 ≤ m → ∃ J,
    tail m 1 (J+1) < base m ∧ base m+1/(m:ℚ)^5 < tail m 1 J) :
    OMA.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro n hn hp u v
  obtain ⟨m,rfl⟩ : ∃ m,n=2*m := ⟨n/2,by omega⟩
  obtain ⟨J,h₁,h₂⟩ := h m (by omega)
  exact excluded_at m J (by omega) h₁ h₂ u v
end PascalDiagonal

/-! Initial values of the three normalized binomial rows. -/
open Finset
namespace PascalDiagonal

theorem seed_1_0 (m : ℕ) (hm : 151 ≤ m) :
    q m 1 0 = (let m : ℚ := m; m/(m + 1)) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [q_start _ _ (by omega)]
  simp [starts,prod_range_succ,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_sub (show 2 ≤ m by omega)]
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_1_1 (m : ℕ) (hm : 151 ≤ m) :
    q m 1 1 = (let m : ℚ := m; 1/2) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 1=0+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_1_0 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_1_2 (m : ℕ) (hm : 151 ≤ m) :
    q m 1 2 = (let m : ℚ := m; (m - 2)*(m - 1)/(2*(m + 1)*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 2=1+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_1_1 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_1_3 (m : ℕ) (hm : 151 ≤ m) :
    q m 1 3 = (let m : ℚ := m; (m - 4)*(m - 3)*(m - 2)/(4*(m + 1)*(m + 2)*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 3=2+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_1_2 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_2_0 (m : ℕ) (hm : 151 ≤ m) :
    q m 2 0 = (let m : ℚ := m; m*(m - 1)/((m + 1)*(m + 2))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [q_start _ _ (by omega)]
  simp [starts,prod_range_succ,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_sub (show 2 ≤ m by omega)]
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_2_1 (m : ℕ) (hm : 151 ≤ m) :
    q m 2 1 = (let m : ℚ := m; 1/2) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 1=0+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_2_0 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_2_2 (m : ℕ) (hm : 151 ≤ m) :
    q m 2 2 = (let m : ℚ := m; (m - 1)/(2*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 2=1+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_2_1 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_2_3 (m : ℕ) (hm : 151 ≤ m) :
    q m 2 3 = (let m : ℚ := m; (m - 3)*(m - 2)/(4*(m + 1)*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 3=2+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_2_2 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_3_0 (m : ℕ) (hm : 151 ≤ m) :
    q m 3 0 = (let m : ℚ := m; m*(m - 2)*(m - 1)/((m + 1)*(m + 2)*(m + 3))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [q_start _ _ (by omega)]
  simp [starts,prod_range_succ,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_sub (show 2 ≤ m by omega)]
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_3_1 (m : ℕ) (hm : 151 ≤ m) :
    q m 3 1 = (let m : ℚ := m; (m - 1)/(2*(m + 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 1=0+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_3_0 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_3_2 (m : ℕ) (hm : 151 ≤ m) :
    q m 3 2 = (let m : ℚ := m; m/(2*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 2=1+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_3_1 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring

theorem seed_3_3 (m : ℕ) (hm : 151 ≤ m) :
    q m 3 3 = (let m : ℚ := m; (m - 2)/(4*(2*m - 1))) := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  rw [show 3=2+1 by decide,q_step _ _ _ (by omega) (by omega),
      seed_3_2 _ hm,ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  push_cast
  all_goals try dsimp
  all_goals field_simp (disch := first | positivity | linarith) <;> ring
end PascalDiagonal

/-! Monotonicity in the triangle height. -/
open Finset
namespace PascalDiagonal

def headBase (m : ℚ) := (3*m^2+7*m-8)/(4*(m+1)*(2*m-1))

theorem base_eq (m : ℕ) (hm : 151 ≤ m) :
    base m = headBase m-2*tail m 2 4-tail m 3 4 := by
  have hmp : (151:ℚ) ≤ m := by exact_mod_cast hm
  unfold base headBase
  rw [tail_step m 2 1 (by omega),tail_step m 2 2 (by omega),tail_step m 2 3 (by omega),
      tail_step m 3 1 (by omega),tail_step m 3 2 (by omega),tail_step m 3 3 (by omega)]
  rw [seed_2_1 m hm,seed_2_2 m hm,seed_2_3 m hm,seed_3_1 m hm,seed_3_2 m hm,seed_3_3 m hm]
  field_simp (disch := first | positivity | linarith) <;> ring

theorem q_height23 (m c : ℕ) (hm : 151 ≤ m) (hc : c=2 ∨ c=3) :
    q m c 3 ≤ q (m+1) c 3 := by
  obtain ⟨k,rfl⟩ : ∃ k,m=k+151 := ⟨m-151,by omega⟩
  have hk : 0 ≤ (k:ℚ) := by positivity
  rcases hc with rfl|rfl
  · rw [seed_2_3 _ (by omega),seed_2_3 _ (by omega)]
    push_cast
    apply (div_le_div_iff₀ (by apply mul_pos (by positivity);linarith) (by apply mul_pos (by positivity);linarith)).mpr
    apply sub_nonneg.mp;ring_nf;positivity
  · rw [seed_3_3 _ (by omega),seed_3_3 _ (by omega)]
    push_cast
    apply (div_le_div_iff₀ (by apply mul_pos (by norm_num);linarith) (by apply mul_pos (by norm_num);linarith)).mpr
    apply sub_nonneg.mp;ring_nf;positivity

theorem base_mono (m : ℕ) (hm : 151 ≤ m) : base (m+1) ≤ base m := by
  rw [base_eq _ (by omega),base_eq _ hm]
  have H (c : ℕ) (hc : c=2 ∨ c=3) : tail m c 4 ≤ tail (m+1) c 4 := by
    apply tail_mono_height
    intro i
    have hd := q_height23 _ _ hm hc
    have e := q_mono_from m c 3 (by omega) (by omega) (by omega) hd (1+i)
    simpa only [←Nat.add_assoc] using e
  have Hh : headBase (m+1:ℕ) ≤ headBase m := by
    obtain ⟨k,rfl⟩ : ∃ k,m=k+151 := ⟨m-151,by omega⟩
    unfold headBase;push_cast
    have hk : 0 ≤ (k:ℚ) := by positivity
    apply (div_le_div_iff₀ (by apply mul_pos (by positivity);linarith) (by apply mul_pos (by positivity);linarith)).mpr
    apply sub_nonneg.mp;ring_nf;positivity
  linarith [H 2 (Or.inl rfl),H 3 (Or.inr rfl)]

theorem one_tail_step_height (m J : ℕ) (hm : 151 ≤ m) (hj : 1 ≤ J) :
    tail m 1 J ≤ tail (m+1) 1 J := by
  apply tail_mono_height
  intro i
  have hh : q m 1 1 ≤ q (m+1) 1 1 := by rw [seed_1_1 _ hm,seed_1_1 _ (by omega)]
  have hd := q_mono_from m 1 1 (by omega) (by omega) (by omega) hh (J+i-1)
  simpa only [show 1+(J+i-1)=J+i by omega] using hd

def gap (m J : ℕ) := base m-tail m 1 J
def upperGap (m J : ℕ) := gap m J+1/(m:ℚ)^5

theorem gaps_antitone (a b J : ℕ) (ha : 151 ≤ a) (hab : a ≤ b) (hj : 1 ≤ J) :
    gap b J ≤ gap a J ∧ upperGap b J ≤ upperGap a J := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ m hm ih =>
    have hbase := base_mono m (by omega)
    have htail := one_tail_step_height m J (by omega) hj
    have hp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have he : 1/((m+1:ℕ):ℚ)^5 ≤ 1/(m:ℚ)^5 := by
      push_cast;apply one_div_le_one_div_of_le (by positivity);gcongr;linarith
    unfold upperGap gap at *;constructor <;> linarith [ih.1,ih.2]
end PascalDiagonal

/-! Polynomial bounds propagated by the binomial recurrence. -/
open Finset
namespace PascalDiagonal

def scaled (m c j : ℕ) := (2:ℚ)^j*q m c j
def den (m c j : ℚ) := (2*m-j)*(m+j+1-c)
def num (m c j : ℚ) := 2*(m-2*j+c)*(m-2*j+c-1)

theorem scaled_nonneg (m c j : ℕ) : 0 ≤ scaled m c j :=
  mul_nonneg (by positivity) (q_nonneg _ _ _)

theorem scaled_step (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ m) :
    scaled m c (j+1) = scaled m c j * (2*ratio m c j) := by
  unfold scaled;rw [q_step _ _ _ hc (by omega),pow_succ];ring

theorem scaled_le (m c j : ℕ) (hm : 4 ≤ m) (hc : c ≤ 3) : scaled m c j ≤ 8 := by
  have hq (i : ℕ) : q m c i ≤ 1 := by
    unfold q
    apply (div_le_iff₀ (show 0 < (central m:ℚ) by exact_mod_cast central_pos m)).mpr
    rw [one_mul]
    exact_mod_cast (Nat.choose_le_choose (m+i-c) (Nat.sub_le (2*m) i)).trans
      (Nat.choose_le_centralBinom _ m)
  induction j with
  | zero => simp [scaled];linarith [hq 0]
  | succ j ih =>
    by_cases hj : 3 ≤ j
    · rw [scaled_step _ _ _ hm (by omega)]
      calc
        _ ≤ scaled m c j*1 := by
          apply mul_le_mul_of_nonneg_left _ (scaled_nonneg m c j)
          linarith [ratio_half m c j hm hc hj]
        _ ≤ 8 := by simpa using ih
    · have hp : (2:ℚ)^(j+1) ≤ 8 := by interval_cases j <;> norm_num
      exact (mul_le_mul_of_nonneg_left (hq (j+1)) (by positivity)).trans (by simpa using hp)

theorem scaled_far (m c j : ℕ) (hm : 151 ≤ m) (hc : c ≤ 3) (hj : 2*j+12 ≤ m) :
    scaled m c (j+1)*den m c j = scaled m c j * num m c j := by
  have hs : (2:ℚ)*j+12 ≤ m := by exact_mod_cast hj
  have hcc : (c:ℚ) ≤ 3 := by exact_mod_cast hc
  have hjp : (0:ℚ) ≤ j := by positivity
  rw [scaled_step _ _ _ (by omega) (by omega),ratio_inside _ _ _ (by omega) (by omega) (by omega)]
  unfold den num;field_simp (disch := first | positivity | linarith) <;> ring

def fits (P rad : ℚ → ℚ → ℚ) (k m c j : ℕ) : Prop :=
  P m j-rad m j ≤ (m:ℚ)^k * scaled m c j ∧ (m:ℚ)^k * scaled m c j ≤ P m j+rad m j

theorem fits_all (P rad : ℚ → ℚ → ℚ) (k c : ℕ) (hc : c ≤ 3)
    (near : ∀ (m j : ℚ), 151 ≤ m → m ≤ 3*(j+4) →
      P m j-rad m j ≤ 0 ∧ 8*m^k ≤ P m j+rad m j)
    (far : ∀ (m j : ℚ), 3 ≤ j → 2*j+12 ≤ m →
      (P m (j+1)-rad m (j+1))*den m c j ≤ (P m j-rad m j)*num m c j ∧
      (P m j+rad m j)*num m c j ≤ (P m (j+1)+rad m (j+1))*den m c j)
    (start : ∀ (m j : ℕ), 151 ≤ m → j ≤ 3 → fits P rad k m c j)
    (m j : ℕ) (hm : 151 ≤ m) : fits P rad k m c j := by
  induction j with
  | zero => exact start _ _ hm (by omega)
  | succ j ih =>
    by_cases hj : j < 3
    · exact start _ _ hm (by omega)
    by_cases hf : 2*j+12 ≤ m
    · have hc' : (c:ℚ) ≤ 3 := by exact_mod_cast hc
      have hj' : (3:ℚ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
      have hf' : (2:ℚ)*j+12 ≤ m := by exact_mod_cast hf
      have hden : 0 < den m c j := by unfold den;apply mul_pos <;> linarith
      have hnum : 0 ≤ num m c j := by
        unfold num;apply mul_nonneg;apply mul_nonneg (by norm_num);all_goals linarith [Nat.cast_nonneg (α:=ℚ) c]
      obtain ⟨hl,hu⟩ := far _ _ hj' hf'
      have hstep := scaled_far m c j hm hc hf
      have hs : ((m:ℚ)^k * scaled m c (j+1))*den m c j =
          ((m:ℚ)^k * scaled m c j)*num m c j := by simpa only [mul_assoc,hstep]
      unfold fits at ih ⊢
      push_cast
      exact ⟨(le_of_mul_le_mul_right (hl.trans ((mul_le_mul_of_nonneg_right ih.1 hnum).trans_eq hs.symm)) hden),
        le_of_mul_le_mul_right (hs.trans_le ((mul_le_mul_of_nonneg_right ih.2 hnum).trans hu)) hden⟩
    · obtain ⟨hl,hu⟩ := near m (j+1:ℕ) (by exact_mod_cast hm) (by exact_mod_cast (show m ≤ 3*((j+1)+4) by omega))
      refine ⟨hl.trans (mul_nonneg (by positivity) (scaled_nonneg _ _ _)),?_⟩
      exact (mul_le_mul_of_nonneg_left (scaled_le _ _ _ (by omega) hc) (by positivity)).trans (by simpa only [mul_comm] using hu)
end PascalDiagonal

/-! Summation of the bounds along a diagonal. -/
namespace PascalDiagonal

def scaledTail (m c j : ℕ) := (2:ℚ)^j * tail m c j

theorem scaledTail_step (m c j : ℕ) (hc : c ≤ m) :
    scaledTail m c j = scaled m c j + scaledTail m c (j+1)/2 := by
  unfold scaledTail scaled;rw [tail_step m c j hc,pow_succ];ring

theorem sum_envelopes (P rad W E : ℚ → ℚ → ℚ) (k c : ℕ) (hc : c ≤ 3)
    (pointwise : ∀ m j, 151 ≤ m → fits P rad k m c j)
    (recW : ∀ m j, W m j=P m j+W m (j+1)/2)
    (recE : ∀ m j, E m j=rad m j+E m (j+1)/2)
    (near : ∀ (m j : ℚ), 151 ≤ m → m ≤ 3*(j+4) → W m j-E m j ≤ 0 ∧ 0 ≤ W m j+E m j)
    (m j : ℕ) (hm : 151 ≤ m) :
      W m j-E m j ≤ (m:ℚ)^k*scaledTail m c j ∧ (m:ℚ)^k*scaledTail m c j ≤ W m j+E m j := by
  by_cases hj : 2*m < j
  · simp only [scaledTail,tail_zero m c j (by omega) hj,mul_zero]
    exact near _ _ (by exact_mod_cast hm) (by exact_mod_cast (show m ≤ 3*(j+4) by omega))
  · have h := sum_envelopes P rad W E k c hc pointwise recW recE near m (j+1) hm
    have p := pointwise m j hm
    unfold fits at p
    push_cast at h
    rw [recW _ (j:ℚ),recE _ (j:ℚ),scaledTail_step _ _ _ (by omega),mul_add,mul_div_assoc']
    constructor <;> linarith [h.1,h.2,p.1,p.2]
termination_by 2*m+1-j
decreasing_by omega
end PascalDiagonal

/-! Quadratic expansion for the boundary tail. -/
namespace PascalDiagonal

def P1 (m j : ℚ) : ℚ := 81*j^4*m/32 - 135*j^3*m/16 - 9*j^2*m^2/4 + 327*j^2*m/32 + 13*j*m^2/4 - 85*j*m/16 + m^3 - m^2 + m
def R1 (_m j : ℚ) : ℚ := 1048576*(j + 4)^6
def W1 (m j : ℚ) : ℚ := 81*j^4*m/16 + 27*j^3*m/8 - 9*j^2*m^2/2 + 975*j^2*m/16 - 5*j*m^2/2 + 1133*j*m/8 + 2*m^3 - 9*m^2 + 213*m
def E1 (_m j : ℚ) : ℚ := 2097152*j^6 + 62914560*j^5 + 849346560*j^4 + 6752829440*j^3 + 34068234240*j^2 + 105004400640*j + 155329757184
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem near1 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    P1 m j-R1 m j ≤ 0 ∧ 8*m^3 ≤ P1 m j+R1 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold P1 R1;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem end1 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    W1 m j-E1 m j ≤ 0 ∧ 0 ≤ W1 m j+E1 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold W1 E1;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem far1 (m j : ℚ) (hj : 3 ≤ j) (hm : 2*j+12 ≤ m) :
    (P1 m (j+1)-R1 m (j+1))*den m 1 j ≤ (P1 m j-R1 m j)*num m 1 j ∧
    (P1 m j+R1 m j)*num m 1 j ≤ (P1 m (j+1)+R1 m (j+1))*den m 1 j := by
  let x := j-3
  let y := m-2*j-12
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=x+3 := by dsimp [x];ring
  have h₂ : m=2*(x+3)+12+y := by dsimp [x,y];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp <;> unfold P1 R1 den num <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem start1 (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 3) : fits P1 R1 3 m 1 j := by
  obtain ⟨x,rfl⟩ : ∃ x,m=x+151 := ⟨m-151,by omega⟩
  have hx : (0:ℚ) ≤ x := by positivity
  unfold fits scaled
  interval_cases j
  · rw [seed_1_0 _ hm]
    unfold P1 R1;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_1_1 _ hm]
    unfold P1 R1;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_1_2 _ hm]
    unfold P1 R1;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_1_3 _ hm]
    unfold P1 R1;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem sum1 (m j : ℕ) (hm : 151 ≤ m) : W1 m j-E1 m j ≤ (m:ℚ)^3*scaledTail m 1 j ∧
    (m:ℚ)^3*scaledTail m 1 j ≤ W1 m j+E1 m j := by
  apply sum_envelopes P1 R1 W1 E1 3 1 (by decide) _ _ _ end1 m j hm
  · exact fits_all _ _ _ _ (by decide) near1 far1 start1
  · intro m j;unfold W1 P1;ring
  · intro m j;unfold E1 R1;ring
end PascalDiagonal

/-! Cubic expansion for the first interior tail. -/
namespace PascalDiagonal

def P2 (m j : ℚ) : ℚ := -243*j^6*m/128 + 2349*j^5*m/128 + 81*j^4*m^2/32 - 9207*j^4*m/128 - 243*j^3*m^2/16 + 18707*j^3*m/128 - 9*j^2*m^3/4 + 1047*j^2*m^2/32 - 10395*j^2*m/64 + 25*j*m^3/4 - 481*j*m^2/16 + 375*j*m/4 + m^4 - 4*m^3 + 10*m^2 - 22*m
def R2 (_m j : ℚ) : ℚ := 33554432*(j + 4)^8
def W2 (m j : ℚ) : ℚ := -243*j^6*m/64 + 891*j^5*m/64 + 81*j^4*m^2/16 - 8397*j^4*m/64 - 81*j^3*m^2/8 - 10831*j^3*m/64 - 9*j^2*m^3/2 + 1047*j^2*m^2/16 - 3075*j^2*m/2 + 7*j*m^3/2 + 485*j*m^2/8 - 61971*j*m/16 + 2*m^4 - 9*m^3 + 141*m^2 - 5745*m
def E2 (_m j : ℚ) : ℚ := 67108864*j^8 + 2684354560*j^7 + 50734301184*j^6 + 605053517824*j^5 + 5087522979840*j^4 + 31361314324480*j^3 + 139175462436864*j^2 + 404930053537792*j + 585610939072512
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem near2 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    P2 m j-R2 m j ≤ 0 ∧ 8*m^4 ≤ P2 m j+R2 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold P2 R2;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem end2 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    W2 m j-E2 m j ≤ 0 ∧ 0 ≤ W2 m j+E2 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold W2 E2;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem far2 (m j : ℚ) (hj : 3 ≤ j) (hm : 2*j+12 ≤ m) :
    (P2 m (j+1)-R2 m (j+1))*den m 2 j ≤ (P2 m j-R2 m j)*num m 2 j ∧
    (P2 m j+R2 m j)*num m 2 j ≤ (P2 m (j+1)+R2 m (j+1))*den m 2 j := by
  let x := j-3
  let y := m-2*j-12
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=x+3 := by dsimp [x];ring
  have h₂ : m=2*(x+3)+12+y := by dsimp [x,y];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp <;> unfold P2 R2 den num <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem start2 (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 3) : fits P2 R2 4 m 2 j := by
  obtain ⟨x,rfl⟩ : ∃ x,m=x+151 := ⟨m-151,by omega⟩
  have hx : (0:ℚ) ≤ x := by positivity
  unfold fits scaled
  interval_cases j
  · rw [seed_2_0 _ hm]
    unfold P2 R2;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_2_1 _ hm]
    unfold P2 R2;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_2_2 _ hm]
    unfold P2 R2;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_2_3 _ hm]
    unfold P2 R2;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem sum2 (m j : ℕ) (hm : 151 ≤ m) : W2 m j-E2 m j ≤ (m:ℚ)^4*scaledTail m 2 j ∧
    (m:ℚ)^4*scaledTail m 2 j ≤ W2 m j+E2 m j := by
  apply sum_envelopes P2 R2 W2 E2 4 2 (by decide) _ _ _ end2 m j hm
  · exact fits_all _ _ _ _ (by decide) near2 far2 start2
  · intro m j;unfold W2 P2;ring
  · intro m j;unfold E2 R2;ring
end PascalDiagonal

/-! Cubic expansion for the second interior tail. -/
namespace PascalDiagonal

def P3 (m j : ℚ) : ℚ := -243*j^6*m/128 + 3321*j^5*m/128 + 81*j^4*m^2/32 - 18387*j^4*m/128 - 351*j^3*m^2/16 + 52799*j^3*m/128 - 9*j^2*m^3/4 + 2199*j^2*m^2/32 - 41517*j^2*m/64 + 37*j*m^3/4 - 1477*j*m^2/16 + 8493*j*m/16 + m^4 - 9*m^3 + 45*m^2 - 177*m
def R3 (_m j : ℚ) : ℚ := 33554432*(j + 4)^8
def W3 (m j : ℚ) : ℚ := -243*j^6*m/64 + 1863*j^5*m/64 + 81*j^4*m^2/16 - 12717*j^4*m/64 - 189*j^3*m^2/8 + 15701*j^3*m/64 - 9*j^2*m^3/2 + 1551*j^2*m^2/16 - 3039*j^2*m/2 + 19*j*m^3/2 - 331*j*m^2/8 - 30615*j*m/16 + 2*m^4 - 13*m^3 + 127*m^2 - 3715*m
def E3 (_m j : ℚ) : ℚ := 67108864*j^8 + 2684354560*j^7 + 50734301184*j^6 + 605053517824*j^5 + 5087522979840*j^4 + 31361314324480*j^3 + 139175462436864*j^2 + 404930053537792*j + 585610939072512
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem near3 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    P3 m j-R3 m j ≤ 0 ∧ 8*m^4 ≤ P3 m j+R3 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold P3 R3;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem end3 (m j : ℚ) (hm : 151 ≤ m) (hj : m ≤ 3*(j+4)) :
    W3 m j-E3 m j ≤ 0 ∧ 0 ≤ W3 m j+E3 m j := by
  let x := m-151
  let y := 3*(j+4)-m
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=(151+x+y)/3-4 := by dsimp [x,y];ring
  have h₂ : m=151+x := by dsimp [x];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp
  all_goals unfold W3 E3;ring_nf;positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem far3 (m j : ℚ) (hj : 3 ≤ j) (hm : 2*j+12 ≤ m) :
    (P3 m (j+1)-R3 m (j+1))*den m 3 j ≤ (P3 m j-R3 m j)*num m 3 j ∧
    (P3 m j+R3 m j)*num m 3 j ≤ (P3 m (j+1)+R3 m (j+1))*den m 3 j := by
  let x := j-3
  let y := m-2*j-12
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := by dsimp [y];linarith
  have h₁ : j=x+3 := by dsimp [x];ring
  have h₂ : m=2*(x+3)+12+y := by dsimp [x,y];ring
  rw [h₁,h₂]
  constructor <;> apply sub_nonneg.mp <;> unfold P3 R3 den num <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem start3 (m j : ℕ) (hm : 151 ≤ m) (hj : j ≤ 3) : fits P3 R3 4 m 3 j := by
  obtain ⟨x,rfl⟩ : ∃ x,m=x+151 := ⟨m-151,by omega⟩
  have hx : (0:ℚ) ≤ x := by positivity
  unfold fits scaled
  interval_cases j
  · rw [seed_3_0 _ hm]
    unfold P3 R3;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_3_1 _ hm]
    unfold P3 R3;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_3_2 _ hm]
    unfold P3 R3;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
  · rw [seed_3_3 _ hm]
    unfold P3 R3;push_cast
    constructor <;> apply sub_nonneg.mp <;> field_simp (disch := first | positivity | linarith) <;> ring_nf <;> positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem sum3 (m j : ℕ) (hm : 151 ≤ m) : W3 m j-E3 m j ≤ (m:ℚ)^4*scaledTail m 3 j ∧
    (m:ℚ)^4*scaledTail m 3 j ≤ W3 m j+E3 m j := by
  apply sum_envelopes P3 R3 W3 E3 4 3 (by decide) _ _ _ end3 m j hm
  · exact fits_all _ _ _ _ (by decide) near3 far3 start3
  · intro m j;unfold W3 P3;ring
  · intro m j;unfold E3 R3;ring
end PascalDiagonal

/-! Two polynomial bounds on the signed discrepancy. -/
namespace PascalDiagonal

def factorM (m S : ℚ) := 2*m^5*S*(m+1)
def lowerM (m j S : ℚ) := 2*m^5*S*(3*m+1)-
  m*S*(m+1)*(2*(W2 m 1+E2 m 1)+(W3 m 1+E3 m 1))-2*m^2*(m+1)*(W1 m j+E1 m j)
def upperM (m j S : ℚ) := 2*m^5*S*(3*m+1)-
  m*S*(m+1)*(2*(W2 m 1-E2 m 1)+(W3 m 1-E3 m 1))-2*m^2*(m+1)*(W1 m j-E1 m j)+2*S*(m+1)

theorem bounded_gap (m j : ℕ) (hm : 151 ≤ m) :
    lowerM m j ((2:ℚ)^j) ≤ gap m j*factorM m (2^j) ∧
    upperGap m j*factorM m (2^j) ≤ upperM m j (2^j) := by
  let S := (2:ℚ)^j
  let a := (m:ℚ)^4*scaledTail m 2 1
  let b := (m:ℚ)^4*scaledTail m 3 1
  let t := (m:ℚ)^3*scaledTail m 1 j
  let raw := 2*(m:ℚ)^5*S*(3*m+1)-m*S*(m+1)*(2*a+b)-2*m^2*(m+1)*t
  have hmp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs : (0:ℚ) ≤ S := by dsimp [S];positivity
  have r : gap m j*factorM m S=raw := by
    unfold gap base factorM
    dsimp [raw,S,a,b,t,scaledTail]
    field_simp <;> ring
  have ru : upperGap m j*factorM m S=raw+2*S*(m+1) := by
    unfold upperGap;rw [add_mul,r];unfold factorM;field_simp <;> ring
  obtain ⟨ta,tb⟩ := sum1 m j hm
  obtain ⟨aa,ab⟩ := sum2 m 1 hm
  obtain ⟨ba,bb⟩ := sum3 m 1 hm
  change _ ≤ t at ta;change t ≤ _ at tb
  change _ ≤ a at aa;change a ≤ _ at ab
  change _ ≤ b at ba;change b ≤ _ at bb
  change lowerM m j S ≤ gap m j*factorM m S ∧ upperGap m j*factorM m S ≤ upperM m j S
  rw [r,ru];unfold lowerM upperM;dsimp only [raw]
  norm_num only [Nat.cast_one] at aa ab ba bb
  constructor <;> gcongr

def shiftB (j : ℚ) := (9*j^2+5*j-96)/4
def need (j : ℚ) := 281474976710656 + 1048576*(j+4)^4

theorem need_double (j : ℕ) (hj : 52 ≤ j) : need (j+1:ℕ) ≤ 2*need j := by
  obtain ⟨k,rfl⟩ : ∃ k,j=k+52 := ⟨j-52,by omega⟩
  unfold need;push_cast;apply sub_nonneg.mp;ring_nf;positivity

theorem need_le (j : ℕ) (hj : 52 ≤ j) : need j ≤ (2:ℚ)^j := by
  induction j,hj using Nat.le_induction with
  | base => norm_num [need]
  | succ j hj ih =>
    rw [pow_succ'];exact (need_double _ hj).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
end PascalDiagonal

/-! Polynomial signs at the four possible half-integer offsets. -/
namespace PascalDiagonal
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem leftOne (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowerM (6*S+shiftB j+(-1)) j S := by
  have formula : lowerM (6*S+shiftB j+(-1)) j S = 31104*S^5 - 13122*S^4*j^4 - 8748*S^4*j^3 + 232794*S^4*j^2 - 150012*S^4*j + 1583712*S^4 - 905989347*S^3*j^6 - 27179113977*S^3*j^5 - 366917199246*S^3*j^4 - 2917222253361*S^3*j^3 - 14717480260527*S^3*j^2 - 45361898095302*S^3*j - 126084076276023216*S^3 - 16307631099*S^2*j^8/16 - 31142726883*S^2*j^7 - 3348762703443*S^2*j^6/8 - 3175989570936*S^2*j^5 - 221681812965723*S^2*j^4/16 - 24251487599601*S^2*j^3 - 377740224865195029*S^2*j^2/4 - 51989548016132625*S^2*j + 1029966216320123592*S^2 - 24461358075*S*j^10/64 - 761014931103*S*j^9/64 - 10193358642327*S*j^8/64 - 36805514839779*S*j^7/32 - 264731563873203*S*j^6/64 + 68883735642831*S*j^5/64 - 1128966286537361691*S*j^4/64 - 620165466013236765*S*j^3/32 + 1522225884734775391*S*j^2/4 + 424898229358957435*S*j/2 - 2103684617835823100*S - 97845255153*j^12/2048 - 1549208893077*j^11/1024 - 41391912858309*j^10/2048 - 141862067114315*j^9/1024 - 775504170716099*j^8/2048 + 1457677020465097*j^7/1024 + 32509717185006593*j^6/2048 + 43936708090110695*j^5/1024 - 19744318099269753*j^4/256 - 42381606844766355*j^3/64 - 11148170719619925*j^2/16 + 2441440206979250*j + 4659891449520000 := by
    unfold lowerM shiftB W1 W2 W3 E1 E2 E3;ring
  rw [formula]
  let x := j-52
  let y := S-need j
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+y := by rw [←h₁];dsimp [y];ring
  rw [h₁,h₂];unfold need;ring_nf;positivity
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem leftHalf (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    0 < lowerM (6*S+shiftB j+(-1/2)) j S := by
  have formula : lowerM (6*S+shiftB j+(-1/2)) j S = 15552*S^5 - 13122*S^4*j^4 - 8748*S^4*j^3 + 203634*S^4*j^2 - 166212*S^4*j + 1985472*S^4 - 905989347*S^3*j^6 - 27179113977*S^3*j^5 - 366917225490*S^3*j^4 - 2917222280577*S^3*j^3 - 14717479606479*S^3*j^2 - 45361897821306*S^3*j - 126084076279777512*S^3 - 16307631099*S^2*j^8/16 - 31142726883*S^2*j^7 - 3350574747747*S^2*j^6/8 - 3182784363099*S^2*j^5 - 223149476644155*S^2*j^4/16 - 24980792800212*S^2*j^3 - 377754942364291377*S^2*j^2/4 - 52000888493340426*S^2*j + 1008946611759974952*S^2 - 24461358075*S*j^10/64 - 761014931103*S*j^9/64 - 1275528811851*S*j^8/8 - 36971609492505*S*j^7/32 - 269197783730373*S*j^6/64 + 34970283414711*S*j^5/64 - 282278640936608385*S*j^4/16 - 620296752159086259*S*j^3/32 + 5963088790632126193*S*j^2/16 + 1665270674793937565*S*j/8 - 8074646597263401617*S/4 - 97845255153*j^12/2048 - 1549208893077*j^11/1024 - 41457143382705*j^10/2048 - 142876754017169*j^9/1024 - 802700941083659*j^8/2048 + 1359307538794685*j^7/1024 + 31797811484665621*j^6/2048 + 44005951769900881*j^5/1024 - 18040177019270295*j^4/256 - 81478518491487447*j^3/128 - 88061675784492403*j^2/128 + 146055093091295801*j/64 + 17528492591338897/4 := by
    unfold lowerM shiftB W1 W2 W3 E1 E2 E3;ring
  rw [formula]
  let x := j-52
  let y := S-need j
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+y := by rw [←h₁];dsimp [y];ring
  rw [h₁,h₂];unfold need;ring_nf;positivity
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem rightZero (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    upperM (6*S+shiftB j+(0)) j S < 0 := by
  have formula : -upperM (6*S+shiftB j+(0)) j S = 13122*S^4*j^4 + 8748*S^4*j^3 - 174474*S^4*j^2 + 182412*S^4*j - 2374272*S^4 - 905949981*S^3*j^6 - 27179065863*S^3*j^5 - 366918176106*S^3*j^4 - 2917222328367*S^3*j^3 - 14717475411489*S^3*j^2 - 45361904594850*S^3*j - 126084076259863248*S^3 - 16307276805*S^2*j^8/16 - 31142687517*S^2*j^7 - 3352392701325*S^2*j^6/8 - 3189579741378*S^2*j^5 - 224616977075997*S^2*j^4/16 - 25710097703418*S^2*j^3 - 377769660130447965*S^2*j^2/4 - 52012228953388722*S^2*j + 987927007364192436*S^2 - 24461003781*S*j^10/64 - 761014104417*S*j^9/64 - 10215117555687*S*j^8/64 - 37137715441329*S*j^7/32 - 273666093074865*S*j^6/64 + 984620812041*S*j^5/64 - 1129263823531320723*S*j^4/64 - 620431928882900211*S*j^3/32 + 1459316059429182311*S*j^2/4 + 407733328087437403*S*j/2 - 1935391713709932242*S - 97844192271*j^12/2048 - 1549207357803*j^11/1024 - 41522429373795*j^10/2048 - 143891500571177*j^9/1024 - 829925148373805*j^8/2048 + 1260496314606063*j^7/1024 + 31073965073100311*j^6/2048 + 44029914112565221*j^5/1024 - 16385587950450743*j^4/256 - 19559554917852915*j^3/32 - 678176139320169*j^2 + 2129811452208864*j + 4115618251711488 := by
    unfold upperM shiftB W1 W2 W3 E1 E2 E3;ring
  apply neg_pos.mp;rw [formula]
  let x := j-52
  let y := S-need j
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+y := by rw [←h₁];dsimp [y];ring
  rw [h₁,h₂];unfold need;ring_nf;positivity
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem rightHalf (j S : ℚ) (hj : 52 ≤ j) (hs : need j ≤ S) :
    upperM (6*S+shiftB j+(1/2)) j S < 0 := by
  have formula : -upperM (6*S+shiftB j+(1/2)) j S = 15552*S^5 + 13122*S^4*j^4 + 8748*S^4*j^3 - 145314*S^4*j^2 + 198612*S^4*j - 2750112*S^4 - 905949981*S^3*j^6 - 27179065863*S^3*j^5 - 366918149862*S^3*j^4 - 2917222301151*S^3*j^3 - 14717476026657*S^3*j^2 - 45361904847246*S^3*j - 126084076256625192*S^3 - 16307276805*S^2*j^8/16 - 31142687517*S^2*j^7 - 3354204535677*S^2*j^6/8 - 3196374494175*S^2*j^5 - 226084654724013*S^2*j^4/16 - 26439403636089*S^2*j^3 - 377784377588147373*S^2*j^2/4 - 52023569427011409*S^2*j + 966907402761825360*S^2 - 24461003781*S*j^10/64 - 761014104417*S*j^9/64 - 5112994487571*S*j^8/32 - 37303809665403*S*j^7/32 - 278137162834863*S*j^6/64 - 33073810239375*S*j^5/64 - 564707028651415125*S*j^4/32 - 620570994158862837*S*j^3/32 + 5711429865365387027*S*j^2/16 + 1596580828303461099*S*j/8 - 7415499233580319165*S/4 - 97844192271*j^12/2048 - 1549207357803*j^11/1024 - 41587658481015*j^10/2048 - 144906185715683*j^9/1024 - 857179971705317*j^8/2048 + 1161240930940987*j^7/1024 + 30338228349043715*j^6/2048 + 44008529735702267*j^5/1024 - 14780953553733313*j^4/256 - 75043642884484971*j^3/128 - 85426293648578793*j^2/128 + 127000657252350175*j/64 + 30881116169292555/8 := by
    unfold upperM shiftB W1 W2 W3 E1 E2 E3;ring
  apply neg_pos.mp;rw [formula]
  let x := j-52
  let y := S-need j
  have hx : 0 ≤ x := by dsimp [x];linarith
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  have h₁ : j=x+52 := by dsimp [x];ring
  have h₂ : S=need (x+52)+y := by rw [←h₁];dsimp [y];ring
  rw [h₁,h₂];unfold need;ring_nf;positivity
end PascalDiagonal

/-! A pair of adjacent integer heights with opposite signs for each large boundary index. -/
namespace PascalDiagonal

def twicePivot (j : ℕ) := 12*2^j+7*j+9*j.choose 2
def pivot (j : ℕ) := (twicePivot j-49)/2

theorem pivot_ge (j : ℕ) (hj : 52 ≤ j) : 151 ≤ pivot j ∧ j ≤ pivot j := by
  unfold pivot twicePivot;omega

theorem pivot_sides (j : ℕ) (hj : 52 ≤ j) :
    ((pivot j:ℕ):ℚ) = 6*(2:ℚ)^j+shiftB j-1 ∨
    ((pivot j:ℕ):ℚ) = 6*(2:ℚ)^j+shiftB j-1/2 := by
  have hh := Nat.choose_succ_right_eq j 1
  simp only [Nat.reduceAdd,Nat.choose_one_right] at hh
  have bin : (j.choose 2:ℚ)*2=(j:ℚ)*(j-1) := by
    have h := congrArg (fun x:ℕ => (x:ℚ)) hh
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_one] using h
  have hbig : 49 ≤ twicePivot j := by unfold twicePivot;omega
  have hcases : 2*pivot j+50=twicePivot j ∨ 2*pivot j+49=twicePivot j := by unfold pivot;omega
  have eq : (twicePivot j:ℚ)=12*(2:ℚ)^j+2*shiftB j+48 := by
    unfold twicePivot shiftB;push_cast;linarith
  rcases hcases with h|h
  · left
    have h' : (2:ℚ)*pivot j+50=twicePivot j := by exact_mod_cast h
    linarith
  · right
    have h' : (2:ℚ)*pivot j+49=twicePivot j := by exact_mod_cast h
    linarith

theorem pivot_signs (j : ℕ) (hj : 52 ≤ j) :
    0 < gap (pivot j) j ∧ upperGap (pivot j+1) j < 0 := by
  let S := (2:ℚ)^j
  have hS : 0 < S := by dsimp [S];positivity
  have hj' : (52:ℚ) ≤ j := by exact_mod_cast hj
  have hs := need_le j hj
  have hm := (pivot_ge j hj).1
  have pos := (bounded_gap (pivot j) j hm).1
  have neg := (bounded_gap (pivot j+1) j (by omega)).2
  have hf (n : ℕ) (hn : 151 ≤ n) : 0 < factorM n S := by
    have hnp : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold factorM;positivity
  have x : 0 < lowerM (pivot j) j S ∧ upperM (pivot j+1:ℕ) j S < 0 := by
    rcases pivot_sides j hj with h|h
    · rw [Nat.cast_add,Nat.cast_one,h]
      rw [show 6*(2:ℚ)^j+shiftB j-1+1=6*(2:ℚ)^j+shiftB j+0 by ring]
      exact ⟨by simpa only [sub_eq_add_neg] using leftOne j S hj' hs,rightZero j S hj' hs⟩
    · rw [Nat.cast_add,Nat.cast_one,h]
      rw [show 6*(2:ℚ)^j+shiftB j-1/2+1=6*(2:ℚ)^j+shiftB j+1/2 by ring]
      exact ⟨by convert leftHalf j S hj' hs using 2 <;> dsimp [S] <;> ring,rightHalf j S hj' hs⟩
  constructor
  · by_contra! nh
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg nh (hf _ hm).le)) (x.1.trans_le pos)
  · by_contra! nh
    exact (not_lt_of_ge (mul_nonneg nh (hf _ (by omega)).le)) (neg.trans_lt x.2)

theorem separated_by (m J M : ℕ) (hm : 151 ≤ m) (hM : 151 ≤ M) (hJ : 1 ≤ J)
    (hp : 0 < gap M J) (hn : upperGap (M+1) J < 0) : 0 < gap m J ∨ upperGap m J < 0 := by
  by_cases h : m ≤ M
  · exact Or.inl (hp.trans_le (gaps_antitone m M J hm h hJ).1)
  · exact Or.inr (((gaps_antitone (M+1) m J (by omega) (by omega) hJ).2).trans_lt hn)
end PascalDiagonal

/-! Outward-rounded dyadic computation for the early boundary indices. -/
namespace PascalDiagonal

def unit : ℕ := 2^216
def cap : ℕ := 216

def steps (m c J : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,2*unit)
  | k+1 =>
    let j := cap-(k+1)
    let p := steps m c J k
    let n := (m+c-2*j)*(m+c-(2*j+1))
    let d := (2*m-j)*(m+j+1-c)
    let inc := if J ≤ j then unit else 0
    (inc + p.1*n/d,inc + p.2*n/d+1)

def initialNum (m c : ℕ) : ℕ := match c with
  | 1 => m
  | 2 => m*(m-1)
  | _ => m*(m-2)*(m-1)

def initialDen (m c : ℕ) : ℕ := match c with
  | 1 => m+1
  | 2 => (m+1)*(m+2)
  | _ => (m+1)*(m+2)*(m+3)

def evalTail (m c J : ℕ) : ℕ × ℕ :=
  let p := steps m c J cap
  (p.1*initialNum m c/initialDen m c,p.2*initialNum m c/initialDen m c+1)

def posCert (m J : ℕ) : Bool :=
  let t := evalTail m 1 J
  let a := evalTail m 2 1
  let b := evalTail m 3 1
  decide ((2*a.2+b.2+t.2)*(m+1) < (3*m+1)*unit)

def negCert (m J : ℕ) : Bool :=
  let t := evalTail m 1 J
  let a := evalTail m 2 1
  let b := evalTail m 3 1
  decide ((3*m+1)*unit*m^5+(m+1)*unit < (2*a.1+b.1+t.1)*(m+1)*m^5)

end PascalDiagonal

/-! Soundness of the dyadic computation. -/
namespace PascalDiagonal

theorem round_nat (p n d : ℕ) (hd : 0 < d) :
    ((p*n/d:ℕ):ℚ) ≤ (p:ℚ)*(n/d) ∧ (p:ℚ)*(n/d) ≤ ((p*n/d:ℕ):ℚ)+1 := by
  have hh : (0:ℚ) < d := by exact_mod_cast hd
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hh).mpr;exact_mod_cast Nat.div_mul_le_self (p*n) d
  · apply (div_le_iff₀ hh).mpr
    have hs := (Nat.lt_mul_div_succ (p*n) hd).le
    rw [Nat.mul_comm d] at hs
    exact_mod_cast hs

theorem step_enclosure (m c J k : ℕ) (hm : 151 ≤ m) (hc : c ≤ 3) (hk : k ≤ cap) :
    ((steps m c J k).1:ℚ)*q m c (cap-k) ≤ (unit:ℚ)*tail m c (max J (cap-k)) ∧
    (unit:ℚ)*tail m c (max J (cap-k)) ≤ ((steps m c J k).2:ℚ)*q m c (cap-k) := by
  induction k with
  | zero =>
    simp only [steps,Nat.cast_zero,zero_mul,Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat]
    constructor
    · exact mul_nonneg (by positivity) (tail_nonneg _ _ _)
    · have le := tail_mono_in_j m c (by omega) (le_max_right J cap)
      have he := tail_le_double m c cap (by omega) hc (by decide)
      calc
        _ ≤ (unit:ℚ)*(2*q m c cap) := mul_le_mul_of_nonneg_left (le.trans he) (by positivity)
        _ = _ := by ring
  | succ k ih =>
    let j := cap-(k+1)
    let n := (m+c-2*j)*(m+c-(2*j+1))
    let d := (2*m-j)*(m+j+1-c)
    let L := (steps m c J k).1
    let H := (steps m c J k).2
    have hj : j+1=cap-k := by dsimp [j];omega
    have hjb : j ≤ 216 := by dsimp [j,cap];omega
    have hdp : 0 < d := by dsimp [d];apply Nat.mul_pos <;> omega
    have hs : ratio m c j = (n:ℚ)/d := by
      dsimp [ratio,n,d];push_cast;ring
    have hqn : q m c (cap-k) = q m c j*((n:ℚ)/d) := by
      rw [←hj,q_step _ _ _ (by omega) (by omega),hs]
    have hh := ih (by omega)
    change (L:ℚ)*_ ≤ _ ∧ _ ≤ (H:ℚ)*_ at hh
    rw [hqn,←hj] at hh
    have rl := mul_le_mul_of_nonneg_right (round_nat L n d hdp).1 (q_nonneg m c j)
    have rh := mul_le_mul_of_nonneg_right (round_nat H n d hdp).2 (q_nonneg m c j)
    change (((if J ≤ j then unit else 0)+L*n/d:ℕ):ℚ)*q m c j ≤ _ ∧
      _ ≤ (((if J ≤ j then unit else 0)+H*n/d+1:ℕ):ℚ)*q m c j
    change _ ≤ (unit:ℚ)*tail m c (max J j) ∧ (unit:ℚ)*tail m c (max J j) ≤ _
    by_cases hle : J ≤ j
    · simp only [if_pos hle,max_eq_right hle,Nat.cast_add,Nat.cast_one]
      rw [max_eq_right (by omega : J ≤ j+1)] at hh
      rw [tail_step m c j (by omega),mul_add]
      constructor <;> linarith [hh.1,hh.2]
    · have hjm : j+1 ≤ J := by omega
      simp only [if_neg hle,zero_add,Nat.cast_add,Nat.cast_one,max_eq_left (by omega : j ≤ J)]
      rw [max_eq_left hjm] at hh
      constructor <;> linarith [hh.1,hh.2]

theorem numerator_seed (m c : ℕ) (hm : 151 ≤ m) (hc : c=1 ∨ c=2 ∨ c=3) :
    0 < initialDen m c ∧ q m c 0=(initialNum m c:ℚ)/initialDen m c := by
  rcases hc with rfl|rfl|rfl
  all_goals constructor
  case inl.left => change 0 < m+1;omega
  case inr.inl.left => change 0 < (m+1)*(m+2);positivity
  case inr.inr.left => change 0 < (m+1)*(m+2)*(m+3);positivity
  · rw [seed_1_0 _ hm];simp [initialNum,initialDen]
  · rw [seed_2_0 _ hm];simp [initialNum,initialDen,Nat.cast_sub (show 1 ≤ m by omega)]
  · rw [seed_3_0 _ hm];simp [initialNum,initialDen,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub (show 2 ≤ m by omega)]

theorem enclosed (m c J : ℕ) (hm : 151 ≤ m) (hc : c=1 ∨ c=2 ∨ c=3) :
    ((evalTail m c J).1:ℚ) ≤ (unit:ℚ)*tail m c J ∧ (unit:ℚ)*tail m c J ≤ ((evalTail m c J).2:ℚ) := by
  have e := step_enclosure m c J cap hm (by omega) le_rfl
  simp only [Nat.sub_self,Nat.max_zero] at e
  obtain ⟨hd,hs⟩ := numerator_seed m c hm hc
  rw [hs] at e
  have rl := round_nat (steps m c J cap).1 (initialNum m c) (initialDen m c) hd
  have rh := round_nat (steps m c J cap).2 (initialNum m c) (initialDen m c) hd
  exact ⟨rl.1.trans e.1,e.2.trans (by simpa only [evalTail,Nat.cast_add,Nat.cast_one] using rh.2)⟩

theorem sign_pos (m J : ℕ) (hm : 151 ≤ m) (h : posCert m J=true) : 0 < gap m J := by
  have hh := of_decide_eq_true h
  have hq : (2*((evalTail m 2 1).2:ℚ)+(evalTail m 3 1).2+(evalTail m 1 J).2)*(m+1) <
      (3*m+1)*(unit:ℚ) := by exact_mod_cast hh
  have u₁ := (enclosed m 1 J hm (by decide)).2
  have u₂ := (enclosed m 2 1 hm (by decide)).2
  have u₃ := (enclosed m 3 1 hm (by decide)).2
  have H : (unit:ℚ)*(2*tail m 2 1+tail m 3 1+tail m 1 J) <
      (3*(m:ℚ)+1)*unit/(m+1) := by
    apply lt_of_le_of_lt _ ((lt_div_iff₀ (by positivity)).mpr hq)
    linarith
  have hun : (0:ℚ) < unit := by norm_num [unit]
  unfold gap base
  rw [show (3*(m:ℚ)+1)*unit/(m+1)=(unit:ℚ)*((3*m+1)/(m+1)) by ring] at H
  have hpos := (mul_lt_mul_iff_right₀ hun).mp H
  have id : (3*(m:ℚ)+1)/(m+1) = 1+2*m/(m+1) := by field_simp;ring
  linarith

theorem sign_neg (m J : ℕ) (hm : 151 ≤ m) (h : negCert m J=true) : upperGap m J < 0 := by
  have hh := of_decide_eq_true h
  have hq : (3*(m:ℚ)+1)*unit*m^5+(m+1)*unit <
      (2*((evalTail m 2 1).1:ℚ)+(evalTail m 3 1).1+(evalTail m 1 J).1)*(m+1)*m^5 := by exact_mod_cast hh
  have u₁ := (enclosed m 1 J hm (by decide)).1
  have u₂ := (enclosed m 2 1 hm (by decide)).1
  have u₃ := (enclosed m 3 1 hm (by decide)).1
  have hm' : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hun : (0:ℚ) < unit := by norm_num [unit]
  have hl : (2*((evalTail m 2 1).1:ℚ)+(evalTail m 3 1).1+(evalTail m 1 J).1) ≤
      (2*tail m 2 1+tail m 3 1+tail m 1 J)*unit := by linarith
  have hfull := hq.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (m:ℚ)+1)) (by positivity))
  unfold upperGap gap base
  apply (mul_lt_mul_iff_left₀ (show 0 < (unit:ℚ)*(m+1)*m^5 by positivity)).mp
  rw [zero_mul]
  convert sub_neg.mpr hfull using 1 <;> field_simp (disch := positivity) <;> ring

end PascalDiagonal

/-! Kernel evaluation of the early transition heights. -/
namespace PascalDiagonal
set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem negative_four : upperGap 151 4 < 0 :=
  sign_neg 151 4 (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem small_thresholds (J : ℕ) (h₁ : 5 ≤ J) (h₂ : J < 52) :
    ∃ M, 151 ≤ M ∧ 0 < gap M J ∧ upperGap (M+1) J < 0 := by
  interval_cases J
  · exact ⟨227,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨443,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨857,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨1660,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨3236,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨6353,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨12547,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨24888,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨49523,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨98737,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨197108,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨393787,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨787079,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨1573591,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨3146539,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨6292356,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨12583906,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨25166916,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨50332842,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨100664597,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨201328005,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨402654713,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨805308017,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨1610614510,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨3221227376,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨6442452982,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨12884904064,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨25769806095,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨51539610019,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨103079217723,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨206158432983,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨412316863352,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨824633723934,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨1649267444936,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨3298534886774,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨6597069770281,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨13194139537121,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨26388279070621,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨52776558137437,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨105553116270882,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨211106232537580,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨422212465070778,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨844424930136972,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨1688849860269155,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨3377699720533311,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨6755399441061407,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
  · exact ⟨13510798882117379,by decide,sign_pos _ _ (by decide) (by decide),sign_neg _ _ (by decide) (by decide)⟩
end PascalDiagonal

/-! Adjacent cuts enclose half the total at every height. -/

namespace PascalDiagonal

theorem all_brackets (m : ℕ) (hm : 151 ≤ m) : ∃ J,
    tail m 1 (J+1) < base m ∧ base m+1/(m:ℚ)^5 < tail m 1 J := by
  have separate (J : ℕ) (hJ : 5 ≤ J) : 0 < gap m J ∨ upperGap m J < 0 := by
    by_cases hs : J < 52
    · obtain ⟨M,hM,hh,hl⟩ := small_thresholds J hJ hs
      exact separated_by m J M hm hM (by omega) hh hl
    · have h := pivot_signs J (by omega)
      exact separated_by m J _ hm (pivot_ge _ (by omega)).1 (by omega) h.1 h.2
  have four := ((gaps_antitone 151 m 4 (by decide) hm (by decide)).2).trans_lt negative_four
  have ex : ∃ J : ℕ, 5 ≤ J ∧ 0 < gap m J := by
    let J := m+52
    have hJ : 52 ≤ J := by dsimp [J];omega
    have hh := (pivot_signs J hJ).1
    exact ⟨J,by omega,hh.trans_le (gaps_antitone m (pivot J) J hm
      (le_trans (by dsimp [J];omega) (pivot_ge _ hJ).2) (by omega)).1⟩
  let k := Nat.find ex
  have hk : 5 ≤ k ∧ 0 < gap m k := Nat.find_spec ex
  let J := k-1
  have hsucc : J+1=k := by dsimp [J];omega
  have hJ4 : 4 ≤ J := by omega
  have hneg : upperGap m J < 0 := by
    by_cases e : J=4
    · simpa [e] using four
    · rcases separate J (by omega) with hp|hn
      · exact False.elim (Nat.find_min ex (show J < Nat.find ex by change J < k;omega) ⟨by omega,hp⟩)
      · exact hn
  refine ⟨J,?_,?_⟩
  · rw [hsucc];exact sub_pos.mp hk.2
  · unfold upperGap gap at hneg;linarith

end PascalDiagonal

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1.H1 :=
  PascalDiagonal.of_brackets PascalDiagonal.all_brackets
