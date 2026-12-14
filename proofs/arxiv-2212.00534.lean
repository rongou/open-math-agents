import OMAStatements.S_arxiv_2212_00534
import Mathlib

open OMA.S_arxiv_2212_00534
namespace WalkEstimate
private abbrev app {m} (s : Fin m → Bool) (b : Bool) : Fin (m+1) → Bool := Fin.snoc s b
private def v (b : Bool) : ℤ := if b then 1 else -1
private lemma pos {m t} (s : Fin m → Bool) (b : Bool) (ht : t ≤ m) : walkPos (app s b) t = walkPos s t := by
  simp [walkPos, Fin.sum_univ_castSucc, app, Nat.not_lt.mpr ht]
private lemma lastpos {m} (s : Fin m → Bool) (b : Bool) : walkPos (app s b) (m+1) = walkPos s m + v b := by
  simp [walkPos, Fin.sum_univ_castSucc, app, v, Fin.is_lt]
private def edge (x y : ℤ) : ℕ := if (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) then 1 else 0
private lemma cross {m} (s : Fin m → Bool) (b : Bool) : crossings (app s b) = crossings s + edge (walkPos s m) (walkPos s m + v b) := by
  unfold crossings
  rw [Finset.range_add_one, Finset.filter_insert]
  have H := Finset.filter_congr (s := Finset.range m) (p := fun t => (walkPos (app s b) t = 0 ∧ walkPos (app s b) (t+1) = 1) ∨ (walkPos (app s b) t = 1 ∧ walkPos (app s b) (t+1) = 0)) (fun t ht => by
    have ht' := Finset.mem_range.mp ht
    rw [pos s b (t:=t) (by omega), pos s b (t:=t+1) (by omega)])
  rw [pos s b le_rfl, lastpos, H]
  unfold edge
  split <;> simp [*]
private def cnt (m : ℕ) (x : ℤ) (c : ℕ) := (Finset.univ.filter fun s : Fin m → Bool => walkPos s m = x ∧ c ≤ crossings s).card
private lemma step (m) (x : ℤ) (c) : cnt (m+1) x c = cnt m (x-1) (c-edge (x-1) x) + cnt m (x+1) (c-edge (x+1) x) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro s hs <;> change (if walkPos (app s _) (m+1) = x ∧ c ≤ crossings (app s _) then 1 else 0) = _ <;> rw [lastpos,cross] <;> simp only [v,if_true,Bool.false_eq_true,if_false] <;> split_ifs <;> first | rfl | (exfalso; grind)
private def W : ℕ → ℤ → ℕ
  | 0,x => if x=0 then 1 else 0
  | m+1,x => W m (x-1) + W m (x+1)
private lemma sym (m) (x : ℤ) : W m (-x) = W m x := by
  induction m generalizing x with
  | zero => simp [W]
  | succ m ih => rw [W,W,show -x-1 = -(x+1) by ring,show -x+1 = -(x-1) by ring,ih,ih,add_comm]
private def img (x : ℤ) (c : ℕ) := if x ≤ 0 then x - 2*((((c+1)/2 : ℕ) : ℤ)) else x + 2*((c/2 : ℕ) : ℤ)
private lemma countW (m) (x : ℤ) (c) : cnt m x c = W m (img x c) := by
  induction m generalizing x c with
  | zero =>
    by_cases h : x=0 ∧ c=0
    · obtain ⟨rfl,rfl⟩ := h; simp [cnt, walkPos,crossings,W,img]
    · have H : img x c ≠ 0 := by unfold img; split_ifs <;> omega
      simp [cnt, walkPos,crossings,W,H,show ¬(0=x ∧ c=0) by omega]
  | succ m ih =>
    rw [step,ih,ih,W]
    have same (a b : ℤ) (h : a=b ∨ a= -b) : W m a = W m b := by rcases h with h|h <;> simp [h,sym]
    congr 1 <;> apply same <;> unfold img edge <;> split_ifs <;> omega
private lemma out (a : ℕ) (z : ℤ) (hz : z < -(a:ℤ)) : W a z = 0 := by
  induction a generalizing z with
  | zero => simp [W,show z ≠ 0 by omega]
  | succ a ha => rw [W,ha _ (by omega),ha _ (by omega)]
private lemma chooseW (m j : ℕ) : W m (2*j-m) = m.choose j := by
  induction m generalizing j with
  | zero => cases j <;> simp [W] <;> omega
  | succ m ih =>
    cases j with
    | zero =>
      rw [W,out m _ (by push_cast; omega),zero_add,Nat.choose_zero_right]
      convert ih 0 using 1 <;> first | simp | (congr 1 <;> push_cast <;> ring)
    | succ j => rw [W,Nat.choose_succ_succ,← ih j,← ih (j+1)]; congr 2 <;> push_cast <;> ring
private lemma monoW (m : ℕ) (x : ℤ) (hx : 0 ≤ x) : W m (x+2) ≤ W m x := by
  induction m generalizing x with
  | zero => simp [W,show x+2 ≠ 0 by omega]
  | succ m ih =>
    rw [W,W]; by_cases h : x=0
    · subst x; norm_num; rw [show (-1:ℤ) = -(1:ℤ) by rfl,sym]; have H := ih 1 (by decide); norm_num at H; omega
    · have A := ih (x-1) (by omega); have B := ih (x+1) (by omega); convert Nat.add_le_add A B using 2 <;> congr 1 <;> ring
private lemma multiMono (m d : ℕ) (x : ℤ) (hx : 0 ≤ x) : W m (x+2*d) ≤ W m x := by
  induction d with
  | zero => simp
  | succ d ih => push_cast; rw [show x+2*((d:ℤ)+1) = (x+2*d)+2 by ring]; exact (monoW _ _ (by positivity)).trans ih
private lemma upper (m l : ℕ) (x : ℤ) (hx : 0 ≤ x) : W (m+l) (x+l) ≤ 2^l * W m x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ,W,pow_succ]; push_cast
    rw [show x+((l:ℤ)+1)-1 = x+l by ring,show x+((l:ℤ)+1)+1 = (x+l)+2 by ring]
    linarith [monoW (m+l) (x+l) (by positivity)]
private lemma lower (m l : ℕ) (x y : ℤ) (h : 0 ≤ x+y-l ∧ 0 ≤ x-y-l) (hp : (y+l)%2=0) : 2^l * W m x ≤ W (m+l) (x+y) + W (m+l) (x-y) := by
  induction l generalizing y with
  | zero =>
    simp only [pow_zero,one_mul,Nat.add_zero]
    by_cases hy : y ≤ 0
    · have H := multiMono m ((-y)/2).toNat (x+y) (by omega); rw [show x+y+2*↑((-y/2).toNat) = x by omega] at H; omega
    · have H := multiMono m (y/2).toNat (x-y) (by omega); rw [show x-y+2*↑((y/2).toNat) = x by omega] at H; omega
  | succ l ih =>
    have A := ih (y-1) (by constructor <;> omega) (by omega)
    have B := ih (y+1) (by constructor <;> omega) (by omega)
    simp only [Nat.add_succ,W,pow_succ]
    have AB := Nat.add_le_add A B
    convert AB using 1 <;> ring_nf <;> simp only [show m.add l = m+l by rfl] <;> ac_rfl 
end WalkEstimate
open WalkEstimate

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_00534.main := by
  intro n k hn hk
  have H : cnt (2*n) 0 (2*k) = W (2*n) (2*k) := by rw [countW,← sym (2*n) (2*k)]; congr 1; unfold img; simp; omega
  have D : (Finset.univ.filter fun s : Fin (2*n) → Bool => walkPos s (2*n)=0).card = (2*n).choose n := by
    trans cnt (2*n) 0 0
    · simp [cnt]
    · rw [countW,← chooseW]; congr 1; simp [img]
  unfold condProb
  rw [D]; change _ ≤ (cnt (2*n) 0 (2*k):ℚ) / _ ∧ (cnt (2*n) 0 (2*k):ℚ) / _ ≤ _
  rw [H]; constructor <;> apply div_le_div_of_nonneg_right _ (by positivity)
  · by_cases h : 2*k ≤ 2*n
    · have A := lower (2*n-2*k) (2*k) (2*k) 0 (by push_cast; omega) (by push_cast; omega)
      simp only [Nat.sub_add_cancel h,add_zero,sub_zero] at A
      rw [show (2:ℕ)^(2*k) = 2^(2*k-1)*2 by rw [← pow_succ]; congr 1; omega] at A
      have C := chooseW (2*n-2*k) n
      rw [show 2*(n:ℤ)-↑(2*n-2*k) = 2*k by omega] at C
      rw [← C]; exact_mod_cast (show 2^(2*k-1)*W (2*n-2*k) (2*k) ≤ W (2*n) (2*k) by nlinarith only [A])
    · simp [Nat.sub_eq_zero_of_le (by omega : 2*n ≤ 2*k),Nat.choose_eq_zero_of_lt hn]
  · by_cases h : k ≤ 2*n
    · have A := upper (2*n-k) k k (by positivity); rw [Nat.sub_add_cancel h,← two_mul] at A
      have C := chooseW (2*n-k) n; rw [show 2*(n:ℤ)-↑(2*n-k) = k by omega] at C
      rw [← C]; exact_mod_cast A
    · have Z := out (2*n) (-(2*(k:ℤ))) (by omega); rw [sym] at Z; simp [Z]
