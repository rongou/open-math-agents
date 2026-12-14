import OMAReductions.R_oeis_a331460_R1
import Mathlib

/-!
# Boundedness and finite cycle tests for the factor-seven iteration

Credit: @ordinarybob. The compressed branch for a nonmultiple of seven
performs exactly two original steps. Over k compressed steps the integer
offset b satisfies b + 6*7^k <= 6*8^k. Every positive periodic point of
period k is therefore at most 6*(8^k-7^k). A sharper minimum bound and checked finite arithmetic exclude all nontrivial cycles of compressed period at most 108. The hypotheses separate possible
unbounded trajectories from finite, explicitly bounded cycle searches.
-/
namespace OMA.R_oeis_a331460_R1_H2_R1
open Function

lemma positive {x : ℕ} (hx : 0 < x) : 0 < (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x := by change 0 < (if x%7=0 then x/7 else x+(x+6)/7); split <;> omega

lemma step_div {x : ℕ} (h : x%7=0) : 7*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x=x := by change 7*(if x%7=0 then x/7 else x+(x+6)/7) = x; rw [if_pos h]; omega
lemma step_grow {x : ℕ} (h : x%7≠0) : 7*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x = 8*x + (7-x%7) := by change 7*(if x%7=0 then x/7 else x+(x+6)/7) = _; rw [if_neg h]; omega

lemma affine_bounds (k n : ℕ) : ∃ a b : ℕ, a ≤ k ∧ b+6*7^k ≤ 6*8^k ∧
    7^k*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n=8^a*n+b := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb,H⟩ := ih
    let x := (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n
    change 7^k*x=8^a*n+b at H
    rw [Function.iterate_succ_apply']
    by_cases e : x%7=0
    · refine ⟨a,b,by omega,?_,?_⟩
      · have cmp : (7:ℕ)^k ≤ 8^k := Nat.pow_le_pow_left (by decide) _
        simp only [pow_succ]; omega
      · change 7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x=8^a*n+b
        rw [pow_succ,mul_assoc,step_div e,H]
    · let z := 7-x%7
      have hz : z ≤ 6 := by dsimp [z]; omega
      refine ⟨a+1,8*b+7^k*z,by omega,?_,?_⟩
      · have Hz := Nat.mul_le_mul_left (7^k) hz
        simp only [pow_succ]; omega
      · change 7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x=8^(a+1)*n+(8*b+7^k*z)
        rw [pow_succ,pow_succ,mul_assoc,step_grow e]
        dsimp [z]
        calc
          _ = 8*(7^k*x)+7^k*(7-x%7) := by ring
          _ = _ := by rw [H]; ring

theorem periodic_bound {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (h : (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n=n) :
    n ≤ 6*(8^k-7^k) := by
  obtain ⟨a,b,_,hb,H⟩ := affine_bounds k n
  rw [h] at H
  have le : 8^a ≤ 7^k := Nat.le_of_mul_le_mul_right (by omega : 8^a*n ≤ 7^k*n) hn
  have ne : (8:ℕ)^a ≠ 7^k := by
    cases a with
    | zero =>
      simp only [pow_zero]
      exact ne_of_lt (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega))
    | succ a =>
      have odd7 : Odd ((7:ℕ)^k) := (show Odd (7:ℕ) by decide).pow
      obtain ⟨u,hu⟩ := odd7
      rw [pow_succ]; omega
  have gap := Nat.mul_le_mul_right n (show 8^a+1 ≤ 7^k by omega)
  rw [Nat.add_mul,one_mul] at gap
  have cmp : (7:ℕ)^k ≤ 8^k := Nat.pow_le_pow_left (by decide) _
  omega




/-- Tracking the additive error relative to the minimum of a trajectory
gives a much sharper cycle-minimum test than a bound for every vertex. -/
lemma relative_error (k n m : ℕ) (hmin : ∀ i ≤ k, m ≤ (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[i] n) :
    ∃ a b : ℕ, a≤k ∧ 7^k*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n=8^a*n+b ∧
      7*m*b ≤ 6*a*(7^k*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n) := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,ha,E,err⟩ := ih (fun i hi => hmin i (by omega))
    let x := (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n
    change 7^k*x = 8^a*n+b at E
    change 7*m*b ≤ 6*a*(7^k*x) at err
    rw [Function.iterate_succ_apply']
    have mnew : m ≤ (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x := by simpa [x,Function.iterate_succ_apply'] using hmin (k+1) le_rfl
    by_cases h : x%7=0
    · have H : 7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x=7^k*x := by rw [pow_succ,mul_assoc,step_div h]
      exact ⟨a,b,by omega,H.trans E,H ▸ err⟩
    · let z := 7-x%7
      have hz : z ≤ 6 := by dsimp [z]; omega
      have H : 7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x=8*(7^k*x)+7^k*z := by
        rw [pow_succ,mul_assoc,step_grow h]; dsimp [z]; ring
      have h1 : 7*m*(7^k*z) ≤ 6*(7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x) := by
        have tmp := Nat.mul_le_mul_left (7^(k+1)) (Nat.mul_le_mul mnew hz)
        calc 7*m*(7^k*z) = 7^(k+1)*(m*z) := by rw [pow_succ]; ring
             _ ≤ 7^(k+1)*((fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x*6) := tmp
             _ = _ := by ring
      have h2 := Nat.mul_le_mul_left (6*a) (show 8*(7^k*x) ≤ 7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x by rw [H]; omega)
      refine ⟨a+1,8*b+7^k*z,by omega,?_,?_⟩
      · change 7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x=_
        rw [H,E,pow_succ]; ring
      · change 7*m*(8*b+7^k*z) ≤ 6*(a+1)*(7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x)
        calc _ = 8*(7*m*b)+7*m*(7^k*z) := by ring
             _ ≤ 8*(6*a*(7^k*x))+6*(7^(k+1)*(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x) := Nat.add_le_add (Nat.mul_le_mul_left 8 err) h1
             _ ≤ _ := by nlinarith only [h2]

theorem cycle_minimum_bound {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (cyc : (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n=n)
    (hmin : ∀ i < k, n ≤ (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[i] n) :
    ∃ a ≤ k, 8^a < 7^k ∧ 7*n*(7^k-8^a) ≤ 6*a*7^k := by
  have hfull : ∀ i ≤ k, n ≤ (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[i] n := by
    intro i hi; rcases lt_or_eq_of_le hi with h|rfl
    · exact hmin i h
    · rw [cyc]
  obtain ⟨a,b,ha,E,err⟩ := relative_error k n n hfull
  rw [cyc] at E err
  have le : (8:ℕ)^a ≤ 7^k := Nat.le_of_mul_le_mul_right (by omega : 8^a*n ≤ 7^k*n) hn
  have ne : (8:ℕ)^a ≠ 7^k := by
    cases a with
    | zero => exact ne_of_lt (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega))
    | succ a =>
      have odd7 : Odd ((7:ℕ)^k) := (show Odd (7:ℕ) by decide).pow
      obtain ⟨u,hu⟩ := odd7
      rw [pow_succ]; omega
  have diff : (7^k-8^a)*n=b := by rw [Nat.sub_mul]; omega
  refine ⟨a,ha,lt_of_le_of_ne le ne,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hn
  calc (7*n*(7^k-8^a))*n = 7*n*b := by rw [← diff]; ring
       _ ≤ 6*a*(7^k*n) := err
       _ = _ := by ring





set_option maxRecDepth 4000 in
private theorem block0 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1001+i.val) < 1001+i.val := by
  let t : Array ℕ := #[1,4,13,2,14,9,3,1,24,2,6,3,22,22,1,2,3,14,7,11,5,1,12,5,6,4,10,9,1,4,10,7]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1001+i.val) < 1001+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block1 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1033+i.val) < 1033+i.val := by
  let t : Array ℕ := #[5,3,2,1,20,7,3,4,2,30,1,3,10,67,2,8,15,1,23,10,2,4,3,27,1,26,2,3,5,21,10,1]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1033+i.val) < 1033+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block2 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1065+i.val) < 1065+i.val := by
  let t : Array ℕ := #[2,10,8,4,10,5,1,4,5,14,13,6,3,1,19,9,30,3,24,2,1,5,3,7,24,2,31,1,6,5,19,2]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1065+i.val) < 1065+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block3 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1097+i.val) < 1097+i.val := by
  let t : Array ℕ := #[6,3,1,13,4,2,3,6,14,1,7,2,51,4,6,22,1,2,22,7,10,35,29,1,10,6,5,15,3,6,1,9]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1097+i.val) < 1097+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block4 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1129+i.val) < 1129+i.val := by
  let t : Array ℕ := #[4,3,5,24,2,1,3,6,14,11,2,6,1,13,4,8,2,3,12,1,13,8,2,4,13,23,1,5,2,15,21,5]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1129+i.val) < 1129+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block5 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1161+i.val) < 1161+i.val := by
  let t : Array ℕ := #[7,1,2,13,6,10,4,3,1,11,4,5,3,9,8,1,35,3,9,6,4,2,1,5,4,19,6,2,3,1,29,7]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1161+i.val) < 1161+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block6 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1193+i.val) < 1193+i.val := by
  let t : Array ℕ := #[5,2,9,66,1,7,14,2,8,22,9,1,3,2,26,7,4,25,1,2,4,20,9,3,11,1,9,7,3,9,4,8]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1193+i.val) < 1193+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block7 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1225+i.val) < 1225+i.val := by
  let t : Array ℕ := #[1,3,4,13,12,5,2,1,5,18,8,29,2,15,1,17,6,4,2,6,23,1,15,3,2,5,4,18,1,5,2,25]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1225+i.val) < 1225+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block8 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1257+i.val) < 1257+i.val := by
  let t : Array ℕ := #[8,12,3,1,2,5,13,3,4,6,1,50,3,5,21,11,51,1,21,6,9,31,28,2,1,9,5,4,14,2,5,1]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1257+i.val) < 1257+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

set_option maxRecDepth 4000 in
private theorem block9 : ∀ i : Fin 32, ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] (1289+i.val) < 1289+i.val := by
  let t : Array ℕ := #[7,8,3,2,4,15,1,3,31,2,5,13,10,1,5,2,6,12,3,7,1,2,11,3,9,12,7,1,3,12,22,5]
  have h : ∀ i : Fin 32, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[t[i.val]!] (1289+i.val) < 1289+i.val := by dsimp only [t]; decide +kernel
  exact fun i => ⟨_,h i⟩

theorem certified_tail_drop {n : ℕ} (lo : 1000 < n) (top : n ≤ 1320) : ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] n < n := by
  by_cases h0 : n < 1033
  · let i : Fin 32 := ⟨n-1001,by omega⟩
    have E : 1001+i.val=n := by dsimp [i]; omega
    simpa only [E] using block0 i
  by_cases h1 : n < 1065
  · let i : Fin 32 := ⟨n-1033,by omega⟩
    have E : 1033+i.val=n := by dsimp [i]; omega
    simpa only [E] using block1 i
  by_cases h2 : n < 1097
  · let i : Fin 32 := ⟨n-1065,by omega⟩
    have E : 1065+i.val=n := by dsimp [i]; omega
    simpa only [E] using block2 i
  by_cases h3 : n < 1129
  · let i : Fin 32 := ⟨n-1097,by omega⟩
    have E : 1097+i.val=n := by dsimp [i]; omega
    simpa only [E] using block3 i
  by_cases h4 : n < 1161
  · let i : Fin 32 := ⟨n-1129,by omega⟩
    have E : 1129+i.val=n := by dsimp [i]; omega
    simpa only [E] using block4 i
  by_cases h5 : n < 1193
  · let i : Fin 32 := ⟨n-1161,by omega⟩
    have E : 1161+i.val=n := by dsimp [i]; omega
    simpa only [E] using block5 i
  by_cases h6 : n < 1225
  · let i : Fin 32 := ⟨n-1193,by omega⟩
    have E : 1193+i.val=n := by dsimp [i]; omega
    simpa only [E] using block6 i
  by_cases h7 : n < 1257
  · let i : Fin 32 := ⟨n-1225,by omega⟩
    have E : 1225+i.val=n := by dsimp [i]; omega
    simpa only [E] using block7 i
  by_cases h8 : n < 1289
  · let i : Fin 32 := ⟨n-1257,by omega⟩
    have E : 1257+i.val=n := by dsimp [i]; omega
    simpa only [E] using block8 i
  let i : Fin 32 := ⟨n-1289,by omega⟩
  have E : 1289+i.val=n := by dsimp [i]; omega
  simpa only [E] using block9 i
set_option maxRecDepth 8000 in
private theorem short_numeric {k a n : ℕ} (hk : 0 < k) (upper : k ≤ 108)
    (slope : 8^a < 7^k) (H : 7*n*(7^k-8^a) ≤ 6*a*7^k) : n ≤ 1320 := by
  let v : Array ℕ := #[0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101]
  have cert : ∀ i : Fin 109, 0 < i.val →
      (7:ℕ)^i.val ≤ 8^(v[i.val]!+1) ∧
      6*v[i.val]!*7^i.val < 7*1321*(7^i.val-8^v[i.val]!) := by
    dsimp only [v]; decide +kernel
  let z := v[k]!
  obtain ⟨cap,key⟩ := cert ⟨k,by omega⟩ hk
  change 7^k ≤ 8^(z+1) at cap
  change 6*z*7^k < 7*1321*(7^k-8^z) at key
  have az : a≤z := by
    by_contra! hi
    have t := Nat.pow_le_pow_right (n:=8) (by decide) (show z+1 ≤ a by omega)
    omega
  have pa := Nat.pow_le_pow_right (n:=8) (by decide) az
  have ea := Nat.mul_le_mul_right (7^k) (Nat.mul_le_mul_left 6 az)
  by_contra! bad
  have low := Nat.mul_le_mul (Nat.mul_le_mul_left 7 (show 1321≤n by omega))
     (show 7^k-8^z ≤ 7^k-8^a by omega)
  omega

theorem certified_short_min {k a n : ℕ} (hk : 0<k) (h : k ≤ 108)
    (S : 8^a < 7^k) (B : 7*n*(7^k-8^a) ≤ 6*a*7^k) : n ≤ 1320 :=
  short_numeric hk h S B


private lemma comp_iterate (n k : ℕ) : ∃ t : ℕ, OMA.S_oeis_a331460.f^[t] n = (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n := by
  have step (x : ℕ) : ∃ t : ℕ, OMA.S_oeis_a331460.f^[t] x = (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7) x := by
    by_cases e : x%7=0
    · exact ⟨1,by simp [OMA.S_oeis_a331460.f,e]⟩
    · exact ⟨2,by simp [Function.iterate_succ_apply',OMA.S_oeis_a331460.f,e]⟩
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := step ((fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n)
    exact ⟨v+u,by rw [Function.iterate_add_apply,hu,Function.iterate_succ_apply',hv]⟩

private lemma iter_positive {n : ℕ} (hn : 0<n) (k : ℕ) : 0 < (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact positive ih

private lemma repeat_if_bounded {n B : ℕ} (bound : ∀ k, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] n ≤ B) :
    ∃ i k : ℕ, 0<k ∧ (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] ((fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[i] n) = (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[i] n := by
  let F : Fin (B+2) → Fin (B+1) := fun i => ⟨(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[i.val] n,by have H := bound i.val; omega⟩
  have rep : ∃ i j : ℕ, i<j ∧ (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[i] n=(fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] n := by
    by_contra! no
    apply Fintype.not_injective_of_card_lt F (by simp)
    intro i j eq
    have E : (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[i.val] n = (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j.val] n := congrArg Fin.val eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with less|same|greater
    · exact (no _ _ less E).elim
    · exact same
    · exact (no _ _ greater E.symm).elim
  obtain ⟨i,j,lt,E⟩ := rep
  exact ⟨i,j-i,by omega,by rw [← Function.iterate_add_apply,show j-i+i=j by omega,E]⟩

/-- Boundedness of the compressed trajectories from the requested odd starts. -/
def H1 : Prop :=
  let g : ℕ → ℕ := fun x => if x%7=0 then x/7 else x+(x+6)/7
  ∀ n : ℕ, 1000 < n → Odd n → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

/-- Only periods above 108 and candidate minima above 1320 remain. Each
period gives finitely many multipliers and finitely many possible minima.
The logarithm-free bound tracks the growth error relative to the least point. -/
def H2 : Prop :=
  let g : ℕ → ℕ := fun x => if x%7=0 then x/7 else x+(x+6)/7
  ∀ k n : ℕ, 108 < k → 1320 < n →
    (∃ a ≤ k, 8^a < 7^k ∧ 7*n*(7^k-8^a) ≤ 6*a*7^k) → g^[k] n=n →
    ∃ j : ℕ, j < k ∧ g^[j] n < n

theorem main : H1 → H2 → OMA.R_oeis_a331460_R1.H2 := by
  intro hb hc n hn large odd
  have cycles (p : ℕ) : 0 < p → ∀ k : ℕ, 0 < k → (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] p = p →
      ∃ s : ℕ, OMA.S_oeis_a331460.f^[s] p = 1 := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp k hk cyc
      by_cases base : p ≤ 1000
      · exact OMA.R_oeis_a331460_R1.small p (by omega) base
      have descend : ∃ j : ℕ, (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] p < p := by
        by_cases tail : p ≤ 1320
        · exact certified_tail_drop (by omega) tail
        by_contra! minimum
        obtain ⟨a,ha,slope,bound⟩ := cycle_minimum_bound hk hp cyc (fun i _ => minimum i)
        have long : 108 < k := by
          by_contra! short
          exact tail (certified_short_min hk short slope bound)
        obtain ⟨j,_,down⟩ := hc k p long (by omega) ⟨a,ha,slope,bound⟩ cyc
        exact (not_lt_of_ge (minimum j)) down
      obtain ⟨j,less⟩ := descend
      have again : (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[k] ((fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] p) = (fun x : ℕ => if x%7=0 then x/7 else x+(x+6)/7)^[j] p := by
        rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,cyc]
      obtain ⟨s,E⟩ := ih _ less (iter_positive hp j) k hk again
      obtain ⟨u,U⟩ := comp_iterate p j
      exact ⟨s+u,by rw [Function.iterate_add_apply,U,E]⟩
  obtain ⟨B,bnd⟩ := hb n large odd
  obtain ⟨i,k,hk,E⟩ := repeat_if_bounded bnd
  obtain ⟨s,one⟩ := cycles _ (iter_positive (by omega : 0 < n) i) k hk E
  obtain ⟨u,U⟩ := comp_iterate n i
  exact ⟨s+u,by rw [Function.iterate_add_apply,U,one]⟩

end OMA.R_oeis_a331460_R1_H2_R1
