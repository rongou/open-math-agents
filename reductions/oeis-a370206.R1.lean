import OMAStatements.S_oeis_a370206
import Mathlib

/-! Exact prime-endpoint characterization of the diagonal subsequence in A370206. -/


namespace A370206Work
open OMA.S_oeis_a370206
open scoped BigOperators

private theorem row_cutoff (n k : ℕ) : k ≤ rowLen n ↔ k*(k+1) ≤ 2*n := by
  unfold rowLen
  have hz : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  have haux : k ≤ (Nat.sqrt (8*n+1)-1)/2 ↔ 2*k+1 ≤ Nat.sqrt (8*n+1) := by omega
  rw [haux, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

private theorem triangular_double (k : ℕ) : 2 * (k*(k+1)/2 : ℕ) = k*(k+1) := by
  have h : 2 ∣ k*(k+1) := by
    rcases Nat.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine ⟨u*(k+1), ?_⟩
      have he : k = 2*u := by omega
      calc
        k*(k+1) = (2*u)*(k+1) := congrArg (fun x => x*(k+1)) he
        _ = _ := by ring
    · refine ⟨k*(u+1), ?_⟩
      have he : k+1 = 2*(u+1) := by omega
      calc
        k*(k+1) = k*(2*(u+1)) := congrArg (fun x => k*x) he
        _ = _ := by ring
  omega


private theorem rat_ceil_div_succ (a k : ℤ) (hk : 0 < k) :
    ⌈((a : ℚ)+1)/(k : ℚ)⌉ = a / k + 1 := by
  have hK : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have h₀ := Int.emod_nonneg a (ne_of_gt hk)
  have h₁ := Int.emod_lt_of_pos a hk
  have h₂ := Int.emod_add_mul_ediv a k
  have hL : (a/k)*k < a+1 := by rw [mul_comm]; omega
  have hU : a+1 ≤ (a/k+1)*k := by rw [add_mul, mul_comm (a/k) k, one_mul]; omega
  apply Int.ceil_eq_iff.mpr
  push_cast
  rw [add_sub_cancel_right]
  exact ⟨(lt_div_iff₀ hK).mpr (by exact_mod_cast hL),
    (div_le_iff₀ hK).mpr (by exact_mod_cast hU)⟩

private theorem height_ediv {n k : ℕ} (hk : 1 ≤ k) :
    A235791 n k = ((n : ℤ) - ((k*(k+1)/2 : ℕ) : ℤ)) / (k : ℤ) + 1 := by
  let d : ℕ := k*(k+1)/2
  have hK : (0 : ℚ) < (k : ℚ) := by positivity
  have hT : 2*(d : ℚ) = (k : ℚ)*((k : ℚ)+1) := by
    exact_mod_cast triangular_double k
  have hEq : ((n : ℚ)+1)/(k : ℚ)-((k : ℚ)+1)/2 =
      (((((n : ℤ)-(d : ℤ)) : ℤ) : ℚ) + 1)/((k : ℤ) : ℚ) := by
    push_cast
    field_simp [hK.ne']
    nlinarith
  unfold A235791
  rw [hEq]
  exact rat_ceil_div_succ ((n : ℤ)-(d : ℤ)) (k : ℤ) (by exact_mod_cast hk)

private theorem ediv_step (a k : ℤ) (hk : 0 < k) :
    a / k - (a-1) / k = if k ∣ a then 1 else 0 := by
  have h₀ := Int.emod_nonneg a (ne_of_gt hk)
  have h₁ := Int.emod_lt_of_pos a hk
  have h₂ := Int.emod_add_mul_ediv a k
  by_cases hD : k ∣ a
  · have hmod : a%k=0 := Int.dvd_iff_emod_eq_zero.mp hD
    have he : (k-1) + k * (a/k-1) = a-1 := by
      rw [mul_sub, mul_one]; omega
    have hq : (a-1)/k = a/k-1 :=
      ((Int.ediv_emod_unique'' (a := a-1) (b := k) (r := k-1) (q := a/k-1)
        (ne_of_gt hk)).mpr ⟨he, by omega, by rw [abs_of_pos hk]; omega⟩).1
    simp [hD,hq]
  · have hmod : a%k≠0 := fun e => hD (Int.dvd_iff_emod_eq_zero.mpr e)
    have he : (a%k-1)+k*(a/k)=a-1 := by omega
    have hq : (a-1)/k = a/k :=
      ((Int.ediv_emod_unique'' (a := a-1) (b := k) (r := a%k-1) (q := a/k)
        (ne_of_gt hk)).mpr ⟨he, by omega, by rw [abs_of_pos hk]; omega⟩).1
    simp [hD,hq]

private theorem triangular_odd (k : ℕ) (ho : k%2=1) :
    (k*(k+1)/2 : ℕ) = k*((k+1)/2) := by
  have h := triangular_double k
  have he : 2*((k+1)/2)=k+1 := by omega
  have hc := congrArg (fun x : ℕ => k*x) he
  nlinarith

private theorem triangular_even (k : ℕ) (he : k%2=0) :
    (k*(k+1)/2 : ℕ) = k*(k/2)+k/2 := by
  have h := triangular_double k
  have he' : 2*(k/2)=k := by omega
  have hc := congrArg (fun x : ℕ => k*x) he'
  nlinarith

private theorem dvd_sub_mul_iff (k a b : ℤ) :
    k ∣ a-k*b ↔ k ∣ a := by
  constructor
  · intro h
    simpa using dvd_add h (dvd_mul_right k b)
  · intro h
    exact dvd_sub h (dvd_mul_right k b)

theorem height_marker {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hR : k ≤ rowLen n) :
    A235791 n k - A235791 (n-1) k = A237048 n k := by
  have hn' : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := by exact Nat.cast_sub hn
  rw [height_ediv hk, height_ediv hk, hn']
  rw [show (n : ℤ)-1-((k*(k+1)/2 : ℕ) : ℤ) = (n : ℤ)-((k*(k+1)/2 : ℕ) : ℤ)-1 by ring]
  have hs := ediv_step ((n:ℤ)-((k*(k+1)/2 : ℕ):ℤ)) (k:ℤ) (by exact_mod_cast hk)
  rw [show ((n : ℤ) - ↑((k*(k+1)/2 : ℕ))) / ↑k + 1 - (((n : ℤ) - ↑((k*(k+1)/2 : ℕ)) - 1) / ↑k + 1) =
    ((n : ℤ) - ↑((k*(k+1)/2 : ℕ))) / ↑k - ((n : ℤ) - ↑((k*(k+1)/2 : ℕ)) - 1) / ↑k by ring, hs]
  unfold A237048
  by_cases hO : k%2=1
  · have hDiv : ((k : ℤ) ∣ (n : ℤ)-((k*(k+1)/2 : ℕ) : ℤ)) ↔ k ∣ n := by
      rw [triangular_odd k hO, Nat.cast_mul, dvd_sub_mul_iff, Int.natCast_dvd_natCast]
    simp only [if_pos hO, hDiv]
  · have hE : k%2=0 := by omega
    have hc : k/2 ≤ n := by
      have h := (row_cutoff n k).mp hR
      exact (Nat.div_le_self k 2).trans (by nlinarith)
    have hc' : ((n-k/2 : ℕ) : ℤ) = (n : ℤ) - (k/2 : ℕ) := by exact Nat.cast_sub hc
    have hDiv : ((k : ℤ) ∣ (n : ℤ)-((k*(k+1)/2 : ℕ) : ℤ)) ↔ k ∣ n-k/2 := by
      rw [triangular_even k hE, Nat.cast_add, Nat.cast_mul,
        show (n:ℤ)-((k:ℤ)*((k/2:ℕ):ℤ)+((k/2:ℕ):ℤ)) =
          ((n:ℤ)-((k/2:ℕ):ℤ))-(k:ℤ)*((k/2:ℕ):ℤ) by ring,
        dvd_sub_mul_iff, ← hc', Int.natCast_dvd_natCast]
    simp only [if_neg hO, hDiv]


theorem triangle_rowLen (t : ℕ) : rowLen ((t*(t+1)/2 : ℕ)) = t := by
  have h := triangular_double t
  apply le_antisymm
  · by_contra hle
    have hlt : t + 1 ≤ rowLen ((t*(t+1)/2 : ℕ)) := by omega
    have hcut := (row_cutoff _ _).mp hlt
    nlinarith
  · exact (row_cutoff _ _).mpr (by omega)

theorem triangle_prev_rowLen {t : ℕ} (ht : 0 < t) : rowLen ((t*(t+1)/2 : ℕ) - 1) = t - 1 := by
  have h := triangular_double t
  have hpos : 1 ≤ (t*(t+1)/2 : ℕ) := by nlinarith
  apply le_antisymm
  · by_contra hle
    have hlt : t ≤ rowLen ((t*(t+1)/2 : ℕ) - 1) := by omega
    have hcut := (row_cutoff _ _).mp hlt
    omega
  · apply (row_cutoff _ _).mpr
    have ht' : t - 1 + 1 = t := by omega
    rw [ht']
    have he : (t - 1) * t + t = t * t := by
      calc
        (t - 1) * t + t = (t - 1 + 1) * t := by rw [add_mul, one_mul]
        _ = t * t := by rw [ht']
    generalize hh : t*(t+1)/2 = d at h hpos ⊢
    rw [mul_add, mul_one] at h
    omega

theorem triangle_last_zero {t : ℕ} (ht : 0 < t) :
    A235791 ((t*(t+1)/2 : ℕ) - 1) t = 0 := by
  have hP : 1 ≤ (t*(t+1)/2 : ℕ) := by have := triangular_double t; nlinarith
  have hcast := Nat.cast_sub (R := ℤ) hP
  rw [height_ediv ht, hcast, Nat.cast_one]
  have hT : (↑((t*(t+1)/2 : ℕ)) : ℤ) - 1 - ↑((t*(t+1)/2 : ℕ)) = -1 := by ring
  rw [hT]
  have h := (Int.ediv_emod_unique'' (a := (-1 : ℤ)) (b := (t : ℤ)) (r := (t : ℤ)-1)
      (q := -1) (by exact_mod_cast ht.ne')).mpr
  have htZ : (0 : ℤ) < t := by exact_mod_cast ht
  rw [(h ⟨by ring, by omega, by rw [abs_of_pos htZ]; omega⟩).1]
  decide

theorem diagonal_diff_eq_T {t : ℕ} (ht : 0 < t) :
    A240542 ((t*(t+1)/2 : ℕ)) - A240542 ((t*(t+1)/2 : ℕ) - 1) = T ((t*(t+1)/2 : ℕ)) t := by
  have hP : 1 ≤ (t*(t+1)/2 : ℕ) := by have := triangular_double t; nlinarith
  unfold A240542 T
  rw [triangle_rowLen, triangle_prev_rowLen ht]
  have hsplit : Finset.Icc 1 t = insert t (Finset.Icc 1 (t-1)) := by
    ext i
    simp
    omega
  have hnot : t ∉ Finset.Icc 1 (t-1) := by simp; omega
  have reindex : (∑ i ∈ Finset.Icc 1 (t - 1), (-1 : ℤ) ^ (i + 1) * A235791 ((t*(t+1)/2 : ℕ) - 1) i) =
      (∑ i ∈ Finset.Icc 1 t, (-1 : ℤ) ^ (i + 1) * A235791 ((t*(t+1)/2 : ℕ) - 1) i) := by
    rw [hsplit, Finset.sum_insert hnot, triangle_last_zero ht, mul_zero, zero_add]
  rw [reindex, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_sub, height_marker hP (Finset.mem_Icc.mp hi).1]
  rw [triangle_rowLen]
  exact (Finset.mem_Icc.mp hi).2

theorem triangle_final_marker {t : ℕ} (ht : 0 < t) :
    A237048 ((t*(t+1)/2 : ℕ)) t = 1 := by
  have hP : 1 ≤ (t*(t+1)/2 : ℕ) := by have := triangular_double t; nlinarith
  rw [← height_marker hP ht (by rw [triangle_rowLen]), triangle_last_zero ht, sub_zero]
  rw [height_ediv ht, sub_self, Int.zero_ediv, zero_add]

end A370206Work
namespace A370206Work
open OMA.S_oeis_a370206

theorem marker_values (n j : ℕ) : A237048 n j = 0 ∨ A237048 n j = 1 := by
  unfold A237048
  split_ifs <;> simp

theorem T_step (n : ℕ) {j : ℕ} (hj : 0 < j) :
    T n j = T n (j-1) + (-1 : ℤ)^(j+1) * A237048 n j := by
  unfold T
  have he : Finset.Icc 1 j = insert j (Finset.Icc 1 (j-1)) := by
    ext i
    simp
    omega
  have hn : j ∉ Finset.Icc 1 (j-1) := by simp; omega
  conv_lhs => rw [he, Finset.sum_insert hn, add_comm]

theorem marker_scan (n s len : ℕ) (hs : 0 < s) :
    ((List.range' s len).map (T n)).destutter' (· ≠ ·) (T n (s-1)) =
      List.scanl (· + ·) (T n (s-1))
        (((List.range' s len).filter fun j => A237048 n j = 1).map fun j => (-1 : ℤ)^(j+1)) := by
  induction len generalizing s with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.map_cons]
    have hsi : s + 1 - 1 = s := by omega
    have hi := ih (s + 1) (by omega)
    rw [hsi] at hi
    rcases marker_values n s with h | h
    · have he : T n s = T n (s-1) := by rw [T_step n hs, h, mul_zero, add_zero]
      rw [List.destutter'_cons_neg _ (by rw [he]; simp)]
      simp only [List.filter_cons, h, zero_ne_one, decide_false, Bool.false_eq_true, if_false]
      simpa [he] using hi
    · have he := T_step n hs
      rw [h, mul_one] at he
      have hn : T n (s-1) ≠ T n s := by
        rw [he]
        have : (-1 : ℤ) ^ (s+1) ≠ 0 := pow_ne_zero _ (by decide)
        omega
      rw [List.destutter'_cons_pos _ hn, hi]
      simp only [List.filter_cons, h, decide_true, if_true, List.map_cons, List.scanl_cons]
      rw [← he]

theorem T_zero (n : ℕ) : T n 0 = 0 := by simp [T]

theorem T_one (n : ℕ) : T n 1 = 1 := by
  rw [T_step n (j := 1) (by decide), T_zero]
  simp [A237048]

theorem width_scan (n : ℕ) (hn : 0 < rowLen n) :
    0 :: (widths n).destutter (· ≠ ·) =
      List.scanl (· + ·) 0
        (((List.range' 1 (rowLen n)).filter fun j => A237048 n j = 1).map
          fun j => (-1 : ℤ) ^ (j + 1)) := by
  have hR : (List.range' 1 (rowLen n)).map (T n) = widths n := by
    simp [List.range'_eq_map_range, widths, Function.comp_def, Nat.add_comm]
  have h := marker_scan n 1 (rowLen n) (by decide)
  rw [hR, show 1 - 1 = 0 by decide, T_zero] at h
  rw [← h, ← hR]
  obtain ⟨r, hr⟩ : ∃ r, rowLen n = r + 1 := ⟨rowLen n - 1, by omega⟩
  rw [hr, List.range'_succ, List.map_cons, T_one, List.destutter_cons',
    List.destutter'_cons_pos _ (show (0 : ℤ) ≠ 1 by decide)]

theorem T_marker_sum (n s len : ℕ) (hs : 0 < s) :
    T n (s-1+len) = T n (s-1) +
      ((((List.range' s len).filter fun j => A237048 n j = 1).map
          fun j => (-1 : ℤ)^(j+1))).sum := by
  induction len generalizing s with
  | zero => simp
  | succ len ih =>
    have he : s-1+(len+1) = s+1-1+len := by omega
    have hp : s+1-1 = s := by omega
    rw [he, ih (s+1) (by omega), hp, T_step n hs, List.range'_succ]
    rcases marker_values n s with h | h <;> simp [h, add_assoc]

theorem width_pattern_of_four {n p b t : ℕ} (ht : rowLen n = t) (htp : 0 < t)
    (hm : (List.range' 1 t).filter (fun j => A237048 n j = 1) = [1,p,b,t])
    (hp : p % 2 = 1) (hb : b % 2 = 0) (hte : t % 2 = 0) :
    pattern n = [1,2,1,0,1,2,1] ∧ T n t = 0 := by
  have hsign :
      ([1,p,b,t] : List ℕ).map (fun j => (-1 : ℤ)^(j+1)) = [1,1,-1,-1] := by
    have hpo : Even (p+1) := by exact ⟨p/2+1, by omega⟩
    have hbo : Odd (b+1) := by exact ⟨b/2, by omega⟩
    have hto : Odd (t+1) := by exact ⟨t/2, by omega⟩
    simp [neg_one_pow_eq_ite, hpo, hbo, hto]
  have hw := width_scan n (ht ▸ htp)
  rw [ht, hm, hsign] at hw
  change 0 :: (widths n).destutter (· ≠ ·) = 0 :: [1,2,1,0] at hw
  have hw' := (List.cons.inj hw).2
  constructor
  · simp [pattern, hw']
  · have hs := T_marker_sum n 1 t (by decide)
    simpa [T_zero, hm, hsign] using hs

end A370206Work

namespace A370206Work
open OMA.S_oeis_a370206

theorem markers_of_pattern {n : ℕ} (hn : 0 < rowLen n)
    (hp : pattern n = [1,2,1,0,1,2,1]) :
    ∃ x p b t : ℕ, ((List.range' 1 (rowLen n)).filter fun j => A237048 n j = 1) =
      [x,p,b,t] ∧ x % 2 = 1 ∧ p % 2 = 1 ∧ b % 2 = 0 ∧ t % 2 = 0 := by
  let l := (widths n).destutter (· ≠ ·)
  change l ++ l.reverse.tail = _ at hp
  have hl : l.length = 4 := by
    have hlen := congrArg List.length hp
    simp at hlen
    omega
  have hleft : l = [1,2,1,0] := by
    have ht := congrArg (List.take 4) hp
    rw [List.take_append_of_le_length (by omega : 4 ≤ l.length),
      List.take_of_length_le (by omega : l.length ≤ 4)] at ht
    exact ht
  let m : List ℕ := (List.range' 1 (rowLen n)).filter fun j => A237048 n j = 1
  have hs := width_scan n hn
  change 0 :: l = List.scanl (·+·) 0 (m.map _) at hs
  rw [hleft] at hs
  have hm : m.length = 4 := by
    have hlen := congrArg List.length hs
    simp at hlen
    omega
  have hex : ∃ x p b t : ℕ, m = [x,p,b,t] := by
    generalize heq : m = ys at hm ⊢
    rcases ys with _ | ⟨x, _ | ⟨p, _ | ⟨b, _ | ⟨t, _ | ⟨u, tl⟩⟩⟩⟩⟩
    all_goals simp_all
  obtain ⟨x,p,b,t,h⟩ := hex
  refine ⟨x,p,b,t,h,?_⟩
  rw [h] at hs
  simp [List.scanl_cons] at hs
  have signParity (j : ℕ) :
      (-1 : ℤ) ^ (j + 1) = if j % 2 = 1 then 1 else -1 := by
    rw [neg_one_pow_eq_ite]
    split_ifs with he ho ho
    · rfl
    · obtain ⟨k,hk⟩ := he
      omega
    · exact False.elim (he ⟨j/2+1, by omega⟩)
    · rfl
  simp only [signParity] at hs
  split_ifs at hs <;> omega

end A370206Work
namespace A370206Work
open OMA.S_oeis_a370206
private theorem paired_even_event {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hjn : j ≤ n) (he : j % 2 = 0) :
    A237048 n j = 1 ↔ ∃ d : ℕ, d ∣ n.divMaxPow 2 ∧
      j = 2 ^ (padicValNat 2 n+1) * d := by
  let x := j / 2
  have hx : 0 < x := by omega
  have hj2 : j = 2*x := by omega
  have hxn : x ≤ n := by omega
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hQ := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hQodd : ¬2 ∣ n.divMaxPow 2 := Nat.not_dvd_divMaxPow (by decide) (by omega)
  have hEven : A237048 n j = (if j ∣ n-x then 1 else 0) := by
    unfold A237048
    rw [if_neg (by omega)]
  rw [hEven]
  constructor
  · intro hm
    have hd : j ∣ n-x := by
      split_ifs at hm with hd
      · exact hd
      · omega
    obtain ⟨y,hy⟩ := hd
    have hnxy : n = x*(2*y+1) := by
      rw [hj2] at hy
      have hAux : n-x+x=n := by omega
      rw [← hAux,hy]
      ring
    have ha : padicValNat 2 n = padicValNat 2 x := by
      rw [hnxy,padicValNat.mul hx.ne' (by omega),padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*y+1)]
      simp
    let d := x.divMaxPow 2
    have hD := Nat.pow_padicValNat_mul_divMaxPow 2 x
    change _ * d = x at hD
    rw [←ha] at hD
    refine ⟨d,?_,?_⟩
    · refine ⟨2*y+1,?_⟩
      have hp : 0 < 2 ^ padicValNat 2 n := by positivity
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [hQ,← mul_assoc,hD,←hnxy]
    · rw [hj2,←hD,pow_succ]
      ring
  · rintro ⟨d,⟨o,hO⟩,hd⟩
    have hd' : x = 2 ^ padicValNat 2 n * d := by
      rw [pow_succ] at hd
      calc
        x = j / 2 := rfl
        _ = (2 ^ padicValNat 2 n * d * 2) / 2 := by rw [hd]; ring_nf
        _ = _ := by omega
    have hno : n = x*o := by rw [←hQ,hO,←mul_assoc,←hd']
    have hOodd : ¬2 ∣ o := fun he => hQodd (hO ▸ dvd_mul_of_dvd_right he d)
    have hOplus : o = 2*(o/2)+1 := by omega
    have hnd : j ∣ n-x := by
      refine ⟨o/2,?_⟩
      have hEq : n = j * (o/2) + x := by
        calc
          n = x*o := hno
          _ = j * (o/2) + x := by
            rw [hj2]
            conv_lhs => rw [hOplus]
            ring
      omega
    rw [if_pos hnd]



private theorem markers_mem {n t j : ℕ} :
    j ∈ (List.range' 1 t).filter (fun i => A237048 n i = 1) ↔
      1 ≤ j ∧ j ≤ t ∧ A237048 n j = 1 := by
  rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  omega

private theorem prime_inputs_markers {a p : ℕ}
    (hp : p.Prime) (hpo : p % 2 = 1) (hlt : p < 2^(a+1))
    (hq : Nat.Prime (2^(a+1)*p+1)) :
    let b := 2^(a+1)
    let t := b*p
    (List.range' 1 t).filter (fun j => A237048 ((t*(t+1)/2 : ℕ)) j = 1) = [1,p,b,t] := by
  let b : ℕ := 2^(a+1)
  let t := b*p
  let n := (t*(t+1)/2 : ℕ)
  let q := t+1
  change Nat.Prime q at hq
  change p < b at hlt
  change _ = [1,p,b,t]
  have hpp := hp.two_le
  have hb : b = 2*2^a := by simp [b, pow_succ, Nat.mul_comm]
  have hbpos : 0 < b := by positivity
  have hbt : b < t := by dsimp [t]; nlinarith
  have htpos : 0 < t := by omega
  have htn : t ≤ n := by have h := triangular_double t; dsimp [n]; nlinarith
  have hn : 1 ≤ n := by omega
  have hnEq : n = 2^a * (p*q) := by
    have h := triangular_double t
    change 2*n = t*q at h
    dsimp [t] at h
    rw [hb] at h
    nlinarith
  have hPQ : ¬2 ∣ p*q := by
    apply Nat.prime_two.not_dvd_mul
    · omega
    · dsimp [q,t]; rw [hb, mul_assoc]; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : padicValNat 2 n = a := by
    rw [hnEq, padicValNat.mul (by positivity) (by positivity),
      padicValNat.eq_zero_of_not_dvd hPQ, add_zero]
    simp
  have hO : n.divMaxPow 2 = p*q := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a)
    have hf := Nat.pow_padicValNat_mul_divMaxPow 2 n
    rw [ha] at hf
    exact hf.trans hnEq
  have small_divisor {d : ℕ} (hd : 0 < d) (hdq : d < q) (hD : d ∣ p*q) :
      d = 1 ∨ d = p := by
    apply hp.eq_one_or_self_of_dvd d
    exact ((hq.coprime_iff_not_dvd.mpr
      (fun h => Nat.not_le_of_lt hdq (Nat.le_of_dvd hd h))).symm).dvd_of_dvd_mul_right hD
  have hset : ∀ j : ℕ, j ∈ (List.range' 1 t).filter (fun j => A237048 n j = 1) ↔
      j ∈ [1,p,b,t] := by
    intro j
    rw [markers_mem, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton]
    constructor
    · rintro ⟨h1,hjt,hm⟩
      by_cases hoe : j%2=1
      · unfold A237048 at hm
        rw [if_pos hoe] at hm
        have hd : j ∣ n := by
          by_contra h
          simp [h] at hm
        rw [hnEq] at hd
        have hc : Nat.Coprime j (2^a) :=
          ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right _
        rcases small_divisor (by omega) (by dsimp [q]; omega) (hc.dvd_of_dvd_mul_left hd) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have he : j%2=0 := by omega
        obtain ⟨d,hd,hjd⟩ := (paired_even_event hn h1 (hjt.trans htn) he).mp hm
        rw [hO] at hd
        rw [ha] at hjd
        change j = b*d at hjd
        have hdp : d ≤ p := by
          apply Nat.le_of_mul_le_mul_left _ hbpos
          rw [←hjd]
          exact hjt
        have hdp0 : 0 < d := by
          apply Nat.pos_of_ne_zero
          intro hz
          rw [hz,mul_zero] at hjd
          omega
        rcases small_divisor hdp0 (by dsimp [q]; omega) hd with h | h
        · exact Or.inr (Or.inr (Or.inl (by rw [hjd,h,mul_one])))
        · exact Or.inr (Or.inr (Or.inr (by rw [hjd,h])))
    · rintro (h | h | h | h) <;> subst j
      · exact ⟨by omega, by omega, by simp [A237048]⟩
      · refine ⟨by omega, by omega, ?_⟩
        simp [A237048, hpo, hnEq, dvd_mul_of_dvd_right (dvd_mul_right p q)]
      · refine ⟨by omega, by omega, (paired_even_event hn (by omega) (by omega) (by omega)).mpr ?_⟩
        exact ⟨1, one_dvd _, by rw [ha,mul_one]⟩
      · refine ⟨by omega, le_rfl, (paired_even_event hn (by omega) htn (by dsimp [t]; rw [hb, mul_assoc]; omega)).mpr ?_⟩
        exact ⟨p, by rw [hO]; exact dvd_mul_right p q, by rw [ha]⟩
  have hs := (List.pairwise_lt_range' (s := 1) (n := t)).filter (fun j => A237048 n j = 1)
  have hh : ([1,p,b,t] : List ℕ).Pairwise (· < ·) := by
    simp [List.pairwise_cons]; omega
  have he := (List.perm_ext_iff_of_nodup hs.nodup hh.nodup).mpr hset
  exact he.eq_of_pairwise' (hs.imp Nat.le_of_lt) (hh.imp Nat.le_of_lt)

end A370206Work
namespace A370206Work
open OMA.S_oeis_a370206

theorem triangle_prime_shape {t : ℕ} (ht : 0 < t)
    (hw : pattern ((t*(t+1)/2 : ℕ)) = [1,2,1,0,1,2,1]) :
    ∃ a p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p < 2^(a+1) ∧
      t = 2^(a+1)*p ∧ (t+1).Prime := by
  let n := (t*(t+1)/2 : ℕ)
  change pattern n = _ at hw
  have hrow : rowLen n = t := triangle_rowLen t
  have htn : t ≤ n := by have h := triangular_double t; dsimp [n]; nlinarith
  have hn : 1 ≤ n := by omega
  obtain ⟨x,p,b,y,hm,hxo,hpo,hbe,hye⟩ := markers_of_pattern (by omega) hw
  rw [hrow] at hm
  have mem (j : ℕ) : 1 ≤ j ∧ j ≤ t ∧ A237048 n j = 1 ↔ j ∈ [x,p,b,y] := by
    rw [← hm, markers_mem]
  have hs := (List.pairwise_lt_range' (s := 1) (n := t)).filter (fun j => A237048 n j = 1)
  rw [hm] at hs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hs
  have hx : x = 1 := by
    have h := (mem 1).mp ⟨by omega, by omega, by simp [A237048]⟩
    simp at h
    have hxpos := ((mem x).mpr (by simp)).1
    omega
  have hy : y = t := by
    have h := (mem t).mp ⟨by omega, le_rfl, triangle_final_marker ht⟩
    simp at h
    have hyle := ((mem y).mpr (by simp)).2.1
    omega
  have odd_mem {j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) (hjo : j%2=1) (hjd : j ∣ n) :
      j = 1 ∨ j = p := by
    have h := (mem j).mp ⟨hj,hjt,by simp [A237048,hjo,hjd]⟩
    simp at h
    omega
  have hpD : p ∣ n := by
    have hp := ((mem p).mpr (by simp)).2.2
    simpa [A237048, hpo] using hp
  have hp : p.Prime := by
    refine Nat.prime_def_lt.mpr ⟨by omega, ?_⟩
    intro j hj hjp
    have hjpos : 1 ≤ j := by
      by_contra h
      have : j = 0 := by omega
      simp [this] at hjp
      omega
    have hjo : j%2 = 1 := by
      by_contra h
      have he : 2 ∣ j := by omega
      have := he.trans hjp
      omega
    rcases odd_mem hjpos (by omega) hjo (hjp.trans hpD) with h | h
    · exact h
    · omega
  let a := padicValNat 2 n
  let c : ℕ := 2^(a+1)
  have hcpos : 0 < c := by positivity
  have hce : c % 2 = 0 := by dsimp [c]; rw [pow_succ]; omega
  have hbmem := (mem b).mpr (by simp)
  have hymem := (mem y).mpr (by simp)
  obtain ⟨u,hu,hub⟩ := (paired_even_event hn hbmem.1 (hbmem.2.1.trans htn) hbe).mp hbmem.2.2
  obtain ⟨v,hv,hvy⟩ := (paired_even_event hn hymem.1 (hymem.2.1.trans htn) hye).mp hymem.2.2
  change b = c*u at hub
  change y = c*v at hvy
  have hupos : 1 ≤ u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at hub
    omega
  have hvpos : 1 ≤ v := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at hvy
    omega
  have hcb : c ≤ b := by rw [hub]; nlinarith
  have hcm := (mem c).mp ⟨by omega, by omega,
    (paired_even_event hn (by omega) (by omega) hce).mpr ⟨1,one_dvd _,by simp [c,a]⟩⟩
  simp at hcm
  have hcbEq : c = b := by omega
  have hva : v = p := by
    have hov : ¬2 ∣ n.divMaxPow 2 := Nat.not_dvd_divMaxPow (by decide) (by omega)
    have hvo : v % 2 = 1 := by
      by_contra h
      exact hov ((by omega : 2∣v).trans hv)
    have hvOuter : n.divMaxPow 2 ∣ n := by
      refine ⟨2^(padicValNat 2 n),?_⟩
      rw [mul_comm, Nat.pow_padicValNat_mul_divMaxPow]
    have hvn := hv.trans hvOuter
    have hvt : v ≤ t := by rw [←hy, hvy]; nlinarith
    rcases odd_mem hvpos hvt hvo hvn with h | h
    · rw [h,mul_one,hcbEq] at hvy
      omega
    · exact h
  have htEq : t = c*p := by rw [←hy,hvy,hva]
  have hnEq : n = 2^a*(p*(t+1)) := by
    have h := triangular_double t
    change 2*n = t*(t+1) at h
    conv at h => rhs; lhs; rw [htEq]
    dsimp [c] at h
    rw [pow_succ] at h
    dsimp [c] at htEq
    rw [pow_succ] at htEq
    nlinarith only [h, htEq, congrArg (fun u : ℕ => (2^a*p)*u) htEq]
  refine ⟨a,p,hp,hpo,by change p < c; omega,htEq,?_⟩
  refine Nat.prime_def_lt.mpr ⟨by omega, ?_⟩
  intro j hj hjD
  have htOdd : (t+1)%2=1 := by omega
  have hjo : j%2=1 := by
    by_contra h
    have he : 2 ∣ j := by omega
    have := he.trans hjD
    omega
  have hjn : j ∣ n := by rw [hnEq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hjD p) _
  rcases odd_mem (by omega) (by omega) hjo hjn with h | h
  · exact h
  · subst j
    have hpt : p ∣ t := by rw [htEq]; exact dvd_mul_left p c
    have h1 := Nat.dvd_sub hjD hpt
    rw [show t+1-t=1 by omega] at h1
    have := Nat.dvd_one.mp h1
    omega

end A370206Work
namespace OMA.R_oeis_a370206_R1
open OMA.S_oeis_a370206 A370206Work

/-- Infinitely many positive endpoints of the required two-prime form. -/
def H1 : Prop :=
  Set.Infinite {t : ℕ | ∃ a p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p < 2^(a+1) ∧
    t = 2^(a+1)*p ∧ (t+1).Prime}

/-- An exact arithmetic characterization of the diagonal subsequence on triangular indices. -/
def H2 : Prop := ∀ t : ℕ, 0 < t →
  ((pattern (t*(t+1)/2 : ℕ) = [1,2,1,0,1,2,1] ∧ MeetsAtDiagonal (t*(t+1)/2 : ℕ)) ↔
  ∃ a p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p < 2^(a+1) ∧
    t = 2^(a+1)*p ∧ (t+1).Prime)

theorem diagonal_iff_prime_shape : H2 := by
  intro t ht
  constructor
  · exact fun h => triangle_prime_shape ht h.1
  · rintro ⟨a,p,hp,hpo,hlt,hEq,hq⟩
    subst t
    have hb : 2^(a+1)%2 = 0 := by rw [pow_succ]; omega
    have hte : (2^(a+1)*p)%2 = 0 := by rw [Nat.mul_mod, hb, zero_mul, Nat.zero_mod]
    have hMark := prime_inputs_markers hp hpo hlt hq
    have h := width_pattern_of_four (triangle_rowLen _) ht hMark hpo hb hte
    refine ⟨h.1,?_,⟨_,rfl⟩,?_⟩
    · have := triangular_double (2^(a+1)*p)
      nlinarith
    · have hz := diagonal_diff_eq_T ht
      rw [h.2] at hz
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370206.main := by
  intro hp he
  let s := {t : ℕ | ∃ a p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p < 2^(a+1) ∧
    t = 2^(a+1)*p ∧ (t+1).Prime}
  have hinj : Function.Injective (fun t : ℕ => t*(t+1)/2) := by
    intro u v huv
    dsimp only at huv
    have hu := triangle_rowLen u
    rw [huv, triangle_rowLen] at hu
    exact hu.symm
  apply (hp.image hinj.injOn).mono
  rintro n ⟨t,ht,rfl⟩
  have htpos : 0 < t := by
    change _ ∈ s at ht
    obtain ⟨a,p,hp,_,_,hEq,_⟩ := ht
    rw [hEq]
    have := hp.two_le
    positivity
  exact (he t htpos).mpr ht

theorem exact_residual : (type_of% @OMA.S_oeis_a370206.main) ↔ H1 := by
  refine ⟨?_, fun h => main h diagonal_iff_prime_shape⟩
  intro h
  have hi : Set.InjOn rowLen {m : ℕ | pattern m = [1,2,1,0,1,2,1] ∧ MeetsAtDiagonal m} := by
    intro n hn m hm hnm
    obtain ⟨_,⟨u,hu⟩,_⟩ := hn.2
    obtain ⟨_,⟨v,hv⟩,_⟩ := hm.2
    change n = (u*(u+1)/2 : ℕ) at hu
    change m = (v*(v+1)/2 : ℕ) at hv
    rw [hu,hv,triangle_rowLen,triangle_rowLen] at hnm
    rw [hu,hv,hnm]
  apply (h.image hi).mono
  rintro t ⟨n,hn,rfl⟩
  obtain ⟨hn0,⟨u,hu⟩,_⟩ := hn.2
  change n = (u*(u+1)/2 : ℕ) at hu
  have hup : 0 < u := by
    by_contra hzero
    have hz : u = 0 := by omega
    rw [hu,hz] at hn0
    exact (by decide : ¬1 ≤ (0*(0+1)/2 : ℕ)) hn0
  rw [hu,triangle_rowLen]
  exact triangle_prime_shape hup (hu ▸ hn.1)

end OMA.R_oeis_a370206_R1
