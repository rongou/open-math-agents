import OMAStatements.S_oeis_a224254
import Mathlib

namespace OMA.R_oeis_a224254_R1
open OMA.S_oeis_a224254
private def lo : ℚ := 1535/512
private def hi : ℚ := 1537/512
private def mag (x : ℤ) : ℚ := x.natAbs

private lemma evenScale {x : ℤ} (h : Even x) : 2 * mag (T x) = mag x := by
  obtain ⟨a, rfl⟩ := h
  have ht : T (a+a) = a := by simp [T, show Even (a+a) from ⟨a,rfl⟩]; omega
  rw [ht, show a+a=2*a by ring]
  simp [mag,Int.natAbs_mul]

private lemma oddScale {x : ℤ} (h : ¬ Even x) (hm : 512 ≤ x.natAbs) :
    lo * mag x ≤ mag (T x) ∧ mag (T x) ≤ hi * mag x := by
  have heq : T x = 3*x+1 := by simp [T,h]
  have l : 3*x.natAbs ≤ (3*x+1).natAbs+1 := by omega
  have u : (3*x+1).natAbs ≤ 3*x.natAbs+1 := by omega
  have hl : (3:ℚ)*x.natAbs ≤ ((3*x+1).natAbs:ℚ)+1 := by exact_mod_cast l
  have hu : ((3*x+1).natAbs:ℚ) ≤ 3*(x.natAbs:ℚ)+1 := by exact_mod_cast u
  have hh : (512:ℚ) ≤ x.natAbs := by exact_mod_cast hm
  rw [heq]; dsimp [mag,lo,hi]; constructor <;> linarith

private lemma orbitBounds (x : ℤ) (k : ℕ) (hbig : ∀ j < k, 512 ≤ (T^[j] x).natAbs) :
    ∃ e o : ℕ, e+o=k ∧
      lo^o * mag x ≤ (2:ℚ)^e * mag (T^[k] x) ∧
      (2:ℚ)^e * mag (T^[k] x) ≤ hi^o * mag x := by
  induction k with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨e,o,hs,hl,hu⟩ := ih (fun j hj => hbig j (by omega))
    rw [Function.iterate_succ_apply']
    by_cases hv : Even (T^[k] x)
    · refine ⟨e+1,o,by omega,?_,?_⟩
      all_goals rw [pow_succ,mul_assoc,evenScale hv]
      · exact hl
      · exact hu
    · obtain ⟨ls,us⟩ := oddScale hv (hbig k (by omega))
      refine ⟨e,o+1,by omega,?_,?_⟩
      · calc
          lo^(o+1)*mag x = lo*(lo^o*mag x) := by ring
          _ ≤ lo*((2:ℚ)^e*mag (T^[k] x)) := mul_le_mul_of_nonneg_left hl (by norm_num [lo])
          _ = (2:ℚ)^e*(lo*mag (T^[k] x)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ls (by positivity)
      · calc
          (2:ℚ)^e*mag (T (T^[k] x)) ≤ (2:ℚ)^e*(hi*mag (T^[k] x)) := mul_le_mul_of_nonneg_left us (by positivity)
          _ = hi*((2:ℚ)^e*mag (T^[k] x)) := by ring
          _ ≤ hi*(hi^o*mag x) := mul_le_mul_of_nonneg_left hu (by norm_num [hi])
          _ = _ := by ring

private lemma periodBound (x : ℤ) (L : ℕ) (hL : 0<L) (hfix : T^[L] x=x)
    (hbig : ∀ j<L, 512 ≤ (T^[j] x).natAbs) : 106 ≤ L := by
  obtain ⟨e,o,hs,hl,hu⟩ := orbitBounds x L hbig
  rw [hfix] at hl hu
  have h0 := hbig 0 hL
  simp only [Function.iterate_zero_apply] at h0
  have hm : 0 < mag x := by unfold mag; exact_mod_cast (show 0 < x.natAbs by omega)
  have l := (mul_le_mul_iff_left₀ hm).mp hl
  have u := (mul_le_mul_iff_left₀ hm).mp hu
  have ho : 0 < o := by
    by_contra! h
    have hz : o=0 := by omega
    rw [hz,pow_zero] at u
    have : (1:ℚ) < 2^e := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have gap1 : (2:ℚ)^19 < lo^12 := by norm_num [lo]
  have gap2 : hi^29 < (2:ℚ)^46 := by norm_num [hi]
  have h1 : 19*o < 12*e := by
    by_contra! h
    have left := pow_lt_pow_left₀ gap1 (by positivity : (0:ℚ) ≤ 2^19) (by omega : o ≠ 0)
    have right := pow_le_pow_left₀ (by unfold lo; positivity : (0:ℚ) ≤ lo^o) l 12
    have z := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h
    rw [← pow_mul,← pow_mul] at left right
    rw [Nat.mul_comm o 12,Nat.mul_comm e 12] at right
    linarith only [left,right,z]
  have h2 : 29*e < 46*o := by
    by_contra! h
    have left := pow_lt_pow_left₀ gap2 (by norm_num [hi] : (0:ℚ) ≤ hi^29) (by omega : o ≠ 0)
    have right := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 2^e) u 29
    have z := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h
    rw [← pow_mul,← pow_mul] at left right
    rw [Nat.mul_comm o 29,Nat.mul_comm e 29] at right
    linarith only [left,right,z]
  omega

private def marker (x : ℤ) : Bool := x==0 || x==1 || x== -1 || x== -5 || x== -17

private def fastT (x : ℤ) : ℤ := if x % 2 = 0 then x/2 else 3*x+1

private lemma fastT_eq (x : ℤ) : fastT x = T x := by simp only [fastT,T,Int.even_iff]

private def walk (fuel : ℕ) (x : ℤ) : Bool :=
  match fuel with
  | 0 => marker x
  | n+1 => marker x || walk n (fastT x)

private lemma walk_sound (n : ℕ) (x : ℤ) (h : walk n x = true) :
    ∃ j, marker (T^[j] x) = true := by
  induction n generalizing x with
  | zero => exact ⟨0,h⟩
  | succ n ih =>
    change (marker x || walk n (fastT x)) = true at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0,h⟩
    · obtain ⟨j,hj⟩ := ih (fastT x) h
      exact ⟨j+1,by simpa [Function.iterate_succ_apply,fastT_eq] using hj⟩

private def blockTest (b : ℕ) : Bool :=
  (List.range 16).all (fun a => walk 144 (((16*b+a:ℕ):ℤ)-511))

/-- Separate kernel checks keep the orbit enumeration within the memory limit. -/
private lemma table_0 : blockTest 0 = true := by decide
private lemma table_1 : blockTest 1 = true := by decide
private lemma table_2 : blockTest 2 = true := by decide
private lemma table_3 : blockTest 3 = true := by decide
private lemma table_4 : blockTest 4 = true := by decide
private lemma table_5 : blockTest 5 = true := by decide
private lemma table_6 : blockTest 6 = true := by decide
private lemma table_7 : blockTest 7 = true := by decide
private lemma table_8 : blockTest 8 = true := by decide
private lemma table_9 : blockTest 9 = true := by decide
private lemma table_10 : blockTest 10 = true := by decide
private lemma table_11 : blockTest 11 = true := by decide
private lemma table_12 : blockTest 12 = true := by decide
private lemma table_13 : blockTest 13 = true := by decide
private lemma table_14 : blockTest 14 = true := by decide
private lemma table_15 : blockTest 15 = true := by decide
private lemma table_16 : blockTest 16 = true := by decide
private lemma table_17 : blockTest 17 = true := by decide
private lemma table_18 : blockTest 18 = true := by decide
private lemma table_19 : blockTest 19 = true := by decide
private lemma table_20 : blockTest 20 = true := by decide
private lemma table_21 : blockTest 21 = true := by decide
private lemma table_22 : blockTest 22 = true := by decide
private lemma table_23 : blockTest 23 = true := by decide
private lemma table_24 : blockTest 24 = true := by decide
private lemma table_25 : blockTest 25 = true := by decide
private lemma table_26 : blockTest 26 = true := by decide
private lemma table_27 : blockTest 27 = true := by decide
private lemma table_28 : blockTest 28 = true := by decide
private lemma table_29 : blockTest 29 = true := by decide
private lemma table_30 : blockTest 30 = true := by decide
private lemma table_31 : blockTest 31 = true := by decide
private lemma table_32 : blockTest 32 = true := by decide
private lemma table_33 : blockTest 33 = true := by decide
private lemma table_34 : blockTest 34 = true := by decide
private lemma table_35 : blockTest 35 = true := by decide
private lemma table_36 : blockTest 36 = true := by decide
private lemma table_37 : blockTest 37 = true := by decide
private lemma table_38 : blockTest 38 = true := by decide
private lemma table_39 : blockTest 39 = true := by decide
private lemma table_40 : blockTest 40 = true := by decide
private lemma table_41 : blockTest 41 = true := by decide
private lemma table_42 : blockTest 42 = true := by decide
private lemma table_43 : blockTest 43 = true := by decide
private lemma table_44 : blockTest 44 = true := by decide
private lemma table_45 : blockTest 45 = true := by decide
private lemma table_46 : blockTest 46 = true := by decide
private lemma table_47 : blockTest 47 = true := by decide
private lemma table_48 : blockTest 48 = true := by decide
private lemma table_49 : blockTest 49 = true := by decide
private lemma table_50 : blockTest 50 = true := by decide
private lemma table_51 : blockTest 51 = true := by decide
private lemma table_52 : blockTest 52 = true := by decide
private lemma table_53 : blockTest 53 = true := by decide
private lemma table_54 : blockTest 54 = true := by decide
private lemma table_55 : blockTest 55 = true := by decide
private lemma table_56 : blockTest 56 = true := by decide
private lemma table_57 : blockTest 57 = true := by decide
private lemma table_58 : blockTest 58 = true := by decide
private lemma table_59 : blockTest 59 = true := by decide
private lemma table_60 : blockTest 60 = true := by decide
private lemma table_61 : blockTest 61 = true := by decide
private lemma table_62 : blockTest 62 = true := by decide
private lemma table_63 : blockTest 63 = true := by decide

private lemma allBlocks (b : Fin 64) : blockTest b = true := by
  fin_cases b
  · exact table_0
  · exact table_1
  · exact table_2
  · exact table_3
  · exact table_4
  · exact table_5
  · exact table_6
  · exact table_7
  · exact table_8
  · exact table_9
  · exact table_10
  · exact table_11
  · exact table_12
  · exact table_13
  · exact table_14
  · exact table_15
  · exact table_16
  · exact table_17
  · exact table_18
  · exact table_19
  · exact table_20
  · exact table_21
  · exact table_22
  · exact table_23
  · exact table_24
  · exact table_25
  · exact table_26
  · exact table_27
  · exact table_28
  · exact table_29
  · exact table_30
  · exact table_31
  · exact table_32
  · exact table_33
  · exact table_34
  · exact table_35
  · exact table_36
  · exact table_37
  · exact table_38
  · exact table_39
  · exact table_40
  · exact table_41
  · exact table_42
  · exact table_43
  · exact table_44
  · exact table_45
  · exact table_46
  · exact table_47
  · exact table_48
  · exact table_49
  · exact table_50
  · exact table_51
  · exact table_52
  · exact table_53
  · exact table_54
  · exact table_55
  · exact table_56
  · exact table_57
  · exact table_58
  · exact table_59
  · exact table_60
  · exact table_61
  · exact table_62
  · exact table_63

private lemma small_hits (x : ℤ) (h : x.natAbs < 512) : ∃ j, marker (T^[j] x) = true := by
  let n := (x+511).toNat
  have hn : n < 1023 := by dsimp [n]; omega
  let b : Fin 64 := ⟨n/16, by omega⟩
  have ha : n%16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hw := List.all_eq_true.mp (allBlocks b) _ ha
  have hx : (((16*(b:ℕ)+n%16:ℕ):ℤ)-511)=x := by dsimp [b,n]; omega
  rw [hx] at hw
  exact walk_sound _ _ hw

private def periodAt (x : ℤ) (L : ℕ) : Bool :=
  decide (T^[L] x = x) && (List.range (L-1)).all (fun k => decide (T^[k+1] x ≠ x))

private lemma minimal_of_checked (x : ℤ) (L : ℕ) (hL : 0<L) (hc : periodAt x L = true) :
    Function.minimalPeriod T x = L := by
  obtain ⟨h,hm⟩ := Bool.and_eq_true_iff.mp hc
  have hp : Function.IsPeriodicPt T L x := of_decide_eq_true h
  refine (hp.minimalPeriod_le hL).antisymm ?_
  by_contra! hh
  have pos := hp.minimalPeriod_pos hL
  have hmem : Function.minimalPeriod T x - 1 ∈ List.range (L-1) := by simp; omega
  have hf := List.all_eq_true.mp hm _ hmem
  have he : Function.minimalPeriod T x - 1 + 1 = Function.minimalPeriod T x := by omega
  simp [he,Function.iterate_minimalPeriod] at hf

private def Known (L : ℕ) : Prop := L=1 ∨ L=2 ∨ L=3 ∨ L=5 ∨ L=18

private lemma knownPoint (x : ℤ) (h : marker x = true) : Known (Function.minimalPeriod T x) := by
  simp [marker,or_assoc] at h
  rcases h with h|h|h|h|h <;> subst x
  · rw [minimal_of_checked 0 1 (by decide) (by decide)]; exact Or.inl rfl
  · rw [minimal_of_checked 1 3 (by decide) (by decide)]; simp [Known]
  · rw [minimal_of_checked (-1) 2 (by decide) (by decide)]; simp [Known]
  · rw [minimal_of_checked (-5) 5 (by decide) (by decide)]; simp [Known]
  · rw [minimal_of_checked (-17) 18 (by decide) (by decide)]; simp [Known]

private lemma small_orbit_period (x : ℤ) (L : ℕ) (hL : 0<L) (hfix : T^[L] x=x)
    (hmin : ∀ k : ℕ, 0<k → k<L → T^[k] x ≠ x)
    (hsmall : ∃ j, (T^[j] x).natAbs < 512) : Known L := by
  have hp : Function.IsPeriodicPt T L x := hfix
  have hper := Function.mk_mem_periodicPts hL hp
  have hminL : Function.minimalPeriod T x = L := by
    refine (hp.minimalPeriod_le hL).antisymm ?_
    by_contra! hh
    exact hmin _ (hp.minimalPeriod_pos hL) hh Function.iterate_minimalPeriod
  obtain ⟨i,hi⟩ := hsmall
  obtain ⟨j,hj⟩ := small_hits _ hi
  rw [← Function.iterate_add_apply] at hj
  have ht := knownPoint _ hj
  rwa [Function.minimalPeriod_apply_iterate hper,hminL] at ht

private lemma knownWitness (L : ℕ) (h : Known L) : IsFullCycleLength L := by
  have make (x : ℤ) (k : ℕ) (hc : periodAt x k = true) : IsFullCycleLength k := by
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    refine ⟨x,of_decide_eq_true ha,?_⟩
    intro j hj hjk
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact of_decide_eq_true (List.all_eq_true.mp hb d (List.mem_range.mpr (by omega)))
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact make 0 1 (by decide)
  · exact make (-1) 2 (by decide)
  · exact make 1 3 (by decide)
  · exact make (-5) 5 (by decide)
  · exact make (-17) 18 (by decide)

/-- Exclude positive integer cycles of long full period whose every member has magnitude at least 512. -/
def H1 : Prop := ∀ L : ℕ, 106 ≤ L → ∀ x : ℤ, 0 < x →
  (∀ j<L, 512 ≤ (T^[j] x).natAbs) → T^[L] x = x →
  ∃ k : ℕ, 0<k ∧ k<L ∧ T^[k] x=x

/-- Exclude negative integer cycles with the same long period and magnitude constraints. -/
def H2 : Prop := ∀ L : ℕ, 106 ≤ L → ∀ x : ℤ, x < 0 →
  (∀ j<L, 512 ≤ (T^[j] x).natAbs) → T^[L] x = x →
  ∃ k : ℕ, 0<k ∧ k<L ∧ T^[k] x=x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224254.main := by
  intro poss negs L hL
  constructor
  · rintro ⟨x,fix,least⟩
    by_cases large : ∀ j<L, 512 ≤ (T^[j] x).natAbs
    · have size := periodBound x L hL fix large
      have xsize := large 0 hL
      simp only [Function.iterate_zero_apply] at xsize
      have e : ∃ k : ℕ, 0<k ∧ k<L ∧ T^[k] x=x := by
        rcases lt_trichotomy x 0 with hn|hz|hp
        · exact negs L size x hn large fix
        · subst x; simp at xsize
        · exact poss L size x hp large fix
      obtain ⟨k,hk,hs,he⟩ := e
      exact (least k hk hs he).elim
    · push Not at large
      obtain ⟨j,_,hj⟩ := large
      exact small_orbit_period x L hL fix least ⟨j,hj⟩
  · exact knownWitness L

end OMA.R_oeis_a224254_R1
