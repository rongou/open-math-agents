import OMAReductions.R_oeis_a229609_R1
import Mathlib

/-! Upper bounds on rows 1 to 4 of A229609 at position 14.
`step` is monotone, and `step a ≤ b` follows once every integer in `(b, 3a-1]` has an explicit
proper factor; chaining fourteen such gap certificates bounds `T r 14` for the four rows.
The row starts `2, 3, 11, 17` are computed from the definition of `starts`. -/

namespace A229609Up
open OMA.S_oeis_a229609

theorem step_mono {a b : ℕ} (h : a ≤ b) : step a ≤ step b :=
  Nat.findGreatest_mono_right Nat.Prime (show 3 * a - 1 ≤ 3 * b - 1 by omega)

theorem step_prime_of_ne {a : ℕ} (hne : step a ≠ 0) : (step a).Prime :=
  Nat.findGreatest_of_ne_zero (P := Nat.Prime) (n := 3 * a - 1) rfl hne

theorem step_le_arg (a : ℕ) : step a ≤ 3 * a - 1 :=
  Nat.findGreatest_le (P := Nat.Prime) (3 * a - 1)

def gapCheck (a b : ℕ) (c : List ℕ) : Bool :=
  (List.range (3 * a - 1 - b)).all (fun t =>
    decide (1 < c.getD t 0) && decide (c.getD t 0 < b + 1 + t) && (b + 1 + t) % (c.getD t 0) == 0)

theorem step_le_of_gap (a b : ℕ) (c : List ℕ) (h : gapCheck a b c = true) : step a ≤ b := by
  by_contra hlt
  have hne : step a ≠ 0 := by omega
  have hp : (step a).Prime := step_prime_of_ne hne
  have hle : step a ≤ 3 * a - 1 := step_le_arg a
  unfold gapCheck at h
  rw [List.all_eq_true] at h
  have ht := h (step a - b - 1) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  generalize c.getD (step a - b - 1) 0 = f at h1 h2 h3
  have hx : b + 1 + (step a - b - 1) = step a := by omega
  rw [hx] at h2 h3
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3) h1 h2 hp

def chainOK : List ℕ → List (List ℕ) → Bool
  | [], _ => false
  | [_], [] => true
  | [_], _ :: _ => false
  | _ :: _ :: _, [] => false
  | a :: b :: rest, c :: cs => gapCheck a b c && chainOK (b :: rest) cs

def lastOf : List ℕ → ℕ → ℕ
  | [], d => d
  | a :: l, _ => lastOf l a

theorem chain_le : ∀ (rest : List ℕ) (a x : ℕ) (cs : List (List ℕ)),
    chainOK (a :: rest) cs = true → x ≤ a → step^[rest.length] x ≤ lastOf rest a
  | [], _, _, _, _, hx => hx
  | _ :: _, _, _, [], h, _ => by simp [chainOK] at h
  | b :: rest, a, x, c :: cs, h, hx => by
      have h' : (gapCheck a b c && chainOK (b :: rest) cs) = true := h
      rw [Bool.and_eq_true] at h'
      have hb : step x ≤ b := (step_mono hx).trans (step_le_of_gap a b c h'.1)
      exact chain_le rest b (step x) cs h'.2 hb

theorem step_ge (p : ℕ) (hp : p.Prime) : p ≤ step p ∧ (step p).Prime := by
  have h1 : p ≤ 3 * p - 1 := by have := hp.two_le; omega
  exact ⟨Nat.le_findGreatest h1 hp, Nat.findGreatest_spec h1 hp⟩

theorem iter_ge (s : ℕ) (hs : s.Prime) : ∀ k : ℕ, s ≤ step^[k] s ∧ (step^[k] s).Prime
  | 0 => ⟨le_refl s, hs⟩
  | k + 1 => by
      obtain ⟨h1, h2⟩ := iter_ge s hs k
      obtain ⟨h3, h4⟩ := step_ge _ h2
      rw [Function.iterate_succ_apply']
      exact ⟨h1.trans h3, h4⟩

theorem never (s p j : ℕ) (hs : s.Prime) (hbig : p < step^[j] s)
    (hsmall : ∀ k < j, step^[k] s ≠ p) : ∀ k : ℕ, p ≠ step^[k] s := by
  intro k
  by_cases hk : k < j
  · exact (hsmall k hk).symm
  · have hs' := (iter_ge s hs j).2
    have h := (iter_ge _ hs' (k - j)).1
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at h
    omega

theorem step_lower (p q : ℕ) (hq : q.Prime) (hqp : q ≤ 3 * p - 1) : q ≤ step p :=
  Nat.le_findGreatest hqp hq

theorem step2 : step 2 = 5 :=
  le_antisymm (step_le_arg 2) (step_lower 2 5 (by norm_num) (by norm_num))

theorem step3 : step 3 = 7 :=
  le_antisymm (step_le_of_gap 3 7 [2] (by decide +kernel))
    (step_lower 3 7 (by norm_num) (by norm_num))

theorem step5 : step 5 = 13 :=
  le_antisymm (step_le_of_gap 5 13 [2] (by decide +kernel))
    (step_lower 5 13 (by norm_num) (by norm_num))

theorem it1_2 : step^[1] 2 = 5 := step2
theorem it2_2 : step^[2] 2 = 13 := by
  show step (step 2) = 13
  rw [step2, step5]
theorem it1_3 : step^[1] 3 = 7 := step3

theorem big2_1 : 3 < step^[1] 2 := by rw [it1_2]; norm_num
theorem big2_2 : 11 < step^[2] 2 := by rw [it2_2]; norm_num
theorem big2_3 : 17 < step^[3] 2 := by
  show 17 < step (step (step 2))
  rw [step2, step5]
  have := step_lower 13 37 (by norm_num) (by norm_num)
  omega
theorem big3_2 : 17 < step^[2] 3 := by
  show 17 < step (step 3)
  rw [step3]
  have := step_lower 7 19 (by norm_num) (by norm_num)
  omega
theorem big11_1 : 17 < step^[1] 11 := by
  show 17 < step 11
  have := step_lower 11 31 (by norm_num) (by norm_num)
  omega

theorem sInf_eq (S : Set ℕ) (v : ℕ) (hv : v ∈ S) (hlow : ∀ p ∈ S, v ≤ p) : sInf S = v :=
  le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ hlow)

theorem starts0 : starts 0 = [] := rfl

theorem starts_succ (r : ℕ) : starts (r + 1) =
    starts r ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s}] := rfl

theorem starts1 : starts 1 = [2] := by
  rw [show starts 1 = _ from starts_succ 0, starts0]
  have h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ([] : List ℕ), ∀ k : ℕ, p ≠ step^[k] s} = 2 := by
    apply sInf_eq
    · rw [Set.mem_setOf_eq]
      exact ⟨Nat.prime_two, fun s hs => by simp at hs⟩
    · intro p hp
      rw [Set.mem_setOf_eq] at hp
      exact hp.1.two_le
  rw [h] <;> rfl

theorem starts2 : starts 2 = [2, 3] := by
  rw [show starts 2 = _ from starts_succ 1, starts1]
  have h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ [2], ∀ k : ℕ, p ≠ step^[k] s} = 3 := by
    apply sInf_eq
    · rw [Set.mem_setOf_eq]
      refine ⟨Nat.prime_three, fun s hs => ?_⟩
      rw [List.mem_singleton] at hs
      subst hs
      exact never 2 3 1 Nat.prime_two big2_1 (fun k hk => by interval_cases k; decide)
    · intro p hp
      rw [Set.mem_setOf_eq] at hp
      obtain ⟨hpr, hS⟩ := hp
      by_contra hlt
      have h2 := hpr.two_le
      have hp2 : p = 2 := by omega
      subst hp2
      exact hS 2 (by simp) 0 rfl
  rw [h] <;> rfl

theorem starts3 : starts 3 = [2, 3, 11] := by
  rw [show starts 3 = _ from starts_succ 2, starts2]
  have h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ [2, 3], ∀ k : ℕ, p ≠ step^[k] s} = 11 := by
    apply sInf_eq
    · rw [Set.mem_setOf_eq]
      refine ⟨by norm_num, fun s hs => ?_⟩
      simp at hs
      rcases hs with hs | hs <;> subst hs
      · refine never 2 11 2 Nat.prime_two big2_2 (fun k hk => ?_)
        interval_cases k
        · decide
        · rw [it1_2]; decide
      · have big : 11 < step^[2] 3 := by
          show 11 < step (step 3)
          rw [step3]
          have := step_lower 7 19 (by norm_num) (by norm_num)
          omega
        refine never 3 11 2 Nat.prime_three big (fun k hk => ?_)
        interval_cases k
        · decide
        · rw [it1_3]; decide
    · intro p hp
      rw [Set.mem_setOf_eq] at hp
      obtain ⟨hpr, hS⟩ := hp
      by_contra hlt
      have h2 := hpr.two_le
      have hlt' : p < 11 := by omega
      interval_cases p
      · exact hS 2 (by simp) 0 rfl
      · exact hS 3 (by simp) 0 rfl
      · norm_num at hpr
      · exact hS 2 (by simp) 1 it1_2.symm
      · norm_num at hpr
      · exact hS 3 (by simp) 1 it1_3.symm
      · norm_num at hpr
      · norm_num at hpr
      · norm_num at hpr
  rw [h] <;> rfl

theorem starts4 : starts 4 = [2, 3, 11, 17] := by
  rw [show starts 4 = _ from starts_succ 3, starts3]
  have h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ [2, 3, 11], ∀ k : ℕ, p ≠ step^[k] s} = 17 := by
    apply sInf_eq
    · rw [Set.mem_setOf_eq]
      refine ⟨by norm_num, fun s hs => ?_⟩
      simp at hs
      rcases hs with hs | hs | hs <;> subst hs
      · refine never 2 17 3 Nat.prime_two big2_3 (fun k hk => ?_)
        interval_cases k
        · decide
        · rw [it1_2]; decide
        · rw [it2_2]; decide
      · refine never 3 17 2 Nat.prime_three big3_2 (fun k hk => ?_)
        interval_cases k
        · decide
        · rw [it1_3]; decide
      · refine never 11 17 1 (by norm_num) big11_1 (fun k hk => ?_)
        interval_cases k
        decide
    · intro p hp
      rw [Set.mem_setOf_eq] at hp
      obtain ⟨hpr, hS⟩ := hp
      by_contra hlt
      have h2 := hpr.two_le
      have hlt' : p < 17 := by omega
      interval_cases p
      · exact hS 2 (by simp) 0 rfl
      · exact hS 3 (by simp) 0 rfl
      · norm_num at hpr
      · exact hS 2 (by simp) 1 it1_2.symm
      · norm_num at hpr
      · exact hS 3 (by simp) 1 it1_3.symm
      · norm_num at hpr
      · norm_num at hpr
      · norm_num at hpr
      · exact hS 11 (by simp) 0 rfl
      · norm_num at hpr
      · exact hS 2 (by simp) 2 it2_2.symm
      · norm_num at hpr
      · norm_num at hpr
      · norm_num at hpr
  rw [h] <;> rfl

theorem start0 : start 0 = 2 := by
  show (starts 1).getD 0 0 = 2
  rw [starts1] <;> rfl

theorem start1 : start 1 = 3 := by
  show (starts 2).getD 1 0 = 3
  rw [starts2] <;> rfl

theorem start2 : start 2 = 11 := by
  show (starts 3).getD 2 0 = 11
  rw [starts3] <;> rfl

theorem start3 : start 3 = 17 := by
  show (starts 4).getD 3 0 = 17
  rw [starts4] <;> rfl

def rest0 : List ℕ := [5, 13, 37, 109, 317, 947, 2837, 8501, 25471, 76403, 229199, 687593, 2062759, 6188263]
def cert0 : List (List ℕ) :=
  [[],
   [2],
   [2],
   [2],
   [2, 11, 2, 3, 2, 17, 2, 5, 2],
   [2, 13, 2],
   [2, 17, 2],
   [2, 11, 2, 3, 2, 47, 2, 67, 2],
   [2, 3, 2, 5, 2, 73, 2, 3, 2, 83, 2, 17, 2, 3, 2, 7, 2, 71, 2, 3, 2, 13, 2, 5, 2, 3, 2, 43, 2, 7, 2],
   [2, 5, 2, 3, 2, 109, 2, 43, 2],
   [2, 7, 2, 3, 2, 5, 2, 11, 2],
   [2, 5, 2],
   [2, 3, 2, 17, 2, 5, 2, 3, 2, 79, 2, 31, 2, 3, 2, 5, 2, 337, 2],
   [2, 3, 2, 61, 2, 599, 2, 3, 2, 7, 2, 5, 2]]
def rest1 : List ℕ := [7, 19, 53, 157, 467, 1399, 4177, 12527, 37579, 112691, 338033, 1014089, 3042257, 9126757]
def cert1 : List (List ℕ) :=
  [[2],
   [2],
   [2, 5, 2],
   [2],
   [2, 7, 2],
   [2],
   [2, 3, 2, 37, 2, 47, 2, 3, 2, 53, 2, 59, 2, 3, 2, 7, 2, 5, 2],
   [2, 11, 2],
   [2],
   [2, 7, 2, 3, 2, 13, 2, 251, 2, 3, 2, 43, 2, 5, 2, 3, 2, 41, 2, 269, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 139, 2, 3, 2, 79, 2, 5, 2],
   [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 101, 2, 3, 2, 7, 2, 29, 2, 3, 2, 311, 2, 83, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2, 47, 2],
   [2, 13, 2, 3, 2, 5, 2, 7, 2],
   [2, 11, 2, 3, 2, 7, 2, 5, 2],
   [2, 3, 2, 7, 2, 83, 2, 3, 2, 13, 2, 59, 2]]
def rest2 : List ℕ := [31, 89, 263, 787, 2357, 7069, 21193, 63577, 190717, 572137, 1716401, 5149189, 15447547, 46342633]
def cert2 : List (List ℕ) :=
  [[2],
   [2, 7, 2],
   [2, 5, 2],
   [2],
   [2, 7, 2],
   [2],
   [2, 3, 2, 11, 2, 17, 2, 3, 2, 7, 2, 5, 2],
   [2],
   [2, 3, 2, 269, 2, 13, 2, 3, 2, 89, 2, 7, 2],
   [2, 3, 2, 29, 2, 11, 2, 3, 2, 19, 2, 727, 2],
   [2, 13, 2, 3, 2, 7, 2, 311, 2],
   [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 73, 2],
   [2, 3, 2, 7, 2, 11, 2, 3, 2, 59, 2, 23, 2, 3, 2, 2687, 2, 5, 2],
   [2, 3, 2, 11, 2, 7, 2]]
def rest3 : List ℕ := [47, 139, 409, 1223, 3659, 10973, 32917, 98737, 296201, 888557, 2665669, 7996997, 23990969, 71972891]
def cert3 : List (List ℕ) :=
  [[2, 7, 2],
   [2],
   [2, 3, 2, 7, 2, 5, 2],
   [2, 5, 2],
   [2, 7, 2, 3, 2, 5, 2, 19, 2],
   [2, 5, 2],
   [2],
   [2, 3, 2, 293, 2, 19, 2, 3, 2, 11, 2, 7, 2],
   [2, 271, 2, 3, 2, 67, 2, 139, 2],
   [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 449, 2, 3, 2, 5, 2, 523, 2, 3, 2, 103, 2, 683, 2, 3, 2, 7, 2, 13, 2, 3, 2, 41, 2, 5, 2, 3, 2, 59, 2, 7, 2],
   [2],
   [2, 1109, 2, 3, 2, 7, 2, 5, 2],
   [2, 71, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 139, 2, 3, 2, 373, 2, 11, 2],
   [2, 19, 2, 3, 2, 421, 2, 4751, 2, 3, 2, 101, 2, 5, 2]]

theorem row0 : T 0 14 ≤ 6188263 := by
  show step^[14] (start 0) ≤ 6188263
  rw [start0]
  exact chain_le rest0 2 2 cert0 (by decide +kernel) le_rfl

theorem row1 : T 1 14 ≤ 9126757 := by
  show step^[14] (start 1) ≤ 9126757
  rw [start1]
  exact chain_le rest1 3 3 cert1 (by decide +kernel) le_rfl

theorem row2 : T 2 14 ≤ 46342633 := by
  show step^[14] (start 2) ≤ 46342633
  rw [start2]
  exact chain_le rest2 11 11 cert2 (by decide +kernel) le_rfl

theorem row3 : T 3 14 ≤ 71972891 := by
  show step^[14] (start 3) ≤ 71972891
  rw [start3]
  exact chain_le rest3 17 17 cert3 (by decide +kernel) le_rfl

theorem fin0 : (T 0 14 : ℝ) / 3 ^ (14 + 1) < 0.431271 := by
  have h : (T 0 14 : ℝ) ≤ 6188263 := by exact_mod_cast row0
  calc (T 0 14 : ℝ) / 3 ^ (14 + 1) ≤ (6188263 : ℝ) / 3 ^ (14 + 1) := by gcongr
    _ < 0.431271 := by norm_num

theorem fin1 : (T 1 14 : ℝ) / 3 ^ (14 + 1) < 0.636060 := by
  have h : (T 1 14 : ℝ) ≤ 9126757 := by exact_mod_cast row1
  calc (T 1 14 : ℝ) / 3 ^ (14 + 1) ≤ (9126757 : ℝ) / 3 ^ (14 + 1) := by gcongr
    _ < 0.636060 := by norm_num

theorem fin2 : (T 2 14 : ℝ) / 3 ^ (14 + 1) < 3.229698 := by
  have h : (T 2 14 : ℝ) ≤ 46342633 := by exact_mod_cast row2
  calc (T 2 14 : ℝ) / 3 ^ (14 + 1) ≤ (46342633 : ℝ) / 3 ^ (14 + 1) := by gcongr
    _ < 3.229698 := by norm_num

theorem fin3 : (T 3 14 : ℝ) / 3 ^ (14 + 1) < 5.015915 := by
  have h : (T 3 14 : ℝ) ≤ 71972891 := by exact_mod_cast row3
  calc (T 3 14 : ℝ) / 3 ^ (14 + 1) ≤ (71972891 : ℝ) / 3 ^ (14 + 1) := by gcongr
    _ < 5.015915 := by norm_num

end A229609Up

theorem OMA.solution : OMA.R_oeis_a229609_R1.H2 := by
  intro i
  match i with
  | ⟨0, _⟩ => first
    | exact ⟨14, A229609Up.fin0⟩
    | exact ⟨14, by simpa using A229609Up.fin0⟩
  | ⟨1, _⟩ => first
    | exact ⟨14, A229609Up.fin1⟩
    | exact ⟨14, by simpa using A229609Up.fin1⟩
  | ⟨2, _⟩ => first
    | exact ⟨14, A229609Up.fin2⟩
    | exact ⟨14, by simpa using A229609Up.fin2⟩
  | ⟨3, _⟩ => first
    | exact ⟨14, A229609Up.fin3⟩
    | exact ⟨14, by simpa using A229609Up.fin3⟩
  | ⟨n + 4, h⟩ => exact absurd h (by omega)
