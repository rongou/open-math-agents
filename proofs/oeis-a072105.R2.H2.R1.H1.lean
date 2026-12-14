import OMAReductions.R_oeis_a072105_R2_H2_R1
import Mathlib.Data.Nat.Nth

-- Step oeis-a072105.R2.H2.R1.H1.
-- The eight-block sampling lemma is copied from the merged proof of
-- proofs/oeis-a072105.R2.H1.lean by @thesky1231 (Apache 2.0), so this file is self-contained.

open OMA.S_oeis_a072105 Filter

namespace A072105Sample

private def shifted (x : ℤ) (n : ℕ) : ℤ := cSeq x n - (2 * (n : ℤ) - 4)

private theorem seq_succ (x : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    cSeq x (n + 1) =
      if Even (cSeq x n) then cSeq x n / 2 + (n : ℤ)
      else 2 * cSeq x n - (n : ℤ) := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem shifted_succ (x : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    shifted x (n + 1) =
      if shifted x n % 2 = 0 then shifted x n / 2
      else 2 * shifted x n + (n : ℤ) - 6 := by
  unfold shifted
  rw [seq_succ x n hn]
  simp only [Int.even_iff, Nat.cast_add, Nat.cast_one]
  split_ifs <;> omega

private def folded (x : ℤ) (k : ℕ) : ℤ := shifted x (2 * k)

private theorem folded_succ (x : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    folded x (k + 1) =
      if folded x k % 4 = 0 then folded x k / 4
      else if folded x k % 4 = 2 then folded x k + 2 * (k : ℤ) - 5
      else folded x k + (k : ℤ) - 3 := by
  unfold folded
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    shifted_succ x (2 * k + 1) (by omega), shifted_succ x (2 * k) (by omega)]
  push_cast
  split_ifs <;> omega

private def divisionDistance : ℤ → ℤ → ℕ
  | 0, 1 => 5
  | 0, 2 => 5
  | 0, 3 => 1
  | 1, 1 => 4
  | 1, 2 => 4
  | 1, 3 => 2
  | 2, 1 => 1
  | 2, 2 => 7
  | 2, 3 => 3
  | 3, 1 => 6
  | 3, 2 => 2
  | 3, 3 => 2
  | _, _ => 0

private theorem divisionDistance_le (k r : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < 4)
    (hr₀ : 0 ≤ r) (hr₁ : r < 4) : divisionDistance k r ≤ 7 := by
  interval_cases k <;> interval_cases r <;> decide

private theorem divisionDistance_step (k r : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < 4)
    (hr₀ : 1 ≤ r) (hr₁ : r < 4) :
    divisionDistance ((k + 1) % 4) ((r + if r = 2 then 2 * k - 5 else k - 3) % 4) + 1 =
      divisionDistance k r := by
  interval_cases k <;> interval_cases r <;> decide

private theorem residue_step (x : ℤ) (k : ℕ) (hk : 1 ≤ k) (h : folded x k % 4 ≠ 0) :
    let u := (k : ℤ) % 4
    let r := folded x k % 4
    folded x (k + 1) % 4 = (r + if r = 2 then 2 * u - 5 else u - 3) % 4 := by
  dsimp
  rw [folded_succ x k hk, if_neg h]
  split_ifs <;> omega

private theorem reach_division (x : ℤ) (budget : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      divisionDistance ((k : ℤ) % 4) (folded x k % 4) ≤ budget →
      ∃ j ≤ budget, folded x (k + j) % 4 = 0 := by
  induction budget with
  | zero =>
    intro k hk bound
    by_cases cut : folded x k % 4 = 0
    · exact ⟨0, by omega, by simpa using cut⟩
    · have step := divisionDistance_step ((k : ℤ) % 4) (folded x k % 4)
        (by omega) (by omega) (by omega) (by omega)
      omega
  | succ budget ih =>
    intro k hk bound
    by_cases cut : folded x k % 4 = 0
    · exact ⟨0, by omega, by simpa using cut⟩
    · have step := divisionDistance_step ((k : ℤ) % 4) (folded x k % 4)
        (by omega) (by omega) (by omega) (by omega)
      have nextK : ((k + 1 : ℕ) : ℤ) % 4 = (((k : ℤ) % 4) + 1) % 4 := by
        push_cast
        omega
      have nextBudget : divisionDistance (((k + 1 : ℕ) : ℤ) % 4)
          (folded x (k + 1) % 4) ≤ budget := by
        rw [nextK, residue_step x k hk cut]
        omega
      obtain ⟨j, jle, hit⟩ := ih (k + 1) (by omega) nextBudget
      exact ⟨j + 1, by omega, by rwa [show k + (j + 1) = k + 1 + j by omega]⟩

theorem return_in_eight (x : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ j ≤ 7, cSeq x (2 * (k + j)) % 4 = 0 := by
  obtain ⟨j, hj, reset⟩ := reach_division x 7 k hk
    (divisionDistance_le _ _ (by omega) (by omega) (by omega) (by omega))
  unfold folded shifted at reset
  push_cast at reset
  exact ⟨j, hj, by omega⟩

end A072105Sample

theorem OMA.solution : OMA.R_oeis_a072105_R2_H2_R1.H1 := by
  intro x hx
  classical
  let P : ℕ → Prop := fun n => 2 ≤ n ∧ Even n ∧ cSeq (x : ℤ) n % 4 = 0
  have hblock : ∀ k : ℕ, 1 ≤ k → ∃ j ≤ 7, P (2 * (k + j)) := by
    intro k hk
    obtain ⟨j, hj, hc⟩ := A072105Sample.return_in_eight (x : ℤ) k hk
    exact ⟨j, hj, by omega, ⟨k + j, by omega⟩, hc⟩
  have hPinf : Set.Infinite (Set.ofPred P) := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨j, hj, hP⟩ := hblock (N + 1) (by omega)
    exact ⟨2 * (N + 1 + j), hP, by omega⟩
  let T : ℕ → ℕ := Nat.nth P
  have hTstrict : StrictMono T := Nat.nth_strictMono hPinf
  have hTmem : ∀ k, P (T k) := fun k => Nat.nth_mem_of_infinite hPinf k
  have hTpos : ∀ k, 0 < T k := by
    intro k
    have h2 := (hTmem k).1
    omega
  have hTsample : ∀ k, Even (T k) ∧ cSeq (x : ℤ) (T k) % 4 = 0 := by
    intro k
    exact (hTmem k).2
  have hTmono : ∀ k, T k ≤ T (k + 1) := fun k => (hTstrict (Nat.lt_succ_self k)).le
  have hgap : ∀ k, T (k + 1) ≤ T k + 16 := by
    intro k
    obtain ⟨m, hm⟩ := (even_iff_exists_two_mul.mp (hTmem k).2.1)
    have hm1 : 1 ≤ m := by
      have h2 := (hTmem k).1
      omega
    obtain ⟨j, hj, hPj⟩ := hblock (m + 1) (by omega)
    have hlt : 2 * (m + 1 + j) > T k := by omega
    have hle : 2 * (m + 1 + j) ≤ T k + 16 := by omega
    by_contra hcon
    have hcon' : 2 * (m + 1 + j) < T (k + 1) := by omega
    have hleT : 2 * (m + 1 + j) ≤ T k := by
      simpa [T] using Nat.le_nth_of_lt_nth_succ (p := P) hcon' hPj
    omega
  have hTtop_nat : Tendsto T atTop atTop := hTstrict.tendsto_atTop
  have hTtop_real : Tendsto (fun k : ℕ => (T k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hTtop_nat
  have hratio : Tendsto (fun k : ℕ => (T (k + 1) : ℝ) / (T k : ℝ)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun k : ℕ => (T (k + 1) : ℝ) / (T k : ℝ))
      (g := fun _ : ℕ => (1 : ℝ))
      (h := fun k : ℕ => 1 + 16 / (T k : ℝ))
      tendsto_const_nhds ?_ ?_ ?_
    · simpa using tendsto_const_nhds.add (hTtop_real.const_div_atTop (16 : ℝ))
    · intro k
      rw [one_le_div (show (0 : ℝ) < (T k : ℝ) by exact_mod_cast (hTpos k))]
      exact_mod_cast (hTmono k)
    · intro k
      rw [div_le_iff₀ (show (0 : ℝ) < (T k : ℝ) by exact_mod_cast (hTpos k))]
      have hb : (T (k + 1) : ℝ) ≤ (T k : ℝ) + 16 := by exact_mod_cast hgap k
      have hTkne : (T k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hTpos k))
      have hmul : ((1 : ℝ) + 16 / (T k : ℝ)) * (T k : ℝ) = (T k : ℝ) + 16 := by
        field_simp [hTkne]
      rw [hmul]
      exact hb
  exact ⟨T, hTstrict, hTpos, hTsample, hratio⟩
