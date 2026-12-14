import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Cover the extension of profile 267 with four frontier groups. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators

open private SharpCheck.Inv SharpCheck.cfgOf SharpCheck.run SharpCheck.CutOK
    BalanceProfile.sharpCfg FastSharp.runOf K4Split.tab_12_8_66 K4Split.tab_12_8_66_ok
    from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (4518781900554240,2824461793132045,[257, 127, 73, 31, 23],257,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,991,1531} ∨
      T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,1471,1531}

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (6445394338775040,4033375401087395,[367, 127, 73, 43, 31],367,3)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,991,1531} ∨
      T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,1471,1531}

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (6725628875243520,4209217380426355,[383, 127, 73, 43, 31, 23],383,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,991,1531} ∨
      T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,1471,1531}

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (7566332484648960,4736743318443235,[431, 127, 73, 43, 31, 23],431,6),
    (9773179459338240,6121498905737545,[557, 127, 73, 43, 23],557,5),
    (13030905945784320,8165661915552955,[743, 127, 73, 43, 23],743,4),
    (13346169799311360,8363484142309285,[761, 73, 43, 31, 23],761,4),
    (13556345701662720,8495365626813505,[773, 127, 73, 31, 23],773,5),
    (14502137262243840,9088832307082495,[827, 127, 73, 43, 31],827,5),
    (15132664969297920,9484476760595155,[863, 127, 73, 43, 31, 23],863,6),
    (17374541261045760,10891212595306835,[991, 127, 73, 43, 23],991,3),
    (18075127602216960,11330817543654235,[1031, 127, 73, 31, 23],1031,4),
    (19336183016325120,12122106450679555,[1103, 127, 73, 43, 31],1103,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,991,1531} ∨
      T.filter (· ≤ 1531) = {5,11,19,23,31,37,43,73,127,383,1471,1531}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1.H2 := by
  intro g1 g2 g3 g4 p prime high residue far T allowed balance hwin
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (4518781900554240,2824461793132045,[257, 127, 73, 31, 23],257,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (6445394338775040,4033375401087395,[367, 127, 73, 43, 31],367,3)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (6725628875243520,4209217380426355,[383, 127, 73, 43, 31, 23],383,4)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (7566332484648960,4736743318443235,[431, 127, 73, 43, 31, 23],431,6),
    (9773179459338240,6121498905737545,[557, 127, 73, 43, 23],557,5),
    (13030905945784320,8165661915552955,[743, 127, 73, 43, 23],743,4),
    (13346169799311360,8363484142309285,[761, 73, 43, 31, 23],761,4),
    (13556345701662720,8495365626813505,[773, 127, 73, 31, 23],773,5),
    (14502137262243840,9088832307082495,[827, 127, 73, 43, 31],827,5),
    (15132664969297920,9484476760595155,[863, 127, 73, 43, 31, 23],863,6),
    (17374541261045760,10891212595306835,[991, 127, 73, 43, 23],991,3),
    (18075127602216960,11330817543654235,[1031, 127, 73, 31, 23],1031,4),
    (19336183016325120,12122106450679555,[1103, 127, 73, 43, 31],1103,4)]
  let frontier := (f1 ++ f2) ++ (f3 ++ f4)
  have checked : FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 frontier
      17514658529280 10990123708685 [127,73,43,31,23] 127 3 ≠ 0 := by
    dsimp only [frontier,f1,f2,f3,f4]
    decide +kernel
  have above : (2 : ℕ)^66 < p := lt_of_le_of_lt (by decide) far
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p)
    above allowed normalized
  let cfg := SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66
  have cuts : SharpCheck.CutOK cfg T := by
    have canonical := BalanceProfile.sharp_cuts (bits := 66) profile (by decide)
    unfold BalanceProfile.sharpCfg at canonical
    rwa [K4Split.tab_12_8_66_ok] at canonical
  by_contra missing
  have branch : ∀ st ∈ frontier, SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False := by
    intro st member seen
    apply missing
    simp only [frontier,List.mem_append] at member
    rcases member with (in1 | in2) | (in3 | in4)
    · exact g1 p prime high residue far T allowed balance st in1 seen
    · exact g2 p prime high residue far T allowed balance st in2 seen
    · exact g3 p prime high residue far T allowed balance st in3 seen
    · exact g4 p prime high residue far T allowed balance st in4 seen
  refine SharpCheck.run_sound (C := cfg) profile (by decide) cuts frontier branch 96
    17514658529280 10990123708685 [127,73,43,31,23] 127 3 ?_
    ⟨by decide, ?_, by decide, ?_, ?_⟩
  · rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
    exact checked
  · change (17514658529280 : ℚ) / 10990123708685 =
      (∏ r ∈ T.filter (· ≤ 127), (1 + 1/(r:ℚ)))
    rw [hwin]
    decide +kernel
  · change ([127,73,43,31,23] : List ℕ).toFinset =
      (T.filter (· ≤ 127)).filter (fun r ↦ ∀ q ∈ T.filter (· ≤ 127), ¬ r ∣ q+1)
    rw [hwin]
    decide +kernel
  · change 3 = ∑ r ∈ T.filter (· ≤ 127), (r+1).factorization 3
    rw [hwin]
    decide +kernel

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1
