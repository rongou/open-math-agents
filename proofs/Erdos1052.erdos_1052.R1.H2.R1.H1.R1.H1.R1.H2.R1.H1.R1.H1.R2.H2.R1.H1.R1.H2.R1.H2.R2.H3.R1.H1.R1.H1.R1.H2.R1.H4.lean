import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Refute the ten smaller initial continuations of window 267. -/
namespace Profile267SmallerCases

open Finset
open scoped BigOperators
open private SharpCheck.Refuted SharpCheck.cfgOf SharpCheck.run SharpCheck.CutOK
  BalanceProfile.sharpCfg FastSharp.runOf K4Split.tab_12_8_66 K4Split.tab_12_8_66_ok
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private abbrev cfg := SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed0 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 7566332484648960 4736743318443235 [431, 127, 73, 43, 31, 23] 431 6 ≠ 0 := by
  decide +kernel

private theorem branch0 : SharpCheck.Refuted cfg (7566332484648960,4736743318443235,[431, 127, 73, 43, 31, 23],431,6) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 7566332484648960 4736743318443235 [431, 127, 73, 43, 31, 23] 431 6 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed1 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 9773179459338240 6121498905737545 [557, 127, 73, 43, 23] 557 5 ≠ 0 := by
  decide +kernel

private theorem branch1 : SharpCheck.Refuted cfg (9773179459338240,6121498905737545,[557, 127, 73, 43, 23],557,5) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 9773179459338240 6121498905737545 [557, 127, 73, 43, 23] 557 5 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed2 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 13030905945784320 8165661915552955 [743, 127, 73, 43, 23] 743 4 ≠ 0 := by
  decide +kernel

private theorem branch2 : SharpCheck.Refuted cfg (13030905945784320,8165661915552955,[743, 127, 73, 43, 23],743,4) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 13030905945784320 8165661915552955 [743, 127, 73, 43, 23] 743 4 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed3 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 13346169799311360 8363484142309285 [761, 73, 43, 31, 23] 761 4 ≠ 0 := by
  decide +kernel

private theorem branch3 : SharpCheck.Refuted cfg (13346169799311360,8363484142309285,[761, 73, 43, 31, 23],761,4) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 13346169799311360 8363484142309285 [761, 73, 43, 31, 23] 761 4 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed4 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 13556345701662720 8495365626813505 [773, 127, 73, 31, 23] 773 5 ≠ 0 := by
  decide +kernel

private theorem branch4 : SharpCheck.Refuted cfg (13556345701662720,8495365626813505,[773, 127, 73, 31, 23],773,5) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 13556345701662720 8495365626813505 [773, 127, 73, 31, 23] 773 5 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed5 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 14502137262243840 9088832307082495 [827, 127, 73, 43, 31] 827 5 ≠ 0 := by
  decide +kernel

private theorem branch5 : SharpCheck.Refuted cfg (14502137262243840,9088832307082495,[827, 127, 73, 43, 31],827,5) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 14502137262243840 9088832307082495 [827, 127, 73, 43, 31] 827 5 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed6 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 15132664969297920 9484476760595155 [863, 127, 73, 43, 31, 23] 863 6 ≠ 0 := by
  decide +kernel

private theorem branch6 : SharpCheck.Refuted cfg (15132664969297920,9484476760595155,[863, 127, 73, 43, 31, 23],863,6) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 15132664969297920 9484476760595155 [863, 127, 73, 43, 31, 23] 863 6 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed7 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 17374541261045760 10891212595306835 [991, 127, 73, 43, 23] 991 3 ≠ 0 := by
  decide +kernel

private theorem branch7 : SharpCheck.Refuted cfg (17374541261045760,10891212595306835,[991, 127, 73, 43, 23],991,3) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 17374541261045760 10891212595306835 [991, 127, 73, 43, 23] 991 3 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed7

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed8 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 18075127602216960 11330817543654235 [1031, 127, 73, 31, 23] 1031 4 ≠ 0 := by
  decide +kernel

private theorem branch8 : SharpCheck.Refuted cfg (18075127602216960,11330817543654235,[1031, 127, 73, 31, 23],1031,4) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 18075127602216960 11330817543654235 [1031, 127, 73, 31, 23] 1031 4 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed8

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem computed9 :
    FastSharp.runOf 12 8 66 K4Split.tab_12_8_66 [] 19336183016325120 12122106450679555 [1103, 127, 73, 43, 31] 1103 4 ≠ 0 := by
  decide +kernel

private theorem branch9 : SharpCheck.Refuted cfg (19336183016325120,12122106450679555,[1103, 127, 73, 43, 31],1103,4) := by
  refine SharpCheck.refuted_of_run (C := cfg) (by decide) (fr := []) (by simp) ?_
  change SharpCheck.run (SharpCheck.cfgOf 12 8 66 K4Split.tab_12_8_66) []
    96 19336183016325120 12122106450679555 [1103, 127, 73, 43, 31] 1103 4 ≠ 0
  rw [← FastSharp.runOf_eq 12 8 66 K4Split.tab_12_8_66]
  exact computed9

theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro p prime high residue far T allowed balance st member seen
  have closed : SharpCheck.Refuted cfg st := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact branch0
    · exact branch1
    · exact branch2
    · exact branch3
    · exact branch4
    · exact branch5
    · exact branch6
    · exact branch7
    · exact branch8
    · exact branch9
  have above : (2 : ℕ)^66 < p := lt_of_le_of_lt (by decide) far
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p)
    above allowed normalized
  have cuts : SharpCheck.CutOK cfg T := by
    have canonical := BalanceProfile.sharp_cuts (bits := 66) profile (by decide)
    unfold BalanceProfile.sharpCfg at canonical
    rwa [K4Split.tab_12_8_66_ok] at canonical
  exact (closed T profile cuts seen).elim

end Profile267SmallerCases

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.H4 := Profile267SmallerCases.solved
