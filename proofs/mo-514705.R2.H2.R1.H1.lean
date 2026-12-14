import OMAReductions.R_mo_514705_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Embedding
namespace WFrankl
open Finset
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def flag (p: Prop) [Decidable p]: ℤ := if p then 1 else 0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma flag_nonneg (p: Prop) [Decidable p]: 0 ≤ flag p := by
  by_cases h: p <;> simp [flag, h]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma flag_le (p: Prop) [Decidable p]: flag p ≤ 1 := by
  by_cases h: p <;> simp [flag, h]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma shadow (p a b c: Prop) [Decidable p] [Decidable a] [Decidable b] [Decidable c]
    (ab: a → b → p) (ac: a → c → p) (bc: b → c → p) :
    flag a + flag b + flag c ≤ 1 + 2 * flag p := by
  by_cases hp: p <;> by_cases ha: a <;> by_cases hb: b <;> by_cases hc: c <;>
    simp_all [flag]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s0: Finset (Fin 5) := ∅
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s1: Finset (Fin 5) := {0}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s2: Finset (Fin 5) := {1}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s3: Finset (Fin 5) := {0,1}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s4: Finset (Fin 5) := {2}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s5: Finset (Fin 5) := {0,2}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s6: Finset (Fin 5) := {1,2}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s7: Finset (Fin 5) := {0,1,2}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s8: Finset (Fin 5) := {3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s9: Finset (Fin 5) := {0,3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s10: Finset (Fin 5) := {1,3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s11: Finset (Fin 5) := {0,1,3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s12: Finset (Fin 5) := {2,3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s13: Finset (Fin 5) := {0,2,3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s14: Finset (Fin 5) := {1,2,3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s15: Finset (Fin 5) := {0,1,2,3}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s16: Finset (Fin 5) := {4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s17: Finset (Fin 5) := {0,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s18: Finset (Fin 5) := {1,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s19: Finset (Fin 5) := {0,1,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s20: Finset (Fin 5) := {2,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s21: Finset (Fin 5) := {0,2,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s22: Finset (Fin 5) := {1,2,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s23: Finset (Fin 5) := {0,1,2,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s24: Finset (Fin 5) := {3,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s25: Finset (Fin 5) := {0,3,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s26: Finset (Fin 5) := {1,3,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s27: Finset (Fin 5) := {0,1,3,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s28: Finset (Fin 5) := {2,3,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s29: Finset (Fin 5) := {0,2,3,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s30: Finset (Fin 5) := {1,2,3,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def s31: Finset (Fin 5) := {0,1,2,3,4}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma enumerate (w: Finset (Fin 5) → ℤ) :
    (∑ A, w A) = w s0 + w s1 + w s2 + w s3 + w s4 + w s5 + w s6 + w s7 + w s8 + w s9 + w s10 + w s11 + w s12 + w s13 + w s14 + w s15 + w s16 + w s17 + w s18 + w s19 + w s20 + w s21 + w s22 + w s23 + w s24 + w s25 + w s26 + w s27 + w s28 + w s29 + w s30 + w s31 := by
  have E: (univ: Finset (Finset (Fin 5))) = {s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31} := by decide
  rw [E]
  repeat' rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem five_atom_trace (F: Finset (Finset (Fin 5)))
    (closed: ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (empty: ∅ ∈ F) (single: ∀ i: Fin 5, {i} ∈ F) :
    0 ≤ ∑ A ∈ F, (5 - 2 * (A.card: ℤ)) := by
  let e := flag (s3 ∈ F) + flag (s5 ∈ F) + flag (s6 ∈ F) + flag (s9 ∈ F) + flag (s10 ∈ F) + flag (s12 ∈ F) + flag (s17 ∈ F) + flag (s18 ∈ F) + flag (s20 ∈ F) + flag (s24 ∈ F)
  let t := flag (s7 ∈ F) + flag (s11 ∈ F) + flag (s13 ∈ F) + flag (s14 ∈ F) + flag (s19 ∈ F) + flag (s21 ∈ F) + flag (s22 ∈ F) + flag (s25 ∈ F) + flag (s26 ∈ F) + flag (s28 ∈ F)
  let f := flag (s15 ∈ F) + flag (s23 ∈ F) + flag (s27 ∈ F) + flag (s29 ∈ F) + flag (s30 ∈ F)
  let g := flag (s31 ∈ F)
  have hc {A B C: Finset (Fin 5)} (eq: A ∩ B = C) (a: A ∈ F) (b: B ∈ F): C ∈ F :=
    eq ▸ closed A a B b
  have row3 := shadow (s3 ∈ F) (s7 ∈ F) (s11 ∈ F) (s19 ∈ F)
    (hc (show s7 ∩ s11 = s3 by decide)) (hc (show s7 ∩ s19 = s3 by decide))
    (hc (show s11 ∩ s19 = s3 by decide))
  have row5 := shadow (s5 ∈ F) (s7 ∈ F) (s13 ∈ F) (s21 ∈ F)
    (hc (show s7 ∩ s13 = s5 by decide)) (hc (show s7 ∩ s21 = s5 by decide))
    (hc (show s13 ∩ s21 = s5 by decide))
  have row6 := shadow (s6 ∈ F) (s7 ∈ F) (s14 ∈ F) (s22 ∈ F)
    (hc (show s7 ∩ s14 = s6 by decide)) (hc (show s7 ∩ s22 = s6 by decide))
    (hc (show s14 ∩ s22 = s6 by decide))
  have row9 := shadow (s9 ∈ F) (s11 ∈ F) (s13 ∈ F) (s25 ∈ F)
    (hc (show s11 ∩ s13 = s9 by decide)) (hc (show s11 ∩ s25 = s9 by decide))
    (hc (show s13 ∩ s25 = s9 by decide))
  have row10 := shadow (s10 ∈ F) (s11 ∈ F) (s14 ∈ F) (s26 ∈ F)
    (hc (show s11 ∩ s14 = s10 by decide)) (hc (show s11 ∩ s26 = s10 by decide))
    (hc (show s14 ∩ s26 = s10 by decide))
  have row12 := shadow (s12 ∈ F) (s13 ∈ F) (s14 ∈ F) (s28 ∈ F)
    (hc (show s13 ∩ s14 = s12 by decide)) (hc (show s13 ∩ s28 = s12 by decide))
    (hc (show s14 ∩ s28 = s12 by decide))
  have row17 := shadow (s17 ∈ F) (s19 ∈ F) (s21 ∈ F) (s25 ∈ F)
    (hc (show s19 ∩ s21 = s17 by decide)) (hc (show s19 ∩ s25 = s17 by decide))
    (hc (show s21 ∩ s25 = s17 by decide))
  have row18 := shadow (s18 ∈ F) (s19 ∈ F) (s22 ∈ F) (s26 ∈ F)
    (hc (show s19 ∩ s22 = s18 by decide)) (hc (show s19 ∩ s26 = s18 by decide))
    (hc (show s22 ∩ s26 = s18 by decide))
  have row20 := shadow (s20 ∈ F) (s21 ∈ F) (s22 ∈ F) (s28 ∈ F)
    (hc (show s21 ∩ s22 = s20 by decide)) (hc (show s21 ∩ s28 = s20 by decide))
    (hc (show s22 ∩ s28 = s20 by decide))
  have row24 := shadow (s24 ∈ F) (s25 ∈ F) (s26 ∈ F) (s28 ∈ F)
    (hc (show s25 ∩ s26 = s24 by decide)) (hc (show s25 ∩ s28 = s24 by decide))
    (hc (show s26 ∩ s28 = s24 by decide))
  have incidences: 3 * t ≤ 10 + 2 * e := by
    dsimp only [t, e]
    linarith only [row3, row5, row6, row9, row10, row12, row17, row18, row20, row24]
  have enonneg: 0 ≤ e := by
    dsimp only [e]
    linarith only [flag_nonneg (s3 ∈ F), flag_nonneg (s5 ∈ F), flag_nonneg (s6 ∈ F), flag_nonneg (s9 ∈ F), flag_nonneg (s10 ∈ F), flag_nonneg (s12 ∈ F), flag_nonneg (s17 ∈ F), flag_nonneg (s18 ∈ F), flag_nonneg (s20 ∈ F), flag_nonneg (s24 ∈ F)]
  have gbound: g ≤ 1 := flag_le _
  have fbound: f ≤ 5 := by
    dsimp only [f]
    linarith only [flag_le (s15 ∈ F), flag_le (s23 ∈ F), flag_le (s27 ∈ F), flag_le (s29 ∈ F), flag_le (s30 ∈ F)]
  have raw: 0 ≤ 20 + e - t - 3*f - 5*g := by
    by_cases small: f ≤ 4
    · omega
    · have allFour: s15 ∈ F ∧ s23 ∈ F ∧ s27 ∈ F ∧ s29 ∈ F ∧ s30 ∈ F := by
        by_contra miss
        dsimp only [f] at small
        by_cases h15: s15 ∈ F <;> by_cases h23: s23 ∈ F <;> by_cases h27: s27 ∈ F <;> by_cases h29: s29 ∈ F <;> by_cases h30: s30 ∈ F <;> simp_all only [flag, if_true, if_false, and_self, not_true_eq_false, not_false_eq_true] <;> omega
      obtain ⟨h15, h23, h27, h29, h30⟩ := allFour
      have h7: s7 ∈ F := hc (show s15 ∩ s23 = s7 by decide) h15 h23
      have h11: s11 ∈ F := hc (show s15 ∩ s27 = s11 by decide) h15 h27
      have h13: s13 ∈ F := hc (show s15 ∩ s29 = s13 by decide) h15 h29
      have h14: s14 ∈ F := hc (show s15 ∩ s30 = s14 by decide) h15 h30
      have h19: s19 ∈ F := hc (show s23 ∩ s27 = s19 by decide) h23 h27
      have h21: s21 ∈ F := hc (show s23 ∩ s29 = s21 by decide) h23 h29
      have h22: s22 ∈ F := hc (show s23 ∩ s30 = s22 by decide) h23 h30
      have h25: s25 ∈ F := hc (show s27 ∩ s29 = s25 by decide) h27 h29
      have h26: s26 ∈ F := hc (show s27 ∩ s30 = s26 by decide) h27 h30
      have h28: s28 ∈ F := hc (show s29 ∩ s30 = s28 by decide) h29 h30
      have h3: s3 ∈ F := hc (show s7 ∩ s11 = s3 by decide) h7 h11
      have h5: s5 ∈ F := hc (show s7 ∩ s13 = s5 by decide) h7 h13
      have h6: s6 ∈ F := hc (show s7 ∩ s14 = s6 by decide) h7 h14
      have h9: s9 ∈ F := hc (show s11 ∩ s13 = s9 by decide) h11 h13
      have h10: s10 ∈ F := hc (show s11 ∩ s14 = s10 by decide) h11 h14
      have h12: s12 ∈ F := hc (show s13 ∩ s14 = s12 by decide) h13 h14
      have h17: s17 ∈ F := hc (show s19 ∩ s21 = s17 by decide) h19 h21
      have h18: s18 ∈ F := hc (show s19 ∩ s22 = s18 by decide) h19 h22
      have h20: s20 ∈ F := hc (show s21 ∩ s22 = s20 by decide) h21 h22
      have h24: s24 ∈ F := hc (show s25 ∩ s26 = s24 by decide) h25 h26
      have eTen: e = 10 := by simp [e, flag, h3, h5, h6, h9, h10, h12, h17, h18, h20, h24]
      omega
  have sel (A: Finset (Fin 5)) :
      (if A ∈ F then (5 - 2 * (A.card: ℤ)) else 0) = (5 - 2 * (A.card: ℤ)) * flag (A ∈ F) := by
    by_cases h: A ∈ F <;> simp [flag, h]
  have expn: (∑ A ∈ F, (5 - 2 * (A.card: ℤ))) =
      ∑ A: Finset (Fin 5), (5 - 2 * (A.card: ℤ)) * flag (A ∈ F) := by
    simp_rw [← sel, ← Finset.sum_filter]
    simp
  rw [expn, enumerate]
  change 0 ≤ (5 - 2 * (s0.card: ℤ)) * flag (s0 ∈ F) + (5 - 2 * (s1.card: ℤ)) * flag (s1 ∈ F) + (5 - 2 * (s2.card: ℤ)) * flag (s2 ∈ F) + (5 - 2 * (s3.card: ℤ)) * flag (s3 ∈ F) + (5 - 2 * (s4.card: ℤ)) * flag (s4 ∈ F) + (5 - 2 * (s5.card: ℤ)) * flag (s5 ∈ F) + (5 - 2 * (s6.card: ℤ)) * flag (s6 ∈ F) + (5 - 2 * (s7.card: ℤ)) * flag (s7 ∈ F) + (5 - 2 * (s8.card: ℤ)) * flag (s8 ∈ F) + (5 - 2 * (s9.card: ℤ)) * flag (s9 ∈ F) + (5 - 2 * (s10.card: ℤ)) * flag (s10 ∈ F) + (5 - 2 * (s11.card: ℤ)) * flag (s11 ∈ F) + (5 - 2 * (s12.card: ℤ)) * flag (s12 ∈ F) + (5 - 2 * (s13.card: ℤ)) * flag (s13 ∈ F) + (5 - 2 * (s14.card: ℤ)) * flag (s14 ∈ F) + (5 - 2 * (s15.card: ℤ)) * flag (s15 ∈ F) + (5 - 2 * (s16.card: ℤ)) * flag (s16 ∈ F) + (5 - 2 * (s17.card: ℤ)) * flag (s17 ∈ F) + (5 - 2 * (s18.card: ℤ)) * flag (s18 ∈ F) + (5 - 2 * (s19.card: ℤ)) * flag (s19 ∈ F) + (5 - 2 * (s20.card: ℤ)) * flag (s20 ∈ F) + (5 - 2 * (s21.card: ℤ)) * flag (s21 ∈ F) + (5 - 2 * (s22.card: ℤ)) * flag (s22 ∈ F) + (5 - 2 * (s23.card: ℤ)) * flag (s23 ∈ F) + (5 - 2 * (s24.card: ℤ)) * flag (s24 ∈ F) + (5 - 2 * (s25.card: ℤ)) * flag (s25 ∈ F) + (5 - 2 * (s26.card: ℤ)) * flag (s26 ∈ F) + (5 - 2 * (s27.card: ℤ)) * flag (s27 ∈ F) + (5 - 2 * (s28.card: ℤ)) * flag (s28 ∈ F) + (5 - 2 * (s29.card: ℤ)) * flag (s29 ∈ F) + (5 - 2 * (s30.card: ℤ)) * flag (s30 ∈ F) + (5 - 2 * (s31.card: ℤ)) * flag (s31 ∈ F)
  have base0: flag (s0 ∈ F) = 1 := if_pos empty
  have base1: flag (s1 ∈ F) = 1 := if_pos (single 0)
  have base2: flag (s2 ∈ F) = 1 := if_pos (single 1)
  have base4: flag (s4 ∈ F) = 1 := if_pos (single 2)
  have base8: flag (s8 ∈ F) = 1 := if_pos (single 3)
  have base16: flag (s16 ∈ F) = 1 := if_pos (single 4)
  simp only [show s0.card = 0 by decide, show s1.card = 1 by decide, show s2.card = 1 by decide, show s3.card = 2 by decide, show s4.card = 1 by decide, show s5.card = 2 by decide, show s6.card = 2 by decide, show s7.card = 3 by decide, show s8.card = 1 by decide, show s9.card = 2 by decide, show s10.card = 2 by decide, show s11.card = 3 by decide, show s12.card = 2 by decide, show s13.card = 3 by decide, show s14.card = 3 by decide, show s15.card = 4 by decide, show s16.card = 1 by decide, show s17.card = 2 by decide, show s18.card = 2 by decide, show s19.card = 3 by decide, show s20.card = 2 by decide, show s21.card = 3 by decide, show s22.card = 3 by decide, show s23.card = 4 by decide, show s24.card = 2 by decide, show s25.card = 3 by decide, show s26.card = 3 by decide, show s27.card = 4 by decide, show s28.card = 3 by decide, show s29.card = 4 by decide, show s30.card = 4 by decide, show s31.card = 5 by decide, base0, base1, base2, base4, base8, base16]
  dsimp only [e, t, f, g] at raw
  push_cast
  linarith only [raw]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma small_atom_trace {n: ℕ} (size: n ≤ 4) (F: Finset (Finset (Fin n)))
    (empty: ∅ ∈ F) (single: ∀ i: Fin n, {i} ∈ F) :
    0 ≤ ∑ A ∈ F, ((n: ℤ) - 2 * A.card) := by
  have total: (∑ A: Finset (Fin n), ((n: ℤ) - 2 * A.card)) = 0 := by
    interval_cases n <;> decide
  have removed: ∑ A ∈ univ \ F, ((n: ℤ) - 2 * A.card) ≤ 0 := by
    apply Finset.sum_nonpos
    intro A hA
    have absent := (Finset.mem_sdiff.mp hA).2
    have two: 2 ≤ A.card := by
      by_contra! less
      have cases: A.card = 0 ∨ A.card = 1 := by omega
      rcases cases with h0 | h1
      · exact absent ((Finset.card_eq_zero.mp h0).symm ▸ empty)
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact absent (single i)
    omega
  have both := Finset.sum_sdiff (Finset.subset_univ F) (f := fun A => (n: ℤ) - 2 * A.card)
  omega
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem atom_trace {α: Type*} [Fintype α] [DecidableEq α] (size: Fintype.card α ≤ 5)
    (F: Finset (Finset α)) (closed: ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (empty: ∅ ∈ F) (single: ∀ i: α, {i} ∈ F) :
    0 ≤ ∑ A ∈ F, ((Fintype.card α: ℤ) - 2 * A.card) := by
  let n := Fintype.card α
  let e: α ≃ Fin n := Fintype.equivFin α
  let G := F.map e.finsetCongr.toEmbedding
  have put {A: Finset α} (ha: A ∈ F): A.map e.toEmbedding ∈ G :=
    Finset.mem_map.mpr ⟨A, ha, rfl⟩
  have ec: ∅ ∈ G := by simpa using put empty
  have sc (i: Fin n): {i} ∈ G := by simpa using put (single (e.symm i))
  have cc: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G := by
    intro A ha B hb
    obtain ⟨S, hs, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨T, ht, rfl⟩ := Finset.mem_map.mp hb
    simpa [Equiv.finsetCongr_apply, Finset.map_inter] using put (closed S hs T ht)
  have worker {k: ℕ} (hk: k ≤ 5) (H: Finset (Finset (Fin k)))
      (cl: ∀ A ∈ H, ∀ B ∈ H, A ∩ B ∈ H) (em: ∅ ∈ H) (si: ∀ i: Fin k, {i} ∈ H) :
      0 ≤ ∑ A ∈ H, ((k: ℤ) - 2 * A.card) := by
    by_cases four: k ≤ 4
    · exact small_atom_trace four H em si
    · have eq: k = 5 := by omega
      subst k
      exact five_atom_trace H cl em si
  have out := worker (k := n) size G cc ec sc
  simpa [G, Equiv.finsetCongr_apply, n] using out
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem local_atom_trace {α: Type*} [DecidableEq α] (T: Finset α) (size: T.card ≤ 5)
    (G: Finset (Finset α)) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    (empty: ∅ ∈ G) (single: ∀ i ∈ T, {i} ∈ G) :
    0 ≤ ∑ A ∈ G.filter (· ⊆ T), ((T.card: ℤ) - 2 * A.card) := by
  let R := G.filter (· ⊆ T)
  let down (A: Finset α) := A.subtype (· ∈ T)
  let H := R.image down
  have up {A: Finset α} (ha: A ∈ R) :
      (down A).map (Function.Embedding.subtype _) = A :=
    Finset.subtype_map_of_mem (fun _ hx => (Finset.mem_filter.mp ha).2 hx)
  have hc: ∀ A ∈ H, ∀ B ∈ H, A ∩ B ∈ H := by
    intro A ha B hb
    obtain ⟨S, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨V, hv, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨S ∩ V, ?_, ?_⟩
    · obtain ⟨sm, st⟩ := Finset.mem_filter.mp hs
      obtain ⟨vm, _⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨closed S sm V vm, Finset.inter_subset_left.trans st⟩
    · ext i
      simp [down]
  have he: ∅ ∈ H := by
    refine Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr ⟨empty, Finset.empty_subset _⟩, ?_⟩
    ext i
    simp [down]
  have hs (i: T): {i} ∈ H := by
    refine Finset.mem_image.mpr ⟨{i.val}, Finset.mem_filter.mpr
      ⟨single i.val i.property, Finset.singleton_subset_iff.mpr i.property⟩, ?_⟩
    ext j
    simp only [down, Finset.mem_subtype, Finset.mem_singleton]
    exact Subtype.ext_iff.symm
  have inject: Set.InjOn down (↑R: Set (Finset α)) := by
    intro A ha B hb eq
    rw [← up ha, ← up hb, eq]
  have v := atom_trace (α := T) (by simpa using size) H hc he hs
  rw [show H = R.image down from rfl, Finset.sum_image inject] at v
  have eq: (∑ A ∈ R, ((Fintype.card T: ℤ) - 2 * (down A).card)) =
      ∑ A ∈ R, ((T.card: ℤ) - 2 * A.card) := by
    apply Finset.sum_congr rfl
    intro A ha
    have card: (down A).card = A.card := by
      simpa only [Finset.card_map] using congrArg Finset.card (up ha)
    simp [card]
  exact eq ▸ v
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem whole_class_trace {α: Type*} [DecidableEq α] (P G: Finset (Finset α))
    (size: P.card ≤ 5) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G)
    (present: P ⊆ G) (nonempty: ∀ A ∈ P, A.Nonempty)
    (incomparable: ∀ A ∈ P, ∀ B ∈ P, A ⊆ B → A = B)
    (decompose: ∀ C ∈ G, (P.filter (· ⊆ C)).biUnion id = C) :
    0 ≤ ∑ C ∈ G, ((P.card: ℤ) - 2 * (P.filter (· ⊆ C)).card) := by
  let atoms (C: Finset α) := P.filter (· ⊆ C)
  let H := G.image atoms
  have hc: ∀ S ∈ H, ∀ T ∈ H, S ∩ T ∈ H := by
    intro S hs T ht
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨A ∩ B, closed A ha B hb, ?_⟩
    ext K
    simp only [atoms, Finset.mem_filter, Finset.mem_inter, Finset.subset_inter_iff]
    tauto
  have he: ∅ ∈ H := by
    refine Finset.mem_image.mpr ⟨∅, empty, ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨ap, ae⟩ := Finset.mem_filter.mp ha
    obtain ⟨x, hx⟩ := nonempty A ap
    exact Finset.notMem_empty x (ae hx)
  have hs: ∀ A ∈ P, {A} ∈ H := by
    intro A ha
    refine Finset.mem_image.mpr ⟨A, present ha, ?_⟩
    ext B
    simp only [atoms, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, sub⟩
      exact incomparable B hb A ha sub
    · rintro rfl
      exact ⟨ha, Finset.Subset.rfl⟩
  have filt: H.filter (· ⊆ P) = H := by
    apply Finset.filter_true_of_mem
    intro S hs
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.filter_subset _ _
  have bdC := local_atom_trace P size H hc he hs
  rw [filt] at bdC
  have inj: Set.InjOn atoms (↑G: Set (Finset α)) := by
    intro A ha B hb eq
    exact (decompose A ha).symm.trans ((congrArg (fun X: Finset (Finset α) => X.biUnion id) eq).trans (decompose B hb))
  simpa only [H, Finset.sum_image inj, atoms] using bdC
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
def complementFamily (F: Finset (Finset α)) (U: Finset α) :=
  F.image (fun A => U \ A)
def margin (F: Finset (Finset α)) (m: ℕ) (c: Finset α → ℝ) (k: α): ℝ :=
  (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) -
    ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B
def delta (G: Finset (Finset α)) (T: Finset α) (k: α): ℝ :=
  ∑ C ∈ G.filter (· ⊆ T), if k ∈ C then -1 else 1
def monomial (x: α → ℝ) (B: Finset α): ℝ := ∏ k ∈ B, x k
theorem raw_sum {F: Finset (Finset α)} {U: Finset α} (cover: ∀ A ∈ F, A ⊆ U)
    (m: ℕ) (c: Finset α → ℝ) (w: α → ℝ) :
    (∑ k ∈ U, w k * margin F m c k) =
      ∑ B ∈ U.powersetCard m, c B * ∑ k ∈ U \ B, w k * delta (complementFamily F U) (U \ B) k := by
  calc
    _ = ∑ k ∈ U, ∑ B ∈ U.powersetCard m, w k *
        (if k ∈ B then 0 else c B * delta (complementFamily F U) (U \ B) k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.mul_sum]
      congr 1
      exact WeightedFranklHigh.score_expand cover hk m c
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B hB
      have filt: U.filter (· ∉ B) = U \ B := by ext k; simp
      rw [← filt, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h: k ∈ B <;> simp [h, mul_left_comm]
theorem witness_of_weighted_sum {F: Finset (Finset α)} {U: Finset α} {m: ℕ}
    {c: Finset α → ℝ} {w: α → ℝ}
    (wn: ∀ k ∈ U, 0 ≤ w k) (wp: ∃ k ∈ U, 0 < w k)
    (hs: 0 ≤ ∑ k ∈ U, w k * margin F m c k): ∃ k ∈ U, 0 ≤ margin F m c k := by
  by_contra! ctC
  obtain ⟨k, hk, hp⟩ := wp
  have neg: ∑ i ∈ U, w i * margin F m c i < 0 := by
    apply Finset.sum_neg'
    · intro i hi
      exact mul_nonpos_of_nonneg_of_nonpos (wn i hi) (ctC i hi).le
    · exact ⟨k, hk, mul_neg_of_pos_of_neg hp (ctC k hk)⟩
  exact hs.not_gt neg
theorem witness_of_raw {F: Finset (Finset α)} {U: Finset α} (cover: ∀ A ∈ F, A ⊆ U)
    {m: ℕ} (c: Finset α → ℝ) (cn: ∀ B, 0 ≤ c B) (w: α → ℝ)
    (wn: ∀ k ∈ U, 0 ≤ w k) (wp: ∃ k ∈ U, 0 < w k)
    (localBound: ∀ B ∈ U.powersetCard m,
      0 ≤ ∑ k ∈ U \ B, w k * delta (complementFamily F U) (U \ B) k) :
    ∃ k ∈ U, 0 ≤ margin F m c k := by
  apply witness_of_weighted_sum wn wp
  rw [raw_sum cover]
  exact Finset.sum_nonneg fun B hB => mul_nonneg (cn B) (localBound B hB)
theorem raise_degree (U: Finset α) (m: ℕ) (k: α) (hk: k ∈ U)
    (v: Finset α → ℝ) :
    (∑ B ∈ (U.powersetCard m).filter (k ∉ ·), v (insert k B)) =
      ∑ D ∈ (U.powersetCard (m+1)).filter (k ∈ ·), v D := by
  refine Finset.sum_bij' (fun B _ => insert k B) (fun D _ => D.erase k) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hB, hn⟩ := Finset.mem_filter.mp hB
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hk sub, by simp [hn, card]⟩, Finset.mem_insert_self _ _⟩
  · intro D hD
    obtain ⟨hD, hin⟩ := Finset.mem_filter.mp hD
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset _ _).trans sub, by simp [Finset.card_erase_of_mem hin, card]⟩,
      Finset.notMem_erase _ _⟩
  · intro B hB; exact Finset.erase_insert (Finset.mem_filter.mp hB).2
  · intro D hD; exact Finset.insert_erase (Finset.mem_filter.mp hD).2
  · intro B _; rfl
theorem exterior_sum {F: Finset (Finset α)} {U: Finset α} (cover: ∀ A ∈ F, A ⊆ U)
    (m: ℕ) (x b: α → ℝ) :
    (∑ k ∈ U, (b k * x k) * margin F m (monomial x) k) =
      ∑ D ∈ U.powersetCard (m+1), monomial x D *
        ∑ k ∈ D, b k * delta (complementFamily F U) (insert k (U \ D)) k := by
  let G := complementFamily F U
  let v (k: α) (D: Finset α) := monomial x D * (b k * delta G (insert k (U \ D)) k)
  calc
    _ = ∑ k ∈ U, ∑ B ∈ (U.powersetCard m).filter (k ∉ ·), v k (insert k B) := by
      apply Finset.sum_congr rfl
      intro k hk
      have ex: margin F m (monomial x) k =
          ∑ B ∈ U.powersetCard m, if k ∈ B then 0 else monomial x B * delta G (U \ B) k :=
        WeightedFranklHigh.score_expand cover hk m (monomial x)
      rw [ex, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B hB
      by_cases hin: k ∈ B
      · simp [hin]
      · have comp: insert k (U \ insert k B) = U \ B := by
          ext i
          by_cases eq: i = k
          · subst i; simp [hk, hin]
          · simp [eq]
        simp only [hin, not_false_eq_true, if_true, if_false, v, monomial, Finset.prod_insert hin, comp]
        ring
    _ = ∑ k ∈ U, ∑ D ∈ (U.powersetCard (m+1)).filter (k ∈ ·), v k D := by
      apply Finset.sum_congr rfl
      intro k hk
      exact raise_degree U m k hk (v k)
    _ = _ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D hD
      have eq: U.filter (· ∈ D) = D := by
        ext k
        exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(Finset.mem_powersetCard.mp hD).1 h,h⟩⟩
      rw [← Finset.sum_filter, eq, Finset.mul_sum]
theorem witness_of_exterior {F: Finset (Finset α)} {U: Finset α} (cover: ∀ A ∈ F, A ⊆ U)
    {m: ℕ} (x b: α → ℝ) (xn: ∀ k, 0 ≤ x k) (bn: ∀ k ∈ U, 0 ≤ b k)
    (pos: ∃ k ∈ U, 0 < b k * x k)
    (localBound: ∀ D ∈ U.powersetCard (m+1),
      0 ≤ ∑ k ∈ D, b k * delta (complementFamily F U) (insert k (U \ D)) k) :
    ∃ k ∈ U, 0 ≤ margin F m (monomial x) k := by
  apply witness_of_weighted_sum (w := fun k => b k * x k) (fun i hi => mul_nonneg (bn i hi) (xn i)) pos
  rw [exterior_sum cover]
  exact Finset.sum_nonneg fun D hD => mul_nonneg (Finset.prod_nonneg fun i _ => xn i) (localBound D hD)
theorem nonnegative_of_positive (F: Finset (Finset α)) (U: Finset α) (m: ℕ)
    (positive: ∀ y: α → ℝ, (∀ i, 0 < y i) → ∃ k ∈ U, 0 ≤ margin F m (monomial y) k)
    (x: α → ℝ) (xn: ∀ i, 0 ≤ x i) :
    ∃ k ∈ U, 0 ≤ margin F m (monomial x) k := by
  let q (k: α) (t: ℝ) := margin F m (monomial (fun i => x i+t)) k
  let E: Set ℝ := ⋃ k ∈ U, {t: ℝ | 0 ≤ q k t}
  have cl: IsClosed E := by
    apply isClosed_biUnion_finset
    intro k hk
    apply isClosed_le continuous_const
    dsimp [q, margin, monomial]
    fun_prop
  have pos: Set.Ioi (0: ℝ) ⊆ E := by
    intro t ht
    obtain ⟨k,hk,h⟩ := positive (fun i => x i+t) (fun i => add_pos_of_nonneg_of_pos (xn i) ht)
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk,h⟩⟩
  have mem: (0: ℝ) ∈ E := closure_minimal pos cl (by simp [closure_Ioi])
  obtain ⟨k,h⟩ := Set.mem_iUnion.mp mem
  obtain ⟨hk,hkq⟩ := Set.mem_iUnion.mp h
  exact ⟨k,hk, by simpa [q] using hkq⟩
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
structure Cores (G: Finset (Finset α)) (U: Finset α) where
  M: α → Finset α
  point: ∀ i ∈ U, i ∈ M i
  member: ∀ i ∈ U, M i ∈ G
  least: ∀ i ∈ U, ∀ C ∈ G, i ∈ C → M i ⊆ C
  bdC: ∀ i ∈ U, (M i).card ≤ 3
  inside: ∀ i ∈ U, M i ⊆ U
theorem small_cores {G: Finset (Finset α)} {U: Finset α}
    (meet: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (inside: ∀ C ∈ G, C ⊆ U)
    (small: ∀ i ∈ U, ∃ C ∈ G, i ∈ C ∧ C.card ≤ 3): Nonempty (Cores G U) := by
  classical
  have existsM (i: U): ∃ K ∈ G, i.val ∈ K ∧ (∀ C ∈ G, i.val ∈ C → K ⊆ C) ∧ K.card ≤ 3 := by
    obtain ⟨C,cg,ic,sc⟩ := small i i.property
    obtain ⟨K,kg,ik,le⟩ := WeightedFranklHigh.minimum_complement G meet ⟨C,cg,ic⟩
    exact ⟨K,kg,ik,le,(Finset.card_le_card (le C cg ic)).trans sc⟩
  choose K kg kp kl ks using existsM
  let M (i: α) := if h: i ∈ U then K ⟨i,h⟩ else ∅
  refine ⟨⟨M, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi; simpa [M, hi] using kp ⟨i,hi⟩
  · intro i hi; simpa [M, hi] using kg ⟨i,hi⟩
  · intro i hi; simpa [M, hi] using kl ⟨i,hi⟩
  · intro i hi; simpa [M, hi] using ks ⟨i,hi⟩
  · intro i hi; simpa [M, hi] using inside _ (kg ⟨i,hi⟩)
noncomputable def classWeight (M: α → Finset α) (k: α): ℝ := ((M k).card: ℝ)⁻¹
theorem weighted_sign {T C: Finset α} (sub: C ⊆ T) (w: α → ℝ) :
    (∑ k ∈ T, w k * (if k ∈ C then -1 else 1)) = (∑ k ∈ T, w k) - 2 * ∑ k ∈ C, w k := by
  have aux (k: α): w k * (if k ∈ C then -1 else 1) = w k - (if k ∈ C then 2 * w k else 0) := by
    by_cases h: k ∈ C <;> simp [h]; ring
  simp_rw [aux]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
  have filt: T.filter (· ∈ C) = C := by
    ext k
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨sub h,h⟩⟩
  rw [filt]
theorem pure_local {G: Finset (Finset α)} {U T: Finset α}
    (cores: Cores G U) (meet: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G)
    (pure: ∀ i ∈ U, ∀ j ∈ cores.M i, cores.M j = cores.M i)
    (tu: T ⊆ U) (size: T.card ≤ 5) :
    0 ≤ ∑ k ∈ T, classWeight cores.M k * delta G T k := by
  classical
  let M := cores.M
  let w := classWeight M
  let P := (T.image M).filter (· ⊆ T)
  let R := G.filter (· ⊆ T)
  have pmem {A: Finset α} (h: A ∈ P): ∃ i ∈ T, M i = A := Finset.mem_image.mp (Finset.mem_filter.mp h).1
  have pnon {A: Finset α} (h: A ∈ P): A.Nonempty := by
    obtain ⟨i, hi, rfl⟩ := pmem h
    exact ⟨i, cores.point i (tu hi)⟩
  have pmatch {A: Finset α} (h: A ∈ P) {j: α} (hj: j ∈ A): M j = A := by
    obtain ⟨i, hi, rfl⟩ := pmem h
    exact pure i (tu hi) j hj
  have psum {A: Finset α} (h: A ∈ P): (∑ k ∈ A, w k) = 1 := by
    have e: (∑ k ∈ A, w k) = ∑ _k ∈ A, (A.card: ℝ)⁻¹ := by
      exact Finset.sum_congr rfl fun k hk => by simp [w, classWeight, pmatch h hk]
    rw [e, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Finset.card_pos.mpr (pnon h)).ne')
  have pd: ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B := by
    intro A ha B hb ne
    apply Finset.disjoint_left.mpr
    intro i ia ib
    exact ne ((pmatch ha ia).symm.trans (pmatch hb ib))
  have pack (Q: Finset (Finset α)) (qp: Q ⊆ P) :
      (∑ k ∈ Q.biUnion id, w k) = (Q.card: ℝ) := by
    rw [Finset.sum_biUnion (t := id) (f := w) (fun A ha B hb ne => pd A (qp ha) B (qp hb) ne)]
    simpa using Finset.sum_congr (s₁ := Q) (s₂ := Q) (f := fun A => ∑ k ∈ A, w k)
      (g := fun _ => (1: ℝ)) rfl (fun A ha => psum (qp ha))
  have part: P.biUnion id ⊆ T := by
    intro i hi
    obtain ⟨A, ha, ia⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp ha).2 ia
  have total: (P.card: ℝ) ≤ ∑ k ∈ T, w k := by
    rw [← pack P Finset.Subset.rfl]
    apply Finset.sum_le_sum_of_subset_of_nonneg part
    intro k _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have decomp (C: Finset α) (hC: C ∈ R): (P.filter (· ⊆ C)).biUnion id = C := by
    obtain ⟨cg, ct⟩ := Finset.mem_filter.mp hC
    ext i
    constructor
    · intro hi
      obtain ⟨A, ha, ia⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp ha).2 ia
    · intro ic
      have it := ct ic
      have sub := cores.least i (tu it) C cg ic
      have mp: M i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem M it, sub.trans ct⟩
      exact Finset.mem_biUnion.mpr ⟨M i, Finset.mem_filter.mpr ⟨mp,sub⟩, cores.point i (tu it)⟩
  have rc: ∀ A ∈ R, ∀ B ∈ R, A ∩ B ∈ R := by
    intro A ha B hb
    obtain ⟨ag, at'⟩ := Finset.mem_filter.mp ha
    obtain ⟨bg, _⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨meet A ag B bg, Finset.inter_subset_left.trans at'⟩
  have pp: P ⊆ R := by
    intro A ha
    obtain ⟨i, hi, rfl⟩ := pmem ha
    exact Finset.mem_filter.mpr ⟨cores.member i (tu hi),(Finset.mem_filter.mp ha).2⟩
  have pincomp: ∀ A ∈ P, ∀ B ∈ P, A ⊆ B → A = B := by
    intro A ha B hb sub
    obtain ⟨i,ia⟩ := pnon ha
    exact (pmatch ha ia).symm.trans (pmatch hb (sub ia))
  have count: P.card ≤ 5 :=
    ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans size
  have lower := whole_class_trace P R count rc
    (Finset.mem_filter.mpr ⟨empty, Finset.empty_subset _⟩) pp (fun _ h => pnon h) pincomp decomp
  have realLower: 0 ≤ ∑ C ∈ R, ((P.card: ℝ) - 2 * (P.filter (· ⊆ C)).card) := by
    exact_mod_cast lower
  calc
    0 ≤ ∑ C ∈ R, ((P.card: ℝ) - 2 * (P.filter (· ⊆ C)).card) := realLower
    _ ≤ ∑ C ∈ R, ∑ k ∈ T, w k * (if k ∈ C then -1 else 1) := by
      apply Finset.sum_le_sum
      intro C hc
      rw [weighted_sign (Finset.mem_filter.mp hc).2]
      have cp := pack (P.filter (· ⊆ C)) (Finset.filter_subset _ _)
      rw [decomp C hc] at cp
      linarith
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      exact (Finset.mul_sum ..).symm
theorem pure_witness {F: Finset (Finset α)} {U: Finset α} (cover: ∀ A ∈ F, A ⊆ U)
    (up: U.Nonempty) (uin: U ∈ F) (closed: ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {m: ℕ} (size: U.card - m ≤ 5) (c: Finset α → ℝ) (cn: ∀ B, 0 ≤ c B)
    (cores: Cores (complementFamily F U) U)
    (pure: ∀ i ∈ U, ∀ j ∈ cores.M i, cores.M j = cores.M i) :
    ∃ k ∈ U, 0 ≤ margin F m c k := by
  let w := classWeight cores.M
  have emp: ∅ ∈ complementFamily F U := Finset.mem_image.mpr ⟨U,uin,by simp⟩
  have meet: ∀ A ∈ complementFamily F U, ∀ B ∈ complementFamily F U, A ∩ B ∈ complementFamily F U :=
    WeightedFranklHigh.complements_closed closed
  obtain ⟨i,hi⟩ := up
  apply witness_of_raw cover c cn w
  · intro k _; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · refine ⟨i,hi,inv_pos.mpr ?_⟩
    exact_mod_cast Finset.card_pos.mpr (show (cores.M i).Nonempty from ⟨i, cores.point i hi⟩)
  · intro B hB
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hB
    exact pure_local cores meet emp pure Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset sub, card]; exact size)
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
theorem improper_triple_counts {G: Finset (Finset α)} {U T: Finset α} (d: Cores G U)
    (empty: ∅ ∈ G) {k j: α} (ku: k ∈ U) (jp: j ∈ d.M k) (p3: (d.M k).card = 3)
    (diff: d.M j ≠ d.M k) (tu: T ⊆ U) (t5: T.card = 5) :
    (G.filter (fun C => C ⊆ T ∧ k ∈ C)).card ≤ (G.filter (fun C => C ⊆ T ∧ k ∉ C)).card := by
  classical
  let P := d.M k
  let L := G.filter (fun C => C ⊆ T ∧ k ∈ C)
  let R := G.filter (fun C => C ⊆ T ∧ k ∉ C)
  have pl {C: Finset α} (hc: C ∈ L): P ⊆ C :=
    d.least k ku C (mem_filter.mp hc).1 (mem_filter.mp hc).2.2
  by_cases pt: P ⊆ T
  swap
  · have e: L = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun C hc => pt ((pl hc).trans (mem_filter.mp hc).2.1)
    change L.card ≤ R.card
    simp [e]
  have opt: (T \ P).card = 2 := by rw [card_sdiff_of_subset pt,t5]; change 5 - (d.M k).card = 2; omega
  obtain ⟨a,b,ab,opts⟩ := card_eq_two.mp opt
  have ha: a ∈ T \ P := opts ▸ by simp
  have hb: b ∈ T \ P := opts ▸ by simp
  obtain ⟨at',ap⟩ := mem_sdiff.mp ha
  obtain ⟨bt,bp⟩ := mem_sdiff.mp hb
  have cases_of {i: α} (it: i ∈ T): i ∈ P ∨ i = a ∨ i = b := by
    by_cases ip: i ∈ P
    · exact Or.inl ip
    · have h := mem_sdiff.mpr ⟨it,ip⟩
      rw [opts] at h
      simpa using Or.inr (a := i ∈ P) (show i = a ∨ i = b by simpa using h)
  have ju := d.inside k ku jp
  have mj: d.M j ⊆ P := d.least j ju P (d.member k ku) jp
  have kn: k ∉ d.M j := fun kj => diff (Finset.Subset.antisymm mj (d.least k ku _ (d.member j ju) kj))
  have optNo {i: α} (iu: i ∈ U) (ip: i ∉ P): k ∉ d.M i := by
    intro ki
    have le: P ⊆ d.M i := d.least k ku _ (d.member i iu) ki
    have eq: P = d.M i := eq_of_subset_of_card_le le (by change (d.M i).card ≤ (d.M k).card; rw [p3]; exact d.bdC i iu)
    exact ip (eq ▸ d.point i iu)
  let f (C: Finset α) := if a ∈ C then (if b ∈ C then d.M j else d.M a)
    else (if b ∈ C then d.M b else ∅)
  have maps {C: Finset α} (hc: C ∈ L): f C ∈ R := by
    obtain ⟨cg, ct, kc⟩ := mem_filter.mp hc
    by_cases ac: a ∈ C <;> by_cases bc: b ∈ C
    · exact (by simpa [f,ac,bc,R] using (show d.M j ∈ R from
        mem_filter.mpr ⟨d.member j ju, mj.trans pt, kn⟩))
    · have le := d.least a (tu at') C cg ac
      simpa [f,ac,bc] using (show d.M a ∈ R from
        mem_filter.mpr ⟨d.member a (tu at'),le.trans ct,optNo (tu at') ap⟩)
    · have le := d.least b (tu bt) C cg bc
      simpa [f,ac,bc] using (show d.M b ∈ R from
        mem_filter.mpr ⟨d.member b (tu bt),le.trans ct,optNo (tu bt) bp⟩)
    · simpa [f,ac,bc] using (show ∅ ∈ R from mem_filter.mpr ⟨empty,empty_subset _,notMem_empty k⟩)
  -- The output records both optional membership bits.
  have recover {C: Finset α} (hc: C ∈ L) :
      ((a ∈ C) ↔ (a ∈ f C ∨ f C = d.M j)) ∧ ((b ∈ C) ↔ (b ∈ f C ∨ f C = d.M j)) := by
    obtain ⟨cg, ct, kc⟩ := mem_filter.mp hc
    have aj: a ∉ d.M j := fun h => ap (mj h)
    have bj: b ∉ d.M j := fun h => bp (mj h)
    have aa := d.point a (tu at')
    have bb := d.point b (tu bt)
    have dd: d.M j ≠ ∅ := (show (d.M j).Nonempty from ⟨j,d.point j ju⟩).ne_empty
    have ajne: d.M a ≠ d.M j := fun eq => aj (eq ▸ aa)
    have bjne: d.M b ≠ d.M j := fun eq => bj (eq ▸ bb)
    by_cases ac: a ∈ C <;> by_cases bc: b ∈ C
    · simp [f, ac, bc]
    · have miss: b ∉ d.M a := fun h => bc (d.least a (tu at') C cg ac h)
      simp [f, ac, bc, aa, miss, ajne]
    · have miss: a ∉ d.M b := fun h => ac (d.least b (tu bt) C cg bc h)
      simp [f, ac, bc, bb, miss, bjne]
    · simp [f, ac, bc, Ne.symm dd]
  have inj: Set.InjOn f (↑L: Set (Finset α)) := by
    intro C hc D hd e
    have acd: a ∈ C ↔ a ∈ D := (by simpa only [e] using (recover hc).1: a ∈ C ↔ a ∈ f D ∨ f D = d.M j).trans (recover hd).1.symm
    have bcd: b ∈ C ↔ b ∈ D := (by simpa only [e] using (recover hc).2: b ∈ C ↔ b ∈ f D ∨ f D = d.M j).trans (recover hd).2.symm
    ext i
    by_cases it: i ∈ T
    · rcases cases_of it with ip | rfl | rfl
      · exact iff_of_true (pl hc ip) (pl hd ip)
      · exact acd
      · exact bcd
    · exact iff_of_false (fun h => it ((mem_filter.mp hc).2.1 h)) (fun h => it ((mem_filter.mp hd).2.1 h))
  change L.card ≤ R.card
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro D hD
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hD
  exact maps hC
theorem improper_triple_witness {F: Finset (Finset α)} {U: Finset α} (cover: ∀ A ∈ F, A ⊆ U)
    (uin: U ∈ F) {m: ℕ} (size: U.card - m = 5)
    (c: Finset α → ℝ) (cn: ∀ B, 0 ≤ c B) (d: Cores (complementFamily F U) U)
    {k j: α} (ku: k ∈ U) (jp: j ∈ d.M k) (p3: (d.M k).card = 3) (diff: d.M j ≠ d.M k) :
    0 ≤ margin F m c k := by
  have emp: ∅ ∈ complementFamily F U := Finset.mem_image.mpr ⟨U,uin,by simp⟩
  apply WeightedFranklHigh.local_counts_imp_witness cover size c cn ku
  intro T tu t5 _
  exact improper_triple_counts d emp ku jp p3 diff tu t5
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
def lower (G: Finset (Finset α)) (S: Finset α) := G.filter (· ⊆ S)
def fiber (G: Finset (Finset α)) (S: Finset α) (k: α) := S.powerset.filter (fun A => insert k A ∈ G)
theorem delta_insert {G: Finset (Finset α)} {S: Finset α} {k: α} (hk: k ∉ S) :
    delta G (insert k S) k = ((lower G S).card: ℝ) - (fiber G S k).card := by
  let T := insert k S
  let R := lower G T
  have split: delta G T k = ((R.filter (k ∉ ·)).card: ℝ) - (R.filter (k ∈ ·)).card := by
    have e (C: Finset α): (if k ∈ C then (-1:ℝ) else 1) =
        (if k ∉ C then (1:ℝ) else 0) - (if k ∈ C then (1:ℝ) else 0) := by
      by_cases c: k ∈ C <;> simp [c]
    change (∑ C ∈ R, _) = _
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp
  have lo: R.filter (k ∉ ·) = lower G S := by
    ext C
    simp only [R, T, lower, mem_filter]
    constructor
    · rintro ⟨⟨hc,sub⟩,nk⟩
      exact ⟨hc, fun i hi => (mem_insert.mp (sub hi)).resolve_left (fun eq => nk (eq ▸ hi))⟩
    · rintro ⟨hc,sub⟩
      exact ⟨⟨hc,sub.trans (subset_insert _ _)⟩,fun h => hk (sub h)⟩
  have hi: (fiber G S k).image (insert k) = R.filter (k ∈ ·) := by
    ext C
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      obtain ⟨bs,cg⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨cg,Finset.insert_subset_insert k (mem_powerset.mp bs)⟩,mem_insert_self _ _⟩
    · intro h
      obtain ⟨hR,kc⟩ := mem_filter.mp h
      obtain ⟨cg,ct⟩ := mem_filter.mp hR
      refine mem_image.mpr ⟨C.erase k, mem_filter.mpr ⟨mem_powerset.mpr ?_, by simpa [insert_erase kc] using cg⟩,insert_erase kc⟩
      intro i hi
      obtain ⟨ik,ic⟩ := mem_erase.mp hi
      exact (mem_insert.mp (ct ic)).resolve_left ik
  have inj: Set.InjOn (insert k) (↑(fiber G S k): Set (Finset α)) := by
    intro A a B b eq
    have ka: k ∉ A := fun h => hk (mem_powerset.mp (mem_filter.mp a).1 h)
    have kb: k ∉ B := fun h => hk (mem_powerset.mp (mem_filter.mp b).1 h)
    simpa [erase_insert ka, erase_insert kb] using congrArg (fun C: Finset α => C.erase k) eq
  rw [split, lo, ← hi, card_image_of_injOn inj]
theorem exterior_disjoint {G: Finset (Finset α)} (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    {S: Finset α} {k l: α} (ne: k ≠ l) :
    Disjoint (fiber G S k \ lower G S) (fiber G S l \ lower G S) := by
  apply Finset.disjoint_left.mpr
  intro A hA hB
  obtain ⟨ak, no⟩ := mem_sdiff.mp hA
  obtain ⟨al, _⟩ := mem_sdiff.mp hB
  obtain ⟨sub, kg⟩ := mem_filter.mp ak
  have lg := (mem_filter.mp al).2
  have eq: insert k A ∩ insert l A = A := by
    ext i
    simp only [mem_inter, mem_insert]
    grind
  exact no (mem_filter.mpr ⟨eq ▸ closed _ kg _ lg, mem_powerset.mp sub⟩)
theorem incidence_bound {G: Finset (Finset α)} {S L: Finset α} {E: Finset (Finset α)}
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (outside: ∀ k ∈ L, k ∉ S)
    (allowed: ∀ k ∈ L, fiber G S k ⊆ E) :
    (L.card: ℝ) * ((lower G S).card - ((lower G S) ∩ E).card: ℝ) -
        (E \ lower G S).card ≤ ∑ k ∈ L, delta G (insert k S) k := by
  let H := lower G S
  let X := fiber G S
  have unionSub: (L.biUnion fun k => X k \ H) ⊆ E \ H := by
    intro C hc
    obtain ⟨k, hk, km⟩ := mem_biUnion.mp hc
    obtain ⟨cx, ch⟩ := mem_sdiff.mp km
    exact mem_sdiff.mpr ⟨allowed k hk cx,ch⟩
  have pd: Set.PairwiseDisjoint (↑L: Set α) (fun k => X k \ H) :=
    fun k hk l hl ne => exterior_disjoint closed ne
  have unused: (∑ k ∈ L, ((X k \ H).card: ℝ)) ≤ (E \ H).card := by
    exact_mod_cast (show ∑ k ∈ L, (X k \ H).card ≤ (E \ H).card from
      (Finset.card_biUnion pd).symm.trans_le (Finset.card_le_card unionSub))
  have one (k: α) (hk: k ∈ L) :
      ((H.card: ℝ) - (H ∩ E).card) - (X k \ H).card ≤ delta G (insert k S) k := by
    rw [delta_insert (outside k hk)]
    have sub: X k ∩ H ⊆ H ∩ E := fun C h => mem_inter.mpr ⟨(mem_inter.mp h).2,allowed k hk (mem_inter.mp h).1⟩
    have split := Finset.card_sdiff_add_card_inter (X k) H
    have bdC := Finset.card_le_card sub
    change (H.card: ℝ) - (H ∩ E).card - (X k \ H).card ≤ H.card - (X k).card
    exact_mod_cast (show (H.card: ℤ) - (H ∩ E).card - (X k \ H).card ≤ H.card - (X k).card by omega)
  have bysum := Finset.sum_le_sum one
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at bysum
  change (L.card: ℝ) * ((H.card: ℝ) - (H ∩ E).card) - (E \ H).card ≤ _
  linarith
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
structure Star (G: Finset (Finset α)) (p: α) (K: Finset α): Prop where
  separate: p ∉ K
  parent: {p} ∈ G
  pairs: ∀ k ∈ K, {p,k} ∈ G
  force: ∀ k ∈ K, ∀ C ∈ G, k ∈ C → p ∈ C
lemma parent_cube_size {S: Finset α} {p: α} (ps: p ∈ S) (s4: S.card = 4) :
    (S.powerset.filter (p ∈ ·)).card = 8 := by
  let V := (S.erase p).powerset
  have E: V.image (insert p) = S.powerset.filter (p ∈ ·) := by
    ext A
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ps ((mem_powerset.mp hB).trans (erase_subset _ _))),mem_insert_self _ _⟩
    · intro h
      obtain ⟨as',pa⟩ := mem_filter.mp h
      refine mem_image.mpr ⟨A.erase p,mem_powerset.mpr ?_,insert_erase pa⟩
      exact Finset.erase_subset_erase p (mem_powerset.mp as')
  have inj: Set.InjOn (insert p) (↑V: Set (Finset α)) := by
    intro A a B b e
    have na: p ∉ A := fun h => (mem_erase.mp ((mem_powerset.mp a) h)).1 rfl
    have nb: p ∉ B := fun h => (mem_erase.mp ((mem_powerset.mp b) h)).1 rfl
    simpa [erase_insert na,erase_insert nb] using congrArg (fun C: Finset α => C.erase p) e
  rw [← E,card_image_of_injOn inj]
  simp [V,card_erase_of_mem ps,s4]
theorem star_shadow_bound {G: Finset (Finset α)} {p: α} {K S: Finset α}
    (star: Star G p K) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    (ps: p ∈ S) (s4: S.card = 4) :
    let E := S.powerset.filter (p ∈ ·)
    let H := lower G S
    let h := (H ∩ E).card
    ((K \ S).card: ℝ) * ((H.card: ℝ) - h) - (8 - h) ≤
      ∑ k ∈ K \ S, delta G (insert k S) k := by
  dsimp only
  let E := S.powerset.filter (p ∈ ·)
  let H := lower G S
  have al (k: α) (hk: k ∈ K \ S): fiber G S k ⊆ E := by
    intro A ha
    obtain ⟨sub, kg⟩ := mem_filter.mp ha
    have pk := star.force k (mem_sdiff.mp hk).1 _ kg (mem_insert_self _ _)
    have ne: p ≠ k := fun e => star.separate (e ▸ (mem_sdiff.mp hk).1)
    exact mem_filter.mpr ⟨sub,(mem_insert.mp pk).resolve_left ne⟩
  have bd := incidence_bound (E := E) closed (fun k (hk: k ∈ K \ S) => (mem_sdiff.mp hk).2) al
  have count := card_sdiff_add_card_inter E H
  have es: E.card = 8 := parent_cube_size ps s4
  rw [Finset.inter_comm E H, es] at count
  change ((K \ S).card: ℝ) * ((H.card: ℝ) - (H ∩ E).card) - (8 - (H ∩ E).card) ≤ _
  change ((K \ S).card: ℝ) * ((H.card: ℝ) - (H ∩ E).card) - (E \ H).card ≤ _ at bd
  have eq: ((E \ H).card: ℝ) = 8 - (H ∩ E).card := by exact_mod_cast (show ((E \ H).card: ℤ) = 8 - (H ∩ E).card by omega)
  rwa [eq] at bd
theorem star_forced_counts {G: Finset (Finset α)} {p: α} {K S: Finset α}
    (star: Star G p K) (empty: ∅ ∈ G) (ps: p ∈ S) :
    let E := S.powerset.filter (p ∈ ·)
    let H := lower G S
    (K ∩ S).card + 1 ≤ (H ∩ E).card ∧ (H ∩ E).card + 1 ≤ H.card := by
  dsimp only
  let E := S.powerset.filter (p ∈ ·)
  let H := lower G S
  let q (k: α): Finset α := {p,k}
  have neq {k: α} (hk: k ∈ K ∩ S): k ≠ p := fun eq => star.separate (eq ▸ (mem_inter.mp hk).1)
  have inj: Set.InjOn q (↑(K ∩ S): Set α) := by
    intro a ha b hb eq
    have incl: a ∈ q b := eq ▸ (by simp [q]: a ∈ q a)
    simpa [q,neq ha] using incl
  have miss: {p} ∉ (K ∩ S).image q := by
    intro h
    obtain ⟨k,hk,eq⟩ := mem_image.mp h
    have inc: k ∈ ({p}: Finset α) := eq ▸ (by simp [q]: k ∈ q k)
    exact neq hk (mem_singleton.mp inc)
  have sub: insert {p} ((K ∩ S).image q) ⊆ H ∩ E := by
    intro A ha
    rcases mem_insert.mp ha with rfl | ins
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨star.parent,singleton_subset_iff.mpr ps⟩,
         mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ps),by simp⟩⟩
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp ins
      have ⟨kk,ks⟩ := mem_inter.mp hk
      have sub: q k ⊆ S := insert_subset ps (singleton_subset_iff.mpr ks)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨star.pairs k kk,sub⟩,mem_filter.mpr ⟨mem_powerset.mpr sub,by simp [q]⟩⟩
  have left := card_le_card sub
  rw [card_insert_of_notMem miss, card_image_of_injOn inj] at left
  have emptyH: ∅ ∈ H := mem_filter.mpr ⟨empty,empty_subset _⟩
  have emptyNot: ∅ ∉ H ∩ E := fun h => notMem_empty p (mem_filter.mp (mem_inter.mp h).2).2
  have right := card_le_card (insert_subset emptyH (Finset.inter_subset_left (s₂ := E)))
  rw [card_insert_of_notMem emptyNot] at right
  exact ⟨left,right⟩
theorem many_leaf_shadow {G: Finset (Finset α)} {p: α} {K S: Finset α}
    (star: Star G p K) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G)
    (many: 7 ≤ K.card) (s4: S.card = 4) :
    0 ≤ ∑ k ∈ K \ S, delta G (insert k S) k := by
  by_cases ps: p ∈ S
  · have lowerBound := star_shadow_bound star closed ps s4
    have ⟨parents,space⟩ := star_forced_counts star empty ps
    have split := card_sdiff_add_card_inter K S
    let h := ((lower G S) ∩ S.powerset.filter (p ∈ ·)).card
    have ones: (1: ℝ) ≤ (lower G S).card - (h: ℝ) := by
      exact_mod_cast (show (1: ℤ) ≤ (lower G S).card - (h: ℤ) by dsimp [h]; omega)
    have avail: (8: ℝ) - h ≤ (K \ S).card := by
      exact_mod_cast (show (8: ℤ) - h ≤ (K \ S).card by dsimp [h]; omega)
    have mul := mul_le_mul_of_nonneg_left ones (Nat.cast_nonneg (α := ℝ) (K \ S).card)
    dsimp only at lowerBound
    change (↑(K \ S).card: ℝ) * ((lower G S).card - (h: ℝ)) - (8 - h) ≤ _ at lowerBound
    linarith
  · apply Finset.sum_nonneg
    intro k hk
    have ⟨kk,ks⟩ := mem_sdiff.mp hk
    rw [delta_insert ks]
    have X: fiber G S k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨sub, ag⟩ := mem_filter.mp ha
      have pc := star.force k kk _ ag (mem_insert_self _ _)
      rcases mem_insert.mp pc with eq | pa
      · exact star.separate (eq ▸ kk)
      · exact ps (mem_powerset.mp sub pa)
    simp [X]
theorem many_leaf_witness {F: Finset (Finset α)} {U K: Finset α} {p: α}
    (cover: ∀ A ∈ F, A ⊆ U) (uin: U ∈ F) (closed: ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (star: Star (complementFamily F U) p K) (ku: K ⊆ U) (many: 7 ≤ K.card)
    {m: ℕ} (size: U.card - m = 5) (x: α → ℝ) (xn: ∀ i, 0 ≤ x i) :
    ∃ k ∈ U, 0 ≤ margin F m (monomial x) k := by
  apply nonnegative_of_positive F U m _ x xn
  intro y yp
  let b (k: α): ℝ := if k ∈ K then 1 else 0
  have kp: K.Nonempty := card_pos.mp (by omega)
  obtain ⟨k,hk⟩ := kp
  have emp: ∅ ∈ complementFamily F U := mem_image.mpr ⟨U,uin,by simp⟩
  apply witness_of_exterior cover y b (fun i => (yp i).le) (fun i _ => by dsimp [b]; split <;> norm_num)
    ⟨k,ku hk,by simpa [b,hk] using yp k⟩
  intro D hD
  have ⟨du,dc⟩ := mem_powersetCard.mp hD
  have sk: (U \ D).card = 4 := by rw [card_sdiff_of_subset du,dc]; omega
  have bd := many_leaf_shadow (S := U \ D) star (WeightedFranklHigh.complements_closed closed) emp many sk
  have eq: D.filter (· ∈ K) = K \ (U \ D) := by
    ext i
    simp only [mem_sdiff,mem_filter]
    constructor
    · rintro ⟨id,ik⟩
      exact ⟨ik,fun h => h.2 id⟩
    · rintro ⟨ik,h⟩
      exact ⟨by by_contra miss; exact h ⟨ku ik,miss⟩,ik⟩
  simpa only [b,ite_mul,one_mul,zero_mul,← Finset.sum_filter,eq] using bd
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
def leaves {G: Finset (Finset α)} {U: Finset α} (d: Cores G U) (p: α): Finset α :=
  U.filter (fun k => k ≠ p ∧ d.M k = {p,k})
theorem extract_leaf {G: Finset (Finset α)} {U: Finset α} (d: Cores G U)
    (triplePure: ∀ i ∈ U, (d.M i).card = 3 → ∀ j ∈ d.M i, d.M j = d.M i)
    {k p: α} (ku: k ∈ U) (pk: p ∈ d.M k) (diff: d.M p ≠ d.M k) :
    p ∈ U ∧ d.M p = {p} ∧ k ∈ leaves d p := by
  have pu := d.inside k ku pk
  have pneq: p ≠ k := fun eq => diff (congrArg d.M eq)
  have both: {p,k} ⊆ d.M k := insert_subset pk (singleton_subset_iff.mpr (d.point k ku))
  have card: (d.M k).card = 2 := by
    have low := Finset.card_le_card both
    have hi := d.bdC k ku
    have no: (d.M k).card ≠ 3 := fun e => diff (triplePure k ku e p pk)
    have pair: ({p,k}: Finset α).card = 2 := by simp [pneq]
    omega
  have eq: d.M k = {p,k} := (eq_of_subset_of_card_le both (by simp [card,pneq])).symm
  have le := d.least p pu _ (d.member k ku) pk
  have strict: (d.M p).card < (d.M k).card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨le,diff⟩)
  have root: d.M p = {p} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (d.point p pu))
    (by rw [card_singleton]; omega)).symm
  exact ⟨pu,root,mem_filter.mpr ⟨ku,pneq.symm,eq⟩⟩
theorem leaf_star {G: Finset (Finset α)} {U: Finset α} (d: Cores G U) {p: α}
    (pu: p ∈ U) (root: d.M p = {p}): Star G p (leaves d p) := by
  constructor
  · intro h; exact (mem_filter.mp h).2.1 rfl
  · exact root ▸ d.member p pu
  · intro k hk
    have ⟨ku,_,eq⟩ := mem_filter.mp hk
    exact eq ▸ d.member k ku
  · intro k hk A ha ka
    have ⟨ku,_,eq⟩ := mem_filter.mp hk
    apply d.least k ku A ha ka
    rw [eq]
    exact mem_insert_self _ _
theorem canonical_of_small_stars
    (remaining: ∀ {n m: ℕ} (F: Finset (Finset (Fin n))) (U: Finset (Fin n))
      (x: Fin n → ℝ) (d: Cores (complementFamily F U) U),
      (∀ A ∈ F, A ⊆ U) → U ∈ F → U.Nonempty → 0 < m → U.card - m = 5 →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ i, 0 < x i) →
      (∀ i ∈ U, (d.M i).card = 3 → ∀ j ∈ d.M i, d.M j = d.M i) →
      (∀ p ∈ U, d.M p = {p} → (leaves d p).card ≤ 6) →
      (∃ p ∈ U, d.M p = {p} ∧ (leaves d p).Nonempty) →
      ∃ k ∈ U, 0 ≤ margin F m (monomial x) k): OMA.R_mo_514705_R2_H2_R1.H1 := by
  intro n m F x mpos _ closed someMember _ xn
  intro U gap compulsory
  have cover: ∀ A ∈ F, A ⊆ U := fun A ha _ ik => mem_biUnion.mpr ⟨A,ha,ik⟩
  obtain ⟨A,ha,k,hk⟩ := someMember
  have up: U.Nonempty := ⟨k,cover A ha hk⟩
  have uin: U ∈ F := WeightedFranklHigh.union_mem F closed ⟨A,ha⟩
  let G := complementFamily F U
  have gc: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G := WeightedFranklHigh.complements_closed closed
  have inside: ∀ C ∈ G, C ⊆ U := by
    intro C hc
    obtain ⟨B,_,rfl⟩ := mem_image.mp hc
    exact sdiff_subset
  have small: ∀ i ∈ U, ∃ C ∈ G, i ∈ C ∧ C.card ≤ 3 := by
    intro i hi
    obtain ⟨B,hB,miss,sm⟩ := compulsory i hi
    refine ⟨U \ B,mem_image.mpr ⟨B,hB,rfl⟩,mem_sdiff.mpr ⟨hi,miss⟩,?_⟩
    change (U \ B).card + 1 < U.card - m at sm
    change U.card - m = 5 at gap
    omega
  obtain ⟨d⟩ := small_cores gc inside small
  have result: ∃ k ∈ U, 0 ≤ margin F m (monomial x) k := by
    apply nonnegative_of_positive F U m _ x xn
    intro y yp
    have cn: ∀ B, 0 ≤ monomial y B := fun B => prod_nonneg fun i _ => (yp i).le
    by_cases triples: ∀ i ∈ U, (d.M i).card = 3 → ∀ j ∈ d.M i, d.M j = d.M i
    swap
    · push Not at triples
      obtain ⟨i,hi,three,j,jc,neq⟩ := triples
      exact ⟨i,hi,improper_triple_witness cover uin gap _ cn d hi jc three neq⟩
    by_cases pure: ∀ i ∈ U, ∀ j ∈ d.M i, d.M j = d.M i
    · exact pure_witness cover up uin closed (le_of_eq gap) _ cn d pure
    push Not at pure
    obtain ⟨l,lu,p,pl,diff⟩ := pure
    obtain ⟨pu,root,lh⟩ := extract_leaf d triples lu pl diff
    by_cases cap: ∀ a ∈ U, d.M a = {a} → (leaves d a).card ≤ 6
    · exact remaining F U y d cover uin up mpos gap closed yp triples cap ⟨p,pu,root,l,lh⟩
    push Not at cap
    obtain ⟨a,au,eq,big⟩ := cap
    exact many_leaf_witness cover uin closed (leaf_star d au eq) (filter_subset _ _) big gap y (fun i => (yp i).le)
  obtain ⟨i,_,win⟩ := result
  exact ⟨i,win⟩
end WFrankl
namespace WFrankl
open Finset
namespace TraceCert
def cell (a: ℕ): Finset (Fin 5) := univ.filter (fun i => a.testBit i = true)
def mark (F: Finset (Finset (Fin 5))) (a: ℕ): ℤ := if cell a ∈ F then 1 else 0
structure Marks (v: ℕ → ℤ): Prop where
  low: ∀ i, 0 ≤ v i
  high: ∀ i, v i ≤ 1
  meet: ∀ i j, v i + v j ≤ 1 + v (i &&& j)
theorem closedMarks_of_family (F: Finset (Finset (Fin 5)))
    (closed: ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F): Marks (mark F) := by
  constructor
  · intro i; unfold mark; split <;> decide
  · intro i; unfold mark; split <;> decide
  · intro i j
    have eq: cell i ∩ cell j = cell (i &&& j) := by ext k; simp [cell, Nat.testBit_and]
    by_cases a: cell i ∈ F <;> by_cases b: cell j ∈ F
    · have h: cell (i &&& j) ∈ F := eq ▸ closed _ a _ b
      simp [mark,a,b,h]
    all_goals unfold mark; simp only [a,b,if_true,if_false]; split <;> omega
theorem sum_masks (f: Finset (Fin 5) → ℤ) :
    (∑ A, f A) = ∑ n: Fin 32, f (cell n.val) := by
  have E: (univ: Finset (Finset (Fin 5))) = univ.image (fun i: Fin 32 => cell i.val) := by decide
  have inj: Function.Injective (fun i: Fin 32 => cell i.val) := by decide
  rw [E,Finset.sum_image inj.injOn]
def form (v: ℕ → ℤ) (w: Fin 5 → ℤ): ℤ :=
  ∑ n: Fin 32, v n.val * ∑ i: Fin 5, w i * (if n.val.testBit i then -1 else 1)
theorem form_eq (F: Finset (Finset (Fin 5))) (w: Fin 5 → ℤ) :
    ((form (mark F) w: ℤ): ℝ) = ∑ i: Fin 5, (w i: ℝ) * delta F univ i := by
  let s (A: Finset (Fin 5)) (i: Fin 5): ℤ := if i ∈ A then -1 else 1
  have mask (n: Fin 32) (i: Fin 5): (if n.val.testBit i then (-1:ℤ) else 1) = s (cell n.val) i := by
    simp [s,cell]
  have z: form (mark F) w = ∑ i: Fin 5, w i * ∑ A ∈ F, s A i := by
    unfold form
    simp_rw [mask]
    let val (A: Finset (Fin 5)): ℤ := (if A ∈ F then 1 else 0) * ∑ i: Fin 5, w i * s A i
    change (∑ n: Fin 32, val (cell n.val)) = _
    rw [← sum_masks]
    have eq: (∑ A, val A) = ∑ A ∈ F, ∑ i: Fin 5, w i * s A i := by
      simp only [val,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
      simp
    rw [eq, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [z]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp [s,delta]
theorem pullback {α: Type*} [DecidableEq α] (G: Finset (Finset α)) (u: Fin 5 ↪ α) :
    let F: Finset (Finset (Fin 5)) := univ.filter (fun A => A.map u ∈ G)
    ∀ i: Fin 5, delta F univ i = delta G (univ.map u) (u i) := by
  intro F i
  let T := univ.map u
  have eq: F.image (·.map u) = G.filter (· ⊆ T) := by
    ext A
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hB).2,Finset.map_subset_map.mpr (subset_univ B)⟩
    · intro h
      obtain ⟨ag,at'⟩ := mem_filter.mp h
      let B := univ.filter (fun i: Fin 5 => u i ∈ A)
      have e: B.map u = A := by
        ext a
        constructor
        · intro ha
          obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
          exact (mem_filter.mp hj).2
        · intro ha
          obtain ⟨j,_,rfl⟩ := mem_map.mp (at' ha)
          exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,e ▸ ag⟩,e⟩
  change _ = ∑ A ∈ G.filter (· ⊆ T), if u i ∈ A then -1 else 1
  rw [← eq,Finset.sum_image (Finset.map_injective u).injOn]
  simp [delta, Finset.mem_map']
structure Chart (F: Finset (Finset (Fin 5))) (M: Fin 5 → ℕ): Prop where
  closed: ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  empty: ∅ ∈ F
  required: ∀ i, cell (M i) ∈ F
  force: ∀ i, ∀ A ∈ F, i ∈ A → i ∈ cell (M i) ∧ cell (M i) ⊆ A
theorem Chart.forced {F M} (h: Chart F M) (P: Finset ℕ)
    (test: ∀ a ∈ P, cell a = ∅ ∨ ∃ i, cell a = cell (M i)) :
    ∀ a ∈ P, mark F a = 1 := by
  intro a ha
  apply if_pos
  rcases test a ha with eq | ⟨i,eq⟩
  · exact eq ▸ h.empty
  · exact eq ▸ h.required i
theorem Chart.banned {F M} (h: Chart F M) (B: Finset ℕ)
    (test: ∀ a ∈ B, ∃ i, i ∈ cell a ∧ ¬(i ∈ cell (M i) ∧ cell (M i) ⊆ cell a)) :
    ∀ a ∈ B, mark F a = 0 := by
  intro a ha
  apply if_neg
  intro ag
  obtain ⟨i,ia,no⟩ := test a ha
  exact no (h.force i _ ag ia)
def orderMap (p: Fin 5) (L: Finset (Fin 5)) (i: Fin 5): Fin 5 :=
  ([p] ++ ([0,1,2,3,4]: List (Fin 5)).filter (· ∈ L) ++
    ([0,1,2,3,4]: List (Fin 5)).filter (fun j => j ∉ L ∧ j ≠ p)).getD i.val 0
lemma reorder_ok: ∀ (p: Fin 5) (K: Finset (Fin 5)), p ∉ K →
    Function.Bijective (orderMap p K) ∧ orderMap p K 0 = p ∧
    ∀ i, orderMap p K i ∈ K ↔ 0 < i.val ∧ i.val ≤ K.card := by
  set_option maxRecDepth 8192 in decide
theorem order_star {α: Type*} [DecidableEq α] (T K: Finset α) (p: α)
    (t5: T.card = 5) (pt: p ∈ T) (pk: p ∉ K) :
    ∃ u: Fin 5 ↪ α, univ.map u = T ∧ u 0 = p ∧
      ∀ i: Fin 5, u i ∈ K ↔ 0 < i.val ∧ i.val ≤ (T ∩ K).card := by
  classical
  let e := T.equivFinOfCardEq t5
  let base: Fin 5 ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let L := univ.filter (fun i: Fin 5 => base i ∈ K)
  let a := e ⟨p,pt⟩
  have ba: base a = p := by simp [a,base]
  have al: a ∉ L := by simp [L,ba,pk]
  obtain ⟨bij, zero, sorted⟩ := reorder_ok a L al
  let u: Fin 5 ↪ α := (⟨orderMap a L, bij.injective⟩: Fin 5 ↪ Fin 5).trans base
  have baseSet: univ.map base = T := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e.symm i).property
    · intro hx
      exact mem_map.mpr ⟨e ⟨x,hx⟩,mem_univ _,by simp [base]⟩
  have ls: L.map base = T ∩ K := by
    ext x
    rw [← baseSet]
    simp only [mem_map,mem_filter,mem_univ,true_and,mem_inter,L]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,rfl⟩, hi⟩
    · rintro ⟨⟨i,rfl⟩, hi⟩; exact ⟨i,hi,rfl⟩
  have card: L.card = (T ∩ K).card := by simpa only [Finset.card_map] using congrArg Finset.card ls
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [← baseSet]
    ext x
    simp only [mem_map,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨orderMap a L i,hi⟩,
      fun ⟨j,hj⟩ => by obtain ⟨i,hi⟩ := bij.surjective j; exact ⟨i,by change base (orderMap a L i) = x; rwa [hi]⟩⟩
  · change base (orderMap a L 0) = p
    rw [zero,ba]
  · intro i
    change base (orderMap a L i) ∈ K ↔ _
    simpa only [L,mem_filter,mem_univ,true_and,card] using sorted i
end TraceCert
end WFrankl
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α]
def cellN (n a: ℕ): Finset (Fin n) := univ.filter (fun i => a.testBit i = true)
def marked {n: ℕ} (u: Fin n ↪ α) (G: Finset (Finset α)) (a: ℕ): ℤ :=
  if (cellN n a).map u ∈ G then 1 else 0
theorem actual_marks {n: ℕ} (u: Fin n ↪ α) (G: Finset (Finset α))
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G): Marks (marked u G) := by
  constructor
  · intro i; unfold marked; split <;> decide
  · intro i; unfold marked; split <;> decide
  · intro i j
    have e: cellN n i ∩ cellN n j = cellN n (i &&& j) := by ext k; simp [cellN,Nat.testBit_and]
    have eq: (cellN n i).map u ∩ (cellN n j).map u = (cellN n (i &&& j)).map u := by rw [← map_inter,e]
    by_cases a: (cellN n i).map u ∈ G <;> by_cases b: (cellN n j).map u ∈ G
    · have h := eq ▸ closed _ a _ b
      simp [marked,a,b,h]
    all_goals unfold marked; simp only [a,b,if_true,if_false]; split <;> omega
structure Fits {n: ℕ} {G: Finset (Finset α)} {U: Finset α} (d: Cores G U)
    (u: Fin n ↪ α) (M: Fin n → ℕ): Prop where
  support: ∀ i, u i ∈ U
  active: ∀ i, d.M (u i) ⊆ univ.map u → (cellN n (M i)).map u = d.M (u i)
  inactive: ∀ i, ¬ d.M (u i) ⊆ univ.map u → cellN n (M i) = ∅
theorem Fits.present {n: ℕ} {G: Finset (Finset α)} {U: Finset α} {d: Cores G U}
    {u: Fin n ↪ α} {M: Fin n → ℕ} (h: Fits d u M) (empty: ∅ ∈ G) (P: Finset ℕ)
    (test: ∀ a ∈ P, cellN n a = ∅ ∨ ∃ i, cellN n a = cellN n (M i)) :
    ∀ a ∈ P, marked u G a = 1 := by
  intro a ha
  apply if_pos
  rcases test a ha with zero | ⟨i,eq⟩
  · simpa [zero] using empty
  · rw [eq]
    by_cases ins: d.M (u i) ⊆ univ.map u
    · rw [h.active i ins]; exact d.member _ (h.support i)
    · rw [h.inactive i ins]; simpa using empty
theorem Fits.absent {n: ℕ} {G: Finset (Finset α)} {U: Finset α} {d: Cores G U}
    {u: Fin n ↪ α} {M: Fin n → ℕ} (h: Fits d u M) (B: Finset ℕ)
    (test: ∀ a ∈ B, ∃ i, i ∈ cellN n a ∧ ¬(i ∈ cellN n (M i) ∧ cellN n (M i) ⊆ cellN n a)) :
    ∀ a ∈ B, marked u G a = 0 := by
  intro a ha
  obtain ⟨i,ia,no⟩ := test a ha
  apply if_neg
  intro mem
  have inside := d.least (u i) (h.support i) _ mem (mem_map_of_mem u ia)
  have small := inside.trans (Finset.map_subset_map.mpr (subset_univ (cellN n a)))
  have eq := h.active i small
  have point: u i ∈ (cellN n (M i)).map u := eq ▸ d.point _ (h.support i)
  exact no ⟨by simpa using point, Finset.map_subset_map.mp (eq ▸ inside)⟩
end WFrankl.TraceCert
namespace WFrankl
open Finset TraceCert
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
def IsLeaf (d: Cores G U) (k: α): Prop :=
  ∃ p ∈ U, d.M p = {p} ∧ k ∈ leaves d p
noncomputable def strictLeaves (d: Cores G U): Finset α := by
  classical
  exact U.filter (IsLeaf d)
theorem mem_strict (d: Cores G U) {i: α}: i ∈ strictLeaves d ↔ IsLeaf d i := by
  classical
  change i ∈ U.filter (IsLeaf d) ↔ _
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨by obtain ⟨p,_,_,hp⟩ := h; exact (mem_filter.mp hp).1,h⟩⟩
noncomputable def owner (d: Cores G U) (i: α): α := by
  classical
  exact if h: IsLeaf d i then h.choose else i
theorem owner_spec (d: Cores G U) {i: α} (hi: IsLeaf d i) :
    owner d i ∈ U ∧ d.M (owner d i) = {owner d i} ∧ i ∈ leaves d (owner d i) := by
  simpa [owner,hi] using hi.choose_spec
theorem leaf_core (d: Cores G U) {i: α} (h: IsLeaf d i) :
    i ∈ U ∧ i ≠ owner d i ∧ d.M i = {owner d i,i} := mem_filter.mp (owner_spec d h).2.2
theorem owner_unique (d: Cores G U) {i p: α} (h: IsLeaf d i) (hp: i ∈ leaves d p) :
    owner d i = p := by
  have ⟨_,ne,eq⟩ := leaf_core d h
  have eq' := (mem_filter.mp hp).2.2
  have incl: owner d i ∈ ({p,i}: Finset α) := eq' ▸ eq ▸ mem_insert_self _ _
  exact (mem_insert.mp incl).resolve_right (fun si => ne (mem_singleton.mp si).symm)
def TriplePure (d: Cores G U): Prop :=
  ∀ i ∈ U, (d.M i).card = 3 → ∀ j ∈ d.M i, d.M j = d.M i
theorem leaf_exclusive (d: Cores G U) (tr: TriplePure d) {l i: α}
    (leaf: IsLeaf d l) (iu: i ∈ U) (li: l ∈ d.M i): i = l := by
  let p := owner d l
  obtain ⟨lu,ne,leq⟩ := leaf_core d leaf
  have root := (owner_spec d leaf).2.1
  have lc: (d.M l).card = 2 := by rw [leq]; simp [ne.symm]
  have sub := d.least l lu _ (d.member i iu) li
  have no3: (d.M i).card ≠ 3 := fun e => by have eq := tr i iu e l li; rw [← eq,lc] at e; contradiction
  have eq: d.M l = d.M i := eq_of_subset_of_card_le sub (by have := d.bdC i iu; omega)
  have incl := d.point i iu
  rw [← eq,leq] at incl
  rcases mem_insert.mp incl with ip | il
  · have one: d.M i = {i} := ip ▸ root
    rw [one] at li
    exact (mem_singleton.mp li).symm
  · exact mem_singleton.mp il
theorem no_revival (d: Cores G U) (tr: TriplePure d) {l i: α}
    (leaf: IsLeaf d l) (iu: i ∈ U) (ne: i ≠ l) (T: Finset α) :
    d.M i ⊆ insert l T ↔ d.M i ⊆ T := by
  constructor
  · intro sub j hj
    exact (mem_insert.mp (sub hj)).resolve_left fun e => ne (leaf_exclusive d tr leaf iu (e ▸ hj))
  · exact fun sub => sub.trans (subset_insert _ _)
theorem pure_or_leaf (d: Cores G U) (tr: TriplePure d) {i: α} (iu: i ∈ U) :
    (∀ j ∈ d.M i, d.M j = d.M i) ∨ IsLeaf d i := by
  classical
  by_cases h: ∀ j ∈ d.M i, d.M j = d.M i
  · exact Or.inl h
  · push Not at h
    obtain ⟨j,ji,ne⟩ := h
    obtain ⟨ju,root,kl⟩ := extract_leaf d tr iu ji ne
    exact Or.inr ⟨j,ju,root,kl⟩
theorem pure_no_leaves (d: Cores G U) {P: Finset α} (big: 2 ≤ P.card)
    (pure: ∀ i ∈ P, d.M i = P) {i: α} (ip: i ∈ P): ¬ IsLeaf d i := by
  intro hi
  obtain ⟨_,ne,leq⟩ := leaf_core d hi
  have root := (owner_spec d hi).2.1
  have pp: owner d i ∈ P := (pure i ip) ▸ leq ▸ mem_insert_self _ _
  have small: P = {owner d i} := (pure _ pp).symm.trans root
  rw [small,card_singleton] at big
  omega
end WFrankl
namespace WFrankl.TraceCert
open Finset
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
def reps: Array ℕ := #[0,16777216,17039360,25427968,25952256,17043456,21237760,21368832,25956352,30306304,17043520,19140672,19206208,21303360,25956416,19208256,25958464,30306368,25958592,17043521,18092097,18124865,19173441,25956417,18125889,19174465,25957441,30306369,18125921,25957473,30306401,25958593,30306403]
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private def keys: Array ℕ := #[0,1,64,65,67,97,99,4096,4097,4101,4160,4161,4163,4165,4193,4195,4288,4289,4293,5121,5125,5185,5189,5217,6208,6209,6211,6336,6337,7399,262144,262145,262153,262208,262209,262211,262217,262241,262243,262464,262465,262473,266240,266241,266245,266249,266304,266305,266307,266309,266313,266337,266339,266432,266433,266437,266441,266560,266561,266565,266569,267265,267269,267329,267333,267361,267585,267589,268352,268353,268355,268361,268480,268481,268489,269543,274432,274433,274441,274496,274497,274499,274505,274529,274531,274752,274753,274761,294913,294921,294977,294985,295009,299009,299017,299073,299081,299105,299201,299209,300033,300097,300129,301121,301129,301249,301257,327744,327745,327747,328000,328001,331840,331841,331843,331845,332096,332097,332101,332865,332869,333121,333125,333888,333889,333891,360811,364907,397312,397313,397317,397376,397377,397379,397381,397409,397411,397504,397505,397509,405504,405505,405568,405569,405571,405601,405603,439309,439373,473536,473537,16777216,16777217,16777233,16777280,16777281,16777283,16777297,16777313,16777315,16777792,16777793,16777809,16781312,16781313,16781317,16781329,16781376,16781377,16781379,16781381,16781393,16781409,16781411,16781504,16781505,16781509,16781521,16781888,16781889,16781893,16781905,16782337,16782341,16782401,16782405,16782433,16782913,16782917,16783424,16783425,16783427,16783441,16783552,16783553,16783569,16784615,16797696,16797697,16797713,16797760,16797761,16797763,16797777,16797793,16797795,16798272,16798273,16798289,17039360,17039361,17039369,17039377,17039424,17039425,17039427,17039433,17039441,17039457,17039459,17039680,17039681,17039689,17039697,17039936,17039937,17039945,17039953,17043456,17043457,17043461,17043465,17043473,17043520,17043521,17043523,17043525,17043529,17043537,17043553,17043555,17043648,17043649,17043653,17043657,17043665,17043776,17043777,17043781,17043785,17043793,17044032,17044033,17044037,17044041,17044049,17044481,17044485,17044545,17044549,17044577,17044801,17044805,17045057,17045061,17045568,17045569,17045571,17045577,17045585,17045696,17045697,17045705,17045713,17046759,17051648,17051649,17051657,17051665,17051712,17051713,17051715,17051721,17051729,17051745,17051747,17051968,17051969,17051977,17051985,17052224,17052225,17052233,17052241,17059840,17059841,17059849,17059857,17059904,17059905,17059907,17059913,17059921,17059937,17059939,17060160,17060161,17060169,17060177,17060416,17060417,17060425,17060433,17072129,17072137,17072193,17072201,17072225,17072705,17072713,17076225,17076233,17076289,17076297,17076321,17076417,17076425,17076801,17076809,17077249,17077313,17077345,17077825,17078337,17078345,17078465,17078473,17092609,17092617,17092673,17092681,17092705,17093185,17093193,17104960,17104961,17104963,17104977,17105216,17105217,17105233,17109056,17109057,17109059,17109061,17109073,17109312,17109313,17109317,17109329,17110081,17110085,17110337,17110341,17111104,17111105,17111107,17111121,17125440,17125441,17125443,17125457,17125696,17125697,17125713,17138027,17142123,17158507,17174528,17174529,17174533,17174545,17174592,17174593,17174595,17174597,17174609,17174625,17174627,17174720,17174721,17174725,17174737,17175104,17175105,17175109,17175121,17182720,17182721,17182737,17182784,17182785,17182787,17182801,17182817,17182819,17183296,17183297,17183313,17216525,17216589,17217101,17250752,17250753,17250769,17563648,17563649,17563665,17563712,17563713,17563715,17563729,17563745,17563747,17564224,17564225,17564241,17567744,17567745,17567749,17567761,17567808,17567809,17567811,17567813,17567825,17567841,17567843,17567936,17567937,17567941,17567953,17568320,17568321,17568325,17568337,17568769,17568773,17568833,17568837,17568865,17569345,17569349,17569856,17569857,17569859,17569873,17569984,17569985,17570001,17571047,17584128,17584129,17584145,17584192,17584193,17584195,17584209,17584225,17584227,17584704,17584705,17584721,17825793,17825809,17825857,17825873,17825889,17829889,17829905,17829953,17829969,17829985,17830081,17830097,17830913,17830977,17831009,17832001,17832017,17832129,17832145,18087937,18087953,18088001,18088017,18088033,18088257,18088273,18092033,18092049,18092097,18092113,18092129,18092225,18092241,18092353,18092369,18093057,18093121,18093153,18093377,18094145,18094161,18094273,18094289,18100225,18100241,18100289,18100305,18100321,18100545,18100561,18120705,18120769,18120801,18124801,18124865,18124897,18124993,18125825,18125889,18125921,18126913,18127041,18153537,18153553,18153793,18153809,18157633,18157649,18157889,18157905,18158657,18158913,18159681,18159697,18223105,18223121,18223169,18223185,18223201,18223297,18223313,18231297,18231313,18231361,18231377,18231393,18299329,18299345,18874432,18874433,18874435,18874944,18874945,18878528,18878529,18878531,18878533,18879040,18879041,18879045,18879553,18879557,18880065,18880069,18880576,18880577,18880579,19136576,19136577,19136579,19136585,19137088,19137089,19137097,19140672,19140673,19140675,19140677,19140681,19141184,19141185,19141189,19141193,19141697,19141701,19142209,19142213,19142720,19142721,19142723,19142729,19148864,19148865,19148867,19148873,19149376,19149377,19149385,19169345,19169353,19169857,19169865,19173441,19173449,19173953,19173961,19174465,19174977,19175489,19175497,19202112,19202113,19202115,19206208,19206209,19206211,19206213,19207233,19207237,19208256,19208257,19208259,19271744,19271745,19271747,19271749,19272256,19272257,19272261,19279936,19279937,19279939,19280448,19280449,19313741,19314253,19923571,19927667,20185715,20189811,20198003,20320883,20329075,20975616,20975617,20975621,20975680,20975681,20975683,20975685,20975713,20975715,20975808,20975809,20975813,20992000,20992001,20992064,20992065,20992067,20992097,20992099,21237760,21237761,21237765,21237769,21237824,21237825,21237827,21237829,21237833,21237857,21237859,21237952,21237953,21237957,21237961,21238080,21238081,21238085,21238089,21254144,21254145,21254153,21254208,21254209,21254211,21254217,21254241,21254243,21254464,21254465,21254473,21270529,21270537,21270593,21270601,21270625,21270721,21270729,21286913,21286921,21286977,21286985,21287009,21303360,21303361,21303363,21303365,21303616,21303617,21303621,21319744,21319745,21319747,21320000,21320001,21336427,21352811,21368832,21368833,21368837,21368896,21368897,21368899,21368901,21368929,21368931,21369024,21369025,21369029,22041621,22041685,22303765,22303829,22304085,22369365,22369621,23091904,23091905,23354048,23354049,23354057,23386817,23386825,25427968,25427969,25427977,25428032,25428033,25428035,25428041,25428065,25428067,25428288,25428289,25428297,25432064,25432065,25432069,25432073,25432128,25432129,25432131,25432133,25432137,25432161,25432163,25432256,25432257,25432261,25432265,25432384,25432385,25432389,25432393,25433089,25433093,25433153,25433157,25433185,25433409,25433413,25434176,25434177,25434179,25434185,25434304,25434305,25434313,25435367,25440256,25440257,25440265,25440320,25440321,25440323,25440329,25440353,25440355,25440576,25440577,25440585,25952256,25952257,25952320,25952321,25952323,25952353,25952355,25956352,25956353,25956357,25956416,25956417,25956419,25956421,25956449,25956451,25956544,25956545,25956549,25957377,25957381,25957441,25957445,25957473,25958464,25958465,25958467,25958592,25958593,25959655,27033625,27033689,27037721,27037785,27037913,27039833,27039961,28115776,28115777,28119872,28119873,28119877,28120897,28120901,30306304,30306305,30306368,30306369,30306371,30306401,30306403]
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private def certificates: Array ℕ := #[668,33436,37020,66204,98972,102556,131740,41052,66652,99420,70684,164508,197724,197276,201756,262812,103452,200860,230044,106588,132188,205340,263260,234524,107036,204892,230492,136220,267292,295580,45140,67156,99924,71188,164564,198228,197332,202260,262868,103956,200916,230100,75276,165068,198284,197836,169156,328348,361676,361172,361116,365764,459420,202372,364756,393940,430236,201924,364700,426652,393884,206348,263372,369348,459868,398532,434716,525404,206404,368844,394444,434268,267460,463900,529436,557724,108044,205004,230604,205508,368732,427100,394332,431132,524956,234692,398364,492188,110676,132692,209428,263764,235028,209932,263820,373380,460372,398980,438804,525908,239116,403012,496836,439308,525964,529604,594972,111124,208980,230996,136724,267796,209988,372876,394892,438356,267908,464404,529940,435724,525516,530052,590940,239172,402956,492748,295636,557780,111628,209036,231052,209540,372820,427604,394836,431636,525012,235140,398868,492244,140812,271884,271940,468492,534028,534084,590492,296140,558284,300228,562372,49235,67667,100435,71699,164627,198739,197395,202771,262931,104467,200979,230163,75787,165131,198795,197899,169219,328355,361739,361235,361123,365827,459427,202883,364819,394003,430243,201987,364707,426659,393891,206859,263435,369411,459875,398595,434723,525411,206915,368907,394507,434275,267523,463907,529443,557731,108555,205067,230667,205571,368739,427107,394339,431139,524963,234755,398371,492195,79882,165642,198858,198410,169730,328418,362250,361242,361186,366338,459490,202946,364826,394010,430306,202498,364770,426722,393954,173825,328929,362257,361753,361697,333024,623260,656609,656098,656035,656028,660704,754332,366352,659682,688866,725267,725204,365848,659619,721683,688803,725148,365792,659612,721620,721564,688796,370433,460001,664288,754780,693472,729859,853091,729796,853084,370440,663777,689377,729355,729292,464096,758812,857123,857116,885404,207041,368921,394521,434401,369432,663651,722187,689251,729180,726275,852643,398616,693283,787107,819875,434912,729628,823459,827484,206593,368865,427233,394465,369376,663644,722124,722012,689244,726212,852636,431328,726044,827491,823452,398560,693276,819868,787100,210954,263946,373506,460386,399106,438818,525922,374017,460449,668320,755284,693920,733954,853602,733828,853588,403201,697952,791776,824544,734465,853665,857312,1020956,439329,525985,734276,853644,828128,832132,951892,211010,373002,395018,438370,268034,464418,529954,374024,667809,689825,733450,733324,464544,759316,857634,857620,730881,853217,857760,1016924,403208,697889,787681,820449,439392,734220,827617,831628,530080,857732,955924,557794,885460,983764,211073,373009,395025,438433,373520,667746,722698,689762,733268,726786,852706,399120,693794,787170,819938,438944,733716,823522,831572,272129,468513,534049,468576,763404,861729,861708,861792,1016476,534112,861764,960012,558305,885964,984268,562400,890052,988356,112650,209162,231178,209666,372834,427618,394850,431650,525026,235266,398882,492258,210177,372897,427681,394913,373408,667732,722572,722516,689748,726660,852692,431776,726548,831586,823508,399008,693780,819924,787156,435745,525537,730692,853196,832160,828100,951388,435808,730636,831649,827596,529632,857284,955420,983708,239361,402977,492769,403040,697868,820428,787660,824516,950940,496864,791748,918172,114771,133203,213523,264275,235539,214027,264331,377475,460883,399491,442899,526419,239627,403523,496899,443403,526475,529667,594979,214538,264394,377538,460890,399554,442906,526426,378049,460953,672408,755795,694424,737986,854106,737923,854099,403649,698456,791832,824600,738497,854169,857368,1020963,443417,526489,738371,854155,828184,836227,952403,243722,407618,497410,407681,702544,792336,825104,501505,796424,922848,829192,955616,443914,526538,530178,595490,738945,854225,857872,1021474,832776,956064,836801,952473,443921,526545,738882,854218,832272,836290,952410,534273,599585,861960,1025569,960096,988384,1053892,115219,213075,231507,137235,268307,214083,376971,395403,442451,268419,464915,530451,436235,525579,530563,590947,239683,403467,492811,214594,377034,395466,442458,268482,464922,530458,378056,671897,690329,737482,737419,465048,759827,858138,858131,731329,853273,858264,1016931,403656,698393,787737,820505,443480,738315,827673,835723,530584,858243,956435,440330,526090,530626,591458,735361,853777,858320,1017442,836808,956568,832769,951969,243778,407562,493322,407688,702481,788241,821009,829185,951521,501512,796417,918753,443984,738826,831761,835786,530640,858306,956442,534280,861953,960033,599648,1025632,984289,1049804,295699,557843,557850,885523,983827,983834,1049363,115723,213131,231563,213635,376915,428115,395347,432147,525075,235651,399379,492307,141323,272395,272451,469003,534539,534595,590499,214657,377041,395473,442521,377552,671834,723146,690266,737363,727234,852762,399568,694298,787226,819994,443032,737811,823578,835667,272577,469017,534553,469080,763915,862233,862219,862296,1016483,534616,862275,960523,440337,526097,735298,853770,836304,832258,951906,534721,591521,862408,1017505,960600,440400,735242,835793,831754,530192,857858,955938,534728,862401,960537,595616,1021600,983778,1049300,243841,407569,493329,407632,702474,821002,788234,825090,951010,497424,792322,918242,296203,558347,558361,886027,984331,984345,1049867,300291,562435,562456,890115,988419,988440,1053955,116234,213194,231626,213698,376922,428122,395354,432154,525082,235714,399386,492314,214209,376985,428185,395417,377496,671827,723083,723027,690259,727171,852755,432280,727059,835674,823571,399512,694291,819987,787219,436249,525593,731203,853259,836248,828163,951395,436312,731147,835737,827659,529688,857347,955427,983715,239809,403481,492825,403544,698379,820491,787723,824579,950947,496920,791811,918179,145418,276490,276546,473098,538634,538690,590562,276609,473105,538641,473168,768010,866321,866314,866384,1016546,538704,866370,964618,538753,591073,866440,1017057,964688,538760,866433,964625,595168,1021152,1049244,296714,558858,558865,886538,984842,984849,1050378,300802,562946,562960,890626,988930,988944,1054466,304897,567041,567048,894721,993025,993032,1058561]
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private def lookup (key: ℕ): ℕ :=
  let rec search: ℕ → ℕ → ℕ → ℕ
    | 0, l, _ => certificates[l]?.getD 0
    | fuel+1, l, r =>
        let m := (l+r)/2
        if key ≤ keys[m]?.getD 0 then search fuel l m else search fuel (m+1) r
  search 10 0 keys.size
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
def repr (code: ℕ) (i: Fin 5): ℕ := (code >>> (5*i.val)) % 32
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
def permAt (cert: ℕ) (i: Fin 5): Fin 5 := Fin.ofNat 5 ((cert >>> (3*i.val)) % 8)
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
def coreOptions (i: Fin 5): Finset ℕ := (Finset.range 32).filter fun a =>
  a=0 ∨ a.testBit i ∧ (cell a).card ≤ 3
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
def compat (i: Fin 5) (a: ℕ) (j: Fin 5) (b: ℕ): Prop :=
  j ∈ cell a → b ≠ 0 ∧ cell b ⊆ cell a ∧ ((cell a).card = 3 → b = a)
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
instance (i j: Fin 5) (a b: ℕ): Decidable (compat i a j b) := by unfold compat; infer_instance
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private def Pos (a b c d e: ℕ): Prop :=
  let M := ![a,b,c,d,e]
  let cert := lookup (a+32*b+1024*c+32768*d+1048576*e)
  let R := repr (reps[cert/32768]?.getD 0)
  let p := permAt cert
  cert/32768 < reps.size ∧ Function.Bijective p ∧
    ∀ i j: Fin 5, j ∈ cell (R i) ↔ p j ∈ cell (M (p i))
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private instance (a b c d e: ℕ): Decidable (Pos a b c d e) := by unfold Pos; infer_instance
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage0: ∀ b ∈ coreOptions 1, compat 0 0 1 b → compat 1 b 0 0 → ∀ c ∈ coreOptions 2, compat 0 0 2 c → compat 2 c 0 0 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 0 3 d → compat 3 d 0 0 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 0 4 e → compat 4 e 0 0 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 0 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage1: ∀ b ∈ coreOptions 1, compat 0 1 1 b → compat 1 b 0 1 → ∀ c ∈ coreOptions 2, compat 0 1 2 c → compat 2 c 0 1 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 1 3 d → compat 3 d 0 1 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 1 4 e → compat 4 e 0 1 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 1 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage3: ∀ b ∈ coreOptions 1, compat 0 3 1 b → compat 1 b 0 3 → ∀ c ∈ coreOptions 2, compat 0 3 2 c → compat 2 c 0 3 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 3 3 d → compat 3 d 0 3 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 3 4 e → compat 4 e 0 3 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 3 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage5: ∀ b ∈ coreOptions 1, compat 0 5 1 b → compat 1 b 0 5 → ∀ c ∈ coreOptions 2, compat 0 5 2 c → compat 2 c 0 5 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 5 3 d → compat 3 d 0 5 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 5 4 e → compat 4 e 0 5 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 5 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage7: ∀ b ∈ coreOptions 1, compat 0 7 1 b → compat 1 b 0 7 → ∀ c ∈ coreOptions 2, compat 0 7 2 c → compat 2 c 0 7 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 7 3 d → compat 3 d 0 7 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 7 4 e → compat 4 e 0 7 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 7 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage9: ∀ b ∈ coreOptions 1, compat 0 9 1 b → compat 1 b 0 9 → ∀ c ∈ coreOptions 2, compat 0 9 2 c → compat 2 c 0 9 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 9 3 d → compat 3 d 0 9 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 9 4 e → compat 4 e 0 9 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 9 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage11: ∀ b ∈ coreOptions 1, compat 0 11 1 b → compat 1 b 0 11 → ∀ c ∈ coreOptions 2, compat 0 11 2 c → compat 2 c 0 11 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 11 3 d → compat 3 d 0 11 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 11 4 e → compat 4 e 0 11 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 11 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage13: ∀ b ∈ coreOptions 1, compat 0 13 1 b → compat 1 b 0 13 → ∀ c ∈ coreOptions 2, compat 0 13 2 c → compat 2 c 0 13 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 13 3 d → compat 3 d 0 13 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 13 4 e → compat 4 e 0 13 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 13 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage17: ∀ b ∈ coreOptions 1, compat 0 17 1 b → compat 1 b 0 17 → ∀ c ∈ coreOptions 2, compat 0 17 2 c → compat 2 c 0 17 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 17 3 d → compat 3 d 0 17 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 17 4 e → compat 4 e 0 17 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 17 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage19: ∀ b ∈ coreOptions 1, compat 0 19 1 b → compat 1 b 0 19 → ∀ c ∈ coreOptions 2, compat 0 19 2 c → compat 2 c 0 19 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 19 3 d → compat 3 d 0 19 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 19 4 e → compat 4 e 0 19 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 19 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage21: ∀ b ∈ coreOptions 1, compat 0 21 1 b → compat 1 b 0 21 → ∀ c ∈ coreOptions 2, compat 0 21 2 c → compat 2 c 0 21 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 21 3 d → compat 3 d 0 21 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 21 4 e → compat 4 e 0 21 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 21 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma coverage25: ∀ b ∈ coreOptions 1, compat 0 25 1 b → compat 1 b 0 25 → ∀ c ∈ coreOptions 2, compat 0 25 2 c → compat 2 c 0 25 → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 25 3 d → compat 3 d 0 25 → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 25 4 e → compat 4 e 0 25 → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos 25 b c d e := by decide
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem orbit_coverage (M: Fin 5 → ℕ) (opts: ∀ i, M i ∈ coreOptions i)
    (comp: ∀ i j, compat i (M i) j (M j)) :
    ∃ (r: Fin reps.size) (p: Equiv.Perm (Fin 5)),
      ∀ i j: Fin 5, j ∈ cell (repr reps[r.val] i) ↔ p j ∈ cell (M (p i)) := by
  have H (a: ℕ) (ha: a ∈ coreOptions 0): ∀ b ∈ coreOptions 1, compat 0 a 1 b → compat 1 b 0 a → ∀ c ∈ coreOptions 2, compat 0 a 2 c → compat 2 c 0 a → compat 1 b 2 c → compat 2 c 1 b → ∀ d ∈ coreOptions 3, compat 0 a 3 d → compat 3 d 0 a → compat 1 b 3 d → compat 3 d 1 b → compat 2 c 3 d → compat 3 d 2 c → ∀ e ∈ coreOptions 4, compat 0 a 4 e → compat 4 e 0 a → compat 1 b 4 e → compat 4 e 1 b → compat 2 c 4 e → compat 4 e 2 c → compat 3 d 4 e → compat 4 e 3 d → Pos a b c d e := by
    have E: coreOptions 0 = {0,1,3,5,7,9,11,13,17,19,21,25} := by decide
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact coverage0
    · exact coverage1
    · exact coverage3
    · exact coverage5
    · exact coverage7
    · exact coverage9
    · exact coverage11
    · exact coverage13
    · exact coverage17
    · exact coverage19
    · exact coverage21
    · exact coverage25
  have h := H (M 0) (opts 0) (M 1) (opts 1) (comp 0 1) (comp 1 0) (M 2) (opts 2) (comp 0 2) (comp 2 0) (comp 1 2) (comp 2 1) (M 3) (opts 3) (comp 0 3) (comp 3 0) (comp 1 3) (comp 3 1) (comp 2 3) (comp 3 2) (M 4) (opts 4) (comp 0 4) (comp 4 0) (comp 1 4) (comp 4 1) (comp 2 4) (comp 4 2) (comp 3 4) (comp 4 3)
  let cert := lookup (M 0+32*M 1+1024*M 2+32768*M 3+1048576*M 4)
  change cert/32768 < reps.size ∧ Function.Bijective (permAt cert) ∧ _ at h
  obtain ⟨index,bijection,sets⟩ := h
  let ix: Fin reps.size := ⟨cert/32768,index⟩
  let e := Equiv.ofBijective (permAt cert) bijection
  refine ⟨ix,e,?_⟩
  have vec: ![M 0,M 1,M 2,M 3,M 4] = M := by funext i; fin_cases i <;> rfl
  intro i j
  change j ∈ cell (repr reps[cert/32768] i) ↔ permAt cert j ∈ cell (M (permAt cert i))
  have get: reps[cert/32768]?.getD 0 = reps[cert/32768] := by simp [index]
  have sets_i_j := sets i j
  change j ∈ cell (repr (reps[cert/32768]?.getD 0) i) ↔ permAt cert j ∈ cell ((![M 0,M 1,M 2,M 3,M 4]: Fin 5 → ℕ) (permAt cert i)) at sets_i_j
  simpa only [vec,get] using sets_i_j
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
lemma bits_unique: ∀ a b: Fin 32, cell a.val = cell b.val → a = b := by decide
lemma bits_zero: ∀ a: Fin 32, cell a = ∅ ↔ a.val = 0 := by decide
lemma bits_surj: ∀ A: Finset (Fin 5), ∃ i: Fin 32, cell i.val = A := by decide
lemma pull_map {n: ℕ} (u: Fin n ↪ α) {C: Finset α} (cu: C ⊆ univ.map u) :
    (univ.filter (fun i => u i ∈ C)).map u = C := by
  ext a
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hi).2
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp (cu h)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
theorem get_fits (d: Cores G U) (u: Fin 5 ↪ α) (sup: ∀ i, u i ∈ U) :
    ∃ B: Fin 5 → Fin 32, Fits d u (fun i => (B i).val) := by
  classical
  let K (i: Fin 5): Finset (Fin 5) :=
    if d.M (u i) ⊆ univ.map u then univ.filter (fun j => u j ∈ d.M (u i)) else ∅
  choose B hb using fun i => bits_surj (K i)
  refine ⟨B, sup, ?_, ?_⟩
  · intro i ins
    change (cell (B i).val).map u = _
    rw [hb]; simpa only [K,if_pos ins] using pull_map u ins
  · intro i out
    change cell (B i).val = ∅
    rw [hb]; simp [K,out]
theorem fits_compatible (d: Cores G U) (tr: TriplePure d) {u: Fin 5 ↪ α}
    {B: Fin 5 → Fin 32} (fits: Fits d u (fun i => (B i).val)) :
    (∀ i, (B i).val ∈ coreOptions i) ∧ (∀ i j, compat i (B i).val j (B j).val) := by
  have act (i: Fin 5) (nz: cell (B i).val ≠ ∅): d.M (u i) ⊆ univ.map u := by
    by_contra out
    exact nz (fits.inactive i out)
  constructor
  · intro i
    apply Finset.mem_filter.mpr
    refine ⟨mem_range.mpr (B i).isLt, ?_⟩
    by_cases zero: cell (B i).val = ∅
    · simp [((bits_zero (B i)).mp zero)]
    · have eq := fits.active i (act i zero)
      have point: u i ∈ (cell (B i).val).map u := eq ▸ d.point _ (fits.support i)
      have inside: i ∈ cell (B i).val := by simpa using point
      have bit: (B i).val.testBit i = true := (mem_filter.mp inside).2
      have card := d.bdC (u i) (fits.support i)
      rw [← eq,card_map] at card
      simp only [decide_eq_true_eq,bit,true_and]; exact Or.inr card
  · intro i j ji
    have eq := fits.active i (act i (show (cell (B i).val).Nonempty from ⟨j,ji⟩).ne_empty)
    have mem: u j ∈ d.M (u i) := eq ▸ mem_map_of_mem u ji
    have sub := d.least (u j) (fits.support j) _ (d.member _ (fits.support i)) mem
    have ej := fits.active j (sub.trans (by rw [← eq]; exact map_subset_map.mpr (subset_univ _)))
    have point: u j ∈ (cell (B j).val).map u := ej ▸ d.point _ (fits.support j)
    have non: (B j).val ≠ 0 := fun h => by have empty := (bits_zero _).mpr h; simp [empty] at point
    change (cell (B i).val).map u = _ at eq
    change (cell (B j).val).map u = _ at ej
    have le: cell (B j).val ⊆ cell (B i).val := map_subset_map.mp (by rw [eq,ej]; exact sub: (cell (B j).val).map u ⊆ (cell (B i).val).map u)
    refine ⟨non,le,?_⟩
    intro three
    have n: (d.M (u i)).card = 3 := by rw [← eq,card_map]; exact three
    have same := tr (u i) (fits.support i) n (u j) mem
    apply congrArg Fin.val
    apply bits_unique
    exact map_injective u (ej.trans (same.trans eq.symm): (cell (B j).val).map u = (cell (B i).val).map u)
theorem normalized_fits (d: Cores G U) (tr: TriplePure d) (T: Finset α) (tu: T ⊆ U) (t5: T.card = 5) :
    ∃ (u: Fin 5 ↪ α) (r: Fin reps.size), univ.map u = T ∧ Fits d u (repr reps[r.val]) := by
  classical
  let e := T.equivFinOfCardEq t5
  let v: Fin 5 ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have vs: univ.map v = T := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e.symm i).property
    · intro hx; exact mem_map.mpr ⟨e ⟨x,hx⟩,mem_univ _,by simp [v]⟩
  obtain ⟨B,fits⟩ := get_fits d v (fun i => tu (e.symm i).property)
  obtain ⟨opts,comp⟩ := fits_compatible d tr fits
  obtain ⟨r,p,iso⟩ := orbit_coverage (fun i => (B i).val) opts comp
  let u := p.toEmbedding.trans v
  have univp: univ.map p.toEmbedding = univ := by ext j; simp
  have set: univ.map u = univ.map v := by change univ.map (p.toEmbedding.trans v) = _; rw [← map_map,univp]
  have cells (i: Fin 5): (cell (repr reps[r.val] i)).map p.toEmbedding = cell (B (p i)).val := by
    ext j
    obtain ⟨a,rfl⟩ := p.surjective j
    simpa using iso i a
  refine ⟨u,r,set.trans vs,fun i => fits.support (p i),?_,?_⟩
  · intro i sub
    rw [set] at sub
    change (cell (repr reps[r.val] i)).map (p.toEmbedding.trans v) = d.M (v (p i))
    rw [← map_map,cells]
    exact fits.active (p i) sub
  · intro i miss
    rw [set] at miss
    have eq := fits.inactive (p i) miss
    have emp := (cells i).trans eq
    exact Finset.map_eq_empty.mp emp
theorem chart_of_fits (d: Cores G U) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ} (fits: Fits d u M)
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G) :
    Chart (univ.filter (fun A: Finset (Fin 5) => A.map u ∈ G)) M := by
  constructor
  · intro A ha B hb
    exact mem_filter.mpr ⟨mem_univ _, by simpa [map_inter] using closed _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2⟩
  · simpa using empty
  · intro i
    by_cases ins: d.M (u i) ⊆ univ.map u
    · exact mem_filter.mpr ⟨mem_univ _,(fits.active i ins) ▸ d.member _ (fits.support i)⟩
    · have eq: cell (M i) = ∅ := fits.inactive i ins
      simpa [eq] using empty
  · intro i A ha ia
    have sub := d.least (u i) (fits.support i) _ (mem_filter.mp ha).2 (mem_map_of_mem u ia)
    have ins := sub.trans (map_subset_map.mpr (subset_univ A))
    have eq := fits.active i ins
    have pt: u i ∈ (cell (M i)).map u := eq ▸ d.point _ (fits.support i)
    exact ⟨by simpa using pt,map_subset_map.mp (eq ▸ sub)⟩
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
private abbrev fsEmpty: Finset ℕ := ∅
private abbrev Pin (v: ℕ → ℤ) (S: Finset ℕ) (n: ℤ) :=
  (i: ℕ) → (hi: i ∈ S := by decide) → v i = n
private abbrev CP (P Z: Finset ℕ) (c: ℤ) (w: Fin 5 → ℤ) :=
  ∀ (v: ℕ → ℤ), Marks v → Pin v P 1 → Pin v Z 0 → c ≤ form v w
private abbrev BP (P Z: Finset ℕ) (A B: (ℕ → ℤ) → ℤ) (c: ℤ) :=
  ∀ (v: ℕ → ℤ), Marks v → Pin v P 1 → Pin v Z 0 → A v ≤ -1 → c ≤ B v
lemma vP {v: ℕ → ℤ} {S: Finset ℕ} {a: ℤ}
    (h: ∀ i ∈ S, v i=a) (i: ℕ) (hi: i ∈ S := by decide): v i=a := h i hi
private abbrev Marks.l {v: ℕ → ℤ} (d: Marks v) := d.low
private abbrev Marks.u {v: ℕ → ℤ} (d: Marks v) := d.high
lemma Marks.m {v: ℕ → ℤ} (h: Marks v) (i j k: ℕ) (eq: i &&& j=k := by decide) :
    v i+v j≤1+v k := eq ▸ h.meet i j
lemma vB {a b: ℤ} (h: a < b): a ≤ b-1 := by omega
abbrev wA (v: ℕ → ℤ) := 0+v 0-v 1+v 2-v 3+v 4-v 5+v 6-v 7+v 8-v 9+v 10-v 11+v 12-v 13+v 14-v 15+v 16-v 17+v 18-v 19+v 20-v 21+v 22-v 23+v 24-v 25+v 26-v 27+v 28-v 29+v 30-v 31
abbrev wB (v: ℕ → ℤ) := 0+v 0+v 1-v 2-v 3+v 4+v 5-v 6-v 7+v 8+v 9-v 10-v 11+v 12+v 13-v 14-v 15+v 16+v 17-v 18-v 19+v 20+v 21-v 22-v 23+v 24+v 25-v 26-v 27+v 28+v 29-v 30-v 31
abbrev wC (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3-v 4-v 5-v 6-v 7+v 8+v 9+v 10+v 11-v 12-v 13-v 14-v 15+v 16+v 17+v 18+v 19-v 20-v 21-v 22-v 23+v 24+v 25+v 26+v 27-v 28-v 29-v 30-v 31
abbrev wD (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7-v 8-v 9-v 10-v 11-v 12-v 13-v 14-v 15+v 16+v 17+v 18+v 19+v 20+v 21+v 22+v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31
abbrev wE (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10+v 11+v 12+v 13+v 14+v 15-v 16-v 17-v 18-v 19-v 20-v 21-v 22-v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31
abbrev f87: Finset ℕ := {0,1,3,4,8,16}
abbrev f81: Finset ℕ := {2,6,10,14,18,22,26,30}
abbrev f91: Finset ℕ := {0,1,3,5,8,16}
abbrev f82: Finset ℕ := {2,4,6,10,12,14,18,20,22,26,28,30}
abbrev f96: Finset ℕ := {0,1,3,5,9,16}
abbrev f78: Finset ℕ := {2,4,6,8,10,12,14,18,20,22,24,26,28,30}
abbrev f6: Finset ℕ := {0,1,3,5,9,17}
abbrev f9: Finset ℕ := {2,4,6,8,10,12,14,16,18,20,22,24,26,28,30}
abbrev f0: Finset ℕ := {0,1,2,4,8,16}
abbrev l4 (v: ℕ → ℤ) := wB v
abbrev l169 (v: ℕ → ℤ) := wB v+wC v
abbrev l27 (v: ℕ → ℤ) := wB v+wC v+wD v
abbrev l35 (v: ℕ → ℤ) := wB v+wC v+wD v+wE v
abbrev l22 (v: ℕ → ℤ) := (24)*wA v+(36)*wB v+(36)*wC v+(36)*wD v+(36)*wE v
abbrev l103 (v: ℕ → ℤ) := (24)*wA v+(68)*wB v+(36)*wC v+(36)*wD v+(36)*wE v
abbrev l148 (v: ℕ → ℤ) := (24)*wA v+(68)*wB v+(68)*wC v+(36)*wD v+(36)*wE v
abbrev l76 (v: ℕ → ℤ) := (24)*wA v+(68)*wB v+(68)*wC v+(68)*wD v+(36)*wE v
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem form_explicit (v: ℕ → ℤ) (w: Fin 5 → ℤ) :
  form v w = v 0 * (w 0 + w 1 + w 2 + w 3 + w 4) + v 1 * ((-w 0) + w 1 + w 2 + w 3 + w 4) + v 2 * (w 0 + (-w 1) + w 2 + w 3 + w 4) + v 3 * ((-w 0) + (-w 1) + w 2 + w 3 + w 4) + v 4 * (w 0 + w 1 + (-w 2) + w 3 + w 4) + v 5 * ((-w 0) + w 1 + (-w 2) + w 3 + w 4) + v 6 * (w 0 + (-w 1) + (-w 2) + w 3 + w 4) + v 7 * ((-w 0) + (-w 1) + (-w 2) + w 3 + w 4) + v 8 * (w 0 + w 1 + w 2 + (-w 3) + w 4) + v 9 * ((-w 0) + w 1 + w 2 + (-w 3) + w 4) + v 10 * (w 0 + (-w 1) + w 2 + (-w 3) + w 4) + v 11 * ((-w 0) + (-w 1) + w 2 + (-w 3) + w 4) + v 12 * (w 0 + w 1 + (-w 2) + (-w 3) + w 4) + v 13 * ((-w 0) + w 1 + (-w 2) + (-w 3) + w 4) + v 14 * (w 0 + (-w 1) + (-w 2) + (-w 3) + w 4) + v 15 * ((-w 0) + (-w 1) + (-w 2) + (-w 3) + w 4) + v 16 * (w 0 + w 1 + w 2 + w 3 + (-w 4)) + v 17 * ((-w 0) + w 1 + w 2 + w 3 + (-w 4)) + v 18 * (w 0 + (-w 1) + w 2 + w 3 + (-w 4)) + v 19 * ((-w 0) + (-w 1) + w 2 + w 3 + (-w 4)) + v 20 * (w 0 + w 1 + (-w 2) + w 3 + (-w 4)) + v 21 * ((-w 0) + w 1 + (-w 2) + w 3 + (-w 4)) + v 22 * (w 0 + (-w 1) + (-w 2) + w 3 + (-w 4)) + v 23 * ((-w 0) + (-w 1) + (-w 2) + w 3 + (-w 4)) + v 24 * (w 0 + w 1 + w 2 + (-w 3) + (-w 4)) + v 25 * ((-w 0) + w 1 + w 2 + (-w 3) + (-w 4)) + v 26 * (w 0 + (-w 1) + w 2 + (-w 3) + (-w 4)) + v 27 * ((-w 0) + (-w 1) + w 2 + (-w 3) + (-w 4)) + v 28 * (w 0 + w 1 + (-w 2) + (-w 3) + (-w 4)) + v 29 * ((-w 0) + w 1 + (-w 2) + (-w 3) + (-w 4)) + v 30 * (w 0 + (-w 1) + (-w 2) + (-w 3) + (-w 4)) + v 31 * ((-w 0) + (-w 1) + (-w 2) + (-w 3) + (-w 4)) := by
  simp only [form, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0*(w 0*(1)+(w 1*(1)+(w 2*(1)+(w 3*(1)+(w 4*(1))))))+(v 1*(w 0*(-1)+(w 1*(1)+(w 2*(1)+(w 3*(1)+(w 4*(1))))))+(v 2*(w 0*(1)+(w 1*(-1)+(w 2*(1)+(w 3*(1)+(w 4*(1))))))+(v 3*(w 0*(-1)+(w 1*(-1)+(w 2*(1)+(w 3*(1)+(w 4*(1))))))+(v 4*(w 0*(1)+(w 1*(1)+(w 2*(-1)+(w 3*(1)+(w 4*(1))))))+(v 5*(w 0*(-1)+(w 1*(1)+(w 2*(-1)+(w 3*(1)+(w 4*(1))))))+(v 6*(w 0*(1)+(w 1*(-1)+(w 2*(-1)+(w 3*(1)+(w 4*(1))))))+(v 7*(w 0*(-1)+(w 1*(-1)+(w 2*(-1)+(w 3*(1)+(w 4*(1))))))+(v 8*(w 0*(1)+(w 1*(1)+(w 2*(1)+(w 3*(-1)+(w 4*(1))))))+(v 9*(w 0*(-1)+(w 1*(1)+(w 2*(1)+(w 3*(-1)+(w 4*(1))))))+(v 10*(w 0*(1)+(w 1*(-1)+(w 2*(1)+(w 3*(-1)+(w 4*(1))))))+(v 11*(w 0*(-1)+(w 1*(-1)+(w 2*(1)+(w 3*(-1)+(w 4*(1))))))+(v 12*(w 0*(1)+(w 1*(1)+(w 2*(-1)+(w 3*(-1)+(w 4*(1))))))+(v 13*(w 0*(-1)+(w 1*(1)+(w 2*(-1)+(w 3*(-1)+(w 4*(1))))))+(v 14*(w 0*(1)+(w 1*(-1)+(w 2*(-1)+(w 3*(-1)+(w 4*(1))))))+(v 15*(w 0*(-1)+(w 1*(-1)+(w 2*(-1)+(w 3*(-1)+(w 4*(1))))))+(v 16*(w 0*(1)+(w 1*(1)+(w 2*(1)+(w 3*(1)+(w 4*(-1))))))+(v 17*(w 0*(-1)+(w 1*(1)+(w 2*(1)+(w 3*(1)+(w 4*(-1))))))+(v 18*(w 0*(1)+(w 1*(-1)+(w 2*(1)+(w 3*(1)+(w 4*(-1))))))+(v 19*(w 0*(-1)+(w 1*(-1)+(w 2*(1)+(w 3*(1)+(w 4*(-1))))))+(v 20*(w 0*(1)+(w 1*(1)+(w 2*(-1)+(w 3*(1)+(w 4*(-1))))))+(v 21*(w 0*(-1)+(w 1*(1)+(w 2*(-1)+(w 3*(1)+(w 4*(-1))))))+(v 22*(w 0*(1)+(w 1*(-1)+(w 2*(-1)+(w 3*(1)+(w 4*(-1))))))+(v 23*(w 0*(-1)+(w 1*(-1)+(w 2*(-1)+(w 3*(1)+(w 4*(-1))))))+(v 24*(w 0*(1)+(w 1*(1)+(w 2*(1)+(w 3*(-1)+(w 4*(-1))))))+(v 25*(w 0*(-1)+(w 1*(1)+(w 2*(1)+(w 3*(-1)+(w 4*(-1))))))+(v 26*(w 0*(1)+(w 1*(-1)+(w 2*(1)+(w 3*(-1)+(w 4*(-1))))))+(v 27*(w 0*(-1)+(w 1*(-1)+(w 2*(1)+(w 3*(-1)+(w 4*(-1))))))+(v 28*(w 0*(1)+(w 1*(1)+(w 2*(-1)+(w 3*(-1)+(w 4*(-1))))))+(v 29*(w 0*(-1)+(w 1*(1)+(w 2*(-1)+(w 3*(-1)+(w 4*(-1))))))+(v 30*(w 0*(1)+(w 1*(-1)+(w 2*(-1)+(w 3*(-1)+(w 4*(-1))))))+(v 31*(w 0*(-1)+(w 1*(-1)+(w 2*(-1)+(w 3*(-1)+(w 4*(-1))))))))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma formW (v: ℕ → ℤ) (a b c d e: ℤ) :
  form v ![a,b,c,d,e] = a*wA v+b*wB v+c*wC v+d*wD v+e*wE v := by
  rw [form_explicit]
  change v 0 * (a + b + c + d + e) + v 1 * ((-a) + b + c + d + e) + v 2 * (a + (-b) + c + d + e) + v 3 * ((-a) + (-b) + c + d + e) + v 4 * (a + b + (-c) + d + e) + v 5 * ((-a) + b + (-c) + d + e) + v 6 * (a + (-b) + (-c) + d + e) + v 7 * ((-a) + (-b) + (-c) + d + e) + v 8 * (a + b + c + (-d) + e) + v 9 * ((-a) + b + c + (-d) + e) + v 10 * (a + (-b) + c + (-d) + e) + v 11 * ((-a) + (-b) + c + (-d) + e) + v 12 * (a + b + (-c) + (-d) + e) + v 13 * ((-a) + b + (-c) + (-d) + e) + v 14 * (a + (-b) + (-c) + (-d) + e) + v 15 * ((-a) + (-b) + (-c) + (-d) + e) + v 16 * (a + b + c + d + (-e)) + v 17 * ((-a) + b + c + d + (-e)) + v 18 * (a + (-b) + c + d + (-e)) + v 19 * ((-a) + (-b) + c + d + (-e)) + v 20 * (a + b + (-c) + d + (-e)) + v 21 * ((-a) + b + (-c) + d + (-e)) + v 22 * (a + (-b) + (-c) + d + (-e)) + v 23 * ((-a) + (-b) + (-c) + d + (-e)) + v 24 * (a + b + c + (-d) + (-e)) + v 25 * ((-a) + b + c + (-d) + (-e)) + v 26 * (a + (-b) + c + (-d) + (-e)) + v 27 * ((-a) + (-b) + c + (-d) + (-e)) + v 28 * (a + b + (-c) + (-d) + (-e)) + v 29 * ((-a) + b + (-c) + (-d) + (-e)) + v 30 * (a + (-b) + (-c) + (-d) + (-e)) + v 31 * ((-a) + (-b) + (-c) + (-d) + (-e)) = _
  unfold wA wB wC wD wE
  ring
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem rawLeaves1: CP f87 f81 (-3) ![0,1,0,0,0] := by
  intro v d p z
  have bdC: -3 ≤ l4 v := by
    by_contra! h
    have bad := vB h
    simp only [l4,wB] at *
    linarith only [d.l 12,d.l 17,d.l 20,d.l 21,d.l 24,d.l 25,d.l 28,d.l 29,d.u 31,d.m 3 4 0,d.m 6 27 2,d.m 7 29 5,d.m 11 29 9,d.m 15 29 13,d.m 19 30 18,d.m 23 26 18,z 2,z 10,z 14,z 18,z 22,p 1,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l4] at bdC
  linarith only [bdC]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem rawLeaves2: CP f91 f82 (0) ![0,1,1,0,0] := by
  intro v d p z
  have bdC: 0 ≤ l169 v := by
    by_contra! h
    have bad := vB h
    simp only [l169,wB,wC] at *
    linarith only [d.l 17,d.l 24,d.l 25,d.u 31,d.m 7 14 6,d.m 8 23 0,d.m 15 25 9,z 6,z 22,z 30,p 1,p 8,p 16,bad]
  rw [formW]
  simp only [l169] at bdC
  linarith only [bdC]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem rawLeaves3: CP f96 f78 (2) ![0,1,1,1,0] := by
  intro v d p z
  have bdC: 2 ≤ l27 v := by
    by_contra! h
    have bad := vB h
    simp only [l27,wB,wC,wD] at *
    linarith only [d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 24,d.l 25,d.u 31,d.m 6 13 4,d.m 7 26 2,d.m 11 28 8,d.m 15 16 0,d.m 23 27 19,d.m 23 29 21,d.m 27 29 25,z 10,z 12,z 14,z 22,z 30,p 1,p 3,p 5,p 9,p 16,bad]
  rw [formW]
  simp only [l27] at bdC
  linarith only [bdC]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem rawLeaves4: CP f6 f9 (4) ![0,1,1,1,1] := by
  intro v d p z
  have bdC: 4 ≤ l35 v := by
    by_contra! h
    have bad := vB h
    simp only [l35,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 5 30 4,d.m 7 26 2,d.m 10 29 8,d.m 14 27 10,d.m 15 23 7,d.m 17 28 16,z 22,z 30,p 0,p 1,p 3,p 5,p 9,p 17,bad]
  rw [formW]
  simp only [l35] at bdC
  linarith only [bdC]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem oneStar0 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f0, v i = 1)
    (_absent: ∀ i ∈ (∅: Finset ℕ), v i = 0) :
    0 ≤ form v ![24,36,36,36,36] := by
  have bdC: 0 ≤ l22 v := by
    by_contra! h
    have bad := vB h
    simp only [l22,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 1 30 0,d.m 7 29 5,d.m 11 29 9,d.m 13 27 9,d.m 14 22 6,d.m 14 26 10,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 26 29 24,d.m 27 29 25,vP p 0,vP p 1,vP p 2,vP p 4,vP p 8,vP p 16,bad]
  rw [formW]
  simp only [l22] at bdC
  linarith only [bdC]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem oneStar1: CP f87 f81 (0) ![24,68,36,36,36] := by
  intro v d p z
  have bdC: 0 ≤ l103 v := by
    by_contra! h
    have bad := vB h
    simp only [l103,wA,wB,wC,wD,wE] at *
    linarith only [d.l 5,d.l 9,d.l 12,d.l 17,d.l 20,d.u 23,d.l 24,d.l 25,d.u 31,d.m 4 11 0,d.m 6 27 2,d.m 7 19 3,d.m 7 29 5,d.m 14 19 2,d.m 15 18 2,d.m 15 23 7,d.m 15 27 11,d.m 15 29 13,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,z 2,z 10,z 14,z 22,z 26,z 30,p 0,p 1,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l103] at bdC
  linarith only [bdC]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem oneStar2: CP f91 f82 (0) ![24,68,68,36,36] := by
  intro v d p z
  have bdC: 0 ≤ l148 v := by
    by_contra! h
    have bad := vB h
    simp only [l148,wA,wB,wC,wD,wE] at *
    linarith only [d.l 9,d.l 17,d.l 24,d.l 25,d.u 31,d.m 3 6 2,d.m 3 22 2,d.m 5 14 4,d.m 7 16 0,d.m 11 13 9,d.m 11 29 9,d.m 15 23 7,d.m 15 26 10,d.m 15 27 11,d.m 15 28 12,d.m 19 29 17,d.m 21 27 17,d.m 23 26 18,d.m 23 27 19,d.m 23 28 20,z 14,z 22,z 30,p 0,p 1,p 3,p 5,p 8,p 16,bad]
  rw [formW]
  simp only [l148] at bdC
  linarith only [bdC]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem oneStar3: CP f96 f78 (0) ![24,68,68,68,36] := by
  intro v d p z
  have bdC: 0 ≤ l76 v := by
    by_contra! h
    have bad := vB h
    simp only [l76,wA,wB,wC,wD,wE] at *
    linarith only [d.l 8,d.l 17,d.l 18,d.l 20,d.l 24,d.u 31,d.m 3 10 2,d.m 3 14 2,d.m 5 14 4,d.m 5 28 4,d.m 6 13 4,d.m 7 12 4,d.m 7 26 2,d.m 11 28 8,d.m 13 22 4,d.m 15 16 0,d.m 21 27 17,d.m 23 27 19,d.m 23 29 21,d.m 27 29 25,z 14,z 22,z 26,z 30,p 0,p 1,p 3,p 5,p 9,p 16,bad]
  rw [formW]
  simp only [l76] at bdC
  linarith only [bdC]
end WFrankl.TraceCert
namespace WFrankl
open Finset TraceCert
variable {α: Type*} [DecidableEq α]
def oneMask (r i: Fin 5): ℕ :=
  if 0 < i.val ∧ i.val ≤ r.val then 1 + 2^i.val else 2^i.val
def leafW (r i: Fin 5): ℤ := if 0 < i.val ∧ i.val ≤ r.val then 1 else 0
def oneW (r i: Fin 5): ℤ := if i=0 then 24 else if i.val ≤ r.val then 68 else 36
def rawLimit (r: Fin 5): ℤ := ![0,-3,0,2,4] r
def starW (p: α) (K: Finset α) (i: α): ℝ := if i=p then 24 else if i ∈ K then 68 else 36
lemma corresponding_cells: ∀ r i, cell (oneMask r i) =
    (if 0 < i.val ∧ i.val ≤ r.val then ({0,i}: Finset (Fin 5)) else {i}) := by decide
theorem one_chart {G: Finset (Finset α)} {p: α} {K: Finset α} (star: Star G p K)
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G) (u: Fin 5 ↪ α)
    (up: u 0 = p) (r: Fin 5) (sorted: ∀ i, u i ∈ K ↔ 0 < i.val ∧ i.val ≤ r.val)
    (single: ∀ i, u i ∉ K → {u i} ∈ G) :
    Chart (univ.filter (fun A: Finset (Fin 5) => A.map u ∈ G)) (oneMask r) := by
  constructor
  · intro A ha B hb
    exact mem_filter.mpr ⟨mem_univ _, by simpa [map_inter] using closed _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2⟩
  · simpa using empty
  · intro i
    rw [corresponding_cells]
    by_cases h: 0 < i.val ∧ i.val ≤ r.val
    · rw [if_pos h]
      simpa [up] using star.pairs (u i) ((sorted i).mpr h)
    · rw [if_neg h]
      simpa using single i (fun hk => h ((sorted i).mp hk))
  · intro i A ha ia
    rw [corresponding_cells]
    by_cases h: 0 < i.val ∧ i.val ≤ r.val
    · have hp := star.force _ ((sorted i).mpr h) _ (mem_filter.mp ha).2 (mem_map_of_mem u ia)
      rw [← up] at hp
      have zero: (0: Fin 5) ∈ A := by simpa using hp
      rw [if_pos h]
      exact ⟨by simp,insert_subset zero (singleton_subset_iff.mpr ia)⟩
    · rw [if_neg h]
      exact ⟨by simp,singleton_subset_iff.mpr ia⟩
theorem chart_leaf_bound {F: Finset (Finset (Fin 5))} (r: Fin 5) (hr: 0 < r.val)
    (h: Chart F (oneMask r)): rawLimit r ≤ form (mark F) (leafW r) := by
  have data := closedMarks_of_family F h.closed
  fin_cases r
  · contradiction
  · have c := rawLeaves1 (mark F) data (h.forced _ (by decide)) (h.banned _ (by decide))
    change rawLimit 1 ≤ form (mark F) (leafW 1)
    rw [show leafW 1 = ![0,1,0,0,0] from by funext j; fin_cases j <;> rfl]
    exact c
  · have c := rawLeaves2 (mark F) data (h.forced _ (by decide)) (h.banned _ (by decide))
    change rawLimit 2 ≤ form (mark F) (leafW 2)
    rw [show leafW 2 = ![0,1,1,0,0] from by funext j; fin_cases j <;> rfl]
    exact c
  · have c := rawLeaves3 (mark F) data (h.forced _ (by decide)) (h.banned _ (by decide))
    change rawLimit 3 ≤ form (mark F) (leafW 3)
    rw [show leafW 3 = ![0,1,1,1,0] from by funext j; fin_cases j <;> rfl]
    exact c
  · have c := rawLeaves4 (mark F) data (h.forced _ (by decide)) (h.banned _ (by decide))
    change rawLimit 4 ≤ form (mark F) (leafW 4)
    rw [show leafW 4 = ![0,1,1,1,1] from by funext j; fin_cases j <;> rfl]
    exact c
theorem chart_constant_bound {F: Finset (Finset (Fin 5))} (r: Fin 5) (hr: r.val ≤ 3)
    (h: Chart F (oneMask r)): 0 ≤ form (mark F) (oneW r) := by
  have data := closedMarks_of_family F h.closed
  fin_cases r
  · have c := oneStar0 (mark F) data (h.forced _ (by decide)) (h.banned _ (by decide))
    change 0 ≤ form (mark F) (oneW 0)
    rw [show oneW 0 = ![24,36,36,36,36] from by funext j; fin_cases j <;> rfl]
    exact c
  · have c := oneStar1 (mark F) data (h.forced _ (by decide)) (h.banned _ (by decide))
    change 0 ≤ form (mark F) (oneW 1)
    rw [show oneW 1 = ![24,68,36,36,36] from by funext j; fin_cases j <;> rfl]
    exact c
  · have c := oneStar2 (mark F) data (h.forced _ (by decide)) (h.banned _ (by decide))
    change 0 ≤ form (mark F) (oneW 2)
    rw [show oneW 2 = ![24,68,68,36,36] from by funext j; fin_cases j <;> rfl]
    exact c
  · have c := oneStar3 (mark F) data (h.forced _ (by decide)) (h.banned _ (by decide))
    change 0 ≤ form (mark F) (oneW 3)
    rw [show oneW 3 = ![24,68,68,68,36] from by funext j; fin_cases j <;> rfl]
    exact c
  · contradiction
theorem to_labels {G: Finset (Finset α)} {T: Finset α} (u: Fin 5 ↪ α) (ut: univ.map u = T)
    (w: Fin 5 → ℤ) (b: α → ℝ) (matchW: ∀ i, (w i: ℝ) = b (u i)) :
    ((form (mark (univ.filter (fun A: Finset (Fin 5) => A.map u ∈ G))) w: ℤ): ℝ) =
    ∑ k ∈ T, b k * delta G T k := by
  rw [← ut, Finset.sum_map, form_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [matchW i, pullback G u i]
theorem one_star_local {G: Finset (Finset α)} {p: α} {K T: Finset α} (star: Star G p K)
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G) (t5: T.card = 5)
    (pt: p ∈ T) (single: ∀ i ∈ T, i ∉ K → {i} ∈ G) :
    ((T ∩ K).card ≤ 3 → 0 ≤ ∑ k ∈ T, starW p K k * delta G T k) ∧
    (∀ (r: Fin 5), (T ∩ K).card = r.val → 0 < r.val →
      (rawLimit r: ℝ) ≤ ∑ k ∈ T ∩ K, delta G T k) := by
  obtain ⟨u,ut,up,sorted⟩ := order_star T K p t5 pt star.separate
  have cap: (T ∩ K).card < 5 := by
    have proper: T ∩ K ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun eq => star.separate ((mem_inter.mp (eq ▸ pt)).2)⟩
    exact (card_lt_card proper).trans_eq t5
  let r: Fin 5 := ⟨(T ∩ K).card,cap⟩
  let F: Finset (Finset (Fin 5)) := univ.filter (fun A => A.map u ∈ G)
  have hc: Chart F (oneMask r) := one_chart star closed empty u up r sorted
    (fun i miss => single (u i) (ut ▸ mem_map_of_mem u (mem_univ i)) miss)
  constructor
  · intro small
    have z := chart_constant_bound r small hc
    have trans := to_labels (G := G) u ut (oneW r) (starW p K) (by
      intro i
      by_cases iz: i = 0
      · subst i; simp [oneW,starW,up]
      · have ine: u i ≠ p := fun e => iz (u.injective (e.trans up.symm))
        have pos: 0 < i.val := Fin.pos_iff_ne_zero.mpr iz
        by_cases le: i.val ≤ r.val
        · have lk := (sorted i).mpr ⟨pos,le⟩
          simp [oneW,starW,iz,ine,le,lk]
        · have lk: u i ∉ K := fun h => le ((sorted i).mp h).2
          simp [oneW,starW,iz,ine,le,lk])
    rw [← trans]
    exact_mod_cast z
  · intro r' eq pos
    have same: r' = r := Fin.ext eq.symm
    subst r'
    have z := chart_leaf_bound r pos hc
    have trans := to_labels (G := G) u ut (leafW r) (fun k => if k ∈ K then 1 else 0) (by
      intro i
      simp only [leafW,sorted,Int.cast_ite,Int.cast_one,Int.cast_zero]; rfl)
    have filt: T.filter (· ∈ K) = T ∩ K := by ext i; simp
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter,filt] at trans
    rw [← trans]
    exact_mod_cast z
theorem one_star_absent {G: Finset (Finset α)} {p: α} {K T: Finset α} (star: Star G p K)
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G) (size: T.card ≤ 5)
    (pt: p ∉ T) (single: ∀ i ∈ T, i ∉ K → {i} ∈ G) :
    0 ≤ ∑ k ∈ T, starW p K k * delta G T k := by
  let O := T \ K
  let R := G.filter (· ⊆ T)
  have cut {C: Finset α} (hC: C ∈ R): C ⊆ O := by
    obtain ⟨cg,ct⟩ := mem_filter.mp hC
    intro i ic
    exact mem_sdiff.mpr ⟨ct ic, fun ik => pt (ct (star.force i ik C cg ic))⟩
  have eq: G.filter (· ⊆ O) = R := by
    ext C
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans sdiff_subset⟩,
      fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,cut h⟩⟩
  have base := local_atom_trace O ((card_le_card (sdiff_subset (s := T) (t := K))).trans size) G closed empty
    (fun i hi => single i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
  rw [eq] at base
  have realbase: 0 ≤ ∑ C ∈ R, ((O.card: ℝ)-2*C.card) := by exact_mod_cast base
  have ordinary: 0 ≤ ∑ k ∈ O, delta G T k := by
    unfold delta
    rw [Finset.sum_comm]
    apply realbase.trans_eq
    apply Finset.sum_congr rfl
    intro C hc
    have h := weighted_sign (cut hc) (fun _ => (1: ℝ))
    simpa using h.symm
  have lose: ∀ i ∈ T ∩ K, 0 ≤ delta G T i := by
    intro i hi
    apply Finset.sum_nonneg
    intro C hc
    have miss: i ∉ C := fun ic => (mem_sdiff.mp (cut hc ic)).2 (mem_inter.mp hi).2
    simp [miss]
  have ord: 0 ≤ ∑ k ∈ O, starW p K k * delta G T k := by
    have h: (∑ k ∈ O, starW p K k * delta G T k) = 36 * ∑ k ∈ O, delta G T k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have ne: i ≠ p := fun e => pt (e ▸ (mem_sdiff.mp hi).1)
      simp [starW,ne,(mem_sdiff.mp hi).2]
    rw [h]; positivity
  have leaf: 0 ≤ ∑ k ∈ T ∩ K, starW p K k * delta G T k := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (by unfold starW; split_ifs <;> norm_num) (lose i hi)
  have split := Finset.sum_sdiff (s₁ := T ∩ K) (s₂ := T) (f := fun k => starW p K k * delta G T k) inter_subset_left
  have sub: T \ (T ∩ K) = O := by ext k; simp [O]
  rw [sub] at split
  linarith
theorem one_star_weighted_witness {G: Finset (Finset α)} {p: α} {K U: Finset α}
    {F: Finset (Finset α)} (cover: ∀ A ∈ F, A ⊆ U) (uin: U ∈ F) (up: U.Nonempty)
    (unionClosed: ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (gdef: G = complementFamily F U)
    (star: Star G p K) (ord: ∀ i ∈ U, i ∉ K → {i} ∈ G) (small: K.card ≤ 3)
    {m: ℕ} (size: U.card-m=5) (c: Finset α → ℝ) (cn: ∀ B, 0 ≤ c B) :
    ∃ k ∈ U, 0 ≤ margin F m c k := by
  subst G
  have empty: ∅ ∈ complementFamily F U := mem_image.mpr ⟨U,uin,by simp⟩
  have closed := WeightedFranklHigh.complements_closed (U := U) unionClosed
  have pos (i: α): 0 < starW p K i := by unfold starW; split_ifs <;> norm_num
  obtain ⟨i,hi⟩ := up
  apply witness_of_raw cover c cn (starW p K) (fun k _ => (pos k).le) ⟨i,hi,pos i⟩
  intro B hB
  have ⟨bu,bc⟩ := mem_powersetCard.mp hB
  have t5: (U \ B).card = 5 := by rw [card_sdiff_of_subset bu,bc]; exact size
  have single: ∀ j ∈ U \ B, j ∉ K → {j} ∈ complementFamily F U := fun j hj => ord j (mem_sdiff.mp hj).1
  by_cases pt: p ∈ U \ B
  · exact (one_star_local star closed empty t5 pt single).1 ((card_le_card inter_subset_right).trans small)
  · exact one_star_absent star closed empty (le_of_eq t5) pt single
end WFrankl
namespace WFrankl.TraceCert
open Finset
abbrev f136: Finset ℕ := {7,11,13,15,19,21,23,25,27,29,31}
abbrev l8 (v: ℕ → ℤ) := (24)*wA v+(68)*wB v+(68)*wC v+(68)*wD v+(68)*wE v
set_option maxHeartbeats 6000000 in
theorem fourMissing7 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 7 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.l 6,d.u 31,d.m 3 30 2,d.m 5 30 4,d.m 9 26 8,d.m 10 29 8,d.m 11 28 8,d.m 13 26 8,d.m 14 21 4,d.m 14 27 10,d.m 14 29 12,d.m 15 23 7,d.m 17 26 16,d.m 17 30 16,d.m 18 29 16,d.m 19 28 16,d.m 21 26 16,d.m 22 25 16,d.m 22 27 18,d.m 22 29 20,d.m 26 29 24,d.m 27 28 24,vP z 28,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing11 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 11 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.l 10,d.l 16,d.u 31,d.m 3 22 2,d.m 3 30 2,d.m 7 28 4,d.m 9 26 8,d.m 9 28 8,d.m 9 30 8,d.m 13 22 4,d.m 14 21 4,d.m 14 23 6,d.m 14 29 12,d.m 15 27 11,d.m 17 22 16,d.m 19 28 16,d.m 22 25 16,d.m 22 29 20,d.m 23 24 16,d.m 23 26 18,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing13 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 13 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.l 12,d.u 31,d.m 3 30 2,d.m 5 30 4,d.m 7 26 2,d.m 9 26 8,d.m 9 30 8,d.m 10 23 2,d.m 11 22 2,d.m 14 21 4,d.m 14 23 6,d.m 14 27 10,d.m 15 29 13,d.m 17 22 16,d.m 19 28 16,d.m 21 26 16,d.m 22 25 16,d.m 22 27 18,d.m 23 26 18,d.m 23 27 19,d.m 23 28 20,d.m 27 28 24,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing15 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 15 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.u 31,d.m 3 30 2,d.m 5 30 4,d.m 7 26 2,d.m 9 26 8,d.m 9 30 8,d.m 11 22 2,d.m 11 28 8,d.m 13 22 4,d.m 13 26 8,d.m 14 21 4,d.m 14 23 6,d.m 14 27 10,d.m 14 29 12,d.m 18 29 16,d.m 19 28 16,d.m 19 29 17,d.m 22 27 18,d.m 23 24 16,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing19 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 19 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.l 16,d.l 18,d.u 31,d.m 3 14 2,d.m 3 30 2,d.m 6 29 4,d.m 7 28 4,d.m 9 28 8,d.m 10 29 8,d.m 11 28 8,d.m 13 22 4,d.m 14 21 4,d.m 14 25 8,d.m 14 29 12,d.m 15 22 6,d.m 15 26 10,d.m 15 28 12,d.m 17 22 16,d.m 17 28 16,d.m 17 30 16,d.m 22 29 20,d.m 23 27 19,d.m 26 29 24,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing21 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 21 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.l 20,d.u 31,d.m 3 14 2,d.m 5 30 4,d.m 7 26 2,d.m 9 14 8,d.m 9 26 8,d.m 11 28 8,d.m 13 26 8,d.m 14 19 2,d.m 14 25 8,d.m 14 27 10,d.m 15 18 2,d.m 15 22 6,d.m 15 24 8,d.m 15 26 10,d.m 15 28 12,d.m 17 26 16,d.m 17 30 16,d.m 19 28 16,d.m 22 27 18,d.m 23 29 21,d.m 27 28 24,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing23 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 23 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.u 31,d.m 3 14 2,d.m 3 30 2,d.m 5 30 4,d.m 7 28 4,d.m 10 29 8,d.m 11 28 8,d.m 13 27 9,d.m 14 21 4,d.m 14 25 8,d.m 14 27 10,d.m 14 29 12,d.m 15 18 2,d.m 15 22 6,d.m 15 25 9,d.m 15 26 10,d.m 15 28 12,d.m 17 26 16,d.m 17 30 16,d.m 19 28 16,d.m 22 25 16,d.m 22 27 18,d.m 22 29 20,d.m 27 28 24,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing25 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 25 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.l 16,d.l 24,d.u 31,d.m 3 30 2,d.m 7 26 2,d.m 7 28 4,d.m 9 14 8,d.m 9 30 8,d.m 11 22 2,d.m 13 22 4,d.m 14 19 2,d.m 14 21 4,d.m 14 23 6,d.m 15 22 6,d.m 15 23 7,d.m 15 26 10,d.m 15 28 12,d.m 17 22 16,d.m 17 30 16,d.m 19 28 16,d.m 23 26 18,d.m 23 28 20,d.m 27 29 25,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing27 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 27 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 16,d.u 31,d.m 3 30 2,d.m 7 26 2,d.m 7 28 4,d.m 7 29 5,d.m 9 30 8,d.m 10 29 8,d.m 11 22 2,d.m 13 22 4,d.m 13 23 5,d.m 14 21 4,d.m 14 25 8,d.m 14 29 12,d.m 15 22 6,d.m 15 23 7,d.m 15 26 10,d.m 17 22 16,d.m 17 30 16,d.m 19 28 16,d.m 22 25 16,d.m 22 29 20,d.m 23 26 18,d.m 23 29 21,d.m 26 29 24,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing29 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 29 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.u 31,d.m 5 30 4,d.m 7 26 2,d.m 7 27 3,d.m 9 14 8,d.m 9 26 8,d.m 9 30 8,d.m 10 23 2,d.m 11 22 2,d.m 11 28 8,d.m 13 22 4,d.m 14 21 4,d.m 14 23 6,d.m 14 25 8,d.m 14 27 10,d.m 15 18 2,d.m 15 23 7,d.m 15 28 12,d.m 17 30 16,d.m 19 28 16,d.m 22 27 18,d.m 23 27 19,d.m 23 28 20,d.m 27 28 24,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem fourMissing31 (v: ℕ → ℤ) (d: Marks v)
    (p: ∀ i ∈ f6, v i = 1)
    (z: ∀ i ∈ f9, v i = 0) (miss: v 31 = 0) :
    0 ≤ form v ![24,68,68,68,68] := by
  have bdC: 0 ≤ l8 v := by
    by_contra! h
    have bad := vB h
    simp only [l8,wA,wB,wC,wD,wE] at *
    linarith only [d.l 2,d.l 4,d.l 8,d.l 16,d.m 6 27 2,d.m 7 28 4,d.m 10 23 2,d.m 10 29 8,d.m 11 23 3,d.m 11 28 8,d.m 12 23 4,d.m 13 26 8,d.m 14 19 2,d.m 14 23 6,d.m 14 29 12,d.m 15 22 6,d.m 15 25 9,d.m 15 26 10,d.m 15 28 12,d.m 18 29 16,d.m 21 27 17,d.m 22 27 18,d.m 23 28 20,d.m 26 29 24,vP z 30,vP p 0,vP p 1,vP p 3,vP p 5,vP p 9,vP p 17,miss,bad]
  rw [formW]
  simp only [l8] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
theorem four_chart (F: Finset (Finset (Fin 5))) (h: Chart F (oneMask 4)) :
    0 ≤ form (mark F) (oneW 4) ∨ ∀ A: Finset (Fin 5), (0: Fin 5) ∈ A → A ∈ F := by
  let v := mark F
  have d := closedMarks_of_family F h.closed
  have p := h.forced f6 (by decide)
  have z := h.banned f9 (by decide)
  by_cases all: ∀ a ∈ f136, v a = 1
  · right
    intro A pa
    have surj: ∀ C: Finset (Fin 5), ∃ i: Fin 32, cell i.val = C := by decide
    obtain ⟨i,rfl⟩ := surj A
    have cover: ∀ i: Fin 32, (0: Fin 5) ∈ cell i.val →
        i.val ∈ f6 ∨ i.val ∈ f136 := by decide
    have incl: mark F i.val = 1 := (cover i pa).elim (p _) (all _)
    by_contra miss
    simp [mark,miss] at incl
  · left
    push Not at all
    obtain ⟨a,choice,ne⟩ := all
    have zero: v a = 0 := by have lo := d.low a; have hi := d.high a; change mark F a ≠ 1 at ne; change mark F a = 0; omega
    rw [show oneW 4 = ![24,68,68,68,68] from by funext i; fin_cases i <;> rfl]
    simp only [mem_insert,mem_singleton] at choice
    rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fourMissing7 _ d p z zero
    · exact fourMissing11 _ d p z zero
    · exact fourMissing13 _ d p z zero
    · exact fourMissing15 _ d p z zero
    · exact fourMissing19 _ d p z zero
    · exact fourMissing21 _ d p z zero
    · exact fourMissing23 _ d p z zero
    · exact fourMissing25 _ d p z zero
    · exact fourMissing27 _ d p z zero
    · exact fourMissing29 _ d p z zero
    · exact fourMissing31 _ d p z zero
end WFrankl.TraceCert
namespace WFrankl
open Finset TraceCert
variable {α: Type*} [DecidableEq α]
theorem ordinary_count {G: Finset (Finset α)} {p: α} {K S: Finset α}
    (empty: ∅ ∈ G) (ps: p ∈ S) (pk: p ∉ K) (s4: S.card = 4)
    (ord: ∀ i ∈ S, i ∉ K → {i} ∈ G) :
    4 - (S ∩ K).card ≤ ((lower G S) \ S.powerset.filter (p ∈ ·)).card := by
  let O := (S \ K).erase p
  let H := lower G S
  let E := S.powerset.filter (p ∈ ·)
  let q (i: α): Finset α := {i}
  have miss: ∅ ∉ O.image q := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact (singleton_ne_empty i) e
  have sub: insert ∅ (O.image q) ⊆ H \ E := by
    intro C hc
    rcases mem_insert.mp hc with rfl | hi
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨empty,empty_subset _⟩,fun h => notMem_empty p (mem_filter.mp h).2⟩
    · obtain ⟨i,inO,rfl⟩ := mem_image.mp hi
      obtain ⟨ip,ike⟩ := mem_erase.mp inO
      obtain ⟨ins,nk⟩ := mem_sdiff.mp ike
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ord i ins nk,singleton_subset_iff.mpr ins⟩,
        fun h => ip ((mem_singleton.mp (mem_filter.mp h).2).symm)⟩
  have inj: Function.Injective q := fun a b eq => Finset.singleton_inj.mp eq
  have h := card_le_card sub
  rw [card_insert_of_notMem miss, card_image_of_injOn inj.injOn] at h
  have split := card_sdiff_add_card_inter S K
  have pm: p ∈ S \ K := mem_sdiff.mpr ⟨ps,pk⟩
  have os: O.card = (S \ K).card-1 := card_erase_of_mem pm
  have pos := card_pos.mpr (show (S \ K).Nonempty from ⟨p,pm⟩)
  change 4 - (S ∩ K).card ≤ (H \ E).card
  omega
theorem boolean_count {G: Finset (Finset α)} {p: α} {K S: Finset α}
    (ps: p ∈ S) (pk: p ∉ K) (full: ∀ J ⊆ K, insert p J ∈ G) :
    2 ^ (S ∩ K).card ≤ ((lower G S) ∩ S.powerset.filter (p ∈ ·)).card := by
  let P := (S ∩ K).powerset
  have inj: Set.InjOn (insert p) (↑P: Set (Finset α)) := by
    intro A a B b e
    have na: p ∉ A := fun h => pk (mem_inter.mp (mem_powerset.mp a h)).2
    have nb: p ∉ B := fun h => pk (mem_inter.mp (mem_powerset.mp b h)).2
    simpa [erase_insert na,erase_insert nb] using congrArg (fun C: Finset α => C.erase p) e
  have sub: P.image (insert p) ⊆ (lower G S) ∩ S.powerset.filter (p ∈ ·) := by
    intro C hc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    have as' := mem_powerset.mp ha
    have sub := insert_subset ps (as'.trans inter_subset_left)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨full A (as'.trans inter_subset_right),sub⟩,
      mem_filter.mpr ⟨mem_powerset.mpr sub,mem_insert_self _ _⟩⟩
  simpa only [card_image_of_injOn inj,P,card_powerset] using card_le_card sub
theorem four_boolean_shadow {G: Finset (Finset α)} {p: α} {K S: Finset α}
    (star: Star G p K) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G)
    (s4: S.card = 4) (k4: K.card = 4) (ord: ∀ i ∈ S, i ∉ K → {i} ∈ G)
    (full: ∀ J ⊆ K, insert p J ∈ G): 0 ≤ ∑ k ∈ K \ S, delta G (insert k S) k := by
  by_cases ps: p ∈ S
  · have main := star_shadow_bound star closed ps s4
    have ns := ordinary_count empty ps star.separate s4 ord
    have nb := boolean_count ps star.separate full
    let H := lower G S
    let E := S.powerset.filter (p ∈ ·)
    let n := (S ∩ K).card
    have nbound: n ≤ 3 := by
      have sub: S ∩ K ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_left, fun e => star.separate ((mem_inter.mp (e ▸ ps)).2)⟩
      have lt := card_lt_card sub
      dsimp [n]; omega
    have split := card_sdiff_add_card_inter K S
    rw [inter_comm K S, k4] at split
    have lcount: (K \ S).card = 4 - n := by dsimp [n]; omega
    have hsplit := card_sdiff_add_card_inter H E
    have ordinary: (4 - n: ℕ) ≤ (H \ E).card := ns
    have boolean: 2^n ≤ (H ∩ E).card := nb
    change ↑(K \ S).card * ((H.card: ℝ) - (H ∩ E).card) - (8 - (H ∩ E).card) ≤ _ at main
    rw [lcount] at main
    have re: ((H \ E).card: ℝ) + (H ∩ E).card = H.card := by exact_mod_cast hsplit
    have ro: ((4 - n: ℕ): ℝ) ≤ (H \ E).card := by exact_mod_cast ordinary
    have rb: ((2^n: ℕ): ℝ) ≤ (H ∩ E).card := by exact_mod_cast boolean
    interval_cases n <;> norm_num1 at main ro rb <;> linarith only [main,ro,rb,re]
  · apply Finset.sum_nonneg
    intro k hk
    have ⟨kk,ks⟩ := mem_sdiff.mp hk
    rw [delta_insert ks]
    have X: fiber G S k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨sub,ag⟩ := mem_filter.mp ha
      rcases mem_insert.mp (star.force k kk _ ag (mem_insert_self _ _)) with e | i
      · exact star.separate (e ▸ kk)
      · exact ps (mem_powerset.mp sub i)
    simp [X]
theorem four_local_alt {G: Finset (Finset α)} {p: α} {K: Finset α} (star: Star G p K)
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G) (k4: K.card = 4) :
    0 ≤ ∑ k ∈ insert p K, starW p K k * delta G (insert p K) k ∨
      ∀ J ⊆ K, insert p J ∈ G := by
  let T := insert p K
  have t5: T.card = 5 := by simp [T,star.separate,k4]
  obtain ⟨u,ut,up,sorted⟩ := order_star T K p t5 (mem_insert_self _ _) star.separate
  have cap: (T ∩ K).card = (4:Fin 5).val := by rw [inter_eq_right.mpr (subset_insert _ _),k4]; decide
  let F: Finset (Finset (Fin 5)) := univ.filter (fun A => A.map u ∈ G)
  have hc: Chart F (oneMask 4) := one_chart star closed empty u up 4 (by simpa only [← cap] using sorted) (by
    intro i miss
    have mem: u i ∈ T := ut ▸ mem_map_of_mem u (mem_univ i)
    have e := (mem_insert.mp mem).resolve_right miss
    simpa [e] using star.parent)
  rcases four_chart F hc with good | boolean
  · left
    have tr := to_labels (G := G) u ut (oneW 4) (starW p K) (by
      intro i
      by_cases iz: i = 0
      · subst i; simp [oneW,starW,up]
      · have ine: u i ≠ p := fun e => iz (u.injective (e.trans up.symm))
        have le: i.val ≤ (4:Fin 5).val := by have := i.isLt; omega
        have lk := (sorted i).mpr ⟨Fin.pos_iff_ne_zero.mpr iz, cap ▸ le⟩
        have num: i.val ≤ 4 := le
        simp [oneW,starW,iz,ine,num,lk])
    change 0 ≤ ∑ k ∈ T, _
    rw [← tr]
    exact_mod_cast good
  · right
    intro J jk
    let C := insert p J
    have sub: C ⊆ T := insert_subset_insert p jk
    let A := univ.filter (fun i: Fin 5 => u i ∈ C)
    have eq: A.map u = C := by
      ext i
      constructor
      · intro ii
        obtain ⟨j,hj,rfl⟩ := mem_map.mp ii
        exact (mem_filter.mp hj).2
      · intro ii
        have it: i ∈ univ.map u := ut ▸ sub ii
        obtain ⟨j,_,rfl⟩ := mem_map.mp it
        exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ii⟩,rfl⟩
    have pc: (0: Fin 5) ∈ A := mem_filter.mpr ⟨mem_univ _,up ▸ mem_insert_self _ _⟩
    change C ∈ G
    rw [← eq]
    exact (mem_filter.mp (boolean A pc)).2
theorem four_leaf_witness {G: Finset (Finset α)} {p: α} {K U: Finset α}
    {F: Finset (Finset α)} (cover: ∀ A ∈ F, A ⊆ U) (uin: U ∈ F) (up: U.Nonempty)
    (unionClosed: ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (gdef: G = complementFamily F U)
    (star: Star G p K) (ku: K ⊆ U) (ord: ∀ i ∈ U, i ∉ K → {i} ∈ G) (k4: K.card = 4)
    {m: ℕ} (size: U.card-m=5) (x: α → ℝ) (xn: ∀ i, 0 ≤ x i) :
    ∃ k ∈ U, 0 ≤ margin F m (monomial x) k := by
  subst G
  have empty: ∅ ∈ complementFamily F U := mem_image.mpr ⟨U,uin,by simp⟩
  have closed := WeightedFranklHigh.complements_closed (U := U) unionClosed
  rcases four_local_alt star closed empty k4 with base | full
  · have pos (i: α): 0 < starW p K i := by unfold starW; split_ifs <;> norm_num
    obtain ⟨i,hi⟩ := up
    apply witness_of_raw cover (monomial x) (fun B => prod_nonneg fun j _ => xn j) (starW p K)
      (fun j _ => (pos j).le) ⟨i,hi,pos i⟩
    intro B hB
    let T := U \ B
    have ⟨bu,bc⟩ := mem_powersetCard.mp hB
    have t5: T.card = 5 := by dsimp [T]; rw [card_sdiff_of_subset bu,bc]; exact size
    have si: ∀ i ∈ T, i ∉ K → {i} ∈ complementFamily F U := fun i hi => ord i (mem_sdiff.mp hi).1
    by_cases pt: p ∈ T
    · by_cases few: (T ∩ K).card ≤ 3
      · exact (one_star_local star closed empty t5 pt si).1 few
      · have tk: T ∩ K = K := eq_of_subset_of_card_le inter_subset_right (by omega)
        have kt: K ⊆ T := fun i ik => (mem_inter.mp (tk ▸ ik)).1
        have eq: insert p K = T := eq_of_subset_of_card_le (insert_subset pt kt) (by simp [star.separate,k4,t5])
        change 0 ≤ ∑ j ∈ T, starW p K j * delta _ T j
        rwa [← eq]
    · exact one_star_absent star closed empty (le_of_eq t5) pt si
  · apply nonnegative_of_positive F U m _ x xn
    intro y yp
    let b (i: α): ℝ := if i ∈ K then 1 else 0
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < K.card by omega)
    apply witness_of_exterior cover y b (fun i => (yp i).le) (fun i _ => by dsimp [b]; split_ifs <;> norm_num)
      ⟨k,ku hk,by simpa [b,hk] using yp k⟩
    intro D hD
    have ⟨du,dc⟩ := mem_powersetCard.mp hD
    have s4: (U \ D).card = 4 := by rw [card_sdiff_of_subset du,dc]; omega
    have bd := four_boolean_shadow star closed empty s4 k4 (fun i hi => ord i (mem_sdiff.mp hi).1) full
    have eq: D.filter (· ∈ K) = K \ (U \ D) := by
      ext i
      simp only [mem_sdiff,mem_filter]
      exact ⟨fun ⟨id,ik⟩ => ⟨ik,fun h => h.2 id⟩,
        fun ⟨ik,h⟩ => ⟨by by_contra miss; exact h ⟨ku ik,miss⟩,ik⟩⟩
    simpa only [b,ite_mul,one_mul,zero_mul,← Finset.sum_filter,eq] using bd
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
def elementary (z: α → ℝ) (U: Finset α) (r: ℕ): ℝ :=
  ∑ A ∈ U.powersetCard r, monomial z A
theorem elementary_nonneg {z: α → ℝ} (zn: ∀ i, 0 ≤ z i) (U: Finset α) (r: ℕ) :
    0 ≤ elementary z U r :=
  sum_nonneg fun A _ => prod_nonneg fun i _ => zn i
@[simp] theorem elementary_zero (z: α → ℝ) (U: Finset α): elementary z U 0 = 1 := by
  simp [elementary,monomial]
theorem partition_layer (K O: Finset α) (dis: Disjoint K O) (z: α → ℝ) (q: ℕ) (g: ℕ → ℝ) :
    (∑ A ∈ (K ∪ O).powersetCard q, monomial z A * g (A ∩ K).card) =
      ∑ i ∈ range (q+1), g i * elementary z K i * elementary z O (q-i) := by
  classical
  let X := (K ∪ O).powersetCard q
  let v (A: Finset α) := monomial z A * g (A ∩ K).card
  have split (A: Finset α) (h: A ⊆ K ∪ O): (A ∩ K) ∪ (A ∩ O) = A := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun h => h.elim And.left And.left, fun hx => (mem_union.mp (h hx)).elim (fun k => Or.inl ⟨hx,k⟩) (fun o => Or.inr ⟨hx,o⟩)⟩
  have inter {A B: Finset α} (ak: A ⊆ K) (bo: B ⊆ O): (A ∪ B) ∩ K = A ∧ (A ∪ B) ∩ O = B := by
    constructor <;> ext x <;> simp only [mem_union,mem_inter]
    · exact ⟨fun ⟨h,hk⟩ => h.elim id (fun b => (Finset.disjoint_left.mp dis hk (bo b)).elim),fun a => ⟨Or.inl a,ak a⟩⟩
    · exact ⟨fun ⟨h,ho⟩ => h.elim (fun a => (Finset.disjoint_left.mp dis (ak a) ho).elim) id,fun b => ⟨Or.inr b,bo b⟩⟩
  have send: ∀ A ∈ X, (A ∩ K).card ∈ range (q+1) := by
    intro A ha
    have le := card_le_card (inter_subset_left: A ∩ K ⊆ A)
    have eq := (mem_powersetCard.mp ha).2
    exact mem_range.mpr (by omega)
  change (∑ A ∈ X, v A) = _
  rw [← sum_fiberwise_of_maps_to send v]
  apply Finset.sum_congr rfl
  intro i hi
  have iq := mem_range.mp hi
  let L := X.filter (fun A => (A ∩ K).card = i)
  let R := K.powersetCard i ×ˢ O.powersetCard (q-i)
  have bij: (∑ A ∈ L, v A) = ∑ b ∈ R, v (b.1 ∪ b.2) := by
    refine Finset.sum_bij' (fun A _ => (A ∩ K,A ∩ O)) (fun b _ => b.1 ∪ b.2) ?_ ?_ ?_ ?_ ?_
    · intro A ha
      obtain ⟨ax,ai⟩ := mem_filter.mp ha
      obtain ⟨au,ac⟩ := mem_powersetCard.mp ax
      have ds: Disjoint (A ∩ K) (A ∩ O) := dis.mono inter_subset_right inter_subset_right
      have cc := Finset.card_union_of_disjoint ds
      rw [split A au,ac,ai] at cc
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,ai⟩,mem_powersetCard.mpr ⟨inter_subset_right,by change (A ∩ O).card = q-i; omega⟩⟩
    · intro b hb
      obtain ⟨al,br⟩ := mem_product.mp hb
      have ⟨ak,ac⟩ := mem_powersetCard.mp al
      have ⟨bo,bc⟩ := mem_powersetCard.mp br
      have ds := dis.mono ak bo
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.union_subset_union ak bo, by rw [card_union_of_disjoint ds,ac,bc]; omega⟩,
        (congrArg Finset.card (inter ak bo).1).trans ac⟩
    · intro A ha; exact split A (mem_powersetCard.mp (mem_filter.mp ha).1).1
    · intro b hb
      obtain ⟨a,t⟩ := mem_product.mp hb
      exact Prod.ext (inter (mem_powersetCard.mp a).1 (mem_powersetCard.mp t).1).1
        (inter (mem_powersetCard.mp a).1 (mem_powersetCard.mp t).1).2
    · intro A ha; rw [split A (mem_powersetCard.mp (mem_filter.mp ha).1).1]
  change (∑ A ∈ L, v A) = _
  rw [bij]
  calc
    _ = ∑ b ∈ R, g i * monomial z b.1 * monomial z b.2 := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨a,t⟩ := mem_product.mp hb
      have ⟨ak,ac⟩ := mem_powersetCard.mp a
      have bo := (mem_powersetCard.mp t).1
      simp only [v,(inter ak bo).1,ac,monomial,prod_union (dis.mono ak bo)]
      ring
    _ = _ := by
      simp only [R,Finset.sum_product,elementary,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
theorem elementary_one_two {z: α → ℝ} (zn: ∀ i, 0 ≤ z i) (O: Finset α) :
    3 * elementary z O 3 ≤ elementary z O 1 * elementary z O 2 := by
  have single: elementary z O 1 = ∑ i ∈ O, z i := by
    unfold elementary
    rw [Finset.powersetCard_one]
    rw [Finset.sum_map]
    simp [monomial]
  have add (i: α) (hi: i ∈ O): (∑ A ∈ (O.powersetCard 3).filter (i ∈ ·), monomial z A) ≤ z i * elementary z O 2 := by
    have eq: (∑ A ∈ (O.powersetCard 2).filter (i ∉ ·), monomial z (insert i A)) = ∑ A ∈ (O.powersetCard 3).filter (i ∈ ·), monomial z A :=
      raise_degree O 2 i hi (monomial z)
    rw [← eq, elementary, Finset.mul_sum]
    calc
      _ = ∑ A ∈ (O.powersetCard 2).filter (i ∉ ·), z i * monomial z A := by
        apply Finset.sum_congr rfl
        intro A ha
        simp [monomial,(mem_filter.mp ha).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun A _ _ => mul_nonneg (zn i) (prod_nonneg fun j _ => zn j))
  have total := Finset.sum_le_sum add
  rw [← Finset.sum_mul,← single] at total
  apply le_trans _ total
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, elementary, Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro A hA
  have f: O.filter (· ∈ A) = A := by
    ext i
    exact mem_filter.trans ⟨And.right,fun ha => ⟨(mem_powersetCard.mp hA).1 ha,ha⟩⟩
  rw [← Finset.sum_filter,f,Finset.sum_const,nsmul_eq_mul,(mem_powersetCard.mp hA).2]
  norm_num
theorem two_averages (E V: ℕ → ℝ) (en: ∀ i, 0 ≤ E i) (vn: ∀ i, 0 ≤ V i)
    (triple: 3 * V 3 ≤ V 1 * V 2) :
    0 ≤ 13*V 3 + 6*E 1*V 2 + E 2*V 1 - 2*E 3 ∨
      0 ≤ -3*E 1*V 3 + 2*E 3*V 1 + 4*E 4 := by
  by_cases first: 0 ≤ 13*V 3 + 6*E 1*V 2 + E 2*V 1 - 2*E 3
  · exact Or.inl first
  · right
    have ee: 2*E 1*V 2 ≤ E 3 := by
      have a := mul_nonneg (en 2) (vn 1)
      have b := mul_nonneg (en 1) (vn 2)
      linarith [vn 3]
    have a := mul_le_mul_of_nonneg_right ee (vn 1)
    have b := mul_le_mul_of_nonneg_left triple (en 1)
    nlinarith [en 4, mul_nonneg (en 3) (vn 1)]
theorem complement_layer (U: Finset α) (m q: ℕ) (mq: m + q = U.card)
    (x: α → ℝ) (xp: ∀ i, 0 < x i) (f: Finset α → ℝ) :
    (∑ B ∈ U.powersetCard m, monomial x B * f (U \ B)) =
      monomial x U * ∑ T ∈ U.powersetCard q, monomial (fun i => (x i)⁻¹) T * f T := by
  have inv {A: Finset α} (h: A ⊆ U): U \ (U \ A) = A := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun ⟨iu,nn⟩ => by by_contra n; exact nn ⟨iu,n⟩, fun ai => ⟨h ai,fun a => a.2 ai⟩⟩
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun B _ => U \ B) (fun T _ => U \ T) ?_ ?_ ?_ ?_ ?_
  · intro B hb
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hb
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,card]; omega⟩
  · intro T ht
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,card]; omega⟩
  · intro B hb; exact inv (mem_powersetCard.mp hb).1
  · intro T ht; exact inv (mem_powersetCard.mp ht).1
  · intro B hb
    have e: monomial x (U \ B) * monomial x B = monomial x U := prod_sdiff (mem_powersetCard.mp hb).1
    have nz: monomial x (U \ B) ≠ 0 := (Finset.prod_pos fun i _ => xp i).ne'
    have rev: monomial (fun i => (x i)⁻¹) (U \ B) = (monomial x (U \ B))⁻¹ := by simp [monomial]
    rw [rev,← e]
    field_simp
theorem parent_layer_lower (p: α) (K O: Finset α) (dis: Disjoint K O) (sep: p ∉ K ∪ O)
    (q: ℕ) (z: α → ℝ) (zn: ∀ i, 0 ≤ z i) (g: ℕ → ℝ) (f: Finset α → ℝ)
    (absent: ∀ A ∈ (K ∪ O).powersetCard (q+1), 0 ≤ f A)
    (contains: ∀ A ∈ (K ∪ O).powersetCard q, g (A ∩ K).card ≤ f (insert p A)) :
    z p * (∑ i ∈ range (q+1), g i * elementary z K i * elementary z O (q-i)) ≤
      ∑ A ∈ (insert p (K ∪ O)).powersetCard (q+1), monomial z A * f A := by
  let V := K ∪ O
  let W := V.powersetCard q
  let L := V.powersetCard (q+1)
  have miss {A: Finset α} (ha: A ∈ W): p ∉ A := fun h => sep ((mem_powersetCard.mp ha).1 h)
  have inj: Set.InjOn (insert p) (↑W: Set (Finset α)) := by
    intro A a B b ex
    simpa [erase_insert (miss a),erase_insert (miss b)] using congrArg (fun C: Finset α => C.erase p) ex
  have dj: Disjoint L (W.image (insert p)) := by
    apply Finset.disjoint_left.mpr
    intro A ha him
    obtain ⟨B,_,rfl⟩ := mem_image.mp him
    exact sep ((mem_powersetCard.mp ha).1 (mem_insert_self _ _))
  rw [Finset.powersetCard_succ_insert sep,Finset.sum_union dj,Finset.sum_image inj, ← partition_layer K O dis,Finset.mul_sum]
  have zero: 0 ≤ ∑ A ∈ L, monomial z A * f A := Finset.sum_nonneg fun A ha =>
    mul_nonneg (prod_nonneg fun i _ => zn i) (absent A ha)
  apply le_add_of_nonneg_of_le zero
  apply Finset.sum_le_sum
  intro A ha
  change z p * (monomial z A * g (A ∩ K).card) ≤ monomial z (insert p A) * f (insert p A)
  have incl := contains A ha
  have h := mul_le_mul_of_nonneg_left incl (mul_nonneg (zn p) (show 0 ≤ monomial z A from prod_nonneg fun i _ => zn i))
  simpa [monomial,prod_insert (miss ha),mul_assoc] using h
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
def weightFour (n: ℕ): ℝ := if n=0 then 13 else if n=1 then 6 else if n=2 then 1 else -2
def weightFive (n: ℕ): ℝ := if n=1 then -3 else if n=3 then 2 else if n=4 then 4 else 0
theorem medium_shadow {G: Finset (Finset α)} {p: α} {K S: Finset α}
    (star: Star G p K) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (empty: ∅ ∈ G)
    (ps: p ∈ S) (s4: S.card = 4) (many: 5 ≤ K.card) (ord: ∀ i ∈ S, i ∉ K → {i} ∈ G) :
    weightFour (S ∩ K).card ≤ ∑ k ∈ K \ S, delta G (insert k S) k := by
  let H := lower G S
  let E := S.powerset.filter (p ∈ ·)
  let n := (S ∩ K).card
  have nbound: n ≤ 3 := by
    have sub: S ∩ K ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_left, fun e => star.separate ((mem_inter.mp (e ▸ ps)).2)⟩
    have lt := card_lt_card sub
    dsimp [n]; omega
  have par := (star_forced_counts star empty ps).1
  rw [inter_comm K S] at par
  have rb: ((n+1: ℕ): ℝ) ≤ (H ∩ E).card := by exact_mod_cast par
  have ordinary := ordinary_count empty ps star.separate s4 ord
  have split := card_sdiff_add_card_inter H E
  have oh: ((4-n: ℕ): ℝ) ≤ (H.card: ℝ) - (H ∩ E).card := by
    exact_mod_cast (show ((4-n: ℕ): ℤ) ≤ (H.card: ℤ) - (H ∩ E).card by
      change 4 - n ≤ (H \ E).card at ordinary; omega)
  have ex := card_sdiff_add_card_inter K S
  rw [inter_comm K S] at ex
  have lc: ((5 - n: ℕ): ℝ) ≤ (K \ S).card := by exact_mod_cast (show 5-n ≤ (K \ S).card by dsimp [n]; omega)
  have mult := mul_le_mul lc oh (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have main := star_shadow_bound star closed ps s4
  change ↑(K \ S).card * ((H.card: ℝ) - (H ∩ E).card) - (8 - (H ∩ E).card) ≤ _ at main
  change weightFour n ≤ _
  interval_cases n
  · change 13 ≤ _
    norm_num1 at mult rb
    linarith only [mult,rb,main]
  · change 6 ≤ _
    norm_num1 at mult rb
    linarith only [mult,rb,main]
  · change 1 ≤ _
    norm_num1 at mult rb
    linarith only [mult,rb,main]
  · change -2 ≤ _
    norm_num1 at mult rb
    linarith only [mult,rb,main]
lemma no_parent {G: Finset (Finset α)} {p: α} {K T: Finset α}
    (star: Star G p K) (miss: p ∉ T) {k: α} (kk: k ∈ K): 0 ≤ delta G T k := by
  apply Finset.sum_nonneg
  intro C hc
  have ⟨cg,ct⟩ := mem_filter.mp hc
  have nk: k ∉ C := fun h => miss (ct (star.force k kk C cg h))
  simp [nk]
theorem medium_witness {G: Finset (Finset α)} {p: α} {K U: Finset α} {F: Finset (Finset α)}
    (cover: ∀ A ∈ F, A ⊆ U) (uin: U ∈ F) (closedF: ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (gdef: G = complementFamily F U) (star: Star G p K) (pu: p ∈ U) (ku: K ⊆ U)
    (ord: ∀ i ∈ U, i ∉ K → {i} ∈ G) (many: 5 ≤ K.card)
    {m: ℕ} (size: U.card-m=5) (x: α → ℝ) (xn: ∀ i, 0 ≤ x i) :
    ∃ k ∈ U, 0 ≤ margin F m (monomial x) k := by
  subst G
  let G := complementFamily F U
  have empty: ∅ ∈ G := mem_image.mpr ⟨U,uin,by simp⟩
  have closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G := WeightedFranklHigh.complements_closed closedF
  let O := U \ insert p K
  have dis: Disjoint K O := Finset.disjoint_left.mpr fun i ik io => (mem_sdiff.mp io).2 (mem_insert_of_mem ik)
  have sep: p ∉ K ∪ O := fun h => (mem_union.mp h).elim star.separate (fun io => (mem_sdiff.mp io).2 (mem_insert_self _ _))
  have split: insert p (K ∪ O) = U := by
    ext i
    simp only [O,mem_insert,mem_union,mem_sdiff]
    constructor
    · rintro (rfl | h | ⟨h,_⟩); exact pu; exact ku h; exact h
    · intro hi
      by_cases ip: i = p; exact Or.inl ip
      by_cases ik: i ∈ K; exact Or.inr (Or.inl ik)
      exact Or.inr (Or.inr ⟨hi,fun h => h.elim ip ik⟩)
  have ins (A: Finset α): insert p A ∩ K = A ∩ K := by ext i; simp only [mem_inter,mem_insert]; grind [star.separate]
  let R (A: Finset α) := ∑ k ∈ A ∩ K, delta G A k
  let N (S: Finset α) := ∑ k ∈ K \ S, delta G (insert k S) k
  apply nonnegative_of_positive F U m _ x xn
  intro y yp
  let z (i: α) := (y i)⁻¹
  have zn (i: α): 0 ≤ z i := inv_nonneg.mpr (yp i).le
  have rp: z p > 0 := inv_pos.mpr (yp p)
  let E := elementary z K
  let V := elementary z O
  let b (i: α): ℝ := if i ∈ K then 1 else 0
  have five := parent_layer_lower p K O dis sep 4 z zn weightFive R (by
    intro A ha
    have miss: p ∉ A := fun h => sep ((mem_powersetCard.mp ha).1 h)
    exact sum_nonneg fun k hk => no_parent star miss (mem_inter.mp hk).2) (by
    intro A ha
    let T := insert p A
    have ⟨av,ac⟩ := mem_powersetCard.mp ha
    have miss: p ∉ A := fun h => sep (av h)
    have t5: T.card = 5 := by simp [T,miss,ac]
    have tu: T ⊆ U := split ▸ insert_subset_insert p av
    have nbound: (A ∩ K).card ≤ 4 := (card_le_card inter_subset_left).trans_eq ac
    let r: Fin 5 := ⟨(A ∩ K).card, by omega⟩
    by_cases zero: (A ∩ K).card=0
    · have eq := card_eq_zero.mp zero
      simp [weightFive,R,ins,eq]
    · have pos: 0 < r.val := by dsimp [r]; omega
      have hh := (one_star_local star closed empty t5 (mem_insert_self _ _) (fun i hi => ord i (tu hi))).2 r (by exact congrArg Finset.card (ins A)) pos
      have coef: ∀ a: Fin 5, (rawLimit a: ℝ) = weightFive a.val := by intro a; fin_cases a <;> norm_num [rawLimit,weightFive] <;> rfl
      rw [coef] at hh
      exact hh)
  have four := parent_layer_lower p K O dis sep 3 z zn weightFour N (by
    intro A ha
    have miss: p ∉ A := fun h => sep ((mem_powersetCard.mp ha).1 h)
    apply Finset.sum_nonneg
    intro k hk
    have kk := (mem_sdiff.mp hk).1
    exact no_parent star (fun h => (mem_insert.mp h).elim (fun e => star.separate (e ▸ kk)) miss) kk) (by
    intro A ha
    have ⟨av,ac⟩ := mem_powersetCard.mp ha
    have miss: p ∉ A := fun h => sep (av h)
    have tu: insert p A ⊆ U := split ▸ insert_subset_insert p av
    have s4: (insert p A).card = 4 := by simp [miss,ac]
    have bnd := medium_shadow star closed empty (mem_insert_self p A) s4 many (fun i hi => ord i (tu hi))
    rwa [ins] at bnd)
  rw [split] at four five
  have nlim: z p * (13*V 3 + 6*E 1*V 2 + E 2*V 1 - 2*E 3) ≤ ∑ A ∈ U.powersetCard 4, monomial z A * N A := by
    have eq: 13*V 3 + 6*E 1*V 2 + E 2*V 1 - 2*E 3 =
        ∑ i ∈ range (3+1), weightFour i * elementary z K i * elementary z O (3-i) := by
      simp [Finset.sum_range_succ,weightFour,E,V] <;> ring
    rw [eq]; exact four
  have rlim: z p * (-3*E 1*V 3 + 2*E 3*V 1 + 4*E 4) ≤ ∑ A ∈ U.powersetCard 5, monomial z A * R A := by
    have eq: -3*E 1*V 3 + 2*E 3*V 1 + 4*E 4 =
        ∑ i ∈ range (4+1), weightFive i * elementary z K i * elementary z O (4-i) := by
      simp [Finset.sum_range_succ,weightFive,E,V] <;> ring
    rw [eq]; exact five
  have tr := two_averages E V (elementary_nonneg zn K) (elementary_nonneg zn O) (elementary_one_two zn O)
  have puProd: 0 ≤ monomial y U := prod_nonneg fun i _ => (yp i).le
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < K.card by omega)
  rcases tr with h | h
  · apply witness_of_weighted_sum (w := fun i => b i * y i)
      (fun i _ => mul_nonneg (by dsimp [b]; split_ifs <;> norm_num) (yp i).le)
      ⟨k,ku hk,by simpa [b,hk] using yp k⟩
    rw [exterior_sum cover]
    have eq: ∀ D ∈ U.powersetCard (m+1),
        (∑ i ∈ D, b i * delta G (insert i (U \ D)) i) = N (U \ D) := by
      intro D hD
      have fil: D.filter (· ∈ K) = K \ (U \ D) := by
        ext i
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun ⟨id,ik⟩ => ⟨ik,fun hh => hh.2 id⟩,fun ⟨ik,hh⟩ => ⟨by by_contra miss; exact hh ⟨ku ik,miss⟩,ik⟩⟩
      simp only [b,ite_mul,one_mul,zero_mul,← Finset.sum_filter,fil,N]
    have e: (∑ D ∈ U.powersetCard (m+1), monomial y D * ∑ i ∈ D, b i * delta G (insert i (U \ D)) i) =
        ∑ D ∈ U.powersetCard (m+1), monomial y D * N (U \ D) := Finset.sum_congr rfl fun D hD => by rw [eq D hD]
    rw [e,complement_layer U (m+1) 4 (by omega) y yp N]
    exact mul_nonneg puProd ((mul_nonneg rp.le h).trans nlim)
  · apply witness_of_weighted_sum (w := b) (fun i _ => by dsimp [b]; split_ifs <;> norm_num)
      ⟨k,ku hk,by simp [b,hk]⟩
    rw [raw_sum cover]
    have e: (∑ B ∈ U.powersetCard m, monomial y B * ∑ i ∈ U \ B, b i * delta G (U \ B) i) =
        ∑ B ∈ U.powersetCard m, monomial y B * R (U \ B) := by
      apply Finset.sum_congr rfl
      intro B hB
      have eq: (U \ B).filter (· ∈ K) = (U \ B) ∩ K := by ext i; simp
      simp only [b,ite_mul,one_mul,zero_mul,← Finset.sum_filter,eq,R]
    rw [e,complement_layer U m 5 (by omega) y yp R]
    exact mul_nonneg puProd ((mul_nonneg rp.le h).trans rlim)
end WFrankl
namespace WFrankl.TraceCert
open Finset
abbrev f89: Finset ℕ := {0}
abbrev f98: Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31}
abbrev f38: Finset ℕ := {0,16}
abbrev f34: Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31}
abbrev f8: Finset ℕ := {0,8,16}
abbrev f10: Finset ℕ := {1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28,29,30,31}
abbrev f62: Finset ℕ := {0,8,24}
abbrev f55: Finset ℕ := {1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31}
abbrev f68: Finset ℕ := {0,24}
abbrev f69: Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31}
abbrev f4: Finset ℕ := {0,4,8,16}
abbrev f3: Finset ℕ := {1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31}
abbrev f29: Finset ℕ := {0,4,8,20}
abbrev f21: Finset ℕ := {1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,26,27,29,30,31}
abbrev f59: Finset ℕ := {0,4,12,20}
abbrev f49: Finset ℕ := {1,2,3,5,6,7,8,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,26,27,29,30,31}
abbrev f64: Finset ℕ := {0,4,24}
abbrev f50: Finset ℕ := {1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,29,30,31}
abbrev f54: Finset ℕ := {0,28}
abbrev f51: Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31}
abbrev f2: Finset ℕ := {0,2,4,8,16}
abbrev f1: Finset ℕ := {1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31}
abbrev f13: Finset ℕ := {0,2,4,8,18}
abbrev f12: Finset ℕ := {1,3,5,7,9,11,13,15,16,17,19,20,21,23,24,25,27,28,29,31}
abbrev f36: Finset ℕ := {0,2,4,10,18}
abbrev f32: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31}
abbrev f39: Finset ℕ := {0,2,4,24}
abbrev f33: Finset ℕ := {1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,29,31}
abbrev f48: Finset ℕ := {0,2,6,10,18}
abbrev f47: Finset ℕ := {1,3,4,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31}
abbrev f56: Finset ℕ := {0,2,6,24}
abbrev f52: Finset ℕ := {1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,28,29,31}
abbrev f37: Finset ℕ := {0,2,28}
abbrev f41: Finset ℕ := {1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,31}
abbrev f31: Finset ℕ := {0,6,24}
abbrev f40: Finset ℕ := {1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31}
abbrev f7: Finset ℕ := {0,1,2,4,8,17}
abbrev f5: Finset ℕ := {16,18,20,22,24,26,28,30}
abbrev f14: Finset ℕ := {0,1,2,4,9,17}
abbrev f11: Finset ℕ := {8,10,12,14,16,18,20,22,24,26,28,30}
abbrev f26: Finset ℕ := {0,1,2,4,24}
abbrev f23: Finset ℕ := {8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23}
abbrev f16: Finset ℕ := {0,1,2,5,9,17}
abbrev f15: Finset ℕ := {4,6,8,10,12,14,16,18,20,22,24,26,28,30}
abbrev f58: Finset ℕ := {0,1,2,5,24}
abbrev f61: Finset ℕ := {4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,28,30}
abbrev f25: Finset ℕ := {0,1,2,28}
abbrev f24: Finset ℕ := {4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27}
abbrev f44: Finset ℕ := {0,1,3,5,24}
abbrev f35: Finset ℕ := {2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,28,30}
abbrev f43: Finset ℕ := {0,1,3,28}
abbrev f42: Finset ℕ := {2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,30}
abbrev f19: Finset ℕ := {0,1,6,24}
abbrev f30: Finset ℕ := {2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,27,28,29}
abbrev f17: Finset ℕ := {0,3,28}
abbrev f22: Finset ℕ := {1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30}
abbrev l99 (v: ℕ → ℤ) := (24)*wE v
abbrev l23 (v: ℕ → ℤ) := (36)*wE v
abbrev l100 (v: ℕ → ℤ) := (24)*wD v+(36)*wE v
abbrev l187 (v: ℕ → ℤ) := (36)*wD v+(24)*wE v
abbrev l158 (v: ℕ → ℤ) := (36)*wD v+(36)*wE v
abbrev l60 (v: ℕ → ℤ) := (24)*wD v+(68)*wE v
abbrev l75 (v: ℕ → ℤ) := (9)*wD v+(9)*wE v
abbrev l140 (v: ℕ → ℤ) := (24)*wC v+(36)*wD v+(36)*wE v
abbrev l111 (v: ℕ → ℤ) := (36)*wC v+(24)*wD v+(36)*wE v
abbrev l39 (v: ℕ → ℤ) := (36)*wC v+(36)*wD v+(24)*wE v
abbrev l87 (v: ℕ → ℤ) := (36)*wC v+(36)*wD v+(36)*wE v
abbrev l125 (v: ℕ → ℤ) := (24)*wC v+(36)*wD v+(68)*wE v
abbrev l176 (v: ℕ → ℤ) := (24)*wC v+(68)*wD v+(68)*wE v
abbrev l173 (v: ℕ → ℤ) := (24)*wC v+(9)*wD v+(9)*wE v
abbrev l116 (v: ℕ → ℤ) := (36)*wC v+(9)*wD v+(9)*wE v
abbrev l34 (v: ℕ → ℤ) := (4)*wC v+(4)*wD v+(4)*wE v
abbrev l127 (v: ℕ → ℤ) := (24)*wB v+(36)*wC v+(36)*wD v+(36)*wE v
abbrev l84 (v: ℕ → ℤ) := (36)*wB v+(24)*wC v+(36)*wD v+(36)*wE v
abbrev l137 (v: ℕ → ℤ) := (36)*wB v+(36)*wC v+(24)*wD v+(36)*wE v
abbrev l171 (v: ℕ → ℤ) := (36)*wB v+(36)*wC v+(36)*wD v+(24)*wE v
abbrev l166 (v: ℕ → ℤ) := (36)*wB v+(36)*wC v+(36)*wD v+(36)*wE v
abbrev l160 (v: ℕ → ℤ) := (24)*wB v+(36)*wC v+(36)*wD v+(68)*wE v
abbrev l150 (v: ℕ → ℤ) := (24)*wB v+(36)*wC v+(68)*wD v+(68)*wE v
abbrev l124 (v: ℕ → ℤ) := (24)*wB v+(36)*wC v+(9)*wD v+(9)*wE v
abbrev l41 (v: ℕ → ℤ) := (36)*wB v+(24)*wC v+(9)*wD v+(9)*wE v
abbrev l77 (v: ℕ → ℤ) := (36)*wB v+(36)*wC v+(9)*wD v+(9)*wE v
abbrev l88 (v: ℕ → ℤ) := (24)*wB v+(68)*wC v+(68)*wD v+(68)*wE v
abbrev l129 (v: ℕ → ℤ) := (24)*wB v+(68)*wC v+(9)*wD v+(9)*wE v
abbrev l61 (v: ℕ → ℤ) := (24)*wB v+(4)*wC v+(4)*wD v+(4)*wE v
abbrev l24 (v: ℕ → ℤ) := (36)*wB v+(4)*wC v+(4)*wD v+(4)*wE v
abbrev l136 (v: ℕ → ℤ) := (9)*wB v+(9)*wC v+(9)*wD v+(9)*wE v
abbrev l159 (v: ℕ → ℤ) := (36)*wA v+(24)*wB v+(36)*wC v+(36)*wD v+(36)*wE v
abbrev l32 (v: ℕ → ℤ) := (36)*wA v+(36)*wB v+(24)*wC v+(36)*wD v+(36)*wE v
abbrev l153 (v: ℕ → ℤ) := (36)*wA v+(36)*wB v+(36)*wC v+(24)*wD v+(36)*wE v
abbrev l144 (v: ℕ → ℤ) := (36)*wA v+(36)*wB v+(36)*wC v+(36)*wD v+(24)*wE v
abbrev l122 (v: ℕ → ℤ) := (36)*wA v+(36)*wB v+(36)*wC v+(36)*wD v+(36)*wE v
abbrev l154 (v: ℕ → ℤ) := (24)*wA v+(36)*wB v+(36)*wC v+(36)*wD v+(68)*wE v
abbrev l66 (v: ℕ → ℤ) := (24)*wA v+(36)*wB v+(36)*wC v+(68)*wD v+(68)*wE v
abbrev l78 (v: ℕ → ℤ) := (24)*wA v+(36)*wB v+(36)*wC v+(9)*wD v+(9)*wE v
abbrev l48 (v: ℕ → ℤ) := (36)*wA v+(24)*wB v+(36)*wC v+(9)*wD v+(9)*wE v
abbrev l40 (v: ℕ → ℤ) := (36)*wA v+(36)*wB v+(24)*wC v+(9)*wD v+(9)*wE v
abbrev l63 (v: ℕ → ℤ) := (36)*wA v+(36)*wB v+(36)*wC v+(9)*wD v+(9)*wE v
abbrev l82 (v: ℕ → ℤ) := (24)*wA v+(36)*wB v+(68)*wC v+(68)*wD v+(68)*wE v
abbrev l177 (v: ℕ → ℤ) := (24)*wA v+(36)*wB v+(68)*wC v+(9)*wD v+(9)*wE v
abbrev l112 (v: ℕ → ℤ) := (24)*wA v+(36)*wB v+(4)*wC v+(4)*wD v+(4)*wE v
abbrev l90 (v: ℕ → ℤ) := (36)*wA v+(24)*wB v+(4)*wC v+(4)*wD v+(4)*wE v
abbrev l42 (v: ℕ → ℤ) := (36)*wA v+(36)*wB v+(4)*wC v+(4)*wD v+(4)*wE v
abbrev l79 (v: ℕ → ℤ) := (24)*wA v+(68)*wB v+(68)*wC v+(9)*wD v+(9)*wE v
abbrev l179 (v: ℕ → ℤ) := (24)*wA v+(68)*wB v+(4)*wC v+(4)*wD v+(4)*wE v
abbrev l149 (v: ℕ → ℤ) := (24)*wA v+(9)*wB v+(9)*wC v+(9)*wD v+(9)*wE v
abbrev l74 (v: ℕ → ℤ) := (36)*wA v+(9)*wB v+(9)*wC v+(9)*wD v+(9)*wE v
abbrev l68 (v: ℕ → ℤ) := (9)*wA v+(9)*wB v+(4)*wC v+(4)*wD v+(4)*wE v
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl0: CP f89 f98 (0) ![0,0,0,0,0] := by
  intro v d _present _absent
  have bdC: (0: ℤ) ≤ 0 := le_rfl
  rw [formW]
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl1: CP f38 f34 (0) ![0,0,0,0,24] := by
  intro v d p z
  have bdC: 0 ≤ l99 v := by
    by_contra! h
    have bad := vB h
    simp only [l99,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l99] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl2: CP f38 f34 (0) ![0,0,0,0,36] := by
  intro v d p z
  have bdC: 0 ≤ l23 v := by
    by_contra! h
    have bad := vB h
    simp only [l23,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l23] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl3: CP f8 f10 (0) ![0,0,0,24,36] := by
  intro v d p z
  have bdC: 0 ≤ l100 v := by
    by_contra! h
    have bad := vB h
    simp only [l100,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 24,d.m 8 16 0,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 8,bad]
  rw [formW]
  simp only [l100] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl4: CP f8 f10 (0) ![0,0,0,36,24] := by
  intro v d p z
  have bdC: 0 ≤ l187 v := by
    by_contra! h
    have bad := vB h
    simp only [l187,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 24,d.m 8 16 0,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 16,bad]
  rw [formW]
  simp only [l187] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl5: CP f8 f10 (0) ![0,0,0,36,36] := by
  intro v d p z
  have bdC: 0 ≤ l158 v := by
    by_contra! h
    have bad := vB h
    simp only [l158,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.u 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l158] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl6: CP f62 f55 (0) ![0,0,0,24,68] := by
  intro v d p z
  have bdC: 0 ≤ l60 v := by
    by_contra! h
    have bad := vB h
    simp only [l60,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 18 24 16,d.m 20 24 16,d.m 21 24 16,z 16,z 17,z 19,z 20,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 8,bad]
  rw [formW]
  simp only [l60] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl7: CP f68 f69 (0) ![0,0,0,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l75 v := by
    by_contra! h
    have bad := vB h
    simp only [l75,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.u 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l75] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl8: CP f4 f3 (0) ![0,0,24,36,36] := by
  intro v d p z
  have bdC: 0 ≤ l140 v := by
    by_contra! h
    have bad := vB h
    simp only [l140,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,bad]
  rw [formW]
  simp only [l140] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl9: CP f4 f3 (0) ![0,0,36,24,36] := by
  intro v d p z
  have bdC: 0 ≤ l111 v := by
    by_contra! h
    have bad := vB h
    simp only [l111,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 8,bad]
  rw [formW]
  simp only [l111] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl10: CP f4 f3 (0) ![0,0,36,36,24] := by
  intro v d p z
  have bdC: 0 ≤ l39 v := by
    by_contra! h
    have bad := vB h
    simp only [l39,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 16,bad]
  rw [formW]
  simp only [l39] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl11: CP f4 f3 (0) ![0,0,36,36,36] := by
  intro v d p z
  have bdC: 0 ≤ l87 v := by
    by_contra! h
    have bad := vB h
    simp only [l87,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l87] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl12: CP f29 f21 (0) ![0,0,24,36,68] := by
  intro v d p z
  have bdC: 0 ≤ l125 v := by
    by_contra! h
    have bad := vB h
    simp only [l125,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 13,d.l 14,d.l 15,d.m 8 20 0,d.m 15 28 12,d.m 17 28 16,d.m 18 28 16,d.m 19 28 16,d.m 26 28 24,d.m 27 28 24,z 16,z 21,z 22,z 23,z 24,z 25,z 26,z 29,z 30,z 31,p 0,p 4,p 8,bad]
  rw [formW]
  simp only [l125] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl13: CP f59 f49 (0) ![0,0,24,68,68] := by
  intro v d p z
  have bdC: 0 ≤ l176 v := by
    by_contra! h
    have bad := vB h
    simp only [l176,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.m 12 27 8,d.m 20 25 16,d.m 25 28 24,d.m 27 28 24,z 13,z 14,z 15,z 21,z 22,z 23,z 24,z 25,z 26,z 29,z 30,z 31,p 0,p 4,bad]
  rw [formW]
  simp only [l176] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl14: CP f64 f50 (0) ![0,0,24,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l173 v := by
    by_contra! h
    have bad := vB h
    simp only [l173,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.u 4,d.l 8,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 17 28 16,d.m 21 28 20,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 29,z 30,z 31,p 0,p 24,bad]
  rw [formW]
  simp only [l173] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl15: CP f64 f50 (0) ![0,0,36,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l116 v := by
    by_contra! h
    have bad := vB h
    simp only [l116,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.u 4,d.l 8,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 17 28 16,d.m 21 28 20,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 29,z 30,z 31,p 0,p 24,bad]
  rw [formW]
  simp only [l116] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl16: CP f54 f51 (0) ![0,0,4,4,4] := by
  intro v d p z
  have bdC: 0 ≤ l34 v := by
    by_contra! h
    have bad := vB h
    simp only [l34,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.m 9 28 8,d.m 22 28 20,d.m 25 28 24,z 12,z 13,z 14,z 15,z 20,z 21,z 23,z 24,z 26,z 27,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l34] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl17: CP f2 f1 (0) ![0,24,36,36,36] := by
  intro v d p z
  have bdC: 0 ≤ l127 v := by
    by_contra! h
    have bad := vB h
    simp only [l127,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 17,d.l 19,d.u 28,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 12 24 8,d.m 14 20 4,d.m 14 22 6,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,z 13,z 15,z 21,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l127] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl18: CP f2 f1 (0) ![0,36,24,36,36] := by
  intro v d p z
  have bdC: 0 ≤ l84 v := by
    by_contra! h
    have bad := vB h
    simp only [l84,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 13,d.l 17,d.l 21,d.u 26,d.u 30,d.m 10 28 8,d.m 14 18 2,d.m 14 22 6,d.m 14 24 8,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,d.m 22 28 20,z 11,z 15,z 19,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l84] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl19: CP f2 f1 (0) ![0,36,36,24,36] := by
  intro v d p z
  have bdC: 0 ≤ l137 v := by
    by_contra! h
    have bad := vB h
    simp only [l137,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 11,d.l 13,d.l 17,d.l 25,d.u 30,d.m 6 18 2,d.m 12 22 4,d.m 14 22 6,d.m 14 26 10,d.m 14 28 12,d.m 18 20 16,d.m 22 26 18,d.m 22 28 20,d.m 26 28 24,z 7,z 15,z 19,z 21,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l137] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl20: CP f2 f1 (0) ![0,36,36,36,24] := by
  intro v d p z
  have bdC: 0 ≤ l171 v := by
    by_contra! h
    have bad := vB h
    simp only [l171,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.u 14,d.l 17,d.l 19,d.l 21,d.l 25,d.u 30,d.m 6 28 4,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 22 26 18,d.m 22 28 20,d.m 26 28 24,z 7,z 11,z 13,z 15,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l171] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl21: CP f2 f1 (0) ![0,36,36,36,36] := by
  intro v d p z
  have bdC: 0 ≤ l166 v := by
    by_contra! h
    have bad := vB h
    simp only [l166,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 17,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,z 15,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l166] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl22: CP f13 f12 (0) ![0,24,36,36,68] := by
  intro v d p z
  have bdC: 0 ≤ l160 v := by
    by_contra! h
    have bad := vB h
    simp only [l160,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 13,d.l 17,d.u 30,d.m 4 18 0,d.m 4 26 0,d.m 7 22 6,d.m 13 30 12,d.m 14 22 6,d.m 14 26 10,d.m 15 26 10,d.m 22 25 16,d.m 22 26 18,z 19,z 20,z 21,z 23,z 24,z 25,z 27,z 28,z 29,z 31,p 0,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l160] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl23: CP f36 f32 (0) ![0,24,36,68,68] := by
  intro v d p z
  have bdC: 0 ≤ l150 v := by
    by_contra! h
    have bad := vB h
    simp only [l150,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 8,d.l 9,d.l 11,d.l 16,d.l 17,d.l 19,d.u 26,d.u 30,d.m 7 30 6,d.m 12 26 8,d.m 13 30 12,d.m 14 22 6,d.m 20 26 16,d.m 21 30 20,z 15,z 23,z 24,z 25,z 27,z 28,z 29,z 31,p 0,p 2,p 4,p 10,p 18,bad]
  rw [formW]
  simp only [l150] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl24: CP f39 f33 (0) ![0,24,36,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l124 v := by
    by_contra! h
    have bad := vB h
    simp only [l124,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 8,d.l 9,d.l 10,d.l 11,d.l 17,d.l 19,d.l 25,d.m 4 24 0,d.m 6 24 0,d.m 6 28 4,d.m 12 26 8,d.m 13 24 8,d.m 13 30 12,d.m 17 30 16,d.m 19 30 18,z 7,z 12,z 14,z 15,z 20,z 21,z 22,z 23,z 27,z 29,z 31,p 0,p 2,p 24,bad]
  rw [formW]
  simp only [l124] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl25: CP f39 f33 (0) ![0,36,24,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l41 v := by
    by_contra! h
    have bad := vB h
    simp only [l41,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 8,d.l 9,d.l 13,d.l 17,d.l 21,d.l 25,d.m 4 26 0,d.m 6 24 0,d.m 6 26 2,d.m 10 24 8,d.m 13 30 12,d.m 14 28 12,d.m 17 30 16,d.m 21 30 20,z 7,z 11,z 14,z 15,z 18,z 19,z 22,z 23,z 27,z 29,z 31,p 0,p 4,p 24,bad]
  rw [formW]
  simp only [l41] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl26: CP f39 f33 (0) ![0,36,36,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l77 v := by
    by_contra! h
    have bad := vB h
    simp only [l77,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 8,d.l 9,d.l 17,d.l 25,d.m 6 24 0,d.m 6 26 2,d.m 6 28 4,d.m 9 30 8,d.m 17 30 16,z 7,z 14,z 15,z 22,z 23,z 27,z 29,z 31,p 0,p 24,bad]
  rw [formW]
  simp only [l77] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl27: CP f48 f47 (0) ![0,24,68,68,68] := by
  intro v d p z
  have bdC: 0 ≤ l88 v := by
    by_contra! h
    have bad := vB h
    simp only [l88,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 8,d.l 9,d.l 11,d.l 17,d.l 19,d.m 5 30 4,d.m 12 26 8,d.m 13 22 4,d.m 13 30 12,d.m 14 20 4,d.m 14 21 4,d.m 14 22 6,d.m 14 25 8,d.m 17 30 16,d.m 21 26 16,d.m 22 24 16,d.m 25 30 24,d.m 29 30 28,z 15,z 23,z 27,z 28,z 31,p 0,p 2,p 6,p 10,p 18,bad]
  rw [formW]
  simp only [l88] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl28: CP f56 f52 (0) ![0,24,68,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l129 v := by
    by_contra! h
    have bad := vB h
    simp only [l129,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 5 6 4,d.m 6 24 0,d.m 9 30 8,d.m 23 30 22,z 4,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 28,z 29,z 31,p 0,p 2,p 24,bad]
  rw [formW]
  simp only [l129] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl29: CP f37 f41 (0) ![0,24,4,4,4] := by
  intro v d p z
  have bdC: 0 ≤ l61 v := by
    by_contra! h
    have bad := vB h
    simp only [l61,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 4,d.l 5,d.l 8,d.l 9,d.l 12,d.l 13,d.l 16,d.l 17,d.l 20,d.l 21,d.l 24,d.l 25,d.l 29,d.m 2 28 0,d.m 7 30 6,d.m 21 30 20,z 3,z 6,z 10,z 11,z 14,z 15,z 18,z 19,z 22,z 23,z 26,z 27,z 31,p 0,p 28,bad]
  rw [formW]
  simp only [l61] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl30: CP f37 f41 (0) ![0,36,4,4,4] := by
  intro v d p z
  have bdC: 0 ≤ l24 v := by
    by_contra! h
    have bad := vB h
    simp only [l24,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 4,d.l 5,d.l 8,d.l 9,d.l 12,d.l 13,d.l 16,d.l 17,d.l 20,d.l 21,d.l 24,d.l 25,d.l 29,d.m 2 28 0,d.m 7 30 6,d.m 21 30 20,z 3,z 6,z 10,z 11,z 14,z 15,z 18,z 19,z 22,z 23,z 26,z 27,z 31,p 0,p 28,bad]
  rw [formW]
  simp only [l24] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl31: CP f31 f40 (0) ![0,9,9,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l136 v := by
    by_contra! h
    have bad := vB h
    simp only [l136,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 9,d.l 16,d.l 17,d.m 9 30 8,d.m 29 30 28,z 14,z 15,z 22,z 23,z 26,z 27,z 28,z 31,p 0,bad]
  rw [formW]
  simp only [l136] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl32: CP f0 fsEmpty (0) ![24,36,36,36,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l22 v := by
    by_contra! h
    have bad := vB h
    simp only [l22,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 1 30 0,d.m 7 29 5,d.m 11 29 9,d.m 13 27 9,d.m 14 22 6,d.m 14 26 10,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 26 29 24,d.m 27 29 25,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l22] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl33: CP f0 fsEmpty (0) ![36,24,36,36,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l159 v := by
    by_contra! h
    have bad := vB h
    simp only [l159,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 7 30 6,d.m 11 30 10,d.m 13 25 9,d.m 13 28 12,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 19 30 18,d.m 21 28 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l159] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl34: CP f0 fsEmpty (0) ![36,36,24,36,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l32 v := by
    by_contra! h
    have bad := vB h
    simp only [l32,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 4 27 0,d.m 7 30 6,d.m 11 26 10,d.m 11 29 9,d.m 13 30 12,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 19 25 17,d.m 21 30 20,d.m 22 27 18,d.m 23 29 21,d.m 25 26 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l32] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl35: CP f0 fsEmpty (0) ![36,36,36,24,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l153 v := by
    by_contra! h
    have bad := vB h
    simp only [l153,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 7 29 5,d.m 7 30 6,d.m 8 23 0,d.m 11 29 9,d.m 11 30 10,d.m 13 30 12,d.m 14 27 10,d.m 15 19 3,d.m 15 27 11,d.m 15 28 12,d.m 19 21 17,d.m 21 22 20,d.m 22 27 18,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l153] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl36: CP f0 fsEmpty (0) ![36,36,36,36,24] := by
  intro v d p _absent
  have bdC: 0 ≤ l144 v := by
    by_contra! h
    have bad := vB h
    simp only [l144,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 31,d.m 7 11 3,d.m 7 13 5,d.m 11 13 9,d.m 14 23 6,d.m 14 27 10,d.m 15 28 12,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,d.m 27 30 26,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l144] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl37: CP f0 fsEmpty (0) ![36,36,36,36,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l122 v := by
    by_contra! h
    have bad := vB h
    simp only [l122,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 7 30 6,d.m 10 29 8,d.m 11 29 9,d.m 11 30 10,d.m 13 19 1,d.m 13 27 9,d.m 14 19 2,d.m 14 21 4,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 17 30 16,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l122] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl38: CP f7 f5 (0) ![24,36,36,36,68] := by
  intro v d p z
  have bdC: 0 ≤ l154 v := by
    by_contra! h
    have bad := vB h
    simp only [l154,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 9,d.l 10,d.l 12,d.l 15,d.u 31,d.m 4 25 0,d.m 4 27 0,d.m 14 23 6,d.m 15 21 5,d.m 15 23 7,d.m 15 27 11,d.m 15 29 13,d.m 18 21 16,d.m 19 22 18,d.m 22 25 16,d.m 23 25 17,d.m 23 29 21,d.m 27 29 25,z 16,z 20,z 24,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l154] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl39: CP f14 f11 (0) ![24,36,36,68,68] := by
  intro v d p z
  have bdC: 0 ≤ l66 v := by
    by_contra! h
    have bad := vB h
    simp only [l66,wA,wB,wC,wD,wE] at *
    linarith only [d.l 5,d.l 6,d.l 7,d.l 10,d.l 14,d.l 16,d.u 31,d.m 2 29 0,d.m 4 25 0,d.m 4 27 0,d.m 9 24 8,d.m 11 23 3,d.m 13 21 5,d.m 14 25 8,d.m 14 29 12,d.m 15 19 3,d.m 15 23 7,d.m 22 27 18,d.m 22 29 20,d.m 23 27 19,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 9,p 17,bad]
  rw [formW]
  simp only [l66] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl40: CP f26 f23 (0) ![24,36,36,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l78 v := by
    by_contra! h
    have bad := vB h
    simp only [l78,wA,wB,wC,wD,wE] at *
    linarith only [d.u 7,d.l 9,d.l 12,d.l 17,d.l 20,d.u 31,d.m 1 6 0,d.m 3 6 2,d.m 5 6 4,d.m 11 30 10,d.m 13 24 8,d.m 13 30 12,d.m 14 24 8,d.m 14 29 12,d.m 15 24 8,d.m 19 24 16,d.m 19 30 18,d.m 21 24 16,d.m 22 24 16,d.m 22 27 18,d.m 23 24 16,d.m 27 29 25,d.m 27 30 26,d.m 29 30 28,z 15,z 23,p 0,p 1,p 2,p 4,p 24,bad]
  rw [formW]
  simp only [l78] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl41: CP f26 f23 (0) ![36,24,36,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l48 v := by
    by_contra! h
    have bad := vB h
    simp only [l48,wA,wB,wC,wD,wE] at *
    linarith only [d.u 7,d.l 10,d.l 17,d.l 18,d.l 20,d.u 31,d.m 3 5 1,d.m 5 6 4,d.m 5 24 0,d.m 11 29 9,d.m 13 24 8,d.m 14 29 12,d.m 15 24 8,d.m 19 24 16,d.m 19 30 18,d.m 21 24 16,d.m 22 24 16,d.m 22 27 18,d.m 22 29 20,d.m 23 24 16,d.m 27 29 25,d.m 27 30 26,d.m 29 30 28,z 15,z 23,p 0,p 1,p 2,p 4,p 24,bad]
  rw [formW]
  simp only [l48] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl42: CP f26 f23 (0) ![36,36,24,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l40 v := by
    by_contra! h
    have bad := vB h
    simp only [l40,wA,wB,wC,wD,wE] at *
    linarith only [d.u 7,d.l 9,d.l 12,d.l 17,d.l 20,d.u 31,d.m 3 5 1,d.m 3 6 2,d.m 3 24 0,d.m 11 24 8,d.m 11 29 9,d.m 13 24 8,d.m 13 27 9,d.m 13 30 12,d.m 14 27 10,d.m 15 24 8,d.m 19 24 16,d.m 21 24 16,d.m 22 27 18,d.m 23 24 16,d.m 27 29 25,d.m 27 30 26,d.m 29 30 28,z 15,z 23,p 0,p 1,p 2,p 4,p 24,bad]
  rw [formW]
  simp only [l40] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl43: CP f26 f23 (0) ![36,36,36,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l63 v := by
    by_contra! h
    have bad := vB h
    simp only [l63,wA,wB,wC,wD,wE] at *
    linarith only [d.u 7,d.l 9,d.l 10,d.l 12,d.l 17,d.l 20,d.u 31,d.m 3 5 1,d.m 3 6 2,d.m 5 6 4,d.m 11 24 8,d.m 11 29 9,d.m 13 24 8,d.m 15 24 8,d.m 19 24 16,d.m 19 30 18,d.m 21 24 16,d.m 22 27 18,d.m 23 24 16,d.m 27 29 25,d.m 27 30 26,d.m 29 30 28,z 14,z 15,z 22,z 23,p 0,p 1,p 2,p 4,p 24,bad]
  rw [formW]
  simp only [l63] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl44: CP f16 f15 (0) ![24,36,68,68,68] := by
  intro v d p z
  have bdC: 0 ≤ l82 v := by
    by_contra! h
    have bad := vB h
    simp only [l82,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 4,d.l 6,d.l 8,d.l 10,d.l 18,d.u 29,d.u 31,d.m 5 12 4,d.m 11 23 3,d.m 13 20 4,d.m 13 22 4,d.m 14 21 4,d.m 14 25 8,d.m 15 23 7,d.m 15 27 11,d.m 17 26 16,d.m 17 28 16,d.m 21 24 16,d.m 21 26 16,d.m 23 27 19,z 22,z 28,z 30,p 0,p 1,p 2,p 5,p 9,p 17,bad]
  rw [formW]
  simp only [l82] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl45: CP f58 f61 (0) ![24,36,68,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l177 v := by
    by_contra! h
    have bad := vB h
    simp only [l177,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.u 29,d.u 31,d.m 5 24 0,d.m 7 20 4,d.m 7 24 0,d.m 7 27 3,d.m 7 28 4,d.m 12 24 8,d.m 13 24 8,d.m 14 24 8,d.m 21 24 16,d.m 23 24 16,z 6,z 13,z 15,z 22,z 23,z 28,z 30,p 0,p 1,p 2,p 24,bad]
  rw [formW]
  simp only [l177] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl46: CP f25 f24 (0) ![24,36,4,4,4] := by
  intro v d p z
  have bdC: 0 ≤ l112 v := by
    by_contra! h
    have bad := vB h
    simp only [l112,wA,wB,wC,wD,wE] at *
    linarith only [d.u 3,d.l 4,d.l 5,d.l 9,d.l 12,d.l 13,d.l 16,d.l 17,d.l 20,d.l 21,d.l 24,d.l 25,d.u 30,d.u 31,d.m 6 28 4,d.m 10 28 8,d.m 11 28 8,d.m 18 28 16,d.m 22 28 20,z 7,z 14,z 15,z 19,z 23,z 26,z 27,p 0,p 1,p 28,bad]
  rw [formW]
  simp only [l112] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl47: CP f25 f24 (0) ![36,24,4,4,4] := by
  intro v d p z
  have bdC: 0 ≤ l90 v := by
    by_contra! h
    have bad := vB h
    simp only [l90,wA,wB,wC,wD,wE] at *
    linarith only [d.u 3,d.l 4,d.l 6,d.l 10,d.l 12,d.l 14,d.l 16,d.l 18,d.l 20,d.l 22,d.l 24,d.l 26,d.u 29,d.u 31,d.m 9 28 8,d.m 11 28 8,d.m 17 28 16,z 5,z 7,z 13,z 15,z 19,z 21,z 23,z 25,z 27,p 0,p 2,p 28,bad]
  rw [formW]
  simp only [l90] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl48: CP f25 f24 (0) ![36,36,4,4,4] := by
  intro v d p z
  have bdC: 0 ≤ l42 v := by
    by_contra! h
    have bad := vB h
    simp only [l42,wA,wB,wC,wD,wE] at *
    linarith only [d.u 3,d.l 4,d.l 5,d.l 6,d.l 8,d.l 12,d.l 16,d.l 20,d.u 31,d.m 11 28 8,d.m 11 29 9,d.m 11 30 10,d.m 13 30 12,d.m 14 28 12,d.m 19 28 16,d.m 19 29 17,d.m 19 30 18,d.m 21 28 20,d.m 22 29 20,d.m 25 28 24,d.m 26 28 24,d.m 27 28 24,z 7,z 15,z 23,z 27,p 0,p 1,p 2,p 28,bad]
  rw [formW]
  simp only [l42] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl49: CP f44 f35 (0) ![24,68,68,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l79 v := by
    by_contra! h
    have bad := vB h
    simp only [l79,wA,wB,wC,wD,wE] at *
    linarith only [d.l 2,d.l 9,d.l 10,d.l 12,d.l 17,d.l 18,d.l 20,d.l 25,d.l 26,d.l 28,d.u 31,d.m 3 6 2,d.m 5 14 4,d.m 7 24 0,d.m 13 24 8,d.m 14 24 8,d.m 15 24 8,d.m 19 24 16,d.m 21 24 16,d.m 22 24 16,d.m 27 29 25,z 6,z 11,z 15,z 23,z 30,p 0,p 1,p 5,p 24,bad]
  rw [formW]
  simp only [l79] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl50: CP f43 f42 (0) ![24,68,4,4,4] := by
  intro v d p z
  have bdC: 0 ≤ l179 v := by
    by_contra! h
    have bad := vB h
    simp only [l179,wA,wB,wC,wD,wE] at *
    linarith only [d.u 3,d.l 5,d.l 9,d.l 13,d.l 17,d.l 21,d.l 25,d.l 29,d.u 31,d.m 6 28 4,d.m 7 28 4,d.m 10 28 8,d.m 11 28 8,d.m 15 28 12,d.m 18 28 16,d.m 19 28 16,d.m 23 28 20,d.m 26 28 24,d.m 27 28 24,z 2,z 7,z 10,z 14,z 15,z 19,z 22,z 23,z 27,z 30,p 0,p 1,p 28,bad]
  rw [formW]
  simp only [l179] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl51: CP f19 f30 (0) ![24,9,9,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l149 v := by
    by_contra! h
    have bad := vB h
    simp only [l149,wA,wB,wC,wD,wE] at *
    linarith only [d.l 2,d.l 10,d.l 12,d.l 14,d.l 18,d.l 20,d.l 26,d.l 28,d.u 31,d.m 5 6 4,d.m 6 13 4,d.m 6 21 4,d.m 7 24 0,d.m 7 25 1,d.m 9 30 8,d.m 11 24 8,d.m 12 25 8,d.m 17 24 16,d.m 19 24 16,d.m 21 24 16,d.m 23 30 22,z 3,z 15,z 23,z 27,z 29,p 0,p 6,p 24,bad]
  rw [formW]
  simp only [l149] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl52: CP f19 f30 (0) ![36,9,9,9,9] := by
  intro v d p z
  have bdC: 0 ≤ l74 v := by
    by_contra! h
    have bad := vB h
    simp only [l74,wA,wB,wC,wD,wE] at *
    linarith only [d.l 4,d.u 7,d.l 10,d.l 12,d.l 14,d.l 16,d.l 18,d.l 20,d.l 22,d.l 26,d.l 28,d.u 31,d.m 6 13 4,d.m 6 19 2,d.m 6 27 2,d.m 7 11 3,d.m 11 24 8,d.m 12 25 8,z 3,z 5,z 9,z 15,z 17,z 21,z 23,z 27,z 29,p 0,p 6,p 24,bad]
  rw [formW]
  simp only [l74] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma sl53: CP f17 f22 (0) ![9,9,4,4,4] := by
  intro v d p z
  have bdC: 0 ≤ l68 v := by
    by_contra! h
    have bad := vB h
    simp only [l68,wA,wB,wC,wD,wE] at *
    linarith only [d.l 2,d.l 4,d.l 5,d.l 6,d.l 8,d.l 9,d.l 10,d.l 12,d.l 16,d.l 17,d.l 18,d.l 20,d.u 31,d.m 3 13 1,d.m 3 21 1,d.m 3 25 1,d.m 14 28 12,d.m 22 28 20,d.m 26 28 24,d.m 27 28 24,z 7,z 11,z 15,z 19,z 23,z 27,z 29,z 30,p 0,p 3,p 28,bad]
  rw [formW]
  simp only [l68] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def singleCatalog: List ((Fin 5 → ℕ) × (Fin 5 → ℤ)) :=
  [(![0,0,0,0,0], ![0,0,0,0,0]),
   (![0,0,0,0,16], ![0,0,0,0,24]),
   (![0,0,0,0,16], ![0,0,0,0,36]),
   (![0,0,0,8,16], ![0,0,0,24,36]),
   (![0,0,0,8,16], ![0,0,0,36,24]),
   (![0,0,0,8,16], ![0,0,0,36,36]),
   (![0,0,0,8,24], ![0,0,0,24,68]),
   (![0,0,0,24,24], ![0,0,0,9,9]),
   (![0,0,4,8,16], ![0,0,24,36,36]),
   (![0,0,4,8,16], ![0,0,36,24,36]),
   (![0,0,4,8,16], ![0,0,36,36,24]),
   (![0,0,4,8,16], ![0,0,36,36,36]),
   (![0,0,4,8,20], ![0,0,24,36,68]),
   (![0,0,4,12,20], ![0,0,24,68,68]),
   (![0,0,4,24,24], ![0,0,24,9,9]),
   (![0,0,4,24,24], ![0,0,36,9,9]),
   (![0,0,28,28,28], ![0,0,4,4,4]),
   (![0,2,4,8,16], ![0,24,36,36,36]),
   (![0,2,4,8,16], ![0,36,24,36,36]),
   (![0,2,4,8,16], ![0,36,36,24,36]),
   (![0,2,4,8,16], ![0,36,36,36,24]),
   (![0,2,4,8,16], ![0,36,36,36,36]),
   (![0,2,4,8,18], ![0,24,36,36,68]),
   (![0,2,4,10,18], ![0,24,36,68,68]),
   (![0,2,4,24,24], ![0,24,36,9,9]),
   (![0,2,4,24,24], ![0,36,24,9,9]),
   (![0,2,4,24,24], ![0,36,36,9,9]),
   (![0,2,6,10,18], ![0,24,68,68,68]),
   (![0,2,6,24,24], ![0,24,68,9,9]),
   (![0,2,28,28,28], ![0,24,4,4,4]),
   (![0,2,28,28,28], ![0,36,4,4,4]),
   (![0,6,6,24,24], ![0,9,9,9,9]),
   (![1,2,4,8,16], ![24,36,36,36,36]),
   (![1,2,4,8,16], ![36,24,36,36,36]),
   (![1,2,4,8,16], ![36,36,24,36,36]),
   (![1,2,4,8,16], ![36,36,36,24,36]),
   (![1,2,4,8,16], ![36,36,36,36,24]),
   (![1,2,4,8,16], ![36,36,36,36,36]),
   (![1,2,4,8,17], ![24,36,36,36,68]),
   (![1,2,4,9,17], ![24,36,36,68,68]),
   (![1,2,4,24,24], ![24,36,36,9,9]),
   (![1,2,4,24,24], ![36,24,36,9,9]),
   (![1,2,4,24,24], ![36,36,24,9,9]),
   (![1,2,4,24,24], ![36,36,36,9,9]),
   (![1,2,5,9,17], ![24,36,68,68,68]),
   (![1,2,5,24,24], ![24,36,68,9,9]),
   (![1,2,28,28,28], ![24,36,4,4,4]),
   (![1,2,28,28,28], ![36,24,4,4,4]),
   (![1,2,28,28,28], ![36,36,4,4,4]),
   (![1,3,5,24,24], ![24,68,68,9,9]),
   (![1,3,28,28,28], ![24,68,4,4,4]),
   (![1,6,6,24,24], ![24,9,9,9,9]),
   (![1,6,6,24,24], ![36,9,9,9,9]),
   (![3,3,28,28,28], ![9,9,4,4,4])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem single_catalog_bound (F: Finset (Finset (Fin 5))) (M: Fin 5 → ℕ)
    (w: Fin 5 → ℤ) (chart: Chart F M) (member: (M,w) ∈ singleCatalog) :
    0 ≤ ∑ i: Fin 5, (w i: ℝ) * delta F univ i := by
  rw [← form_eq]
  have d := closedMarks_of_family F chart.closed
  suffices 0 ≤ form (mark F) w by exact_mod_cast this
  simp only [singleCatalog, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl0 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl1 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl2 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl3 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl4 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl5 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl6 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl7 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl8 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl9 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl10 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl11 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl12 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl13 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl14 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl15 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl16 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl17 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl18 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl19 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl20 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl21 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl22 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl23 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl24 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl25 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl26 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl27 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl28 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl29 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl30 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl31 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl32 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl33 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl34 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl35 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl36 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl37 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl38 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl39 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl40 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl41 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl42 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl43 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl44 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl45 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl46 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl47 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl48 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl49 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl50 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl51 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl52 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sl53 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
abbrev f46: Finset ℕ := {0,2,4,10,20}
abbrev f60: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,18,19,21,23,24,25,26,27,28,29,31}
abbrev f20: Finset ℕ := {0,1,2,4,9,18}
abbrev f18: Finset ℕ := {8,10,12,14,16,17,20,21,24,25,26,28,29,30}
abbrev f28: Finset ℕ := {0,1,2,5,9,18}
abbrev f27: Finset ℕ := {4,6,8,10,12,14,16,17,20,21,22,24,25,26,28,29,30}
abbrev l161 (v: ℕ → ℤ) := (39)*wE v
abbrev l130 (v: ℕ → ℤ) := (45)*wE v
abbrev l163 (v: ℕ → ℤ) := (36)*wD v+(39)*wE v
abbrev l44 (v: ℕ → ℤ) := (36)*wD v+(45)*wE v
abbrev l102 (v: ℕ → ℤ) := (39)*wD v+(36)*wE v
abbrev l38 (v: ℕ → ℤ) := (39)*wD v+(45)*wE v
abbrev l105 (v: ℕ → ℤ) := (45)*wD v+(36)*wE v
abbrev l64 (v: ℕ → ℤ) := (45)*wD v+(39)*wE v
abbrev l131 (v: ℕ → ℤ) := (45)*wD v+(45)*wE v
abbrev l71 (v: ℕ → ℤ) := (36)*wD v+(64)*wE v
abbrev l145 (v: ℕ → ℤ) := (39)*wD v+(61)*wE v
abbrev l143 (v: ℕ → ℤ) := (36)*wC v+(39)*wD v+(45)*wE v
abbrev l73 (v: ℕ → ℤ) := (36)*wC v+(45)*wD v+(39)*wE v
abbrev l142 (v: ℕ → ℤ) := (36)*wC v+(45)*wD v+(45)*wE v
abbrev l147 (v: ℕ → ℤ) := (39)*wC v+(36)*wD v+(45)*wE v
abbrev l36 (v: ℕ → ℤ) := (39)*wC v+(45)*wD v+(36)*wE v
abbrev l113 (v: ℕ → ℤ) := (39)*wC v+(45)*wD v+(45)*wE v
abbrev l141 (v: ℕ → ℤ) := (45)*wC v+(36)*wD v+(39)*wE v
abbrev l46 (v: ℕ → ℤ) := (45)*wC v+(36)*wD v+(45)*wE v
abbrev l172 (v: ℕ → ℤ) := (45)*wC v+(39)*wD v+(36)*wE v
abbrev l97 (v: ℕ → ℤ) := (45)*wC v+(39)*wD v+(45)*wE v
abbrev l59 (v: ℕ → ℤ) := (45)*wC v+(45)*wD v+(36)*wE v
abbrev l56 (v: ℕ → ℤ) := (45)*wC v+(45)*wD v+(39)*wE v
abbrev l51 (v: ℕ → ℤ) := (45)*wC v+(45)*wD v+(45)*wE v
abbrev l188 (v: ℕ → ℤ) := (36)*wC v+(39)*wD v+(64)*wE v
abbrev l93 (v: ℕ → ℤ) := (36)*wC v+(45)*wD v+(64)*wE v
abbrev l123 (v: ℕ → ℤ) := (39)*wC v+(36)*wD v+(61)*wE v
abbrev l86 (v: ℕ → ℤ) := (39)*wC v+(45)*wD v+(61)*wE v
abbrev l180 (v: ℕ → ℤ) := (36)*wC v+(64)*wD v+(64)*wE v
abbrev l31 (v: ℕ → ℤ) := (36)*wB v+(39)*wC v+(45)*wD v+(45)*wE v
abbrev l151 (v: ℕ → ℤ) := (36)*wB v+(45)*wC v+(39)*wD v+(45)*wE v
abbrev l47 (v: ℕ → ℤ) := (36)*wB v+(45)*wC v+(45)*wD v+(39)*wE v
abbrev l183 (v: ℕ → ℤ) := (36)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l132 (v: ℕ → ℤ) := (39)*wB v+(36)*wC v+(45)*wD v+(45)*wE v
abbrev l110 (v: ℕ → ℤ) := (39)*wB v+(45)*wC v+(36)*wD v+(45)*wE v
abbrev l58 (v: ℕ → ℤ) := (39)*wB v+(45)*wC v+(45)*wD v+(36)*wE v
abbrev l164 (v: ℕ → ℤ) := (39)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l152 (v: ℕ → ℤ) := (45)*wB v+(36)*wC v+(39)*wD v+(45)*wE v
abbrev l50 (v: ℕ → ℤ) := (45)*wB v+(36)*wC v+(45)*wD v+(39)*wE v
abbrev l54 (v: ℕ → ℤ) := (45)*wB v+(36)*wC v+(45)*wD v+(45)*wE v
abbrev l104 (v: ℕ → ℤ) := (45)*wB v+(39)*wC v+(36)*wD v+(45)*wE v
abbrev l120 (v: ℕ → ℤ) := (45)*wB v+(39)*wC v+(45)*wD v+(36)*wE v
abbrev l67 (v: ℕ → ℤ) := (45)*wB v+(39)*wC v+(45)*wD v+(45)*wE v
abbrev l167 (v: ℕ → ℤ) := (45)*wB v+(45)*wC v+(36)*wD v+(39)*wE v
abbrev l133 (v: ℕ → ℤ) := (45)*wB v+(45)*wC v+(36)*wD v+(45)*wE v
abbrev l162 (v: ℕ → ℤ) := (45)*wB v+(45)*wC v+(39)*wD v+(36)*wE v
abbrev l186 (v: ℕ → ℤ) := (45)*wB v+(45)*wC v+(39)*wD v+(45)*wE v
abbrev l118 (v: ℕ → ℤ) := (45)*wB v+(45)*wC v+(45)*wD v+(36)*wE v
abbrev l43 (v: ℕ → ℤ) := (45)*wB v+(45)*wC v+(45)*wD v+(39)*wE v
abbrev l181 (v: ℕ → ℤ) := (45)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l106 (v: ℕ → ℤ) := (36)*wB v+(39)*wC v+(45)*wD v+(64)*wE v
abbrev l156 (v: ℕ → ℤ) := (36)*wB v+(45)*wC v+(39)*wD v+(64)*wE v
abbrev l117 (v: ℕ → ℤ) := (36)*wB v+(45)*wC v+(45)*wD v+(64)*wE v
abbrev l52 (v: ℕ → ℤ) := (39)*wB v+(36)*wC v+(45)*wD v+(61)*wE v
abbrev l89 (v: ℕ → ℤ) := (39)*wB v+(45)*wC v+(36)*wD v+(61)*wE v
abbrev l115 (v: ℕ → ℤ) := (39)*wB v+(45)*wC v+(45)*wD v+(61)*wE v
abbrev l81 (v: ℕ → ℤ) := (36)*wB v+(39)*wC v+(64)*wD v+(64)*wE v
abbrev l121 (v: ℕ → ℤ) := (36)*wB v+(45)*wC v+(64)*wD v+(64)*wE v
abbrev l55 (v: ℕ → ℤ) := (36)*wB v+(39)*wC v+(64)*wD v+(61)*wE v
abbrev l185 (v: ℕ → ℤ) := (39)*wB v+(36)*wC v+(61)*wD v+(64)*wE v
abbrev l168 (v: ℕ → ℤ) := (36)*wA v+(39)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l30 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(39)*wC v+(45)*wD v+(45)*wE v
abbrev l29 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(45)*wC v+(39)*wD v+(45)*wE v
abbrev l94 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(39)*wE v
abbrev l135 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l57 (v: ℕ → ℤ) := (39)*wA v+(36)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l126 (v: ℕ → ℤ) := (39)*wA v+(45)*wB v+(36)*wC v+(45)*wD v+(45)*wE v
abbrev l91 (v: ℕ → ℤ) := (39)*wA v+(45)*wB v+(45)*wC v+(36)*wD v+(45)*wE v
abbrev l53 (v: ℕ → ℤ) := (39)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(36)*wE v
abbrev l45 (v: ℕ → ℤ) := (39)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l134 (v: ℕ → ℤ) := (45)*wA v+(36)*wB v+(39)*wC v+(45)*wD v+(45)*wE v
abbrev l26 (v: ℕ → ℤ) := (45)*wA v+(36)*wB v+(45)*wC v+(39)*wD v+(45)*wE v
abbrev l33 (v: ℕ → ℤ) := (45)*wA v+(36)*wB v+(45)*wC v+(45)*wD v+(39)*wE v
abbrev l128 (v: ℕ → ℤ) := (45)*wA v+(36)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l28 (v: ℕ → ℤ) := (45)*wA v+(39)*wB v+(36)*wC v+(45)*wD v+(45)*wE v
abbrev l155 (v: ℕ → ℤ) := (45)*wA v+(39)*wB v+(45)*wC v+(36)*wD v+(45)*wE v
abbrev l80 (v: ℕ → ℤ) := (45)*wA v+(39)*wB v+(45)*wC v+(45)*wD v+(36)*wE v
abbrev l95 (v: ℕ → ℤ) := (45)*wA v+(39)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l114 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(36)*wC v+(39)*wD v+(45)*wE v
abbrev l175 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(36)*wC v+(45)*wD v+(39)*wE v
abbrev l119 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(36)*wC v+(45)*wD v+(45)*wE v
abbrev l139 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(39)*wC v+(36)*wD v+(45)*wE v
abbrev l37 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(39)*wC v+(45)*wD v+(36)*wE v
abbrev l107 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(39)*wC v+(45)*wD v+(45)*wE v
abbrev l85 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(45)*wC v+(36)*wD v+(39)*wE v
abbrev l184 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(45)*wC v+(36)*wD v+(45)*wE v
abbrev l83 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(45)*wC v+(39)*wD v+(36)*wE v
abbrev l174 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(45)*wC v+(39)*wD v+(45)*wE v
abbrev l189 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(36)*wE v
abbrev l146 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(39)*wE v
abbrev l157 (v: ℕ → ℤ) := (45)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(45)*wE v
abbrev l182 (v: ℕ → ℤ) := (36)*wA v+(39)*wB v+(45)*wC v+(45)*wD v+(64)*wE v
abbrev l101 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(39)*wC v+(45)*wD v+(64)*wE v
abbrev l138 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(45)*wC v+(39)*wD v+(64)*wE v
abbrev l70 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(64)*wE v
abbrev l165 (v: ℕ → ℤ) := (39)*wA v+(36)*wB v+(45)*wC v+(45)*wD v+(61)*wE v
abbrev l25 (v: ℕ → ℤ) := (39)*wA v+(45)*wB v+(36)*wC v+(45)*wD v+(61)*wE v
abbrev l69 (v: ℕ → ℤ) := (39)*wA v+(45)*wB v+(45)*wC v+(36)*wD v+(61)*wE v
abbrev l170 (v: ℕ → ℤ) := (39)*wA v+(45)*wB v+(45)*wC v+(45)*wD v+(61)*wE v
abbrev l72 (v: ℕ → ℤ) := (36)*wA v+(39)*wB v+(45)*wC v+(64)*wD v+(64)*wE v
abbrev l109 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(39)*wC v+(64)*wD v+(64)*wE v
abbrev l65 (v: ℕ → ℤ) := (36)*wA v+(45)*wB v+(45)*wC v+(64)*wD v+(64)*wE v
abbrev l178 (v: ℕ → ℤ) := (36)*wA v+(39)*wB v+(45)*wC v+(64)*wD v+(61)*wE v
abbrev l98 (v: ℕ → ℤ) := (39)*wA v+(36)*wB v+(45)*wC v+(61)*wD v+(64)*wE v
abbrev l108 (v: ℕ → ℤ) := (36)*wA v+(39)*wB v+(64)*wC v+(64)*wD v+(61)*wE v
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl0: CP f89 f98 (0) ![0,0,0,0,0] := by
  intro v d _present _absent
  have bdC: (0: ℤ) ≤ 0 := le_rfl
  rw [formW]
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl1: CP f38 f34 (0) ![0,0,0,0,36] := by
  intro v d p z
  have bdC: 0 ≤ l23 v := by
    by_contra! h
    have bad := vB h
    simp only [l23,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l23] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl2: CP f38 f34 (0) ![0,0,0,0,39] := by
  intro v d p z
  have bdC: 0 ≤ l161 v := by
    by_contra! h
    have bad := vB h
    simp only [l161,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l161] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl3: CP f38 f34 (0) ![0,0,0,0,45] := by
  intro v d p z
  have bdC: 0 ≤ l130 v := by
    by_contra! h
    have bad := vB h
    simp only [l130,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l130] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl4: CP f8 f10 (0) ![0,0,0,36,39] := by
  intro v d p z
  have bdC: 0 ≤ l163 v := by
    by_contra! h
    have bad := vB h
    simp only [l163,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 24,d.m 8 16 0,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 8,bad]
  rw [formW]
  simp only [l163] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl5: CP f8 f10 (0) ![0,0,0,36,45] := by
  intro v d p z
  have bdC: 0 ≤ l44 v := by
    by_contra! h
    have bad := vB h
    simp only [l44,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 24,d.m 8 16 0,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 8,bad]
  rw [formW]
  simp only [l44] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl6: CP f8 f10 (0) ![0,0,0,39,36] := by
  intro v d p z
  have bdC: 0 ≤ l102 v := by
    by_contra! h
    have bad := vB h
    simp only [l102,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 24,d.m 8 16 0,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 16,bad]
  rw [formW]
  simp only [l102] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl7: CP f8 f10 (0) ![0,0,0,39,45] := by
  intro v d p z
  have bdC: 0 ≤ l38 v := by
    by_contra! h
    have bad := vB h
    simp only [l38,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 24,d.m 8 16 0,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 8,bad]
  rw [formW]
  simp only [l38] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl8: CP f8 f10 (0) ![0,0,0,45,36] := by
  intro v d p z
  have bdC: 0 ≤ l105 v := by
    by_contra! h
    have bad := vB h
    simp only [l105,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 24,d.m 8 16 0,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 16,bad]
  rw [formW]
  simp only [l105] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl9: CP f8 f10 (0) ![0,0,0,45,39] := by
  intro v d p z
  have bdC: 0 ≤ l64 v := by
    by_contra! h
    have bad := vB h
    simp only [l64,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 24,d.m 8 16 0,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 16,bad]
  rw [formW]
  simp only [l64] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl10: CP f8 f10 (0) ![0,0,0,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l131 v := by
    by_contra! h
    have bad := vB h
    simp only [l131,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.u 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,bad]
  rw [formW]
  simp only [l131] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl11: CP f62 f55 (0) ![0,0,0,36,64] := by
  intro v d p z
  have bdC: 0 ≤ l71 v := by
    by_contra! h
    have bad := vB h
    simp only [l71,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 17 24 16,d.m 18 24 16,d.m 20 24 16,d.m 21 24 16,z 16,z 17,z 19,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 8,bad]
  rw [formW]
  simp only [l71] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl12: CP f62 f55 (0) ![0,0,0,39,61] := by
  intro v d p z
  have bdC: 0 ≤ l145 v := by
    by_contra! h
    have bad := vB h
    simp only [l145,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 17 24 16,d.m 18 24 16,d.m 20 24 16,d.m 21 24 16,d.m 22 24 16,z 16,z 19,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 8,bad]
  rw [formW]
  simp only [l145] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl13: CP f4 f3 (0) ![0,0,36,39,45] := by
  intro v d p z
  have bdC: 0 ≤ l143 v := by
    by_contra! h
    have bad := vB h
    simp only [l143,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,bad]
  rw [formW]
  simp only [l143] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl14: CP f4 f3 (0) ![0,0,36,45,39] := by
  intro v d p z
  have bdC: 0 ≤ l73 v := by
    by_contra! h
    have bad := vB h
    simp only [l73,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 16,bad]
  rw [formW]
  simp only [l73] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl15: CP f4 f3 (0) ![0,0,36,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l142 v := by
    by_contra! h
    have bad := vB h
    simp only [l142,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l142] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl16: CP f4 f3 (0) ![0,0,39,36,45] := by
  intro v d p z
  have bdC: 0 ≤ l147 v := by
    by_contra! h
    have bad := vB h
    simp only [l147,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,bad]
  rw [formW]
  simp only [l147] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl17: CP f4 f3 (0) ![0,0,39,45,36] := by
  intro v d p z
  have bdC: 0 ≤ l36 v := by
    by_contra! h
    have bad := vB h
    simp only [l36,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 16,bad]
  rw [formW]
  simp only [l36] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl18: CP f4 f3 (0) ![0,0,39,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l113 v := by
    by_contra! h
    have bad := vB h
    simp only [l113,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l113] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl19: CP f4 f3 (0) ![0,0,45,36,39] := by
  intro v d p z
  have bdC: 0 ≤ l141 v := by
    by_contra! h
    have bad := vB h
    simp only [l141,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 8,p 16,bad]
  rw [formW]
  simp only [l141] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl20: CP f4 f3 (0) ![0,0,45,36,45] := by
  intro v d p z
  have bdC: 0 ≤ l46 v := by
    by_contra! h
    have bad := vB h
    simp only [l46,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l46] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl21: CP f4 f3 (0) ![0,0,45,39,36] := by
  intro v d p z
  have bdC: 0 ≤ l172 v := by
    by_contra! h
    have bad := vB h
    simp only [l172,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 8,p 16,bad]
  rw [formW]
  simp only [l172] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl22: CP f4 f3 (0) ![0,0,45,39,45] := by
  intro v d p z
  have bdC: 0 ≤ l97 v := by
    by_contra! h
    have bad := vB h
    simp only [l97,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l97] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl23: CP f4 f3 (0) ![0,0,45,45,36] := by
  intro v d p z
  have bdC: 0 ≤ l59 v := by
    by_contra! h
    have bad := vB h
    simp only [l59,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l59] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl24: CP f4 f3 (0) ![0,0,45,45,39] := by
  intro v d p z
  have bdC: 0 ≤ l56 v := by
    by_contra! h
    have bad := vB h
    simp only [l56,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l56] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl25: CP f4 f3 (0) ![0,0,45,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l51 v := by
    by_contra! h
    have bad := vB h
    simp only [l51,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 20 4,d.m 12 24 8,d.m 20 24 16,z 13,z 14,z 15,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l51] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl26: CP f29 f21 (0) ![0,0,36,39,64] := by
  intro v d p z
  have bdC: 0 ≤ l188 v := by
    by_contra! h
    have bad := vB h
    simp only [l188,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 8 20 0,d.m 12 20 4,d.m 20 24 16,d.m 25 28 24,d.m 26 28 24,z 13,z 14,z 15,z 21,z 22,z 23,z 24,z 27,z 29,z 30,z 31,p 0,p 4,p 8,bad]
  rw [formW]
  simp only [l188] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl27: CP f29 f21 (0) ![0,0,36,45,64] := by
  intro v d p z
  have bdC: 0 ≤ l93 v := by
    by_contra! h
    have bad := vB h
    simp only [l93,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.m 8 20 0,d.m 12 20 4,d.m 20 24 16,d.m 20 25 16,d.m 25 28 24,d.m 26 28 24,z 13,z 14,z 15,z 21,z 22,z 23,z 24,z 27,z 29,z 30,z 31,p 0,p 4,p 8,bad]
  rw [formW]
  simp only [l93] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl28: CP f29 f21 (0) ![0,0,39,36,61] := by
  intro v d p z
  have bdC: 0 ≤ l123 v := by
    by_contra! h
    have bad := vB h
    simp only [l123,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 8 20 0,d.m 12 20 4,d.m 20 24 16,d.m 25 28 24,d.m 26 28 24,z 13,z 14,z 15,z 21,z 22,z 23,z 24,z 27,z 29,z 30,z 31,p 0,p 4,p 8,bad]
  rw [formW]
  simp only [l123] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl29: CP f29 f21 (0) ![0,0,39,45,61] := by
  intro v d p z
  have bdC: 0 ≤ l86 v := by
    by_contra! h
    have bad := vB h
    simp only [l86,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 8 20 0,d.m 12 20 4,d.m 20 24 16,d.m 25 28 24,d.m 26 28 24,z 13,z 14,z 15,z 21,z 22,z 23,z 24,z 27,z 29,z 30,z 31,p 0,p 4,p 8,bad]
  rw [formW]
  simp only [l86] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl30: CP f59 f49 (0) ![0,0,36,64,64] := by
  intro v d p z
  have bdC: 0 ≤ l180 v := by
    by_contra! h
    have bad := vB h
    simp only [l180,wC,wD,wE] at *
    linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.u 28,d.m 12 27 8,d.m 20 25 16,d.m 25 28 24,d.m 27 28 24,z 13,z 14,z 15,z 21,z 22,z 23,z 24,z 26,z 29,z 30,z 31,p 0,p 4,bad]
  rw [formW]
  simp only [l180] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl31: CP f2 f1 (0) ![0,36,39,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l31 v := by
    by_contra! h
    have bad := vB h
    simp only [l31,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 17,d.l 19,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 12 24 8,d.m 14 20 4,d.m 14 22 6,d.m 14 24 8,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,z 13,z 15,z 21,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l31] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl32: CP f2 f1 (0) ![0,36,45,39,45] := by
  intro v d p z
  have bdC: 0 ≤ l151 v := by
    by_contra! h
    have bad := vB h
    simp only [l151,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 17,d.l 19,d.u 28,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 12 24 8,d.m 14 20 4,d.m 14 22 6,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,z 13,z 15,z 21,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l151] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl33: CP f2 f1 (0) ![0,36,45,45,39] := by
  intro v d p z
  have bdC: 0 ≤ l47 v := by
    by_contra! h
    have bad := vB h
    simp only [l47,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 17,d.l 19,d.u 28,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 12 24 8,d.m 14 20 4,d.m 14 22 6,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,z 13,z 15,z 21,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l47] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl34: CP f2 f1 (0) ![0,36,45,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l183 v := by
    by_contra! h
    have bad := vB h
    simp only [l183,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 17,d.l 19,d.u 28,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 12 24 8,d.m 14 20 4,d.m 14 22 6,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,z 13,z 15,z 21,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l183] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl35: CP f2 f1 (0) ![0,39,36,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l132 v := by
    by_contra! h
    have bad := vB h
    simp only [l132,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 13,d.l 17,d.l 21,d.u 26,d.u 30,d.m 10 28 8,d.m 14 18 2,d.m 14 22 6,d.m 14 24 8,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,d.m 22 28 20,z 11,z 15,z 19,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l132] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl36: CP f2 f1 (0) ![0,39,45,36,45] := by
  intro v d p z
  have bdC: 0 ≤ l110 v := by
    by_contra! h
    have bad := vB h
    simp only [l110,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 11,d.l 13,d.l 17,d.l 25,d.u 30,d.m 6 28 4,d.m 12 22 4,d.m 14 18 2,d.m 14 20 4,d.m 14 26 10,d.m 14 28 12,d.m 18 20 16,d.m 18 28 16,d.m 22 26 18,d.m 26 28 24,z 7,z 15,z 19,z 21,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l110] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl37: CP f2 f1 (0) ![0,39,45,45,36] := by
  intro v d p z
  have bdC: 0 ≤ l58 v := by
    by_contra! h
    have bad := vB h
    simp only [l58,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.u 14,d.l 17,d.l 19,d.l 21,d.l 25,d.u 30,d.m 6 28 4,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 22 26 18,d.m 22 28 20,d.m 26 28 24,z 7,z 11,z 13,z 15,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l58] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl38: CP f2 f1 (0) ![0,39,45,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l164 v := by
    by_contra! h
    have bad := vB h
    simp only [l164,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 17,d.l 19,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 20 4,d.m 14 22 6,d.m 14 24 8,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,z 13,z 15,z 21,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l164] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl39: CP f2 f1 (0) ![0,45,36,39,45] := by
  intro v d p z
  have bdC: 0 ≤ l152 v := by
    by_contra! h
    have bad := vB h
    simp only [l152,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 13,d.l 17,d.l 21,d.u 26,d.u 30,d.m 10 28 8,d.m 14 18 2,d.m 14 22 6,d.m 14 24 8,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,d.m 22 28 20,z 11,z 15,z 19,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l152] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl40: CP f2 f1 (0) ![0,45,36,45,39] := by
  intro v d p z
  have bdC: 0 ≤ l50 v := by
    by_contra! h
    have bad := vB h
    simp only [l50,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 13,d.l 17,d.l 21,d.u 26,d.u 30,d.m 10 28 8,d.m 14 18 2,d.m 14 22 6,d.m 14 24 8,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,d.m 22 28 20,z 11,z 15,z 19,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l50] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl41: CP f2 f1 (0) ![0,45,36,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l54 v := by
    by_contra! h
    have bad := vB h
    simp only [l54,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 13,d.l 17,d.l 21,d.u 26,d.u 30,d.m 10 28 8,d.m 14 18 2,d.m 14 22 6,d.m 14 24 8,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,d.m 22 28 20,z 11,z 15,z 19,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l54] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl42: CP f2 f1 (0) ![0,45,39,36,45] := by
  intro v d p z
  have bdC: 0 ≤ l104 v := by
    by_contra! h
    have bad := vB h
    simp only [l104,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 11,d.l 13,d.l 17,d.l 25,d.u 30,d.m 6 18 2,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 18 20 16,d.m 18 28 16,d.m 22 26 18,d.m 26 28 24,z 7,z 15,z 19,z 21,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l104] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl43: CP f2 f1 (0) ![0,45,39,45,36] := by
  intro v d p z
  have bdC: 0 ≤ l120 v := by
    by_contra! h
    have bad := vB h
    simp only [l120,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.u 14,d.l 17,d.l 19,d.l 21,d.l 25,d.u 30,d.m 6 28 4,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 22 26 18,d.m 22 28 20,d.m 26 28 24,z 7,z 11,z 13,z 15,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l120] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl44: CP f2 f1 (0) ![0,45,39,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l67 v := by
    by_contra! h
    have bad := vB h
    simp only [l67,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 13,d.l 17,d.l 21,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 22 6,d.m 14 24 8,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,d.m 22 28 20,z 11,z 15,z 19,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l67] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl45: CP f2 f1 (0) ![0,45,45,36,39] := by
  intro v d p z
  have bdC: 0 ≤ l167 v := by
    by_contra! h
    have bad := vB h
    simp only [l167,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 11,d.l 13,d.l 17,d.l 25,d.u 30,d.m 6 18 2,d.m 6 28 4,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 18 20 16,d.m 18 28 16,d.m 22 26 18,d.m 26 28 24,z 7,z 15,z 19,z 21,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l167] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl46: CP f2 f1 (0) ![0,45,45,36,45] := by
  intro v d p z
  have bdC: 0 ≤ l133 v := by
    by_contra! h
    have bad := vB h
    simp only [l133,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 11,d.l 13,d.l 17,d.l 25,d.u 30,d.m 6 18 2,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 18 20 16,d.m 18 28 16,d.m 22 26 18,d.m 26 28 24,z 7,z 15,z 19,z 21,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l133] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl47: CP f2 f1 (0) ![0,45,45,39,36] := by
  intro v d p z
  have bdC: 0 ≤ l162 v := by
    by_contra! h
    have bad := vB h
    simp only [l162,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.u 14,d.l 17,d.l 19,d.l 21,d.l 25,d.u 30,d.m 6 28 4,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 22 26 18,d.m 22 28 20,d.m 26 28 24,z 7,z 11,z 13,z 15,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l162] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl48: CP f2 f1 (0) ![0,45,45,39,45] := by
  intro v d p z
  have bdC: 0 ≤ l186 v := by
    by_contra! h
    have bad := vB h
    simp only [l186,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 11,d.l 13,d.l 17,d.l 25,d.u 30,d.m 6 28 4,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 20 4,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,d.m 26 28 24,z 7,z 15,z 19,z 21,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l186] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl49: CP f2 f1 (0) ![0,45,45,45,36] := by
  intro v d p z
  have bdC: 0 ≤ l118 v := by
    by_contra! h
    have bad := vB h
    simp only [l118,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.u 14,d.l 17,d.l 19,d.l 21,d.l 25,d.u 30,d.m 6 28 4,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 22 26 18,d.m 22 28 20,d.m 26 28 24,z 7,z 11,z 13,z 15,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l118] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl50: CP f2 f1 (0) ![0,45,45,45,39] := by
  intro v d p z
  have bdC: 0 ≤ l43 v := by
    by_contra! h
    have bad := vB h
    simp only [l43,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 17,d.l 19,d.l 21,d.l 25,d.u 30,d.m 6 28 4,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,d.m 22 28 20,d.m 26 28 24,z 7,z 11,z 13,z 15,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l43] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl51: CP f2 f1 (0) ![0,45,45,45,45] := by
  intro v d p z
  have bdC: 0 ≤ l181 v := by
    by_contra! h
    have bad := vB h
    simp only [l181,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 9,d.l 17,d.u 30,d.m 10 28 8,d.m 12 22 4,d.m 14 18 2,d.m 14 26 10,d.m 14 28 12,d.m 18 28 16,d.m 22 26 18,z 15,z 23,z 27,z 29,z 31,p 0,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l181] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl52: CP f13 f12 (0) ![0,36,39,45,64] := by
  intro v d p z
  have bdC: 0 ≤ l106 v := by
    by_contra! h
    have bad := vB h
    simp only [l106,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 13,d.l 17,d.u 30,d.m 4 18 0,d.m 4 26 0,d.m 13 30 12,d.m 14 22 6,d.m 14 26 10,d.m 20 26 16,d.m 22 24 16,d.m 22 25 16,z 15,z 16,z 19,z 21,z 23,z 25,z 27,z 28,z 29,z 31,p 0,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l106] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl53: CP f13 f12 (0) ![0,36,45,39,64] := by
  intro v d p z
  have bdC: 0 ≤ l156 v := by
    by_contra! h
    have bad := vB h
    simp only [l156,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 13,d.l 17,d.u 30,d.m 4 18 0,d.m 13 30 12,d.m 14 22 6,d.m 14 26 10,d.m 18 20 16,d.m 20 26 16,d.m 22 24 16,d.m 22 25 16,d.m 22 26 18,z 15,z 16,z 19,z 21,z 23,z 27,z 28,z 29,z 31,p 0,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l156] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl54: CP f13 f12 (0) ![0,36,45,45,64] := by
  intro v d p z
  have bdC: 0 ≤ l117 v := by
    by_contra! h
    have bad := vB h
    simp only [l117,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 13,d.l 17,d.u 30,d.m 4 18 0,d.m 4 26 0,d.m 13 30 12,d.m 14 22 6,d.m 14 26 10,d.m 14 29 12,d.m 20 26 16,d.m 22 24 16,d.m 22 25 16,d.m 22 26 18,z 15,z 16,z 19,z 21,z 23,z 27,z 28,z 29,z 31,p 0,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l117] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl55: CP f13 f12 (0) ![0,39,36,45,61] := by
  intro v d p z
  have bdC: 0 ≤ l52 v := by
    by_contra! h
    have bad := vB h
    simp only [l52,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 13,d.l 17,d.u 30,d.m 4 18 0,d.m 4 26 0,d.m 13 30 12,d.m 14 18 2,d.m 14 22 6,d.m 14 26 10,d.m 20 26 16,d.m 21 30 20,d.m 22 24 16,d.m 22 25 16,z 15,z 16,z 19,z 23,z 25,z 27,z 28,z 29,z 31,p 0,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l52] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl56: CP f13 f12 (0) ![0,39,45,36,61] := by
  intro v d p z
  have bdC: 0 ≤ l89 v := by
    by_contra! h
    have bad := vB h
    simp only [l89,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 13,d.l 17,d.u 30,d.m 4 18 0,d.m 6 26 2,d.m 13 30 12,d.m 14 22 6,d.m 14 26 10,d.m 18 20 16,d.m 21 22 20,d.m 22 24 16,d.m 22 25 16,d.m 22 26 18,z 15,z 16,z 19,z 21,z 23,z 27,z 28,z 29,z 31,p 0,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l89] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl57: CP f13 f12 (0) ![0,39,45,45,61] := by
  intro v d p z
  have bdC: 0 ≤ l115 v := by
    by_contra! h
    have bad := vB h
    simp only [l115,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 13,d.l 17,d.u 30,d.m 4 26 0,d.m 6 26 2,d.m 14 22 6,d.m 14 26 10,d.m 14 29 12,d.m 18 20 16,d.m 21 22 20,d.m 22 24 16,d.m 22 25 16,d.m 22 26 18,z 15,z 16,z 19,z 21,z 23,z 27,z 28,z 29,z 31,p 0,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l115] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl58: CP f36 f32 (0) ![0,36,39,64,64] := by
  intro v d p z
  have bdC: 0 ≤ l81 v := by
    by_contra! h
    have bad := vB h
    simp only [l81,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 8,d.l 9,d.l 11,d.l 16,d.l 17,d.l 19,d.u 26,d.u 30,d.m 10 29 8,d.m 12 26 8,d.m 13 30 12,d.m 14 22 6,d.m 14 26 10,d.m 20 26 16,d.m 21 30 20,d.m 22 25 16,d.m 22 26 18,z 15,z 23,z 24,z 25,z 27,z 28,z 29,z 31,p 0,p 2,p 4,bad]
  rw [formW]
  simp only [l81] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl59: CP f36 f32 (0) ![0,36,45,64,64] := by
  intro v d p z
  have bdC: 0 ≤ l121 v := by
    by_contra! h
    have bad := vB h
    simp only [l121,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 8,d.l 9,d.l 11,d.l 16,d.l 17,d.l 19,d.u 26,d.u 30,d.m 10 29 8,d.m 12 26 8,d.m 13 30 12,d.m 14 22 6,d.m 14 25 8,d.m 14 26 10,d.m 20 26 16,d.m 21 30 20,d.m 22 25 16,d.m 22 26 18,z 15,z 23,z 24,z 27,z 28,z 29,z 31,p 0,p 2,p 4,bad]
  rw [formW]
  simp only [l121] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl60: CP f46 f60 (0) ![0,36,39,64,61] := by
  intro v d p z
  have bdC: 0 ≤ l55 v := by
    by_contra! h
    have bad := vB h
    simp only [l55,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 8,d.l 9,d.l 17,d.l 19,d.m 13 30 12,d.m 14 22 6,d.m 14 25 8,d.m 17 30 16,d.m 22 24 16,d.m 22 26 18,d.m 25 30 24,d.m 29 30 28,z 12,z 15,z 23,z 24,z 26,z 27,z 28,z 29,z 31,p 0,p 2,p 4,bad]
  rw [formW]
  simp only [l55] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl61: CP f46 f60 (0) ![0,39,36,61,64] := by
  intro v d p z
  have bdC: 0 ≤ l185 v := by
    by_contra! h
    have bad := vB h
    simp only [l185,wB,wC,wD,wE] at *
    linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 8,d.l 9,d.l 13,d.l 17,d.m 14 22 6,d.m 14 25 8,d.m 14 29 12,d.m 17 30 16,d.m 19 30 18,d.m 22 24 16,d.m 25 30 24,d.m 29 30 28,z 15,z 18,z 23,z 24,z 26,z 27,z 28,z 31,p 0,p 2,p 4,bad]
  rw [formW]
  simp only [l185] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl62: CP f0 fsEmpty (0) ![36,39,45,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l168 v := by
    by_contra! h
    have bad := vB h
    simp only [l168,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 1 30 0,d.m 7 29 5,d.m 7 30 6,d.m 11 29 9,d.m 13 27 9,d.m 13 28 12,d.m 14 23 6,d.m 14 26 10,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 22 6,d.m 15 26 10,d.m 15 27 11,d.m 21 27 17,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l168] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl63: CP f0 fsEmpty (0) ![36,45,39,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l30 v := by
    by_contra! h
    have bad := vB h
    simp only [l30,wA,wB,wC,wD,wE] at *
    linarith only [d.u 26,d.u 31,d.m 1 30 0,d.m 4 27 0,d.m 7 29 5,d.m 11 26 10,d.m 11 29 9,d.m 13 27 9,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 19 25 17,d.m 21 30 20,d.m 22 27 18,d.m 22 29 20,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l30] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl64: CP f0 fsEmpty (0) ![36,45,45,39,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l29 v := by
    by_contra! h
    have bad := vB h
    simp only [l29,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 1 30 0,d.m 7 29 5,d.m 7 30 6,d.m 8 23 0,d.m 11 29 9,d.m 13 27 9,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 22 6,d.m 15 26 10,d.m 15 28 12,d.m 19 21 17,d.m 21 22 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l29] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl65: CP f0 fsEmpty (0) ![36,45,45,45,39] := by
  intro v d p _absent
  have bdC: 0 ≤ l94 v := by
    by_contra! h
    have bad := vB h
    simp only [l94,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 31,d.m 1 30 0,d.m 7 11 3,d.m 7 29 5,d.m 11 13 9,d.m 11 29 9,d.m 14 23 6,d.m 14 27 10,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 26 10,d.m 15 27 11,d.m 15 28 12,d.m 21 30 20,d.m 22 27 18,d.m 22 29 20,d.m 23 25 17,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l94] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl66: CP f0 fsEmpty (0) ![36,45,45,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l135 v := by
    by_contra! h
    have bad := vB h
    simp only [l135,wA,wB,wC,wD,wE] at *
    linarith only [d.u 30,d.u 31,d.m 7 26 2,d.m 7 29 5,d.m 7 30 6,d.m 11 29 9,d.m 11 30 10,d.m 13 26 8,d.m 13 27 9,d.m 13 30 12,d.m 14 21 4,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 22 24 16,d.m 22 27 18,d.m 22 29 20,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l135] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl67: CP f0 fsEmpty (0) ![39,36,45,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l57 v := by
    by_contra! h
    have bad := vB h
    simp only [l57,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 1 30 0,d.m 7 30 6,d.m 11 29 9,d.m 11 30 10,d.m 13 25 9,d.m 13 27 9,d.m 13 28 12,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 26 10,d.m 15 27 11,d.m 21 28 20,d.m 22 27 18,d.m 23 25 17,d.m 23 26 18,d.m 23 27 19,d.m 23 28 20,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l57] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl68: CP f0 fsEmpty (0) ![39,45,36,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l126 v := by
    by_contra! h
    have bad := vB h
    simp only [l126,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 1 30 0,d.m 4 27 0,d.m 7 29 5,d.m 7 30 6,d.m 11 19 3,d.m 11 26 10,d.m 11 29 9,d.m 13 27 9,d.m 14 23 6,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 19 25 17,d.m 21 30 20,d.m 22 27 18,d.m 22 29 20,d.m 23 27 19,d.m 23 29 21,d.m 25 26 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l126] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl69: CP f0 fsEmpty (0) ![39,45,45,36,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l91 v := by
    by_contra! h
    have bad := vB h
    simp only [l91,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 1 30 0,d.m 7 29 5,d.m 7 30 6,d.m 8 23 0,d.m 11 29 9,d.m 11 30 10,d.m 13 27 9,d.m 13 30 12,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 21 17,d.m 21 22 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 29 21,d.m 26 29 24,d.m 27 30 26,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l91] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl70: CP f0 fsEmpty (0) ![39,45,45,45,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l53 v := by
    by_contra! h
    have bad := vB h
    simp only [l53,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 31,d.m 1 30 0,d.m 7 11 3,d.m 7 13 5,d.m 7 29 5,d.m 11 13 9,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,d.m 27 30 26,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l53] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl71: CP f0 fsEmpty (0) ![39,45,45,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l45 v := by
    by_contra! h
    have bad := vB h
    simp only [l45,wA,wB,wC,wD,wE] at *
    linarith only [d.u 30,d.u 31,d.m 7 29 5,d.m 7 30 6,d.m 10 28 8,d.m 11 29 9,d.m 11 30 10,d.m 13 26 8,d.m 13 27 9,d.m 14 19 2,d.m 14 21 4,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 21 30 20,d.m 22 24 16,d.m 22 27 18,d.m 22 29 20,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l45] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl72: CP f0 fsEmpty (0) ![45,36,39,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l134 v := by
    by_contra! h
    have bad := vB h
    simp only [l134,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 4 27 0,d.m 7 30 6,d.m 11 29 9,d.m 11 30 10,d.m 13 25 9,d.m 13 28 12,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 19 25 17,d.m 19 26 18,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 25 26 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l134] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl73: CP f0 fsEmpty (0) ![45,36,45,39,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l26 v := by
    by_contra! h
    have bad := vB h
    simp only [l26,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 7 30 6,d.m 8 23 0,d.m 11 29 9,d.m 11 30 10,d.m 13 25 9,d.m 13 28 12,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 19 30 18,d.m 21 22 20,d.m 21 28 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l26] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl74: CP f0 fsEmpty (0) ![45,36,45,45,39] := by
  intro v d p _absent
  have bdC: 0 ≤ l33 v := by
    by_contra! h
    have bad := vB h
    simp only [l33,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 29,d.u 31,d.m 7 30 6,d.m 11 13 9,d.m 11 30 10,d.m 13 28 12,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 25 30 24,d.m 26 29 24,d.m 27 30 26,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l33] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl75: CP f0 fsEmpty (0) ![45,36,45,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l128 v := by
    by_contra! h
    have bad := vB h
    simp only [l128,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 7 30 6,d.m 10 29 8,d.m 11 29 9,d.m 11 30 10,d.m 13 19 1,d.m 13 25 9,d.m 13 28 12,d.m 14 21 4,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 19 30 18,d.m 21 24 16,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l128] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl76: CP f0 fsEmpty (0) ![45,39,36,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l28 v := by
    by_contra! h
    have bad := vB h
    simp only [l28,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 4 27 0,d.m 7 30 6,d.m 11 26 10,d.m 11 29 9,d.m 11 30 10,d.m 13 28 12,d.m 13 30 12,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 25 17,d.m 19 26 18,d.m 21 30 20,d.m 22 27 18,d.m 23 27 19,d.m 23 29 21,d.m 25 26 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l28] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl77: CP f0 fsEmpty (0) ![45,39,45,36,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l155 v := by
    by_contra! h
    have bad := vB h
    simp only [l155,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 7 29 5,d.m 7 30 6,d.m 8 23 0,d.m 11 29 9,d.m 11 30 10,d.m 13 28 12,d.m 14 27 10,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 19 21 17,d.m 19 30 18,d.m 21 22 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l155] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl78: CP f0 fsEmpty (0) ![45,39,45,45,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l80 v := by
    by_contra! h
    have bad := vB h
    simp only [l80,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 29,d.u 31,d.m 7 11 3,d.m 7 30 6,d.m 11 13 9,d.m 11 30 10,d.m 13 28 12,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,d.m 27 30 26,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l80] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl79: CP f0 fsEmpty (0) ![45,39,45,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l95 v := by
    by_contra! h
    have bad := vB h
    simp only [l95,wA,wB,wC,wD,wE] at *
    linarith only [d.u 29,d.u 31,d.m 7 30 6,d.m 10 29 8,d.m 11 29 9,d.m 11 30 10,d.m 13 19 1,d.m 13 25 9,d.m 13 28 12,d.m 14 21 4,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 19 30 18,d.m 21 24 16,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 28 20,d.m 23 29 21,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l95] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl80: CP f0 fsEmpty (0) ![45,45,36,39,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l114 v := by
    by_contra! h
    have bad := vB h
    simp only [l114,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 4 27 0,d.m 7 30 6,d.m 8 23 0,d.m 11 29 9,d.m 11 30 10,d.m 13 30 12,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 25 17,d.m 19 26 18,d.m 19 30 18,d.m 21 22 20,d.m 21 30 20,d.m 23 27 19,d.m 23 29 21,d.m 25 26 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l114] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl81: CP f0 fsEmpty (0) ![45,45,36,45,39] := by
  intro v d p _absent
  have bdC: 0 ≤ l175 v := by
    by_contra! h
    have bad := vB h
    simp only [l175,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 31,d.m 4 27 0,d.m 7 13 5,d.m 7 30 6,d.m 11 13 9,d.m 11 19 3,d.m 11 30 10,d.m 14 23 6,d.m 14 27 10,d.m 14 29 12,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 25 17,d.m 19 26 18,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 27 19,d.m 23 29 21,d.m 25 26 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l175] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl82: CP f0 fsEmpty (0) ![45,45,36,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l119 v := by
    by_contra! h
    have bad := vB h
    simp only [l119,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 3 30 2,d.m 7 30 6,d.m 11 17 1,d.m 11 19 3,d.m 11 26 10,d.m 11 29 9,d.m 11 30 10,d.m 13 26 8,d.m 13 27 9,d.m 13 30 12,d.m 14 23 6,d.m 14 27 10,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 17 26 16,d.m 19 25 17,d.m 21 30 20,d.m 22 27 18,d.m 23 27 19,d.m 23 29 21,d.m 25 26 24,d.m 26 29 24,d.m 27 29 25,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l119] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl83: CP f0 fsEmpty (0) ![45,45,39,36,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l139 v := by
    by_contra! h
    have bad := vB h
    simp only [l139,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 4 27 0,d.m 7 29 5,d.m 7 30 6,d.m 8 23 0,d.m 11 29 9,d.m 11 30 10,d.m 13 27 9,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 25 17,d.m 19 30 18,d.m 21 22 20,d.m 22 27 18,d.m 23 27 19,d.m 23 29 21,d.m 25 26 24,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l139] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl84: CP f0 fsEmpty (0) ![45,45,39,45,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l37 v := by
    by_contra! h
    have bad := vB h
    simp only [l37,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 31,d.m 4 27 0,d.m 7 13 5,d.m 7 30 6,d.m 11 13 9,d.m 11 19 3,d.m 11 30 10,d.m 14 23 6,d.m 14 27 10,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 19 25 17,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 27 19,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,d.m 27 30 26,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l37] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl85: CP f0 fsEmpty (0) ![45,45,39,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l107 v := by
    by_contra! h
    have bad := vB h
    simp only [l107,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 7 26 2,d.m 7 30 6,d.m 11 17 1,d.m 11 19 3,d.m 11 29 9,d.m 11 30 10,d.m 13 19 1,d.m 13 26 8,d.m 13 27 9,d.m 13 30 12,d.m 14 19 2,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 17 30 16,d.m 19 25 17,d.m 21 30 20,d.m 22 27 18,d.m 23 27 19,d.m 23 29 21,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l107] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl86: CP f0 fsEmpty (0) ![45,45,45,36,39] := by
  intro v d p _absent
  have bdC: 0 ≤ l85 v := by
    by_contra! h
    have bad := vB h
    simp only [l85,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 31,d.m 7 11 3,d.m 7 30 6,d.m 8 23 0,d.m 11 13 9,d.m 11 29 9,d.m 11 30 10,d.m 14 27 10,d.m 14 29 12,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 21 17,d.m 19 30 18,d.m 21 22 20,d.m 22 27 18,d.m 23 27 19,d.m 23 29 21,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l85] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl87: CP f0 fsEmpty (0) ![45,45,45,36,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l184 v := by
    by_contra! h
    have bad := vB h
    simp only [l184,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 7 17 1,d.m 7 26 2,d.m 7 29 5,d.m 7 30 6,d.m 11 29 9,d.m 11 30 10,d.m 13 27 9,d.m 13 30 12,d.m 14 21 4,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 25 9,d.m 15 27 11,d.m 15 28 12,d.m 17 30 16,d.m 19 21 17,d.m 19 22 18,d.m 19 30 18,d.m 21 22 20,d.m 23 27 19,d.m 23 29 21,d.m 23 30 22,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l184] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl88: CP f0 fsEmpty (0) ![45,45,45,39,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l83 v := by
    by_contra! h
    have bad := vB h
    simp only [l83,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 31,d.m 7 11 3,d.m 7 13 5,d.m 7 30 6,d.m 11 13 9,d.m 11 30 10,d.m 14 27 10,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 21 17,d.m 19 30 18,d.m 21 22 20,d.m 21 30 20,d.m 22 27 18,d.m 23 27 19,d.m 23 29 21,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l83] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl89: CP f0 fsEmpty (0) ![45,45,45,39,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l174 v := by
    by_contra! h
    have bad := vB h
    simp only [l174,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 7 26 2,d.m 7 29 5,d.m 7 30 6,d.m 11 29 9,d.m 11 30 10,d.m 13 19 1,d.m 13 27 9,d.m 14 21 4,d.m 14 27 10,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 17 30 16,d.m 19 21 17,d.m 19 22 18,d.m 19 30 18,d.m 21 22 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 29 21,d.m 25 30 24,d.m 26 29 24,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l174] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl90: CP f0 fsEmpty (0) ![45,45,45,45,36] := by
  intro v d p _absent
  have bdC: 0 ≤ l189 v := by
    by_contra! h
    have bad := vB h
    simp only [l189,wA,wB,wC,wD,wE] at *
    linarith only [d.u 15,d.u 31,d.m 5 11 1,d.m 7 10 2,d.m 7 11 3,d.m 7 13 5,d.m 7 14 6,d.m 10 13 8,d.m 11 13 9,d.m 11 14 10,d.m 11 30 10,d.m 14 21 4,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,d.m 27 30 26,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l189] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl91: CP f0 fsEmpty (0) ![45,45,45,45,39] := by
  intro v d p _absent
  have bdC: 0 ≤ l146 v := by
    by_contra! h
    have bad := vB h
    simp only [l146,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 5 11 1,d.m 7 10 2,d.m 7 11 3,d.m 7 13 5,d.m 7 30 6,d.m 10 29 8,d.m 11 13 9,d.m 11 30 10,d.m 14 21 4,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 15 28 12,d.m 19 30 18,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,d.m 27 30 26,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l146] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl92: CP f0 fsEmpty (0) ![45,45,45,45,45] := by
  intro v d p _absent
  have bdC: 0 ≤ l157 v := by
    by_contra! h
    have bad := vB h
    simp only [l157,wA,wB,wC,wD,wE] at *
    linarith only [d.u 31,d.m 7 30 6,d.m 10 29 8,d.m 11 29 9,d.m 11 30 10,d.m 13 19 1,d.m 13 27 9,d.m 14 19 2,d.m 14 21 4,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 28 12,d.m 17 30 16,d.m 21 30 20,d.m 22 27 18,d.m 23 25 17,d.m 23 27 19,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,p 0,p 1,p 2,p 4,p 8,p 16,bad]
  rw [formW]
  simp only [l157] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl93: CP f7 f5 (0) ![36,39,45,45,64] := by
  intro v d p z
  have bdC: 0 ≤ l182 v := by
    by_contra! h
    have bad := vB h
    simp only [l182,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 10,d.l 12,d.u 31,d.m 4 27 0,d.m 7 27 3,d.m 7 29 5,d.m 11 29 9,d.m 13 23 5,d.m 13 25 9,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 25 9,d.m 18 21 16,d.m 19 22 18,d.m 19 28 16,d.m 21 22 20,d.m 21 26 16,d.m 22 25 16,d.m 23 25 17,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l182] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl94: CP f7 f5 (0) ![36,45,39,45,64] := by
  intro v d p z
  have bdC: 0 ≤ l101 v := by
    by_contra! h
    have bad := vB h
    simp only [l101,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 9,d.l 10,d.l 12,d.u 31,d.m 4 27 0,d.m 7 27 3,d.m 7 29 5,d.m 11 29 9,d.m 13 23 5,d.m 14 23 6,d.m 15 21 5,d.m 15 25 9,d.m 19 22 18,d.m 19 28 16,d.m 21 22 20,d.m 21 26 16,d.m 22 25 16,d.m 23 25 17,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,z 20,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l101] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl95: CP f7 f5 (0) ![36,45,45,39,64] := by
  intro v d p z
  have bdC: 0 ≤ l138 v := by
    by_contra! h
    have bad := vB h
    simp only [l138,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 9,d.l 10,d.l 12,d.u 31,d.m 4 27 0,d.m 7 27 3,d.m 11 29 9,d.m 13 23 5,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 25 9,d.m 18 21 16,d.m 19 22 18,d.m 21 22 20,d.m 21 26 16,d.m 22 25 16,d.m 23 25 17,d.m 23 27 19,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l138] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl96: CP f7 f5 (0) ![36,45,45,45,64] := by
  intro v d p z
  have bdC: 0 ≤ l70 v := by
    by_contra! h
    have bad := vB h
    simp only [l70,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 9,d.l 10,d.l 12,d.u 31,d.m 4 27 0,d.m 7 27 3,d.m 11 29 9,d.m 13 23 5,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 25 9,d.m 19 22 18,d.m 19 28 16,d.m 21 22 20,d.m 21 26 16,d.m 22 25 16,d.m 23 25 17,d.m 23 29 21,d.m 26 29 24,d.m 27 28 24,d.m 27 29 25,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l70] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl97: CP f7 f5 (0) ![39,36,45,45,61] := by
  intro v d p z
  have bdC: 0 ≤ l165 v := by
    by_contra! h
    have bad := vB h
    simp only [l165,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 10,d.l 12,d.u 31,d.m 4 25 0,d.m 7 27 3,d.m 11 29 9,d.m 13 25 9,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 25 9,d.m 19 22 18,d.m 19 28 16,d.m 20 25 16,d.m 21 26 16,d.m 21 30 20,d.m 22 25 16,d.m 23 25 17,d.m 23 27 19,d.m 23 29 21,d.m 27 28 24,d.m 27 29 25,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l165] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl98: CP f7 f5 (0) ![39,45,36,45,61] := by
  intro v d p z
  have bdC: 0 ≤ l25 v := by
    by_contra! h
    have bad := vB h
    simp only [l25,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 10,d.l 12,d.u 31,d.m 4 27 0,d.m 7 27 3,d.m 11 29 9,d.m 13 23 5,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 25 9,d.m 19 22 18,d.m 19 28 16,d.m 21 22 20,d.m 21 26 16,d.m 22 25 16,d.m 23 25 17,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,d.m 27 28 24,d.m 27 29 25,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l25] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl99: CP f7 f5 (0) ![39,45,45,36,61] := by
  intro v d p z
  have bdC: 0 ≤ l69 v := by
    by_contra! h
    have bad := vB h
    simp only [l69,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 9,d.l 10,d.l 12,d.u 31,d.m 4 27 0,d.m 7 27 3,d.m 11 29 9,d.m 13 23 5,d.m 14 23 6,d.m 15 19 3,d.m 15 21 5,d.m 15 25 9,d.m 18 21 16,d.m 19 22 18,d.m 21 22 20,d.m 21 26 16,d.m 22 25 16,d.m 23 25 17,d.m 23 27 19,d.m 23 29 21,d.m 26 29 24,d.m 27 28 24,d.m 27 29 25,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l69] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl100: CP f7 f5 (0) ![39,45,45,45,61] := by
  intro v d p z
  have bdC: 0 ≤ l170 v := by
    by_contra! h
    have bad := vB h
    simp only [l170,wA,wB,wC,wD,wE] at *
    linarith only [d.l 3,d.l 6,d.l 10,d.l 12,d.u 31,d.m 4 27 0,d.m 7 27 3,d.m 11 29 9,d.m 13 23 5,d.m 14 23 6,d.m 14 27 10,d.m 15 19 3,d.m 15 21 5,d.m 15 27 11,d.m 19 22 18,d.m 19 28 16,d.m 21 26 16,d.m 22 25 16,d.m 23 25 17,d.m 23 26 18,d.m 23 28 20,d.m 23 29 21,d.m 26 29 24,d.m 27 29 25,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
  rw [formW]
  simp only [l170] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl101: CP f14 f11 (0) ![36,39,45,64,64] := by
  intro v d p z
  have bdC: 0 ≤ l72 v := by
    by_contra! h
    have bad := vB h
    simp only [l72,wA,wB,wC,wD,wE] at *
    linarith only [d.l 6,d.l 8,d.l 10,d.l 14,d.l 20,d.u 31,d.m 2 29 0,d.m 4 27 0,d.m 9 24 8,d.m 11 23 3,d.m 13 23 5,d.m 14 25 8,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 23 7,d.m 17 30 16,d.m 22 27 18,d.m 22 29 20,d.m 23 27 19,d.m 23 29 21,d.m 29 30 28,z 26,z 28,p 0,p 1,p 2,p 4,p 9,p 17,bad]
  rw [formW]
  simp only [l72] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl102: CP f14 f11 (0) ![36,45,39,64,64] := by
  intro v d p z
  have bdC: 0 ≤ l109 v := by
    by_contra! h
    have bad := vB h
    simp only [l109,wA,wB,wC,wD,wE] at *
    linarith only [d.l 6,d.l 10,d.l 14,d.l 20,d.u 31,d.m 2 29 0,d.m 4 27 0,d.m 9 24 8,d.m 9 30 8,d.m 11 23 3,d.m 13 23 5,d.m 14 25 8,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 23 7,d.m 17 30 16,d.m 22 27 18,d.m 22 29 20,d.m 23 27 19,d.m 23 29 21,d.m 27 30 26,z 26,z 28,p 0,p 1,p 2,p 4,p 9,p 17,bad]
  rw [formW]
  simp only [l109] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl103: CP f14 f11 (0) ![36,45,45,64,64] := by
  intro v d p z
  have bdC: 0 ≤ l65 v := by
    by_contra! h
    have bad := vB h
    simp only [l65,wA,wB,wC,wD,wE] at *
    linarith only [d.l 6,d.l 10,d.l 12,d.l 16,d.l 20,d.u 31,d.m 2 29 0,d.m 4 27 0,d.m 10 29 8,d.m 11 23 3,d.m 13 23 5,d.m 13 26 8,d.m 14 25 8,d.m 14 29 12,d.m 15 19 3,d.m 15 21 5,d.m 15 23 7,d.m 22 25 16,d.m 22 27 18,d.m 23 24 16,d.m 23 26 18,d.m 23 27 19,d.m 23 29 21,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 9,p 17,bad]
  rw [formW]
  simp only [l65] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl104: CP f20 f18 (0) ![36,39,45,64,61] := by
  intro v d p z
  have bdC: 0 ≤ l178 v := by
    by_contra! h
    have bad := vB h
    simp only [l178,wA,wB,wC,wD,wE] at *
    linarith only [d.l 5,d.l 6,d.l 8,d.l 12,d.l 17,d.l 20,d.u 31,d.m 11 19 3,d.m 11 23 3,d.m 13 14 12,d.m 13 23 5,d.m 14 27 10,d.m 15 22 6,d.m 15 23 7,d.m 15 27 11,d.m 15 28 12,d.m 18 24 16,d.m 18 29 16,d.m 21 27 17,d.m 27 29 25,z 14,z 25,z 26,z 28,z 29,z 30,p 0,p 1,p 2,p 4,p 9,p 18,bad]
  rw [formW]
  simp only [l178] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl105: CP f20 f18 (0) ![39,36,45,61,64] := by
  intro v d p z
  have bdC: 0 ≤ l98 v := by
    by_contra! h
    have bad := vB h
    simp only [l98,wA,wB,wC,wD,wE] at *
    linarith only [d.l 5,d.l 6,d.l 8,d.l 10,d.l 12,d.l 20,d.u 31,d.m 11 19 3,d.m 11 23 3,d.m 13 23 5,d.m 14 27 10,d.m 15 22 6,d.m 15 23 7,d.m 15 27 11,d.m 18 29 16,d.m 21 22 20,d.m 21 27 17,d.m 23 24 16,d.m 23 28 20,d.m 27 29 25,z 21,z 25,z 26,z 28,z 29,z 30,p 0,p 1,p 2,p 4,p 9,p 18,bad]
  rw [formW]
  simp only [l98] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma dl106: CP f28 f27 (0) ![36,39,64,64,61] := by
  intro v d p z
  have bdC: 0 ≤ l108 v := by
    by_contra! h
    have bad := vB h
    simp only [l108,wA,wB,wC,wD,wE] at *
    linarith only [d.l 6,d.l 10,d.l 16,d.l 24,d.u 31,d.m 5 14 4,d.m 5 30 4,d.m 7 27 3,d.m 9 26 8,d.m 9 30 8,d.m 11 23 3,d.m 13 22 4,d.m 13 30 12,d.m 14 23 6,d.m 15 19 3,d.m 15 22 6,d.m 15 26 10,d.m 15 27 11,d.m 21 27 17,d.m 23 25 17,d.m 23 28 20,z 21,z 25,z 28,z 29,z 30,p 0,p 1,p 2,p 5,p 9,p 18,bad]
  rw [formW]
  simp only [l108] at bdC
  linarith only [bdC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def doubleCatalog: List ((Fin 5 → ℕ) × (Fin 5 → ℤ)) :=
  [(![0,0,0,0,0], ![0,0,0,0,0]),
   (![0,0,0,0,16], ![0,0,0,0,36]),
   (![0,0,0,0,16], ![0,0,0,0,39]),
   (![0,0,0,0,16], ![0,0,0,0,45]),
   (![0,0,0,8,16], ![0,0,0,36,39]),
   (![0,0,0,8,16], ![0,0,0,36,45]),
   (![0,0,0,8,16], ![0,0,0,39,36]),
   (![0,0,0,8,16], ![0,0,0,39,45]),
   (![0,0,0,8,16], ![0,0,0,45,36]),
   (![0,0,0,8,16], ![0,0,0,45,39]),
   (![0,0,0,8,16], ![0,0,0,45,45]),
   (![0,0,0,8,24], ![0,0,0,36,64]),
   (![0,0,0,8,24], ![0,0,0,39,61]),
   (![0,0,4,8,16], ![0,0,36,39,45]),
   (![0,0,4,8,16], ![0,0,36,45,39]),
   (![0,0,4,8,16], ![0,0,36,45,45]),
   (![0,0,4,8,16], ![0,0,39,36,45]),
   (![0,0,4,8,16], ![0,0,39,45,36]),
   (![0,0,4,8,16], ![0,0,39,45,45]),
   (![0,0,4,8,16], ![0,0,45,36,39]),
   (![0,0,4,8,16], ![0,0,45,36,45]),
   (![0,0,4,8,16], ![0,0,45,39,36]),
   (![0,0,4,8,16], ![0,0,45,39,45]),
   (![0,0,4,8,16], ![0,0,45,45,36]),
   (![0,0,4,8,16], ![0,0,45,45,39]),
   (![0,0,4,8,16], ![0,0,45,45,45]),
   (![0,0,4,8,20], ![0,0,36,39,64]),
   (![0,0,4,8,20], ![0,0,36,45,64]),
   (![0,0,4,8,20], ![0,0,39,36,61]),
   (![0,0,4,8,20], ![0,0,39,45,61]),
   (![0,0,4,12,20], ![0,0,36,64,64]),
   (![0,2,4,8,16], ![0,36,39,45,45]),
   (![0,2,4,8,16], ![0,36,45,39,45]),
   (![0,2,4,8,16], ![0,36,45,45,39]),
   (![0,2,4,8,16], ![0,36,45,45,45]),
   (![0,2,4,8,16], ![0,39,36,45,45]),
   (![0,2,4,8,16], ![0,39,45,36,45]),
   (![0,2,4,8,16], ![0,39,45,45,36]),
   (![0,2,4,8,16], ![0,39,45,45,45]),
   (![0,2,4,8,16], ![0,45,36,39,45]),
   (![0,2,4,8,16], ![0,45,36,45,39]),
   (![0,2,4,8,16], ![0,45,36,45,45]),
   (![0,2,4,8,16], ![0,45,39,36,45]),
   (![0,2,4,8,16], ![0,45,39,45,36]),
   (![0,2,4,8,16], ![0,45,39,45,45]),
   (![0,2,4,8,16], ![0,45,45,36,39]),
   (![0,2,4,8,16], ![0,45,45,36,45]),
   (![0,2,4,8,16], ![0,45,45,39,36]),
   (![0,2,4,8,16], ![0,45,45,39,45]),
   (![0,2,4,8,16], ![0,45,45,45,36]),
   (![0,2,4,8,16], ![0,45,45,45,39]),
   (![0,2,4,8,16], ![0,45,45,45,45]),
   (![0,2,4,8,18], ![0,36,39,45,64]),
   (![0,2,4,8,18], ![0,36,45,39,64]),
   (![0,2,4,8,18], ![0,36,45,45,64]),
   (![0,2,4,8,18], ![0,39,36,45,61]),
   (![0,2,4,8,18], ![0,39,45,36,61]),
   (![0,2,4,8,18], ![0,39,45,45,61]),
   (![0,2,4,10,18], ![0,36,39,64,64]),
   (![0,2,4,10,18], ![0,36,45,64,64]),
   (![0,2,4,10,20], ![0,36,39,64,61]),
   (![0,2,4,10,20], ![0,39,36,61,64]),
   (![1,2,4,8,16], ![36,39,45,45,45]),
   (![1,2,4,8,16], ![36,45,39,45,45]),
   (![1,2,4,8,16], ![36,45,45,39,45]),
   (![1,2,4,8,16], ![36,45,45,45,39]),
   (![1,2,4,8,16], ![36,45,45,45,45]),
   (![1,2,4,8,16], ![39,36,45,45,45]),
   (![1,2,4,8,16], ![39,45,36,45,45]),
   (![1,2,4,8,16], ![39,45,45,36,45]),
   (![1,2,4,8,16], ![39,45,45,45,36]),
   (![1,2,4,8,16], ![39,45,45,45,45]),
   (![1,2,4,8,16], ![45,36,39,45,45]),
   (![1,2,4,8,16], ![45,36,45,39,45]),
   (![1,2,4,8,16], ![45,36,45,45,39]),
   (![1,2,4,8,16], ![45,36,45,45,45]),
   (![1,2,4,8,16], ![45,39,36,45,45]),
   (![1,2,4,8,16], ![45,39,45,36,45]),
   (![1,2,4,8,16], ![45,39,45,45,36]),
   (![1,2,4,8,16], ![45,39,45,45,45]),
   (![1,2,4,8,16], ![45,45,36,39,45]),
   (![1,2,4,8,16], ![45,45,36,45,39]),
   (![1,2,4,8,16], ![45,45,36,45,45]),
   (![1,2,4,8,16], ![45,45,39,36,45]),
   (![1,2,4,8,16], ![45,45,39,45,36]),
   (![1,2,4,8,16], ![45,45,39,45,45]),
   (![1,2,4,8,16], ![45,45,45,36,39]),
   (![1,2,4,8,16], ![45,45,45,36,45]),
   (![1,2,4,8,16], ![45,45,45,39,36]),
   (![1,2,4,8,16], ![45,45,45,39,45]),
   (![1,2,4,8,16], ![45,45,45,45,36]),
   (![1,2,4,8,16], ![45,45,45,45,39]),
   (![1,2,4,8,16], ![45,45,45,45,45]),
   (![1,2,4,8,17], ![36,39,45,45,64]),
   (![1,2,4,8,17], ![36,45,39,45,64]),
   (![1,2,4,8,17], ![36,45,45,39,64]),
   (![1,2,4,8,17], ![36,45,45,45,64]),
   (![1,2,4,8,17], ![39,36,45,45,61]),
   (![1,2,4,8,17], ![39,45,36,45,61]),
   (![1,2,4,8,17], ![39,45,45,36,61]),
   (![1,2,4,8,17], ![39,45,45,45,61]),
   (![1,2,4,9,17], ![36,39,45,64,64]),
   (![1,2,4,9,17], ![36,45,39,64,64]),
   (![1,2,4,9,17], ![36,45,45,64,64]),
   (![1,2,4,9,18], ![36,39,45,64,61]),
   (![1,2,4,9,18], ![39,36,45,61,64]),
   (![1,2,5,9,18], ![36,39,64,64,61])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem double_catalog_bound (F: Finset (Finset (Fin 5))) (M: Fin 5 → ℕ)
    (w: Fin 5 → ℤ) (chart: Chart F M) (member: (M,w) ∈ doubleCatalog) :
    0 ≤ ∑ i: Fin 5, (w i: ℝ) * delta F univ i := by
  rw [← form_eq]
  have d := closedMarks_of_family F chart.closed
  suffices 0 ≤ form (mark F) w by exact_mod_cast this
  simp only [doubleCatalog, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl0 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl1 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl2 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl3 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl4 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl5 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl6 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl7 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl8 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl9 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl10 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl11 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl12 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl13 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl14 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl15 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl16 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl17 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl18 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl19 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl20 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl21 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl22 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl23 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl24 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl25 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl26 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl27 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl28 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl29 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl30 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl31 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl32 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl33 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl34 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl35 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl36 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl37 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl38 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl39 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl40 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl41 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl42 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl43 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl44 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl45 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl46 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl47 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl48 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl49 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl50 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl51 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl52 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl53 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl54 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl55 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl56 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl57 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl58 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl59 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl60 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl61 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl62 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl63 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl64 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl65 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl66 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl67 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl68 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl69 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl70 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl71 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl72 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl73 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl74 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl75 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl76 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl77 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl78 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl79 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl80 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl81 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl82 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl83 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl84 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl85 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl86 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl87 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl88 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl89 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl90 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl91 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl92 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl93 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl94 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl95 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl96 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl97 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl98 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl99 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl100 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl101 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl102 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl103 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl104 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl105 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact dl106 _ d (chart.forced _ (by decide)) (chart.banned _ (by decide))
end WFrankl.TraceCert
namespace WFrankl
open Finset
theorem canonical_of_mixed_stars
    (remaining: ∀ {n m: ℕ} (F: Finset (Finset (Fin n))) (U: Finset (Fin n))
      (x: Fin n → ℝ) (d: Cores (complementFamily F U) U),
      (∀ A ∈ F, A ⊆ U) → U ∈ F → U.Nonempty → 0 < m → U.card - m = 5 →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ i, 0 < x i) →
      (∀ i ∈ U, (d.M i).card = 3 → ∀ j ∈ d.M i, d.M j = d.M i) →
      (∀ p ∈ U, d.M p = {p} → (leaves d p).card ≤ 6) →
      (∃ p ∈ U, d.M p = {p} ∧ (leaves d p).Nonempty) →
      (∀ p ∈ U, d.M p = {p} → (leaves d p).Nonempty →
        ∃ i ∈ U, i ∉ leaves d p ∧ d.M i ≠ {i}) →
      ∃ k ∈ U, 0 ≤ margin F m (monomial x) k): OMA.R_mo_514705_R2_H2_R1.H1 := by
  apply canonical_of_small_stars
  intro n m F U x d cover uin up mpos gap closed xp trip cap has
  classical
  by_cases mixed: ∀ p ∈ U, d.M p = {p} → (leaves d p).Nonempty →
      ∃ i ∈ U, i ∉ leaves d p ∧ d.M i ≠ {i}
  · exact remaining F U x d cover uin up mpos gap closed xp trip cap has mixed
  push Not at mixed
  obtain ⟨p,pu,root,_,ordinary⟩ := mixed
  let K := leaves d p
  let G := complementFamily F U
  have star: Star G p K := leaf_star d pu root
  have ku: K ⊆ U := filter_subset _ _
  have ord: ∀ i ∈ U, i ∉ K → {i} ∈ G := by
    intro i hi nk
    exact (ordinary i hi nk) ▸ d.member i hi
  by_cases low: K.card ≤ 3
  · exact one_star_weighted_witness cover uin up closed rfl star ord low gap _ (fun B => prod_nonneg fun i _ => (xp i).le)
  by_cases four: K.card = 4
  · exact four_leaf_witness cover uin up closed rfl star ku ord four gap x (fun i => (xp i).le)
  · exact medium_witness cover uin closed rfl star pu ku ord (by omega) gap x (fun i => (xp i).le)
end WFrankl
namespace WFrankl
open Finset TraceCert
variable {α: Type*} [DecidableEq α]
theorem catalog_witness {F: Finset (Finset α)} {U: Finset α} (cover: ∀ A ∈ F, A ⊆ U)
    (w: α → ℝ) (wn: ∀ k ∈ U, 0 ≤ w k) (wp: ∃ k ∈ U, 0 < w k)
    {m: ℕ} (size: U.card-m=5) (c: Finset α → ℝ) (cn: ∀ B, 0 ≤ c B)
    (charts: ∀ T ⊆ U, T.card = 5 →
      ∃ (u: Fin 5 ↪ α) (M: Fin 5 → ℕ) (b: Fin 5 → ℤ),
        univ.map u = T ∧
        let H := univ.filter (fun A: Finset (Fin 5) => A.map u ∈ complementFamily F U)
        Chart H M ∧ ((M,b) ∈ singleCatalog ∨ (M,b) ∈ doubleCatalog) ∧
        ∀ i, (b i: ℝ) = w (u i) ∨ (b i: ℝ) ≤ w (u i) ∧ ∀ A ∈ H, i ∉ A) :
    ∃ k ∈ U, 0 ≤ margin F m c k := by
  apply witness_of_raw cover c cn w wn wp
  intro B hB
  have ⟨bu,bc⟩ := mem_powersetCard.mp hB
  let T := U \ B
  have t5: T.card = 5 := by dsimp [T]; rw [card_sdiff_of_subset bu,bc]; exact size
  obtain ⟨u,M,b,ut,hc,cat,we⟩ := charts T sdiff_subset t5
  let G := complementFamily F U
  let H := univ.filter (fun A: Finset (Fin 5) => A.map u ∈ G)
  have lower: 0 ≤ ∑ i: Fin 5, (b i: ℝ) * delta H univ i :=
    cat.elim (single_catalog_bound H M b hc) (double_catalog_bound H M b hc)
  change 0 ≤ ∑ k ∈ T, w k * delta G T k
  rw [← ut, Finset.sum_map]
  apply lower.trans
  apply Finset.sum_le_sum
  intro i _
  rw [← pullback G u i]
  rcases we i with eq | ⟨le,miss⟩
  · rw [eq]
  · apply mul_le_mul_of_nonneg_right le
    unfold delta
    apply Finset.sum_nonneg
    intro A ha
    simp [miss A (mem_filter.mp ha).1]
end WFrankl
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
def lIndices (M: Fin 5 → ℕ): Finset (Fin 5) :=
  univ.filter (fun i => ∃ j ∈ cell (M i), cell (M j) ≠ cell (M i))
def rCell (M: Fin 5 → ℕ) (i: Fin 5) := (cell (M i)).erase i
def possible (M: Fin 5 → ℕ) := univ.filter (fun i => i ∈ lIndices M ∨ cell (M i) = ∅)
def foreign (M: Fin 5 → ℕ) (k: Fin 5) := (lIndices M).filter (fun i => rCell M i ≠ rCell M k)
def siblings (M: Fin 5 → ℕ) (k: Fin 5) := (lIndices M).filter (fun i => rCell M i = rCell M k)
theorem Fits.active_iff {d: Cores G U} {u: Fin 5 ↪ α} {M: Fin 5 → ℕ} (f: Fits d u M) (i: Fin 5) :
    cell (M i) ≠ ∅ ↔ d.M (u i) ⊆ univ.map u := by
  constructor
  · intro non
    by_contra miss
    exact non (f.inactive i miss)
  · intro yes zero
    have eq := f.active i yes
    change (cell (M i)).map u = _ at eq
    rw [zero,map_empty] at eq
    have bad: u i ∈ (∅: Finset α) := eq ▸ d.point _ (f.support i)
    simpa using bad
theorem Fits.size {d: Cores G U} {u: Fin 5 ↪ α} {M: Fin 5 → ℕ} (f: Fits d u M) {i: Fin 5}
    (act: cell (M i) ≠ ∅): (cell (M i)).card = (d.M (u i)).card := by
  exact (Finset.card_map u).symm.trans (congrArg Finset.card (f.active i ((f.active_iff i).mp act)))
theorem Fits.leaf_iff {d: Cores G U} (tr: TriplePure d) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ}
    (f: Fits d u M) (i: Fin 5) :
    i ∈ lIndices M ↔ IsLeaf d (u i) ∧ cell (M i) ≠ ∅ := by
  constructor
  · intro h
    obtain ⟨j,hj,ne⟩ := (mem_filter.mp h).2
    have act := (show (cell (M i)).Nonempty from ⟨j,hj⟩).ne_empty
    have si := (f.active_iff i).mp act
    have eq := f.active i si
    have ji: u j ∈ d.M (u i) := eq ▸ mem_map_of_mem u hj
    have sj := (d.least _ (f.support j) _ (d.member _ (f.support i)) ji).trans si
    have eqj := f.active j sj
    rcases pure_or_leaf d tr (f.support i) with pure | leaf
    · exact (ne (map_injective u (eqj.trans ((pure _ ji).trans eq.symm)))).elim
    · exact ⟨leaf,act⟩
  · rintro ⟨leaf,act⟩
    have si := (f.active_iff i).mp act
    have eq := f.active i si
    obtain ⟨_,ne,core⟩ := leaf_core d leaf
    have pi: owner d (u i) ∈ d.M (u i) := core ▸ mem_insert_self _ _
    obtain ⟨j,_,ej⟩ := mem_map.mp (si pi)
    have root := (owner_spec d leaf).2.1
    have sj: d.M (u j) ⊆ univ.map u := by rw [ej,root]; exact singleton_subset_iff.mpr (si pi)
    have eqj := f.active j sj
    refine mem_filter.mpr ⟨mem_univ _,j,?_,?_⟩
    · have h: u j ∈ (cell (M i)).map u := eq ▸ ej ▸ pi
      simpa using h
    · intro same
      have ex: d.M (u j) = d.M (u i) := eqj.symm.trans ((congrArg (fun A: Finset (Fin 5) => A.map u) same).trans eq)
      rw [ej,root,core] at ex
      have inc: u i ∈ ({owner d (u i)}: Finset α) := ex ▸ by simp
      exact ne (mem_singleton.mp inc)
theorem Fits.root_of_leaf {d: Cores G U} (tr: TriplePure d) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ}
    (f: Fits d u M) {i: Fin 5} (h: i ∈ lIndices M) :
    (rCell M i).map u = {owner d (u i)} := by
  obtain ⟨leaf,act⟩ := (f.leaf_iff tr i).mp h
  have eq := f.active i ((f.active_iff i).mp act)
  obtain ⟨_,ne,core⟩ := leaf_core d leaf
  change ((cell (M i)).erase i).map u = _
  rw [map_erase,show (cell (M i)).map u = d.M (u i) from eq,core]
  ext a
  simp only [mem_erase,mem_insert,mem_singleton]
  grind
theorem Fits.singleton {d: Cores G U} {u: Fin 5 ↪ α} {M: Fin 5 → ℕ} (f: Fits d u M) {j: Fin 5}
    (s: d.M (u j) = {u j}): cell (M j) = {j} := by
  have act: d.M (u j) ⊆ univ.map u := by rw [s]; exact singleton_subset_iff.mpr (mem_map_of_mem u (mem_univ _))
  apply map_injective u
  rw [map_singleton]; exact (f.active j act).trans s
theorem Fits.inert {d: Cores G U} {u: Fin 5 ↪ α} {M: Fin 5 → ℕ} (f: Fits d u M) {i: Fin 5}
    (zero: cell (M i) = ∅): ∀ A ∈ G, A ⊆ univ.map u → u i ∉ A :=
  fun A ha sub h => ((f.active_iff i).mpr ((d.least _ (f.support i) A ha h).trans sub)) zero
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
set_option maxHeartbeats 6000000 in
def rooted (M: Fin 5 → ℕ) (a: Option (Fin 5)) (i: Fin 5): Prop :=
  ∃ j, a = some j ∧ rCell M i = {j}
set_option maxHeartbeats 6000000 in
instance (M: Fin 5 → ℕ) (a: Option (Fin 5)) (i: Fin 5): Decidable (rooted M a i) := by unfold rooted; infer_instance
set_option maxHeartbeats 6000000 in
def validTag (M: Fin 5 → ℕ) (a: Option (Fin 5)): Prop := ∀ j, a=some j → cell (M j) = {j}
set_option maxHeartbeats 6000000 in
instance (M: Fin 5 → ℕ) (a: Option (Fin 5)): Decidable (validTag M a) := by unfold validTag; infer_instance
set_option maxHeartbeats 6000000 in
def chartWeight1 (M: Fin 5 → ℕ) (a: Option (Fin 5)) (i: Fin 5): ℤ :=
  if cell (M i) = ∅ then 0 else if i ∈ lIndices M then 68 else if a=some i then 24
  else if (cell (M i)).card=2 then 9 else if (cell (M i)).card=3 then 4 else 36
set_option maxHeartbeats 6000000 in
def chartWeight2 (M: Fin 5 → ℕ) (a b: Option (Fin 5)) (i: Fin 5): ℤ :=
  if cell (M i) = ∅ then 0 else if i ∈ lIndices M then (if rooted M a i then 64 else 61)
  else if a=some i then 36 else if b=some i then 39 else 45
set_option maxHeartbeats 6000000 in
def accept1 (M: Fin 5 → ℕ) (a: Option (Fin 5)): Prop :=
  validTag M a ∧ (∀ i ∈ lIndices M, rooted M a i) ∧ (lIndices M).card ≤ 3
set_option maxHeartbeats 6000000 in
instance (M: Fin 5 → ℕ) (a: Option (Fin 5)): Decidable (accept1 M a) := by unfold accept1; infer_instance
set_option maxHeartbeats 6000000 in
def accept2 (M: Fin 5 → ℕ) (a b: Option (Fin 5)): Prop :=
  validTag M a ∧ validTag M b ∧ (∀ j, a=some j → b≠some j) ∧
  (∀ i, cell (M i)=∅ ∨ cell (M i)={i} ∨ i ∈ lIndices M) ∧
  (∀ i ∈ lIndices M, rooted M a i ∨ rooted M b i) ∧
  ((lIndices M).filter (rooted M a)).card ≤ 2 ∧ ((lIndices M).filter (rooted M b)).card ≤ 1
set_option maxHeartbeats 6000000 in
instance (M: Fin 5 → ℕ) (a b: Option (Fin 5)): Decidable (accept2 M a b) := by unfold accept2; infer_instance
set_option maxHeartbeats 6000000 in
theorem accepted1 (r: Fin reps.size) (a: Option (Fin 5)) (good: accept1 (repr reps[r.val]) a): (repr reps[r.val],chartWeight1 (repr reps[r.val]) a) ∈ singleCatalog := by
  revert a; fin_cases r <;> decide
set_option maxHeartbeats 6000000 in
theorem accepted2 (r: Fin reps.size) (a b: Option (Fin 5)) (good: accept2 (repr reps[r.val]) a b): (repr reps[r.val],chartWeight2 (repr reps[r.val]) a b) ∈ doubleCatalog := by
  revert a b; fin_cases r <;> decide
end WFrankl.TraceCert
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α]
theorem sum_of_paid_deficit (D: Finset α) (f: α → ℝ)
    (pay: ∀ k ∈ D, f k < 0 → ∃ j ∈ D, j ≠ k ∧ 0 ≤ f k + f j ∧
      ∀ i ∈ D, i ≠ k → i ≠ j → 0 ≤ f i): 0 ≤ ∑ i ∈ D, f i := by
  by_cases all: ∀ k ∈ D, 0 ≤ f k
  · exact sum_nonneg all
  push Not at all
  obtain ⟨k,hk,neg⟩ := all
  obtain ⟨j,hj,ne,pos,rest⟩ := pay k hk neg
  have jp: j ∈ D.erase k := mem_erase.mpr ⟨ne,hj⟩
  have residualSum: 0 ≤ ∑ i ∈ (D.erase k).erase j, f i :=
    sum_nonneg fun i hi => by
      obtain ⟨ij,inside⟩ := mem_erase.mp hi
      obtain ⟨ik,id⟩ := mem_erase.mp inside
      exact rest i id ik ij
  have e := Finset.sum_erase_add (s := D) f hk
  have e' := Finset.sum_erase_add (s := D.erase k) f jp
  linarith
theorem paid_exterior_witness {F: Finset (Finset α)} {U: Finset α} (cover: ∀ A ∈ F, A ⊆ U)
    {m: ℕ} (x b: α → ℝ) (xn: ∀ i, 0 ≤ x i) (bn: ∀ i ∈ U, 0 ≤ b i)
    (pos: ∃ k ∈ U, 0 < b k * x k)
    (pay: ∀ D ∈ U.powersetCard (m+1),
      let f (k: α) := b k * delta (complementFamily F U) (insert k (U \ D)) k
      ∀ k ∈ D, f k < 0 → ∃ j ∈ D, j ≠ k ∧ 0 ≤ f k + f j ∧
        ∀ i ∈ D, i ≠ k → i ≠ j → 0 ≤ f i) :
    ∃ k ∈ U, 0 ≤ margin F m (monomial x) k := by
  apply witness_of_exterior cover x b xn bn pos
  intro D hD
  exact sum_of_paid_deficit D _ (pay D hD)
end WFrankl
namespace WFrankl
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
def inc (G: Finset (Finset α)) (S: Finset α) (i: α) := delta G (insert i S) i
noncomputable def extras (d: Cores G U) (k: α): Finset α := by classical exact (strictLeaves d).filter (fun i => owner d i ≠ owner d k)
structure LeafNegative (d: Cores G U) (S: Finset α) (k: α): Prop where
  clean: ∀ i ∈ S, IsLeaf d i ∨ d.M i = {i}
  foreignCap: ((extras d k) ∩ insert k S).card ≤ 1
  ownCap: ((extras d k) ∩ insert k S).Nonempty → ((leaves d (owner d k)) ∩ insert k S).card ≤ 2
  lowerFive: (5:ℝ) ≤ (lower G S).card
  deficit: -3 ≤ inc G S k
  one: ((extras d k) ∩ insert k S).Nonempty → -1 ≤ inc G S k
  other: ∀ l ∈ strictLeaves d, l ∉ S → l ≠ k → 0 ≤ inc G S l
  different: ∀ l ∈ extras d k, l ∉ S → 0 ≤ inc G S k + inc G S l
  sibling: ((extras d k) ∩ insert k S).Nonempty → ∀ l ∈ leaves d (owner d k),
    l ∉ insert k S → 3 ≤ inc G S l
structure PureNegative (d: Cores G U) (S: Finset α) (k: α): Prop where
  cap: ((strictLeaves d) ∩ S).card ≤ 2
  tied: ((strictLeaves d) ∩ S).card = 2 →
    ∀ i ∈ (strictLeaves d) ∩ S, ∀ j ∈ (strictLeaves d) ∩ S, owner d i = owner d j
  pay: ∀ l ∈ strictLeaves d, l ∉ S → 0 ≤ 2*inc G S l + inc G S k
structure NegativeFacts (d: Cores G U): Prop where
  leaf: ∀ S ⊆ U, S.card=4 → ∀ k ∈ strictLeaves d, k ∉ S → inc G S k < 0 → LeafNegative d S k
  pure: ∀ S ⊆ U, S.card=4 → ∀ k ∈ U, k ∉ S → ¬ IsLeaf d k → 2 ≤ (d.M k).card →
    inc G S k < 0 → PureNegative d S k
theorem absent_fiber {G: Finset (Finset α)} {U S: Finset α} (d: Cores G U) {i: α}
    (iu: i ∈ U) (si: i ∉ S) (miss: ¬d.M i ⊆ insert i S): inc G S i = (lower G S).card := by
  rw [inc,delta_insert si]
  have e: fiber G S i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨sub,ag⟩ := mem_filter.mp ha
    exact miss ((d.least _ iu _ ag (mem_insert_self _ _)).trans (insert_subset_insert i (mem_powerset.mp sub)))
  simp [e]
lemma retain_one (A: Finset α) (f: α → ℝ) {k: α} (hk: k ∈ A)
    (other: ∀ i ∈ A, i ≠ k → 0 ≤ f i): f k ≤ ∑ i ∈ A, f i := by
  have rest: 0 ≤ ∑ i ∈ A.erase k, f i := sum_nonneg fun i hi => other i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  have eq := Finset.sum_erase_add (s := A) f hk
  linarith
theorem pure_mixed_shadow (d: Cores G U) (facts: NegativeFacts d) {S Q: Finset α}
    (su: S ⊆ U) (s4: S.card=4) (qu: Q ⊆ U) (big: 2 ≤ Q.card)
    (classQ: ∀ i ∈ Q, d.M i = Q)
    (enough: 3 ≤ (strictLeaves d).card ∨ ∃ i ∈ strictLeaves d, ∃ j ∈ strictLeaves d, owner d i ≠ owner d j) :
    0 ≤ (∑ l ∈ strictLeaves d \ S, inc G S l) + (1/2:ℝ) * ∑ i ∈ Q \ S, inc G S i := by
  classical
  let L := strictLeaves d
  let v := inc G S
  by_cases ln: ∃ k ∈ L \ S, v k < 0
  · obtain ⟨k,hk,neg⟩ := ln
    obtain ⟨kl,ks⟩ := mem_sdiff.mp hk
    have h := facts.leaf S su s4 k kl ks neg
    have absent: ∀ i ∈ Q, i ∉ S := by
      intro i iq is
      rcases h.clean i is with leaf | single
      · exact pure_no_leaves d big classQ iq leaf
      · have eq := (classQ i iq).symm.trans single
        rw [eq,card_singleton] at big; omega
    have each (i: α) (iq: i ∈ Q): v i = (lower G S).card := by
      apply absent_fiber d (qu iq) (absent i iq)
      intro sub
      rw [classQ i iq] at sub
      have all: Q ⊆ {i} := by
        intro j jq
        exact mem_singleton.mpr ((mem_insert.mp (sub jq)).resolve_right (absent j jq))
      have c := card_le_card all
      rw [card_singleton] at c; omega
    have qe: Q \ S = Q := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr absent)
    have sumQ: (∑ i ∈ Q \ S, v i) = (Q.card: ℝ)*(lower G S).card := by
      rw [qe]
      calc _ = ∑ _i ∈ Q, ((lower G S).card: ℝ) := sum_congr rfl each
           _ = _ := by simp
    have sumL := retain_one (L \ S) v hk (fun i hi ne => h.other i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 ne)
    have count: (2:ℝ) ≤ Q.card := by exact_mod_cast big
    have credit := mul_le_mul count h.lowerFive (by norm_num) (Nat.cast_nonneg _)
    change 0 ≤ (∑ l ∈ L \ S, v l) + _ * ∑ i ∈ Q \ S, v i
    rw [sumQ]
    linarith [show -3 ≤ v k from h.deficit]
  · have lpos: ∀ l ∈ L \ S, 0 ≤ v l := fun l hl => le_of_not_gt (fun h => ln ⟨l,hl,h⟩)
    by_cases qneg: ∃ k ∈ Q \ S, v k < 0
    swap
    · have allQ: ∀ i ∈ Q \ S, 0 ≤ v i := fun i hi => le_of_not_gt (fun h => qneg ⟨i,hi,h⟩)
      exact add_nonneg (sum_nonneg lpos) (mul_nonneg (by norm_num) (sum_nonneg allQ))
    obtain ⟨k,hk,neg⟩ := qneg
    have ⟨kq,ks⟩ := mem_sdiff.mp hk
    have kn := pure_no_leaves d big classQ kq
    have h := facts.pure S su s4 k (qu kq) ks kn (by rw [classQ k kq]; exact big) neg
    have only: Q \ S = {k} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hk,?_⟩
      intro i hi
      by_contra ne
      have miss: ¬d.M k ⊆ insert k S := fun sub => (mem_sdiff.mp hi).2
        ((mem_insert.mp (sub ((classQ k kq) ▸ (mem_sdiff.mp hi).1))).resolve_left ne)
      have eq := absent_fiber d (qu kq) ks miss
      exact neg.not_ge (by change 0 ≤ inc G S k; rw [eq]; positivity)
    have ext: (L \ S).Nonempty := by
      by_contra no
      have sub: L ⊆ S := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp no)
      have ls: L ∩ S = L := inter_eq_left.mpr sub
      have cap: L.card ≤ 2 := ls ▸ h.cap
      rcases enough with n | ⟨i,hi,j,hj,diff⟩
      · change 3 ≤ L.card at n; omega
      · have ne: i ≠ j := fun eq => diff (congrArg (owner d) eq)
        have lb := card_le_card (insert_subset hi (singleton_subset_iff.mpr hj): {i,j} ⊆ L)
        rw [card_pair ne] at lb
        have eq: (strictLeaves d ∩ S).card = 2 := by change (L ∩ S).card=2; rw [ls]; omega
        exact diff (h.tied eq i (ls ▸ hi) j (ls ▸ hj))
    obtain ⟨l,hl⟩ := ext
    have paid := h.pay l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
    have other := retain_one (L \ S) v hl (fun i hi _ => lpos i hi)
    change 0 ≤ (∑ l ∈ L \ S, v l) + _ * ∑ i ∈ Q \ S, v i
    rw [only,sum_singleton]
    change 0 ≤ 2*v l + v k at paid
    linarith
def SmallTwo (d: Cores G U): Prop :=
  ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ d.M p = {p} ∧ d.M q = {q} ∧
    leaves d p ∪ leaves d q = strictLeaves d ∧ (leaves d p).card ≤ 2 ∧ (leaves d q).card ≤ 1
theorem star_mixed_shadow (d: Cores G U) (facts: NegativeFacts d) {S: Finset α} (su: S ⊆ U) (s4: S.card=4)
    (multiple: ∀ k ∈ strictLeaves d, (extras d k).Nonempty) (noSmall: ¬ SmallTwo d) :
    0 ≤ ∑ l ∈ strictLeaves d \ S, inc G S l := by
  classical
  apply sum_of_paid_deficit
  intro k hk neg
  have ⟨kl,ks⟩ := mem_sdiff.mp hk
  have leaf := (mem_strict d).mp kl
  have kn := owner_spec d leaf
  have h := facts.leaf S su s4 k kl ks neg
  by_cases outside: ∃ j ∈ extras d k, j ∉ S
  · obtain ⟨j,hj,js⟩ := outside
    have pair := mem_filter.mp hj
    exact ⟨j,mem_sdiff.mpr ⟨pair.1,js⟩,fun eq => pair.2 (congrArg (owner d) eq),h.different j hj js,
      fun i hi ne _ => h.other i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 ne⟩
  have sub: extras d k ⊆ S := fun j hj => by by_contra no; exact outside ⟨j,hj,no⟩
  obtain ⟨a,ha⟩ := multiple k kl
  have cap := h.foreignCap
  have eq: extras d k ∩ insert k S = extras d k := inter_eq_left.mpr (sub.trans (subset_insert _ _))
  rw [eq] at cap
  have uniq: extras d k = {a} := eq_of_superset_of_card_ge (singleton_subset_iff.mpr ha) (by simpa using cap)
  have diff := (mem_filter.mp ha).2
  have al := (mem_strict d).mp (mem_filter.mp ha).1
  have an := owner_spec d al
  have far: (extras d k ∩ insert k S).Nonempty := by rw [eq]; exact ⟨a,ha⟩
  have above: 3 ≤ (leaves d (owner d k)).card := by
    by_contra! few
    apply noSmall
    refine ⟨_,kn.1,_,an.1,diff.symm,kn.2.1,an.2.1,?_,by omega,?_⟩
    · ext i
      constructor
      · intro ii
        exact (mem_strict d).mpr ((mem_union.mp ii).elim (fun h => ⟨_,kn.1,kn.2.1,h⟩) (fun h => ⟨_,an.1,an.2.1,h⟩))
      · intro ii
        have il := (mem_strict d).mp ii
        by_cases same: owner d i = owner d k
        · exact mem_union_left _ (same ▸ (owner_spec d il).2.2)
        · have ie: i ∈ extras d k := mem_filter.mpr ⟨ii,same⟩
          rw [uniq,mem_singleton] at ie
          exact mem_union_right _ (ie ▸ an.2.2)
    · apply (card_le_card (show leaves d (owner d a) ⊆ extras d k by
          intro i ii
          have il: IsLeaf d i := ⟨_,an.1,an.2.1,ii⟩
          exact mem_filter.mpr ⟨(mem_strict d).mpr il, fun e => diff ((owner_unique d il ii).symm.trans e)⟩)).trans
      exact cap
  obtain ⟨l,hl,lt⟩: ∃ l ∈ leaves d (owner d k), l ∉ insert k S := by
    by_contra! all
    have eq := inter_eq_left.mpr all
    have cap := h.ownCap far
    rw [eq] at cap; omega
  have ll: IsLeaf d l := ⟨_,kn.1,kn.2.1,hl⟩
  have debt := h.one far
  have pay := h.sibling far l hl lt
  exact ⟨l,mem_sdiff.mpr ⟨(mem_strict d).mpr ll,fun ins => lt (mem_insert_of_mem ins)⟩,
    fun eq => lt (eq ▸ mem_insert_self _ _),by linarith,
    fun i hi ne _ => h.other i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 ne⟩
end WFrankl
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {F G: Finset (Finset α)} {U: Finset α}
noncomputable def tag (u: Fin 5 ↪ α) (p: α): Option (Fin 5) :=
 if h: ∃ j, u j = p then some h.choose else none
lemma tag_iff (u: Fin 5 ↪ α) (p: α) (i: Fin 5): tag u p = some i ↔ u i = p := by
  classical
  unfold tag
  split_ifs with h
  · have eq := h.choose_spec
    constructor
    · intro s; exact (Option.some.inj s) ▸ eq
    · intro s; exact congrArg some (u.injective (eq.trans s.symm))
  · simp only [reduceCtorEq,false_iff]; exact fun e => h ⟨i,e⟩
lemma tag_valid {d: Cores G U} {u: Fin 5 ↪ α} {M: Fin 5 → ℕ} (f: Fits d u M)
    {p: α} (rt: d.M p = {p}): validTag M (tag u p) := by
  intro j eq
  apply f.singleton
  rw [(tag_iff _ _ _).mp eq,rt]
lemma rooted_iff {d: Cores G U} (tr: TriplePure d) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ}
    (f: Fits d u M) (p: α) {i: Fin 5} (h: i ∈ lIndices M) :
    rooted M (tag u p) i ↔ owner d (u i) = p := by
  have eq := f.root_of_leaf tr h
  constructor
  · rintro ⟨j,t,r⟩
    rw [r,map_singleton,singleton_inj] at eq
    exact eq.symm.trans ((tag_iff _ _ _).mp t)
  · intro o
    rw [o] at eq
    have mem: p ∈ (rCell M i).map u := eq ▸ mem_singleton_self _
    obtain ⟨j,_,uj⟩ := mem_map.mp mem
    refine ⟨j,(tag_iff _ _ _).mpr uj,map_injective u ?_⟩
    rw [map_singleton,uj,eq]
lemma count_rooted {d: Cores G U} (tr: TriplePure d) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ}
    (f: Fits d u M) (p: α) :
    ((lIndices M).filter (rooted M (tag u p))).card ≤ (leaves d p).card := by
  rw [← Finset.card_map u]
  apply card_le_card
  intro z mem
  obtain ⟨i,ii,rfl⟩ := mem_map.mp mem
  have ⟨hi,rt⟩ := mem_filter.mp ii
  have eq := (rooted_iff tr f p hi).mp rt
  exact eq ▸ (owner_spec d ((f.leaf_iff tr i).mp hi).1).2.2
lemma inactive_points {d: Cores G U} {u: Fin 5 ↪ α} {M: Fin 5 → ℕ} (f: Fits d u M)
    {i: Fin 5} (off: cell (M i)=∅) :
    ∀ A ∈ univ.filter (fun A: Finset (Fin 5) => A.map u ∈ G), i ∉ A := by
  intro A ha ia
  exact f.inert off _ (mem_filter.mp ha).2 (map_subset_map.mpr (subset_univ A)) (mem_map_of_mem u ia)
theorem one_raw {m: ℕ} (cover: ∀ A ∈ F, A ⊆ U) (uin: U ∈ F)
    (closed: ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (gap: U.card-m=5)
    (d: Cores (complementFamily F U) U) (tr: TriplePure d)
    {p: α} (pu: p ∈ U) (rt: d.M p={p})
    (all: ∀ i, IsLeaf d i → owner d i=p) (few: (leaves d p).card≤3)
    (c: Finset α → ℝ) (cn: ∀ B, 0≤c B): ∃ k ∈ U, 0 ≤ margin F m c k := by
  classical
  let w (i: α): ℝ := if IsLeaf d i then 68 else if i=p then 24 else if (d.M i).card=2 then 9 else if (d.M i).card=3 then 4 else 36
  have pos (i: α): 0 < w i := by dsimp [w]; split_ifs <;> norm_num
  apply catalog_witness cover w (fun i _ => (pos i).le) ⟨p,pu,pos p⟩ gap c cn
  intro T tu t5
  obtain ⟨u,r,ut,f⟩ := normalized_fits d tr T tu t5
  let M := repr reps[r.val]
  change Fits d u M at f
  let a := tag u p
  have leafParent (i: Fin 5) (hi: i ∈ lIndices M): rooted M a i :=
    (rooted_iff tr f p hi).mpr (all _ ((f.leaf_iff tr i).mp hi).1)
  have filterEq: (lIndices M).filter (rooted M a) = lIndices M := filter_eq_self.mpr leafParent
  have cat := accepted1 r a ⟨tag_valid f rt,leafParent,filterEq ▸ (count_rooted tr f p).trans few⟩
  have empty: ∅ ∈ complementFamily F U := mem_image.mpr ⟨U,uin,by simp⟩
  refine ⟨u,M,chartWeight1 M a,ut,chart_of_fits d f (WeightedFranklHigh.complements_closed closed) empty,Or.inl cat,?_⟩
  intro i
  by_cases off: cell (M i)=∅
  · exact Or.inr ⟨by simp [chartWeight1,off,(pos _).le],inactive_points f off⟩
  · apply Or.inl
    have leaf: i ∈ lIndices M ↔ IsLeaf d (u i) := by simpa [off] using f.leaf_iff tr i
    have size := f.size off
    simp only [chartWeight1,off,if_false,leaf,size,a,tag_iff,w]
    split_ifs <;> norm_num
theorem two_raw {m: ℕ} (cover: ∀ A ∈ F, A ⊆ U) (uin: U ∈ F)
    (closed: ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (gap: U.card-m=5)
    (d: Cores (complementFamily F U) U) (tr: TriplePure d)
    (small: SmallTwo d) (ordinary: ∀ i ∈ U, ¬IsLeaf d i → d.M i={i})
    (c: Finset α → ℝ) (cn: ∀ B, 0≤c B): ∃ k ∈ U, 0 ≤ margin F m c k := by
  classical
  obtain ⟨p,pu,q,qu,pq,pr,qr,both,ps,qs⟩ := small
  let w (i: α): ℝ := if IsLeaf d i then (if owner d i=p then 64 else 61) else if i=p then 36 else if i=q then 39 else 45
  have pos (i: α): 0 < w i := by dsimp [w]; split_ifs <;> norm_num
  apply catalog_witness cover w (fun i _ => (pos i).le) ⟨p,pu,pos p⟩ gap c cn
  intro T tu t5
  obtain ⟨u,r,ut,f⟩ := normalized_fits d tr T tu t5
  let M := repr reps[r.val]
  change Fits d u M at f
  let a := tag u p
  let b := tag u q
  have good: accept2 M a b := by
    refine ⟨tag_valid f pr,tag_valid f qr,?_,?_,?_,(count_rooted tr f p).trans ps,(count_rooted tr f q).trans qs⟩
    · intro j pj qj; exact pq (((tag_iff _ _ _).mp pj).symm.trans ((tag_iff _ _ _).mp qj))
    · intro i
      by_cases off: cell (M i)=∅
      · exact Or.inl off
      · by_cases lf: IsLeaf d (u i)
        · exact Or.inr (Or.inr ((f.leaf_iff tr i).mpr ⟨lf,off⟩))
        · exact Or.inr (Or.inl (f.singleton (ordinary _ (f.support i) lf)))
    · intro i hi
      have lf := ((f.leaf_iff tr i).mp hi).1
      have mem: u i ∈ leaves d p ∪ leaves d q := both ▸ (mem_strict d).mpr lf
      exact (mem_union.mp mem).imp (fun h => (rooted_iff tr f p hi).mpr (owner_unique d lf h))
        (fun h => (rooted_iff tr f q hi).mpr (owner_unique d lf h))
  have empty: ∅ ∈ complementFamily F U := mem_image.mpr ⟨U,uin,by simp⟩
  refine ⟨u,M,chartWeight2 M a b,ut,chart_of_fits d f (WeightedFranklHigh.complements_closed closed) empty,Or.inr (accepted2 r a b good),?_⟩
  intro i
  by_cases off: cell (M i)=∅
  · exact Or.inr ⟨by simp [chartWeight2,off,(pos _).le],inactive_points f off⟩
  · apply Or.inl
    have leaf: i ∈ lIndices M ↔ IsLeaf d (u i) := by simpa [off] using f.leaf_iff tr i
    by_cases localLeaf: i ∈ lIndices M
    · have eq: rooted M (tag u p) i ↔ owner d (u i)=p := rooted_iff tr f p localLeaf
      simp only [chartWeight2,off,if_false,localLeaf,if_true,w,leaf.mp localLeaf,a,eq]
      split_ifs <;> norm_num
    · have miss := mt leaf.mpr localLeaf
      simp only [chartWeight2,off,if_false,localLeaf,w,miss,a,b,tag_iff]
      split_ifs <;> norm_num
end WFrankl.TraceCert
namespace WFrankl
open Finset TraceCert
variable {α: Type*} [DecidableEq α]
lemma weighted_selector {D U K: Finset α} (du: D ⊆ U) (ku: K ⊆ U) (g: α → ℝ) :
    (∑ i ∈ D, (if i ∈ K then 1 else 0)*g i) = ∑ i ∈ K \ (U \ D), g i := by
  have eq: D.filter (· ∈ K) = K \ (U \ D) := by
    ext i
    by_cases id: i ∈ D <;> by_cases ik: i ∈ K <;> simp_all <;> exact ku ik
  rw [← eq,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp
lemma selector_witness {F: Finset (Finset α)} {U L Q: Finset α} {m: ℕ}
    (cover: ∀ A ∈ F, A ⊆ U) (gap: U.card-m=5) (x: α → ℝ) (xp: ∀ i, 0<x i)
    (lu: L ⊆ U) (pos: L.Nonempty) (qu: Q ⊆ U)
    (shadow: ∀ S ⊆ U, S.card=4 → 0 ≤ (∑ k ∈ L \ S, inc (complementFamily F U) S k) +
       (1/2:ℝ)*(∑ k ∈ Q \ S, inc (complementFamily F U) S k)) :
    ∃ k ∈ U, 0 ≤ margin F m (monomial x) k := by
  classical
  let b (i: α): ℝ := (if i∈L then 1 else 0) + (1/2)*(if i∈Q then 1 else 0)
  have bn (i: α): 0 ≤ b i := by dsimp [b]; split_ifs <;> norm_num
  obtain ⟨k,kl⟩ := pos
  have positive: 0 < b k := by dsimp [b]; rw [if_pos kl]; split_ifs <;> norm_num
  apply witness_of_exterior cover x b (fun i => (xp i).le) (fun i _ => bn i) ⟨k,lu kl,mul_pos positive (xp k)⟩
  intro D hd
  have ⟨du,dc⟩ := mem_powersetCard.mp hd
  have s4: (U \ D).card = 4 := by rw [card_sdiff_of_subset du,dc]; omega
  have lk := weighted_selector du lu (inc (complementFamily F U) (U \ D))
  have qk := weighted_selector du qu (inc (complementFamily F U) (U \ D))
  change 0 ≤ ∑ i ∈ D, b i * inc (complementFamily F U) (U \ D) i
  simp only [b,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,lk,qk]
  exact shadow _ sdiff_subset s4
theorem canonical_of_negative_facts
    (facts: ∀ {n: ℕ} {F: Finset (Finset (Fin n))} {U: Finset (Fin n)} (d: Cores (complementFamily F U) U),
       TriplePure d → ∅ ∈ complementFamily F U → (∀ A ∈ complementFamily F U, ∀ B ∈ complementFamily F U, A ∩ B ∈ complementFamily F U) → NegativeFacts d) :
    OMA.R_mo_514705_R2_H2_R1.H1 := by
  apply canonical_of_mixed_stars
  intro n m F U x d cover uin _ _ gap closed xp tr _ has mixed
  classical
  obtain ⟨p,pu,root,k,hk⟩ := has
  let L := strictLeaves d
  have lf: IsLeaf d k := ⟨p,pu,root,hk⟩
  have kl: k ∈ L := (mem_strict d).mpr lf
  have lu: L ⊆ U := fun i hi => (leaf_core d ((mem_strict d).mp hi)).1
  have cn (B): 0 ≤ monomial x B := prod_nonneg fun i _ => (xp i).le
  have empty: ∅ ∈ complementFamily F U := mem_image.mpr ⟨U,uin,by simp⟩
  have facts := facts d tr empty (WeightedFranklHigh.complements_closed closed)
  by_cases small: (leaves d p).card ≤ 3 ∧ ∀ i, IsLeaf d i → owner d i=p
  · exact one_raw cover uin closed gap d tr pu root small.2 small.1 _ cn
  by_cases pure: ∃ i ∈ U, ¬IsLeaf d i ∧ 2≤(d.M i).card
  · obtain ⟨i,iu,no,big⟩ := pure
    have cl := (pure_or_leaf d tr iu).resolve_right no
    apply selector_witness cover gap x xp lu ⟨k,kl⟩ (d.inside i iu)
    intro S su s4
    apply pure_mixed_shadow d facts su s4 (d.inside i iu) big cl
    by_cases same: ∀ j, IsLeaf d j → owner d j=p
    · left
      have sub: leaves d p ⊆ L := fun i hi => (mem_strict d).mpr ⟨p,pu,root,hi⟩
      have notSmall: ¬(leaves d p).card ≤ 3 := fun h => small ⟨h,same⟩
      exact le_trans (by omega) (card_le_card sub)
    · push Not at same
      obtain ⟨j,jl,other⟩ := same
      exact Or.inr ⟨j,(mem_strict d).mpr jl,k,kl,(owner_unique d lf hk).symm ▸ other⟩
  · have ordinary: ∀ i ∈ U, ¬IsLeaf d i → d.M i = {i} := by
      intro i iu notleaf
      have low: (d.M i).card ≤ 1 := by by_contra! h; exact pure ⟨i,iu,notleaf,h⟩
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (d.point i iu)) (by simpa using low)).symm
    by_cases two: SmallTwo d
    · exact two_raw cover uin closed gap d tr two ordinary _ cn
    apply selector_witness cover gap x xp lu ⟨k,kl⟩ (empty_subset U)
    intro S su s4
    simp only [empty_sdiff,sum_empty,mul_zero,add_zero]
    apply star_mixed_shadow d facts su s4 _ two
    intro l lh
    have leaf := (mem_strict d).mp lh
    have o := owner_spec d leaf
    obtain ⟨j,ju,jno,nn⟩ := mixed _ o.1 o.2.1 ⟨l,o.2.2⟩
    have jl: IsLeaf d j := by by_contra no; exact nn (ordinary j ju no)
    have diff: owner d j ≠ owner d l := fun e => jno (e ▸ (owner_spec d jl).2.2)
    exact ⟨j,mem_filter.mpr ⟨(mem_strict d).mpr jl,diff⟩⟩
end WFrankl
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
def low5 (v: ℕ → ℤ) (k: Fin 5): ℤ := ∑ a: Fin 32, if a.val.testBit k then 0 else v a.val
def delta5 (v: ℕ → ℤ) (k: Fin 5): ℤ := ∑ a: Fin 32, if a.val.testBit k then -(v a.val) else v a.val
def high6 (v: ℕ → ℤ) (k: Fin 5): ℤ := ∑ a: Fin 32, if a.val.testBit k then 0 else v (32+a.val)
def appendLabel (u: Fin 5 ↪ α) (l: α) (hl: l ∉ univ.map u): Fin 6 ↪ α :=
  Fin.Embedding.snoc u (a := l) (fun ⟨i,e⟩ => hl (e ▸ mem_map_of_mem u (mem_univ i)))
lemma small_mask: ∀ a: Fin 32, cellN 6 a.val = (cell a.val).map Fin.castSuccEmb := by decide
lemma high_mask: ∀ a: Fin 32, cellN 6 (32+a.val) = insert (Fin.last 5) ((cell a.val).map Fin.castSuccEmb) := by decide
lemma last_mask: ∀ j: Fin 5, cellN 6 (32+2^j.val) = {j.castSucc,Fin.last 5} := by decide
lemma append_last (u: Fin 5 ↪ α) {l: α} (hl: l ∉ univ.map u) :
    appendLabel u l hl (Fin.last 5) = l := Fin.Embedding.snoc_last
lemma append_old (u: Fin 5 ↪ α) {l: α} (hl: l ∉ univ.map u) (i: Fin 5) :
    appendLabel u l hl i.castSucc = u i := Fin.Embedding.snoc_castSucc
lemma append_comp (u: Fin 5 ↪ α) {l: α} (hl: l ∉ univ.map u) :
    Fin.castSuccEmb.trans (appendLabel u l hl) = u := by ext i; simp [appendLabel,Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc]
lemma append_image (u: Fin 5 ↪ α) {l: α} (hl: l ∉ univ.map u) :
    univ.map (appendLabel u l hl) = insert l (univ.map u) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (append_last u hl).symm ▸ mem_insert_self _ _
    · apply mem_insert_of_mem
      simpa [appendLabel,Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc] using mem_map_of_mem u (mem_univ j)
  · intro hx
    rcases mem_insert.mp hx with rfl | mem
    · exact mem_map.mpr ⟨Fin.last _,mem_univ _,append_last u hl⟩
    · obtain ⟨j,_,rfl⟩ := mem_map.mp mem
      exact mem_map.mpr ⟨j.castSucc,mem_univ _,by simp [appendLabel,Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc]⟩
theorem extended_fits (d: Cores G U) (tr: TriplePure d) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ}
    (fit: Fits d u M) (bdC: ∀ i, M i < 32) {l: α} (leaf: IsLeaf d l) (hl: l ∉ univ.map u)
    {j: Fin 5} (par: u j = owner d l) :
    Fits d (appendLabel u l hl) (Fin.snoc (α := fun _ => ℕ) M (32+2^j.val)) := by
  let v := appendLabel u l hl
  have ops: ∀ i: Fin 5, v i.castSucc = u i := append_old u hl
  have last: v (Fin.last 5) = l := append_last u hl
  have eq := append_image u hl
  have ⟨lu,_,core⟩ := leaf_core d leaf
  have supp: d.M l ⊆ univ.map v := by rw [eq,core,← par]; exact insert_subset (mem_insert_of_mem (mem_map_of_mem u (mem_univ j))) (singleton_subset_iff.mpr (mem_insert_self _ _))
  constructor
  · exact Fin.lastCases (by change v (Fin.last 5) ∈ U; rw [last]; exact lu) (fun i => by change v i.castSucc ∈ U; rw [ops]; exact fit.support i)
  · intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro _
      simp only [Fin.snoc_last,last_mask,Finset.map_insert,Finset.map_singleton]
      change {v j.castSucc,v (Fin.last 5)} = d.M (v (Fin.last 5))
      rw [ops,last,par,core]
    · intro sub
      change d.M (v a.castSucc) ⊆ univ.map v at sub
      rw [ops,eq] at sub
      have ne: u a ≠ l := fun e => hl (e ▸ mem_map_of_mem u (mem_univ a))
      have old := (no_revival d tr leaf (fit.support a) ne _).mp sub
      change (cellN 6 (Fin.snoc (α := fun _ => ℕ) M (32+2^j.val) a.castSucc)).map v = d.M (v a.castSucc)
      rw [Fin.snoc_castSucc,small_mask ⟨M a,bdC a⟩,map_map,append_comp,ops]
      exact fit.active a old
  · intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro no; exact (no (by change d.M (v (Fin.last 5)) ⊆ _; rw [last]; exact supp)).elim
    · intro no
      have noOld: ¬ d.M (u a) ⊆ univ.map u := fun h => no (by rw [show appendLabel u l hl a.castSucc = u a from ops a,eq]; exact h.trans (subset_insert _ _))
      rw [Fin.snoc_castSucc,small_mask ⟨M a,bdC a⟩]
      have e: cell (M a) = ∅ := fit.inactive a noOld
      simp [e]
lemma erased_masks (u: Fin 5 ↪ α) (k: Fin 5) (g: Finset α → ℤ) :
    (∑ a: Fin 32, if a.val.testBit k then 0 else g ((cell a.val).map u)) =
    ∑ C ∈ ((univ.map u).erase (u k)).powerset, g C := by
  have point (a: Fin 32): a.val.testBit k = true ↔ k ∈ cell a.val := by simp [cell]
  simp_rw [point]
  rw [← sum_masks (fun A => if k ∈ A then 0 else g (A.map u))]
  have e: (univ.filter (fun A: Finset (Fin 5) => k ∉ A)) = (univ.erase k).powerset := by
    ext A
    simp only [mem_filter,mem_univ,true_and,mem_powerset]
    exact ⟨fun h i hi => mem_erase.mpr ⟨fun eq => h (eq ▸ hi),mem_univ _⟩,
      fun h hk => (mem_erase.mp (h hk)).1 rfl⟩
  have flip (A: Finset (Fin 5)): (if k ∈ A then (0: ℤ) else g (A.map u)) = if k ∉ A then g (A.map u) else 0 := by split_ifs <;> simp_all
  simp_rw [flip]
  rw [← sum_filter,e,← Finset.map_erase]
  simp only [Finset.map_eq_image, Finset.powerset_image]
  rw [sum_image (by intro A _ B _ eq; exact Finset.map_injective u (by simpa only [Finset.map_eq_image] using eq))]
theorem low_actual (G: Finset (Finset α)) (u: Fin 5 ↪ α) (k: Fin 5) :
    low5 (marked u G) k = (lower G ((univ.map u).erase (u k))).card := by
  change (∑ a: Fin 32, if a.val.testBit k then 0 else (if (cell a.val).map u ∈ G then 1 else 0)) = _
  rw [erased_masks u k (fun A => if A ∈ G then 1 else 0),← sum_filter]
  have eq: (((univ.map u).erase (u k)).powerset.filter (· ∈ G)) = lower G ((univ.map u).erase (u k)) := by ext C; simp [lower,and_comm]
  simp [eq]
theorem high_actual (G: Finset (Finset α)) (u: Fin 5 ↪ α) (k: Fin 5) {l: α} (hl: l ∉ univ.map u) :
    high6 (marked (appendLabel u l hl) G) k = (fiber G ((univ.map u).erase (u k)) l).card := by
  unfold high6 marked
  simp_rw [high_mask,Finset.map_insert,map_map,append_comp]
  simp only [appendLabel,Fin.Embedding.snoc_last]
  rw [erased_masks u k (fun A => if insert l A ∈ G then 1 else 0),← sum_filter]
  simp [fiber]
theorem delta_actual (G: Finset (Finset α)) (u: Fin 5 ↪ α) (k: Fin 5) :
    ((delta5 (marked u G) k: ℤ): ℝ) = delta G (univ.map u) (u k) := by
  let F := univ.filter (fun A: Finset (Fin 5) => A.map u ∈ G)
  have eq: delta5 (marked u G) k = form (mark F) (fun i => if i = k then 1 else 0) := by
    unfold delta5 form
    apply sum_congr rfl
    intro a _
    have markEq: mark F a.val = marked u G a.val := by
      by_cases h: (cell a.val).map u ∈ G <;> simp [F,mark,marked,show cellN 5 a.val = cell a.val from rfl,h]
    have inner: (∑ i: Fin 5, (if i = k then (1:ℤ) else 0) * (if a.val.testBit i then -1 else 1)) = (if a.val.testBit k then -1 else 1) := by
      rw [Finset.sum_eq_single k] <;> simp_all
    rw [inner,markEq]
    by_cases h: a.val.testBit k <;> simp [h]
  rw [eq,form_eq]
  rw [Finset.sum_eq_single k] <;> simp_all [pullback G u k,F]
theorem marked_agree (G: Finset (Finset α)) (u: Fin 5 ↪ α) {l: α} (hl: l ∉ univ.map u) (a: Fin 32) :
    marked (appendLabel u l hl) G a.val = marked u G a.val := by
  unfold marked
  rw [small_mask a,map_map,append_comp]
  rfl
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
abbrev l0 (v: ℕ → ℤ) := wE v
abbrev l1 (v: ℕ → ℤ) := wD v
abbrev l2 (v: ℕ → ℤ) := wC v
abbrev l17 (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10+v 11+v 12+v 13+v 14+v 15
abbrev l15 (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 16+v 17+v 18+v 19+v 20+v 21+v 22+v 23
abbrev l19 (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3+v 8+v 9+v 10+v 11+v 16+v 17+v 18+v 19+v 24+v 25+v 26+v 27
abbrev l62 (v: ℕ → ℤ) := 0+v 0+v 1+v 4+v 5+v 8+v 9+v 12+v 13+v 16+v 17+v 20+v 21+v 24+v 25+v 28+v 29
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl3_4_0: BP f62 f55 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 18 24 16,z 16,z 17,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,p 8,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl6_4_0: BP f29 f21 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 8 20 0,d.m 19 28 16,z 16,z 17,z 18,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 29,z 30,z 31,p 8,p 4,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl7_3_0: BP f59 f49 l1 l1 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 21,d.l 22,d.l 23,d.m 12 24 8,d.m 17 28 16,z 8,z 9,z 10,z 11,z 13,z 14,z 15,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 20,p 4,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl7_4_0: BP f59 f49 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 13,d.l 14,d.l 15,d.u 28,d.m 12 24 8,d.m 20 25 16,z 16,z 17,z 18,z 19,z 21,z 22,z 23,z 26,z 27,z 29,z 30,z 31,p 0,p 4,p 12,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl11_4_0: BP f13 f12 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 15,d.m 4 26 0,d.m 15 30 14,d.m 18 24 16,d.m 21 22 20,z 16,z 17,z 19,z 20,z 23,z 25,z 27,z 28,z 29,z 31,p 2,p 4,p 8,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl12_3_0: BP f36 f32 l1 l1 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 23,d.m 4 26 0,d.m 10 24 8,d.m 13 14 12,d.m 18 28 16,d.m 23 30 22,z 8,z 9,z 11,z 12,z 15,z 25,z 27,z 29,z 31,p 2,p 4,p 18,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl12_4_0: BP f36 f32 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 15,d.m 4 26 0,d.m 10 18 2,d.m 10 24 8,d.m 15 22 6,d.m 15 30 14,z 16,z 17,z 19,z 20,z 21,z 23,z 25,z 27,z 28,z 29,z 31,p 4,p 10,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl13_3_0: BP f46 f60 l1 l1 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 21,d.l 23,d.m 9 10 8,d.m 14 20 4,d.m 20 26 16,d.m 23 30 22,z 8,z 11,z 12,z 13,z 15,z 24,z 25,z 27,z 28,z 29,z 31,p 0,p 2,p 20,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl13_4_0: BP f46 f60 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 15,d.m 10 22 2,d.m 10 29 8,d.m 15 30 14,d.m 17 20 16,z 16,z 18,z 19,z 21,z 23,z 24,z 25,z 26,z 27,z 28,z 31,p 0,p 4,p 10,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl15_2_0: BP f48 f47 l2 l2 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,wC] at *
  linarith only [d.l 1,d.l 3,d.l 9,d.l 11,d.u 14,d.l 17,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 5 30 4,d.m 6 12 4,d.m 10 22 2,d.m 10 29 8,d.m 18 21 16,z 4,z 7,z 13,z 15,z 20,z 23,z 28,z 31,p 0,p 10,p 18,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl15_3_0: BP f48 f47 l1 l1 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.u 14,d.l 17,d.l 19,d.l 20,d.l 21,d.l 23,d.m 6 12 4,d.m 10 18 2,d.m 18 28 16,d.m 23 30 22,d.m 26 29 24,z 8,z 9,z 11,z 13,z 15,z 24,z 25,z 27,z 31,p 0,p 6,p 18,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl15_4_0: BP f48 f47 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 15,d.m 10 18 2,d.m 10 25 8,d.m 12 22 4,d.m 15 30 14,d.m 26 29 24,z 16,z 17,z 19,z 20,z 21,z 23,z 24,z 27,z 28,z 31,p 0,p 6,p 10,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl16_2_0: BP f56 f52 l2 l2 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,wC] at *
  linarith only [d.l 1,d.l 3,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 6 24 0,d.m 13 24 8,d.m 15 30 14,d.m 23 24 16,z 4,z 5,z 7,z 12,z 14,z 20,z 21,z 22,z 28,z 29,z 31,p 24,p 2,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl20_4_0: BP f7 f5 l0 l17 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l17,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,p 0,p 1,p 2,p 4,p 8,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl20_4_1: BP f7 f5 l0 l0 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 3,d.l 6,d.l 7,d.l 10,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 7 21 5,d.m 8 19 0,d.m 13 25 9,d.m 15 23 7,d.m 15 27 11,d.m 17 20 16,d.m 26 29 24,z 16,z 18,z 22,z 24,z 28,z 30,p 1,p 2,p 4,p 8,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl21_3_0: BP f14 f11 l1 l15 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l15,wD] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 16,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,p 0,p 1,p 2,p 4,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl21_3_1: BP f14 f11 l1 l1 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 18,d.l 20,d.l 22,d.l 23,d.u 31,d.m 2 13 0,d.m 9 17 1,d.m 11 14 10,d.m 12 25 8,d.m 15 23 7,d.m 17 28 16,d.m 23 27 19,d.m 23 29 21,z 8,z 10,z 24,z 26,z 30,p 2,p 4,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl21_4_0: BP f14 f11 l0 l17 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l17,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 8,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,p 0,p 1,p 2,p 4,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl21_4_1: BP f14 f11 l0 l0 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 3,d.l 6,d.l 10,d.l 12,d.l 14,d.l 15,d.u 31,d.m 4 19 0,d.m 9 26 8,d.m 15 21 5,d.m 15 23 7,d.m 15 27 11,d.m 15 29 13,d.m 17 18 16,d.m 25 28 24,z 16,z 20,z 22,z 24,z 30,p 1,p 2,p 4,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl22_3_0: BP f20 f18 l1 l15 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l15,wD] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,p 0,p 1,p 2,p 4,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl22_3_1: BP f20 f18 l1 l1 (-1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 3,d.l 6,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 9 24 8,d.m 11 14 10,d.m 12 27 8,d.m 13 21 5,d.m 15 23 7,d.m 18 29 16,z 8,z 10,z 25,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl22_4_0: BP f20 f18 l0 l17 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l17,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 8,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,p 0,p 1,p 2,p 4,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl22_4_1: BP f20 f18 l0 l0 (-1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 5,d.l 10,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 9 24 8,d.m 15 19 3,d.m 15 22 6,d.m 15 23 7,d.m 15 27 11,d.m 18 29 16,z 16,z 17,z 20,z 21,z 25,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl24_2_0: BP f16 f15 l2 l19 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l19,wC] at *
  linarith only [d.l 3,d.l 8,d.l 10,d.l 11,d.l 16,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,p 0,p 1,p 2,p 9,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl24_2_1: BP f16 f15 l2 l2 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,wC] at *
  linarith only [d.l 3,d.l 10,d.l 19,d.u 21,d.l 24,d.l 25,d.l 26,d.l 27,d.u 31,d.m 5 20 4,d.m 7 28 4,d.m 13 26 8,d.m 14 29 12,d.m 15 27 11,d.m 17 30 16,d.m 23 26 18,z 4,z 6,z 12,z 22,p 0,p 1,p 2,p 9,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl24_3_0: BP f16 f15 l1 l15 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l15,wD] at *
  linarith only [d.l 3,d.l 4,d.l 6,d.l 7,d.l 16,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,p 0,p 1,p 2,p 5,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl24_3_1: BP f16 f15 l1 l1 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 4,d.l 6,d.l 18,d.l 19,d.l 20,d.l 22,d.l 23,d.u 31,d.m 9 17 1,d.m 11 23 3,d.m 13 14 12,d.m 15 23 7,d.m 17 30 16,d.m 23 29 21,d.m 25 26 24,d.m 27 28 24,z 8,z 10,z 12,z 24,p 0,p 2,p 5,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl24_4_0: BP f16 f15 l0 l17 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l17,wE] at *
  linarith only [d.l 3,d.l 4,d.l 6,d.l 7,d.l 8,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,p 0,p 1,p 2,p 5,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl24_4_1: BP f16 f15 l0 l0 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 6,d.l 8,d.l 10,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 12 21 4,d.m 15 19 3,d.m 15 23 7,d.m 15 27 11,d.m 17 30 16,d.m 18 29 16,d.m 25 26 24,z 16,z 20,z 22,z 24,z 28,p 0,p 1,p 2,p 5,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl25_2_0: BP f28 f27 l2 l19 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l19,wC] at *
  linarith only [d.l 3,d.l 8,d.l 10,d.l 11,d.l 16,d.l 17,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,p 0,p 1,p 2,p 9,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl25_2_1: BP f28 f27 l2 l2 (-1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,wC] at *
  linarith only [d.l 10,d.l 17,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.u 31,d.m 5 6 4,d.m 7 27 3,d.m 9 14 8,d.m 13 28 12,d.m 15 27 11,d.m 18 21 16,d.m 23 29 21,z 4,z 12,z 20,z 21,z 22,z 30,p 0,p 1,p 2,p 9,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl25_3_0: BP f28 f27 l1 l15 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l15,wD] at *
  linarith only [d.l 3,d.l 4,d.l 6,d.l 7,d.l 16,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,p 0,p 1,p 2,p 5,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl25_3_1: BP f28 f27 l1 l1 (-1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 6,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 5 27 1,d.m 5 30 4,d.m 9 10 8,d.m 11 23 3,d.m 13 28 12,d.m 15 23 7,d.m 18 24 16,z 8,z 12,z 14,z 25,z 26,z 29,p 0,p 2,p 5,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl25_4_0: BP f28 f27 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 4,d.l 7,d.l 8,d.l 10,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 9 18 0,d.m 14 23 6,d.m 15 19 3,d.m 15 27 11,z 16,z 17,z 20,z 21,z 22,z 24,z 25,z 26,z 28,z 29,z 30,p 1,p 2,p 5,p 9,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl26_2_0: BP f58 f61 l2 l2 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,wC] at *
  linarith only [d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.u 31,d.m 5 20 4,d.m 7 27 3,d.m 15 24 8,d.m 23 29 21,z 4,z 6,z 12,z 13,z 14,z 21,z 22,z 28,z 30,p 0,p 1,p 2,p 24,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl28_1_0: BP f6 f9 l4 l62 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,l62,wB] at *
  linarith only [d.l 4,d.l 8,d.l 12,d.l 13,d.l 16,d.l 20,d.l 21,d.l 24,d.l 25,d.l 28,d.l 29,p 0,p 1,p 5,p 9,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl28_1_1: BP f6 f9 l4 l4 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,wB] at *
  linarith only [d.l 12,d.l 20,d.l 24,d.l 25,d.l 28,d.l 29,d.u 31,d.m 3 10 2,d.m 5 6 4,d.m 5 19 1,d.m 7 27 3,d.m 9 14 8,d.m 11 26 10,d.m 15 29 13,d.m 17 22 16,d.m 23 29 21,z 2,z 18,z 30,p 0,p 5,p 9,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl28_2_0: BP f6 f9 l2 l19 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l19,wC] at *
  linarith only [d.l 2,d.l 8,d.l 10,d.l 11,d.l 16,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,p 0,p 1,p 3,p 9,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl28_2_1: BP f6 f9 l2 l2 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,wC] at *
  linarith only [d.l 2,d.l 10,d.l 11,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.u 31,d.m 3 29 1,d.m 5 6 4,d.m 7 22 6,d.m 9 14 8,d.m 13 28 12,d.m 15 21 5,d.m 17 20 16,d.m 23 26 18,z 4,z 12,z 30,p 0,p 3,p 9,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl28_3_0: BP f6 f9 l1 l15 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l15,wD] at *
  linarith only [d.l 2,d.l 4,d.l 6,d.l 7,d.l 16,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,p 0,p 1,p 3,p 5,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl28_3_1: BP f6 f9 l1 l1 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 6,d.u 9,d.l 18,d.l 19,d.l 20,d.l 22,d.l 23,d.u 25,d.u 31,d.m 5 14 4,d.m 6 27 2,d.m 11 26 10,d.m 13 28 12,d.m 15 23 7,d.m 17 24 16,d.m 23 29 21,z 8,z 10,z 12,z 30,p 0,p 1,p 3,p 5,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl28_4_0: BP f6 f9 l0 l17 (5) := by
  intro v d p _absent ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l17,wE] at *
  linarith only [d.l 2,d.l 4,d.l 6,d.l 7,d.l 8,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,p 0,p 1,p 3,p 5,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl28_4_1: BP f6 f9 l0 l0 (-3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 6,d.l 10,d.l 12,d.l 14,d.l 15,d.u 25,d.u 31,d.m 5 28 4,d.m 6 19 2,d.m 9 17 1,d.m 9 24 8,d.m 15 23 7,d.m 15 27 11,d.m 15 29 13,d.m 21 22 20,z 16,z 18,z 20,z 26,z 30,p 0,p 3,p 5,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl29_1_0: BP f44 f35 l4 l4 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,wB] at *
  linarith only [d.l 4,d.l 9,d.l 12,d.l 13,d.l 17,d.l 20,d.l 21,d.l 28,d.l 29,d.u 31,d.m 3 5 1,d.m 7 14 6,d.m 15 24 8,d.m 18 24 16,d.m 27 29 25,z 2,z 6,z 10,z 11,z 19,z 22,z 23,z 26,z 30,p 0,p 5,p 24,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl29_2_0: BP f44 f35 l2 l2 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,wC] at *
  linarith only [d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.u 31,d.m 3 5 1,d.m 3 6 2,d.m 7 14 6,d.m 13 24 8,d.m 23 29 21,z 4,z 6,z 12,z 15,z 20,z 21,z 22,z 28,z 30,p 0,p 3,p 24,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hl30_1_0: BP f43 f42 l4 l4 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,wB] at *
  linarith only [d.u 3,d.l 5,d.l 9,d.l 13,d.l 17,d.l 21,d.l 25,d.l 29,d.u 31,d.m 6 28 4,d.m 11 28 8,d.m 15 28 12,d.m 18 28 16,d.m 23 28 20,d.m 26 28 24,z 2,z 7,z 10,z 14,z 19,z 22,z 27,z 30,p 0,p 1,p 28,ngC]
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
abbrev l9 (v: ℕ → ℤ) := 0+3*v 0+3*v 1+3*v 2+3*v 3+3*v 4+3*v 5+3*v 6+3*v 7-v 8-v 9-v 10-v 11-v 12-v 13-v 14-v 15+3*v 16+3*v 17+3*v 18+3*v 19+3*v 20+3*v 21+3*v 22+3*v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31
abbrev l10 (v: ℕ → ℤ) := 0+3*v 0+3*v 1+3*v 2+3*v 3+3*v 4+3*v 5+3*v 6+3*v 7+3*v 8+3*v 9+3*v 10+3*v 11+3*v 12+3*v 13+3*v 14+3*v 15-v 16-v 17-v 18-v 19-v 20-v 21-v 22-v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31
abbrev l14 (v: ℕ → ℤ) := 0+3*v 0+3*v 1+3*v 2+3*v 3-v 4-v 5-v 6-v 7+3*v 8+3*v 9+3*v 10+3*v 11-v 12-v 13-v 14-v 15+3*v 16+3*v 17+3*v 18+3*v 19-v 20-v 21-v 22-v 23+3*v 24+3*v 25+3*v 26+3*v 27-v 28-v 29-v 30-v 31
abbrev l20 (v: ℕ → ℤ) := 0+3*v 0+3*v 1-v 2-v 3+3*v 4+3*v 5-v 6-v 7+3*v 8+3*v 9-v 10-v 11+3*v 12+3*v 13-v 14-v 15+3*v 16+3*v 17-v 18-v 19+3*v 20+3*v 21-v 22-v 23+3*v 24+3*v 25-v 26-v 27+3*v 28+3*v 29-v 30-v 31
abbrev l49 (v: ℕ → ℤ) := wA v
abbrev l96 (v: ℕ → ℤ) := 0+3*v 0-v 1+3*v 2-v 3+3*v 4-v 5+3*v 6-v 7+3*v 8-v 9+3*v 10-v 11+3*v 12-v 13+3*v 14-v 15+3*v 16-v 17+3*v 18-v 19+3*v 20-v 21+3*v 22-v 23+3*v 24-v 25+3*v 26-v 27+3*v 28-v 29+3*v 30-v 31
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp4_3_0: BP f68 f69 l1 l1 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 11 24 8,z 8,z 9,z 10,z 12,z 13,z 14,z 15,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp4_4_0: BP f68 f69 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 10 24 8,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,p 0,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp8_3_0: BP f64 f50 l1 l1 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 14 24 8,d.m 17 28 16,z 8,z 9,z 10,z 11,z 12,z 13,z 15,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp8_4_0: BP f64 f50 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 13,d.l 14,d.l 15,d.m 13 28 12,d.m 15 24 8,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,p 0,p 4,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp9_2_0: BP f54 f51 l2 l2 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,wC] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 27 28 24,z 4,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 29,z 30,z 31,p 0,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp9_3_0: BP f54 f51 l1 l1 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 15 28 12,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 24,z 25,z 26,z 27,z 29,z 30,z 31,p 0,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp9_4_0: BP f54 f51 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 13,d.l 14,d.l 15,d.m 15 28 12,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 29,z 30,z 31,p 0,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp14_3_0: BP f39 f33 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 11 24 8,d.m 23 26 18,d.m 23 28 20,d.m 23 30 22,z 8,z 9,z 10,z 12,z 13,z 14,z 15,z 25,z 27,z 29,z 31,p 0,p 2,p 4,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp14_4_0: BP f39 f33 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 28,d.u 30,d.m 15 24 8,d.m 20 26 16,z 16,z 17,z 18,z 19,z 21,z 22,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 4,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp16_3_0: BP f56 f52 l1 l1 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 23,d.u 26,d.m 6 28 4,d.m 23 24 16,d.m 23 30 22,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 27,z 29,z 31,p 0,p 2,p 6,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp16_4_0: BP f56 f52 l0 l0 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 15,d.m 6 28 4,d.m 13 24 8,d.m 15 26 10,d.m 15 30 14,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 27,z 29,z 31,p 0,p 2,p 6,ngC]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp17_2_0: BP f37 f41 l2 l14 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l14,wC] at *
  linarith only [d.l 1,d.l 3,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 27 28 24,d.m 27 30 26,z 4,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 29,z 31,p 0,p 2,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp17_3_0: BP f37 f41 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 1,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 28 8,d.m 25 30 24,z 8,z 10,z 11,z 12,z 13,z 14,z 15,z 24,z 26,z 27,z 29,z 31,p 0,p 2,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp17_4_0: BP f37 f41 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 1,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 10 28 8,d.m 15 30 14,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 29,z 31,p 0,p 2,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp18_1_0: BP f31 f40 l4 l20 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,l20,wB] at *
  linarith only [d.l 1,d.l 4,d.l 5,d.l 8,d.l 9,d.l 12,d.l 13,d.l 16,d.l 17,d.l 20,d.l 21,d.l 25,d.l 28,d.l 29,d.m 3 6 2,d.m 10 24 8,d.m 13 30 12,d.m 14 24 8,z 2,z 7,z 11,z 15,z 18,z 19,z 22,z 23,z 26,z 27,z 31,p 0,p 24,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp18_2_0: BP f31 f40 l2 l14 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l14,wC] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.u 6,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 14 24 8,d.m 27 30 26,z 4,z 5,z 7,z 12,z 13,z 15,z 20,z 21,z 22,z 23,z 28,z 29,z 31,p 0,p 24,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp18_3_0: BP f31 f40 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 6 26 2,d.m 14 24 8,d.m 21 30 20,z 8,z 9,z 10,z 11,z 12,z 13,z 15,z 25,z 27,z 28,z 29,z 31,p 0,p 6,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp18_4_0: BP f31 f40 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 6 26 2,d.m 10 24 8,d.m 15 30 14,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 27,z 28,z 29,z 31,p 0,p 6,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp23_3_0: BP f26 f23 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 14 29 12,d.m 21 30 20,d.m 23 24 16,d.m 23 25 17,d.m 23 26 18,d.m 27 28 24,z 8,z 9,z 10,z 11,z 12,z 13,z 15,p 0,p 1,p 2,p 4,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp23_4_0: BP f26 f23 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 9 24 8,d.m 12 25 8,d.m 15 26 10,d.m 15 27 11,d.m 15 28 12,d.m 15 29 13,d.m 15 30 14,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,p 0,p 1,p 2,p 4,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp26_3_0: BP f58 f61 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 3,d.l 4,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 13 27 9,d.m 15 25 9,d.m 23 24 16,d.m 23 26 18,d.m 29 30 28,z 8,z 9,z 10,z 11,z 12,z 14,z 28,p 0,p 1,p 2,p 5,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp26_4_0: BP f58 f61 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 3,d.l 4,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 27,d.u 31,d.m 15 24 8,d.m 15 25 9,d.m 15 26 10,d.m 29 30 28,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 28,p 0,p 1,p 2,p 5,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp27_2_0: BP f25 f24 l2 l14 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l14,wC] at *
  linarith only [d.l 3,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.u 31,d.m 7 28 4,d.m 27 29 25,d.m 27 30 26,z 4,z 5,z 6,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,p 0,p 1,p 2,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp27_3_0: BP f25 f24 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 23 28 20,d.m 23 29 21,d.m 27 30 26,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 24,z 25,z 26,p 0,p 1,p 2,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp27_4_0: BP f25 f24 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 15 28 12,d.m 15 30 14,d.m 23 29 21,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 24,z 25,z 26,z 27,p 0,p 1,p 2,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp29_3_0: BP f44 f35 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 2,d.l 4,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 3 26 2,d.m 5 30 4,d.m 13 24 8,d.m 14 27 10,d.m 23 25 17,d.m 23 29 21,z 8,z 9,z 10,z 11,z 12,z 15,z 28,p 0,p 1,p 3,p 5,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp29_4_0: BP f44 f35 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 2,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 3 26 2,d.m 5 20 4,d.m 5 22 4,d.m 5 30 4,d.m 10 29 8,d.m 12 27 8,d.m 15 24 8,d.m 15 25 9,z 16,z 17,z 18,z 19,z 21,z 23,z 28,p 0,p 1,p 3,p 5,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp30_2_0: BP f43 f42 l2 l14 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l14,wC] at *
  linarith only [d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.u 31,d.m 3 6 2,d.m 3 14 2,d.m 3 30 2,d.m 11 28 8,d.m 19 29 17,z 4,z 5,z 7,z 12,z 13,z 15,z 20,z 21,z 22,z 23,p 0,p 1,p 3,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp30_3_0: BP f43 f42 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 4,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 3 14 2,d.m 3 26 2,d.m 3 30 2,d.m 19 29 17,d.m 23 28 20,z 8,z 9,z 10,z 11,z 12,z 13,z 15,z 24,z 25,z 27,p 0,p 1,p 3,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp30_4_0: BP f43 f42 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 3 18 2,d.m 3 26 2,d.m 3 30 2,d.m 14 29 12,d.m 15 28 12,z 16,z 17,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 27,p 0,p 1,p 3,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp31_1_0: BP f19 f30 l4 l20 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,l20,wB] at *
  linarith only [d.l 4,d.l 5,d.u 7,d.l 9,d.l 12,d.l 13,d.l 17,d.l 20,d.l 21,d.l 25,d.l 28,d.l 29,d.u 31,d.m 6 26 2,d.m 10 24 8,d.m 11 24 8,d.m 14 24 8,d.m 18 24 16,d.m 19 24 16,d.m 22 24 16,d.m 29 30 28,z 2,z 3,z 15,z 23,z 27,p 0,p 1,p 24,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp31_2_0: BP f19 f30 l2 l14 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l14,wC] at *
  linarith only [d.l 2,d.l 3,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.u 31,d.m 6 27 2,d.m 7 27 3,d.m 12 24 8,d.m 13 24 8,d.m 14 24 8,d.m 22 24 16,d.m 23 24 16,d.m 27 30 26,z 4,z 5,z 15,z 20,z 21,z 28,z 29,p 0,p 1,p 24,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp31_3_0: BP f19 f30 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 3,d.l 4,d.l 5,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 6 11 2,d.m 6 26 2,d.m 23 24 16,d.m 23 25 17,d.m 27 30 26,z 8,z 9,z 10,z 12,z 13,z 14,z 15,z 28,z 29,p 0,p 1,p 6,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp31_4_0: BP f19 f30 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 3,d.l 4,d.l 5,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 6 18 2,d.m 6 19 2,d.m 6 27 2,d.m 15 25 9,d.m 15 30 14,d.m 23 24 16,z 16,z 17,z 20,z 21,z 22,z 26,z 28,z 29,p 0,p 1,p 6,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp32_0_0: BP f17 f22 l49 l96 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l49,l96,wA] at *
  linarith only [d.l 2,d.l 4,d.l 6,d.l 8,d.l 10,d.l 12,d.l 14,d.l 16,d.l 18,d.l 20,d.l 22,d.l 24,d.l 26,d.l 30,d.u 31,d.m 3 22 2,d.m 9 28 8,d.m 17 28 16,d.m 19 28 16,d.m 21 28 20,d.m 27 28 24,z 1,z 5,z 7,z 11,z 13,z 15,z 23,z 25,z 29,p 0,p 28,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp32_1_0: BP f17 f22 l4 l20 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,l20,wB] at *
  linarith only [d.l 1,d.l 4,d.l 5,d.l 8,d.l 9,d.l 12,d.l 13,d.l 16,d.l 17,d.l 20,d.l 21,d.l 24,d.l 25,d.l 29,d.u 31,d.m 3 10 2,d.m 19 28 16,d.m 27 28 24,z 2,z 6,z 7,z 11,z 14,z 15,z 18,z 22,z 23,z 26,z 30,p 0,p 28,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp32_2_0: BP f17 f22 l2 l14 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l14,wC] at *
  linarith only [d.l 1,d.l 2,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.u 31,d.m 27 28 24,z 4,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 29,z 30,p 0,p 3,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp32_3_0: BP f17 f22 l1 l9 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l9,wD] at *
  linarith only [d.l 1,d.l 2,d.l 4,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 31,d.m 3 9 1,d.m 3 10 2,d.m 3 25 1,d.m 23 28 20,z 8,z 11,z 12,z 13,z 14,z 15,z 24,z 26,z 27,z 29,z 30,p 0,p 3,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hp32_4_0: BP f17 f22 l0 l10 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l10,wE] at *
  linarith only [d.l 1,d.l 2,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.u 31,d.m 3 18 2,d.m 3 22 2,d.m 3 25 1,d.m 11 28 8,z 16,z 17,z 19,z 20,z 21,z 23,z 24,z 26,z 27,z 29,z 30,p 0,p 3,bad]
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
abbrev f202: Finset ℕ := {0,8,24,40}
abbrev f144: Finset ℕ := {1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47}
abbrev f192: Finset ℕ := {0,4,8,20,36}
abbrev f118: Finset ℕ := {1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,26,27,29,30,31,32,33,34,35,37,38,39,40,41,42,43,45,46,47}
abbrev f105: Finset ℕ := {0,4,8,20,40}
abbrev f165: Finset ℕ := {1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,41,42,43,45,46,47}
abbrev f102: Finset ℕ := {0,4,12,20,36}
abbrev f166: Finset ℕ := {1,2,3,5,6,7,8,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,26,27,29,30,31,32,33,34,35,37,38,39,48,49,50,51,53,54,55}
abbrev f189: Finset ℕ := {1,2,3,5,6,7,8,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,26,27,29,30,31,32,33,34,35,37,38,39,40,41,42,43,45,46,47}
abbrev f132: Finset ℕ := {0,2,4,8,18,34}
abbrev f164: Finset ℕ := {1,3,5,7,9,11,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,36,37,39,40,41,43,44,45,47}
abbrev f163: Finset ℕ := {0,2,4,8,18,36}
abbrev f200: Finset ℕ := {1,3,5,7,9,11,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,34,35,37,39,40,41,42,43,45,47}
abbrev f103: Finset ℕ := {0,2,4,8,18,40}
abbrev f124: Finset ℕ := {1,3,5,7,9,11,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,34,35,36,37,38,39,41,43,45,47}
abbrev f80: Finset ℕ := {0,2,4,10,18,34}
abbrev f184: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,36,37,39,48,49,51,52,53,55}
abbrev f94: Finset ℕ := {0,2,4,10,18,36}
abbrev f174: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,34,35,37,39,48,49,50,51,52,53,55}
abbrev f140: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,36,37,39,40,41,43,44,45,47}
abbrev f135: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,34,35,37,39,40,41,42,43,44,45,47}
abbrev f100: Finset ℕ := {0,2,4,10,20,34}
abbrev f127: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,18,19,21,23,24,25,26,27,28,29,31,32,33,35,36,37,39,48,49,50,51,52,53,55}
abbrev f85: Finset ℕ := {0,2,4,10,20,36}
abbrev f168: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,18,19,21,23,24,25,26,27,28,29,31,32,33,34,35,37,39,48,49,50,51,53,55}
abbrev f104: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,18,19,21,23,24,25,26,27,28,29,31,32,33,35,36,37,39,40,41,43,44,45,47}
abbrev f121: Finset ℕ := {1,3,5,7,8,9,11,12,13,15,16,17,18,19,21,23,24,25,26,27,28,29,31,32,33,34,35,37,39,40,41,42,43,44,45,47}
abbrev f67: Finset ℕ := {0,2,6,10,18,34}
abbrev f186: Finset ℕ := {1,3,4,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,40,41,43,48,49,51,56,57,59}
abbrev f181: Finset ℕ := {1,3,4,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,36,37,39,48,49,51,52,53,55}
abbrev f178: Finset ℕ := {1,3,4,5,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,36,37,39,40,41,43,44,45,47}
abbrev f74: Finset ℕ := {0,2,6,24,34}
abbrev f116: Finset ℕ := {1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,28,29,31,32,33,35,40,41,42,43,48,49,50,51,56,57,59}
abbrev f188: Finset ℕ := {0,1,2,4,8,17,33}
abbrev f117: Finset ℕ := {16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46}
abbrev f205: Finset ℕ := {0,1,2,4,8,17,34}
abbrev f137: Finset ℕ := {16,18,20,22,24,26,28,30,32,33,36,37,40,41,44,45}
abbrev f150: Finset ℕ := {0,1,2,4,8,17,36}
abbrev f169: Finset ℕ := {16,18,20,22,24,26,28,30,32,33,34,35,40,41,42,43}
abbrev f106: Finset ℕ := {0,1,2,4,8,17,40}
abbrev f167: Finset ℕ := {16,18,20,22,24,26,28,30,32,33,34,35,36,37,38,39}
abbrev f84: Finset ℕ := {0,1,2,4,9,17,33}
abbrev f123: Finset ℕ := {8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,48,50,52,54}
abbrev f79: Finset ℕ := {0,1,2,4,9,17,34}
abbrev f113: Finset ℕ := {8,10,12,14,16,18,20,22,24,26,28,30,32,33,36,37,48,49,50,52,53,54}
abbrev f88: Finset ℕ := {0,1,2,4,9,17,36}
abbrev f107: Finset ℕ := {8,10,12,14,16,18,20,22,24,26,28,30,32,33,34,35,48,49,50,51,52,54}
abbrev f201: Finset ℕ := {8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46}
abbrev f182: Finset ℕ := {8,10,12,14,16,18,20,22,24,26,28,30,32,33,36,37,40,41,42,44,45,46}
abbrev f176: Finset ℕ := {8,10,12,14,16,18,20,22,24,26,28,30,32,33,34,35,40,41,42,43,44,46}
abbrev f93: Finset ℕ := {0,1,2,4,9,18,33}
abbrev f203: Finset ℕ := {8,10,12,14,16,17,20,21,24,25,26,28,29,30,32,34,36,38,48,49,50,52,53,54}
abbrev f92: Finset ℕ := {0,1,2,4,9,18,34}
abbrev f108: Finset ℕ := {8,10,12,14,16,17,20,21,24,25,26,28,29,30,32,33,36,37,48,49,52,53}
abbrev f95: Finset ℕ := {0,1,2,4,9,18,36}
abbrev f122: Finset ℕ := {8,10,12,14,16,17,20,21,24,25,26,28,29,30,32,33,34,35,48,49,50,51,52,53}
abbrev f194: Finset ℕ := {8,10,12,14,16,17,20,21,24,25,26,28,29,30,32,34,36,38,40,42,44,46}
abbrev f110: Finset ℕ := {8,10,12,14,16,17,20,21,24,25,26,28,29,30,32,33,36,37,40,41,42,44,45,46}
abbrev f196: Finset ℕ := {8,10,12,14,16,17,20,21,24,25,26,28,29,30,32,33,34,35,40,41,42,43,44,46}
abbrev f72: Finset ℕ := {0,1,2,5,9,17,33}
abbrev f143: Finset ℕ := {4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,40,42,48,50,56,58}
abbrev f73: Finset ℕ := {0,1,2,5,9,17,34}
abbrev f109: Finset ℕ := {4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,33,40,41,42,48,49,50,56,57,58}
abbrev f119: Finset ℕ := {4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,48,50,52,54}
abbrev f153: Finset ℕ := {4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,33,36,37,38,48,49,50,52,53,54}
abbrev f158: Finset ℕ := {4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46}
abbrev f197: Finset ℕ := {4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,33,36,37,38,40,41,42,44,45,46}
abbrev f70: Finset ℕ := {0,1,2,5,9,18,33}
abbrev f204: Finset ℕ := {4,6,8,10,12,14,16,17,20,21,22,24,25,26,28,29,30,32,34,40,42,48,49,50,56,57,58}
abbrev f71: Finset ℕ := {0,1,2,5,9,18,34}
abbrev f120: Finset ℕ := {4,6,8,10,12,14,16,17,20,21,22,24,25,26,28,29,30,32,33,40,41,42,48,49,56,57,58}
abbrev f146: Finset ℕ := {4,6,8,10,12,14,16,17,20,21,22,24,25,26,28,29,30,32,34,36,38,48,49,50,52,53,54}
abbrev f193: Finset ℕ := {4,6,8,10,12,14,16,17,20,21,22,24,25,26,28,29,30,32,33,36,37,38,48,49,52,53,54}
abbrev f187: Finset ℕ := {4,6,8,10,12,14,16,17,20,21,22,24,25,26,28,29,30,32,34,36,38,40,42,44,46}
abbrev f151: Finset ℕ := {4,6,8,10,12,14,16,17,20,21,22,24,25,26,28,29,30,32,33,36,37,38,40,41,42,44,45,46}
abbrev f76: Finset ℕ := {0,1,2,5,24,33}
abbrev f160: Finset ℕ := {4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,28,30,32,34,40,41,42,43,48,49,50,51,56,58}
abbrev f66: Finset ℕ := {0,1,2,5,24,34}
abbrev f195: Finset ℕ := {4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,28,30,32,33,40,41,42,43,48,49,50,51,56,57}
abbrev f57: Finset ℕ := {0,1,3,5,9,17,33}
abbrev f152: Finset ℕ := {2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,36,40,44,48,52,56,60}
abbrev f170: Finset ℕ := {2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,40,42,48,50,56,58}
abbrev f172: Finset ℕ := {2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,48,50,52,54}
abbrev f198: Finset ℕ := {2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46}
abbrev f45: Finset ℕ := {0,1,3,5,24,33}
abbrev f155: Finset ℕ := {2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,28,30,32,36,40,41,44,45,48,49,52,53,56,60}
abbrev f126: Finset ℕ := {2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,28,30,32,34,40,41,42,43,48,49,50,51,56,58}
abbrev f53: Finset ℕ := {0,1,3,28,33}
abbrev f138: Finset ℕ := {2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,30,32,36,37,40,41,44,45,48,49,52,53,56,57,60}
abbrev l7 (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10+v 11+v 12+v 13+v 14+v 15-v 32-v 33-v 34-v 35-v 36-v 37-v 38-v 39-v 40-v 41-v 42-v 43-v 44-v 45-v 46-v 47
abbrev l6 (v: ℕ → ℤ) := 0+2*v 0+2*v 1+2*v 2+2*v 3+2*v 4+2*v 5+2*v 6+2*v 7+2*v 8+2*v 9+2*v 10+2*v 11+2*v 12+2*v 13+2*v 14+2*v 15-v 16-v 17-v 18-v 19-v 20-v 21-v 22-v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31-v 32-v 33-v 34-v 35-v 36-v 37-v 38-v 39-v 40-v 41-v 42-v 43-v 44-v 45-v 46-v 47
abbrev l11 (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 16+v 17+v 18+v 19+v 20+v 21+v 22+v 23-v 32-v 33-v 34-v 35-v 36-v 37-v 38-v 39-v 48-v 49-v 50-v 51-v 52-v 53-v 54-v 55
abbrev l12 (v: ℕ → ℤ) := 0+2*v 0+2*v 1+2*v 2+2*v 3+2*v 4+2*v 5+2*v 6+2*v 7-v 8-v 9-v 10-v 11-v 12-v 13-v 14-v 15+2*v 16+2*v 17+2*v 18+2*v 19+2*v 20+2*v 21+2*v 22+2*v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31-v 32-v 33-v 34-v 35-v 36-v 37-v 38-v 39-v 48-v 49-v 50-v 51-v 52-v 53-v 54-v 55
abbrev l13 (v: ℕ → ℤ) := 0+v 0+v 1+v 2+v 3+v 8+v 9+v 10+v 11+v 16+v 17+v 18+v 19+v 24+v 25+v 26+v 27-v 32-v 33-v 34-v 35-v 40-v 41-v 42-v 43-v 48-v 49-v 50-v 51-v 56-v 57-v 58-v 59
abbrev l21 (v: ℕ → ℤ) := 0+2*v 0+2*v 1+2*v 2+2*v 3-v 4-v 5-v 6-v 7+2*v 8+2*v 9+2*v 10+2*v 11-v 12-v 13-v 14-v 15+2*v 16+2*v 17+2*v 18+2*v 19-v 20-v 21-v 22-v 23+2*v 24+2*v 25+2*v 26+2*v 27-v 28-v 29-v 30-v 31-v 32-v 33-v 34-v 35-v 40-v 41-v 42-v 43-v 48-v 49-v 50-v 51-v 56-v 57-v 58-v 59
abbrev l18 (v: ℕ → ℤ) := 0+v 0+v 1+v 4+v 5+v 8+v 9+v 12+v 13+v 16+v 17+v 20+v 21+v 24+v 25+v 28+v 29-v 32-v 33-v 36-v 37-v 40-v 41-v 44-v 45-v 48-v 49-v 52-v 53-v 56-v 57-v 60-v 61
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el3_4_3: BP f202 f144 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 24 40 8,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 28,z 29,z 30,z 31,z 32,z 33,z 34,z 35,z 36,z 37,z 38,z 39,z 41,z 42,z 43,z 44,z 45,z 46,z 47,p 0,p 8,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el6_4_2: BP f192 f118 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 20 36 4,d.m 28 44 12,z 16,z 17,z 18,z 19,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 29,z 30,z 31,z 32,z 33,z 34,z 35,z 37,z 38,z 39,z 40,z 41,z 42,z 43,z 45,z 46,z 47,p 0,p 4,p 8,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el6_4_3: BP f105 f165 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 20 40 0,d.m 28 44 12,z 16,z 17,z 18,z 19,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 29,z 30,z 31,z 32,z 33,z 34,z 35,z 36,z 37,z 38,z 39,z 41,z 42,z 43,z 45,z 46,z 47,p 0,p 4,p 8,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el7_3_2: BP f102 f166 l1 l11 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l11,wD] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 21,d.l 22,d.l 23,d.m 12 36 4,d.m 24 52 16,d.m 28 50 16,z 8,z 9,z 10,z 11,z 13,z 14,z 15,z 25,z 26,z 27,z 29,z 30,z 31,z 32,z 33,z 34,z 35,z 37,z 38,z 39,z 48,z 49,z 51,z 53,z 54,z 55,p 0,p 4,p 20,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el7_4_2: BP f102 f189 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 13,d.l 14,d.l 15,d.m 20 36 4,d.m 24 44 8,d.m 28 42 8,z 16,z 17,z 18,z 19,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,z 32,z 33,z 34,z 35,z 37,z 38,z 39,z 40,z 41,z 43,z 45,z 46,z 47,p 0,p 4,p 12,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el11_4_1: BP f132 f164 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 18 34 2,d.m 22 38 6,d.m 26 46 10,d.m 30 42 10,z 16,z 17,z 19,z 20,z 21,z 23,z 24,z 25,z 27,z 28,z 29,z 31,z 32,z 33,z 35,z 36,z 37,z 39,z 40,z 41,z 43,z 44,z 45,z 47,p 0,p 2,p 4,p 8,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el11_4_2: BP f163 f200 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 18 36 0,d.m 22 38 6,d.m 26 46 10,d.m 30 44 12,z 16,z 17,z 19,z 20,z 21,z 23,z 24,z 25,z 27,z 28,z 29,z 31,z 32,z 33,z 34,z 35,z 37,z 39,z 40,z 41,z 42,z 43,z 45,z 47,p 0,p 2,p 4,p 8,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el11_4_3: BP f103 f124 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 18 40 0,d.m 22 46 6,d.m 26 42 10,d.m 30 44 12,z 16,z 17,z 19,z 20,z 21,z 23,z 24,z 25,z 27,z 28,z 29,z 31,z 32,z 33,z 34,z 35,z 36,z 37,z 38,z 39,z 41,z 43,z 45,z 47,p 0,p 2,p 4,p 8,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el12_3_1: BP f80 f184 l1 l11 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l11,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 10 34 2,d.m 14 38 6,d.m 26 52 16,d.m 29 50 16,d.m 30 54 22,z 8,z 9,z 11,z 12,z 13,z 15,z 24,z 25,z 27,z 28,z 31,z 32,z 33,z 35,z 36,z 37,z 39,z 48,z 49,z 51,z 53,z 55,p 0,p 2,p 4,p 18,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el12_3_2: BP f94 f174 l1 l12 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l12,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 10 36 0,d.m 14 38 6,d.m 18 28 16,d.m 26 53 16,d.m 30 54 22,z 8,z 9,z 11,z 12,z 13,z 15,z 24,z 25,z 27,z 29,z 31,z 32,z 33,z 34,z 35,z 37,z 39,z 48,z 49,z 50,z 51,z 52,z 55,p 0,p 2,p 4,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el12_4_1: BP f80 f140 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 18 34 2,d.m 22 46 6,d.m 26 44 8,d.m 29 42 8,d.m 30 38 6,z 16,z 17,z 19,z 20,z 21,z 23,z 24,z 25,z 27,z 28,z 31,z 32,z 33,z 35,z 36,z 37,z 39,z 40,z 41,z 43,z 45,z 47,p 0,p 2,p 4,p 10,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el12_4_2: BP f94 f135 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 10 29 8,d.m 18 36 0,d.m 22 38 6,d.m 26 45 8,d.m 30 46 14,z 16,z 17,z 19,z 20,z 21,z 23,z 24,z 25,z 27,z 28,z 31,z 32,z 33,z 34,z 35,z 37,z 39,z 40,z 41,z 42,z 43,z 44,z 47,p 0,p 2,p 4,p 10,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el13_3_1: BP f100 f127 l1 l11 (3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l11,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 21,d.l 22,d.l 23,d.m 9 10 8,d.m 10 34 2,d.m 14 38 6,d.m 14 39 6,d.m 14 54 6,d.m 14 55 6,d.m 20 25 16,d.m 30 48 16,d.m 30 49 16,d.m 30 50 18,d.m 30 51 18,z 8,z 9,z 11,z 12,z 13,z 15,z 24,z 25,z 26,z 27,z 28,z 29,z 31,z 32,z 33,z 35,z 36,z 37,z 52,z 53,p 0,p 2,p 4,p 20,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el13_3_2: BP f85 f168 l1 l12 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l12,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 21,d.l 22,d.l 23,d.m 10 36 0,d.m 14 38 6,d.m 20 25 16,d.m 27 52 16,d.m 30 54 22,z 8,z 9,z 11,z 12,z 13,z 15,z 24,z 26,z 28,z 29,z 31,z 32,z 33,z 34,z 35,z 37,z 39,z 48,z 49,z 50,z 51,z 53,z 55,p 0,p 2,p 4,p 20,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el13_4_1: BP f100 f104 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 10 25 8,d.m 20 34 0,d.m 22 38 6,d.m 28 42 8,d.m 30 46 14,z 16,z 17,z 18,z 19,z 21,z 23,z 24,z 26,z 27,z 29,z 31,z 32,z 33,z 35,z 36,z 37,z 39,z 40,z 41,z 43,z 44,z 45,z 47,p 0,p 2,p 4,p 10,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el13_4_2: BP f85 f121 l0 l7 (3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 18 20 16,d.m 20 36 4,d.m 22 38 6,d.m 22 39 6,d.m 22 46 6,d.m 22 47 6,d.m 30 40 8,d.m 30 41 8,d.m 30 44 12,d.m 30 45 12,z 16,z 17,z 18,z 19,z 21,z 23,z 24,z 25,z 26,z 27,z 28,z 29,z 31,z 32,z 33,z 34,z 35,z 37,z 42,z 43,p 0,p 2,p 4,p 10,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el15_2_1: BP f67 f186 l2 l13 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l13,wC] at *
  linarith only [d.l 1,d.l 3,d.l 9,d.l 11,d.l 17,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 6 34 2,d.m 12 42 8,d.m 14 57 8,d.m 22 48 16,d.m 28 50 16,d.m 30 58 26,z 4,z 5,z 7,z 13,z 15,z 20,z 21,z 23,z 29,z 31,z 32,z 33,z 35,z 40,z 41,z 43,z 49,z 51,z 56,z 59,p 0,p 2,p 10,p 18,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el15_3_1: BP f67 f181 l1 l11 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l11,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 10 34 2,d.m 12 38 4,d.m 14 53 4,d.m 26 48 16,d.m 28 50 16,d.m 30 54 22,z 8,z 9,z 11,z 13,z 15,z 24,z 25,z 27,z 29,z 31,z 32,z 33,z 35,z 36,z 37,z 39,z 49,z 51,z 52,z 55,p 0,p 2,p 6,p 18,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el15_4_1: BP f67 f178 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 18 34 2,d.m 22 45 4,d.m 24 42 8,d.m 26 40 8,d.m 28 38 4,d.m 30 46 14,z 16,z 17,z 19,z 20,z 21,z 23,z 25,z 27,z 29,z 31,z 32,z 33,z 35,z 36,z 37,z 39,z 41,z 43,z 44,z 47,p 0,p 2,p 6,p 10,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el16_2_1: BP f74 f116 l2 l13 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l13,wC] at *
  linarith only [d.l 1,d.l 3,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 6 34 2,d.m 14 24 8,d.m 20 24 16,d.m 21 24 16,d.m 24 43 8,d.m 30 58 26,z 4,z 5,z 7,z 12,z 13,z 15,z 22,z 23,z 28,z 29,z 31,z 32,z 33,z 35,z 40,z 41,z 42,z 48,z 49,z 50,z 51,z 56,z 57,z 59,p 0,p 2,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el20_4_0: BP f188 f117 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 17 33 1,d.m 19 35 3,d.m 21 37 5,d.m 23 47 7,d.m 25 41 9,d.m 27 39 3,d.m 29 45 13,d.m 31 43 11,z 32,z 34,z 36,z 38,z 40,z 42,z 44,z 46,z 16,z 18,z 20,z 22,z 24,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el20_4_1: BP f205 f137 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 17 34 0,d.m 19 35 3,d.m 21 39 5,d.m 23 38 6,d.m 25 47 9,d.m 27 42 10,d.m 29 46 12,d.m 31 43 11,z 32,z 33,z 36,z 37,z 40,z 41,z 44,z 45,z 16,z 18,z 20,z 22,z 24,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el20_4_2: BP f150 f169 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 3,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 17 36 0,d.m 19 39 3,d.m 21 37 5,d.m 23 45 5,d.m 25 47 9,d.m 27 46 10,d.m 29 44 12,d.m 31 38 6,z 32,z 33,z 34,z 35,z 40,z 41,z 42,z 43,z 16,z 18,z 20,z 22,z 24,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el20_4_3: BP f106 f167 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 13,d.l 14,d.l 15,d.m 17 40 0,d.m 19 43 3,d.m 21 45 5,d.m 23 47 7,d.m 25 41 9,d.m 27 42 10,d.m 29 46 12,d.m 31 44 12,z 32,z 33,z 34,z 35,z 36,z 37,z 38,z 39,z 16,z 18,z 20,z 22,z 24,z 26,z 28,z 30,p 0,p 1,p 2,p 4,p 8,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el21_3_0: BP f84 f123 l1 l11 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l11,wD] at *
  linarith only [d.l 6,d.l 7,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 33 1,d.m 11 55 3,d.m 13 39 5,d.m 15 35 3,d.m 25 54 16,d.m 27 51 19,d.m 29 37 5,d.m 30 49 16,d.m 31 53 21,z 8,z 10,z 12,z 14,z 24,z 26,z 28,z 32,z 34,z 36,z 38,z 48,z 50,z 52,p 0,p 1,p 2,p 4,p 17,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el21_3_1: BP f79 f113 l1 l12 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l12,wD] at *
  linarith only [d.l 5,d.l 6,d.l 7,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 34 0,d.m 11 51 3,d.m 13 53 5,d.m 15 38 6,d.m 17 52 16,d.m 25 48 16,d.m 27 35 3,d.m 29 55 21,d.m 31 39 7,z 8,z 10,z 12,z 14,z 24,z 26,z 28,z 30,z 32,z 33,z 36,z 37,z 49,z 50,z 54,p 0,p 1,p 2,p 4,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el21_3_2: BP f88 f107 l1 l12 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l12,wD] at *
  linarith only [d.l 3,d.l 6,d.l 7,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 36 0,d.m 11 55 3,d.m 13 53 5,d.m 15 38 6,d.m 17 26 16,d.m 25 54 16,d.m 27 50 18,d.m 29 37 5,d.m 31 39 7,z 8,z 10,z 12,z 14,z 24,z 28,z 30,z 32,z 33,z 34,z 35,z 48,z 49,z 51,z 52,p 0,p 1,p 2,p 4,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el21_4_0: BP f84 f201 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 17 33 1,d.m 19 43 3,d.m 21 37 5,d.m 23 47 7,d.m 25 46 8,d.m 27 35 3,d.m 29 39 5,d.m 30 41 8,d.m 31 45 13,z 16,z 18,z 20,z 22,z 24,z 26,z 28,z 32,z 34,z 36,z 38,z 40,z 42,z 44,p 0,p 1,p 2,p 4,p 9,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el21_4_1: BP f79 f182 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 5,d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 9 28 8,d.m 17 34 0,d.m 19 43 3,d.m 21 47 5,d.m 23 39 7,d.m 25 46 8,d.m 27 35 3,d.m 29 44 12,d.m 31 38 6,z 16,z 18,z 20,z 22,z 24,z 26,z 30,z 32,z 33,z 36,z 37,z 40,z 41,z 42,z 45,p 0,p 1,p 2,p 4,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el21_4_2: BP f88 f176 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 3,d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 9 28 8,d.m 17 36 0,d.m 19 47 3,d.m 21 45 5,d.m 23 39 7,d.m 25 46 8,d.m 27 42 10,d.m 29 37 5,d.m 31 38 6,z 16,z 18,z 20,z 22,z 24,z 26,z 30,z 32,z 33,z 34,z 35,z 40,z 41,z 43,z 44,p 0,p 1,p 2,p 4,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el22_3_0: BP f93 f203 l1 l11 (3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l11,wD] at *
  linarith only [d.l 6,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 33 1,d.m 11 55 3,d.m 13 39 5,d.m 15 37 5,d.m 18 24 16,d.m 18 29 16,d.m 27 51 19,d.m 31 35 3,z 8,z 10,z 12,z 14,z 25,z 26,z 28,z 30,z 32,z 34,z 36,z 38,z 48,z 49,z 50,z 52,z 53,z 54,p 0,p 1,p 2,p 4,p 18,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el22_3_1: BP f92 f108 l1 l12 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l12,wD] at *
  linarith only [d.l 5,d.l 6,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 34 0,d.m 9 50 0,d.m 11 51 3,d.m 11 55 3,d.m 13 39 5,d.m 13 55 5,d.m 15 54 6,d.m 15 55 7,d.m 18 48 16,d.m 18 49 16,d.m 27 35 3,d.m 27 51 19,d.m 29 50 16,d.m 31 38 6,d.m 31 39 7,z 8,z 10,z 12,z 14,z 24,z 25,z 26,z 28,z 29,z 30,z 32,z 33,z 36,z 37,z 48,z 52,z 53,p 0,p 1,p 2,p 4,p 18,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el22_3_2: BP f95 f122 l1 l12 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l12,wD] at *
  linarith only [d.l 5,d.l 6,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 36 0,d.m 11 55 3,d.m 13 37 5,d.m 15 38 6,d.m 18 24 16,d.m 18 29 16,d.m 27 39 3,d.m 31 54 22,z 8,z 10,z 12,z 14,z 25,z 26,z 28,z 30,z 32,z 33,z 34,z 35,z 48,z 49,z 50,z 51,z 52,z 53,p 0,p 1,p 2,p 4,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el22_4_0: BP f93 f194 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 5,d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 9 26 8,d.m 18 20 16,d.m 18 33 0,d.m 19 39 3,d.m 19 43 3,d.m 22 39 6,d.m 22 47 6,d.m 23 37 5,d.m 23 45 5,d.m 27 35 3,d.m 27 47 11,d.m 30 41 8,d.m 31 39 7,d.m 31 45 13,z 16,z 17,z 20,z 21,z 24,z 25,z 28,z 29,z 30,z 32,z 34,z 36,z 38,z 40,z 42,z 44,z 46,p 0,p 1,p 2,p 4,p 9,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el22_4_1: BP f92 f110 l0 l7 (3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 5,d.l 6,d.l 7,d.l 10,d.l 12,d.l 13,d.l 14,d.l 15,d.m 9 24 8,d.m 9 46 8,d.m 18 34 2,d.m 19 39 3,d.m 22 38 6,d.m 23 35 3,d.m 27 47 11,d.m 31 43 11,z 16,z 17,z 20,z 21,z 25,z 26,z 28,z 29,z 30,z 32,z 33,z 36,z 37,z 40,z 41,z 42,z 44,z 45,p 0,p 1,p 2,p 4,p 9,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el22_4_2: BP f95 f196 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 9 24 8,d.m 9 46 8,d.m 18 36 0,d.m 19 47 3,d.m 22 38 6,d.m 23 45 5,d.m 27 39 3,d.m 31 37 5,z 16,z 17,z 20,z 21,z 25,z 26,z 28,z 29,z 30,z 32,z 33,z 34,z 35,z 40,z 41,z 42,z 43,z 44,p 0,p 1,p 2,p 4,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el24_2_0: BP f72 f143 l2 l13 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l13,wC] at *
  linarith only [d.l 10,d.l 11,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 5 33 1,d.m 7 43 3,d.m 12 41 8,d.m 13 40 8,d.m 15 35 3,d.m 21 48 16,d.m 23 51 19,d.m 29 57 25,d.m 30 49 16,d.m 31 59 27,z 4,z 6,z 14,z 20,z 22,z 28,z 32,z 34,z 42,z 50,z 56,z 58,p 0,p 1,p 2,p 9,p 17,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el24_2_1: BP f73 f109 l2 l21 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l21,wC] at *
  linarith only [d.l 10,d.l 11,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 5 34 0,d.m 7 43 3,d.m 9 30 8,d.m 13 42 8,d.m 15 35 3,d.m 17 50 16,d.m 21 48 16,d.m 23 51 19,d.m 29 59 25,d.m 31 58 26,z 4,z 6,z 12,z 14,z 20,z 22,z 28,z 32,z 33,z 40,z 41,z 49,z 56,z 57,p 0,p 1,p 2,p 9,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el24_3_0: BP f72 f119 l1 l11 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l11,wD] at *
  linarith only [d.l 6,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 33 1,d.m 11 51 3,d.m 12 37 4,d.m 13 36 4,d.m 15 55 7,d.m 25 48 16,d.m 27 35 3,d.m 29 53 21,d.m 30 49 16,d.m 31 39 7,z 8,z 10,z 14,z 24,z 26,z 28,z 32,z 34,z 38,z 50,z 52,z 54,p 0,p 1,p 2,p 5,p 17,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el24_3_1: BP f73 f153 l1 l12 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l12,wD] at *
  linarith only [d.l 6,d.l 7,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 5 30 4,d.m 9 34 0,d.m 11 39 3,d.m 13 38 4,d.m 15 35 3,d.m 17 50 16,d.m 25 48 16,d.m 27 51 19,d.m 29 55 21,d.m 31 54 22,z 8,z 10,z 12,z 14,z 24,z 26,z 28,z 32,z 33,z 36,z 37,z 49,z 52,z 53,p 0,p 1,p 2,p 5,p 17,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el24_4_0: BP f72 f158 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 6,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 17 33 1,d.m 19 43 3,d.m 21 36 4,d.m 22 37 4,d.m 23 47 7,d.m 25 40 8,d.m 27 35 3,d.m 29 45 13,d.m 30 41 8,d.m 31 39 7,z 16,z 18,z 20,z 24,z 26,z 28,z 32,z 34,z 38,z 42,z 44,z 46,p 0,p 1,p 2,p 5,p 9,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el24_4_1: BP f73 f197 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 5 30 4,d.m 9 42 8,d.m 17 34 0,d.m 19 35 3,d.m 19 39 3,d.m 21 46 4,d.m 23 39 7,d.m 23 43 3,d.m 25 40 8,d.m 27 35 3,d.m 27 43 11,d.m 29 47 13,d.m 31 38 6,z 16,z 18,z 20,z 22,z 24,z 26,z 28,z 32,z 33,z 36,z 37,z 41,z 44,z 45,p 0,p 1,p 2,p 5,p 9,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el25_2_0: BP f70 f204 l2 l13 (3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l13,wC] at *
  linarith only [d.l 10,d.l 11,d.l 17,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 5 33 1,d.m 7 35 3,d.m 13 42 8,d.m 15 43 11,d.m 15 51 3,d.m 18 20 16,d.m 18 21 16,d.m 23 43 3,d.m 23 59 19,d.m 28 41 8,d.m 31 51 19,d.m 31 59 27,z 4,z 6,z 12,z 14,z 22,z 29,z 30,z 32,z 34,z 40,z 48,z 49,z 50,z 56,z 57,z 58,p 0,p 1,p 2,p 9,p 18,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el25_2_1: BP f71 f120 l2 l21 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l21,wC] at *
  linarith only [d.l 10,d.l 11,d.l 17,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 5 34 0,d.m 7 35 3,d.m 9 58 8,d.m 13 42 8,d.m 15 43 11,d.m 15 51 3,d.m 18 20 16,d.m 23 43 3,d.m 23 59 19,d.m 29 50 16,d.m 31 51 19,d.m 31 59 27,z 4,z 6,z 12,z 14,z 21,z 22,z 28,z 30,z 32,z 33,z 40,z 41,z 48,z 49,z 56,z 57,p 0,p 1,p 2,p 9,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el25_3_0: BP f70 f146 l1 l11 (3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l11,wD] at *
  linarith only [d.l 6,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 33 1,d.m 11 35 3,d.m 11 39 3,d.m 13 38 4,d.m 15 39 7,d.m 15 51 3,d.m 18 24 16,d.m 18 52 16,d.m 27 35 3,d.m 27 51 19,d.m 28 37 4,d.m 31 55 23,z 8,z 10,z 12,z 14,z 25,z 26,z 29,z 30,z 32,z 34,z 36,z 48,z 49,z 50,z 53,z 54,p 0,p 1,p 2,p 5,p 18,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el25_3_1: BP f71 f193 l1 l12 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l12,wD] at *
  linarith only [d.l 4,d.l 6,d.l 7,d.l 17,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 9 34 0,d.m 11 35 3,d.m 11 39 3,d.m 13 38 4,d.m 15 39 7,d.m 15 51 3,d.m 18 24 16,d.m 27 35 3,d.m 27 51 19,d.m 29 50 16,d.m 31 55 23,z 8,z 10,z 12,z 14,z 25,z 26,z 28,z 30,z 32,z 33,z 36,z 37,z 48,z 49,z 52,z 53,z 54,p 0,p 1,p 2,p 5,p 18,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el25_4_0: BP f70 f187 l0 l6 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l6,wE] at *
  linarith only [d.l 4,d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 5 36 4,d.m 9 28 8,d.m 9 40 8,d.m 18 20 16,d.m 18 33 0,d.m 19 35 3,d.m 19 39 3,d.m 20 37 4,d.m 23 39 7,d.m 23 43 3,d.m 27 35 3,d.m 27 47 11,d.m 28 41 8,d.m 31 43 11,d.m 31 45 13,z 16,z 17,z 21,z 22,z 24,z 25,z 26,z 29,z 30,z 32,z 34,z 38,z 42,z 44,z 46,p 0,p 1,p 2,p 5,p 9,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el25_4_1: BP f71 f151 l0 l7 (3) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l7,wE] at *
  linarith only [d.l 6,d.l 8,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 5 22 4,d.m 5 46 4,d.m 18 34 2,d.m 19 43 3,d.m 23 47 7,d.m 27 35 3,d.m 31 39 7,z 16,z 17,z 20,z 21,z 24,z 25,z 26,z 28,z 29,z 30,z 32,z 33,z 36,z 37,z 38,z 40,z 41,z 42,z 44,z 45,p 0,p 1,p 2,p 5,p 9,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el26_2_0: BP f76 f160 l2 l13 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l13,wC] at *
  linarith only [d.l 3,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 26,d.l 27,d.m 5 33 1,d.m 7 35 3,d.m 24 41 8,d.m 29 59 25,d.m 31 57 25,z 4,z 6,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 28,z 30,z 32,z 34,z 40,z 42,z 43,z 48,z 49,z 50,z 51,z 56,z 58,p 0,p 1,p 2,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el26_2_1: BP f66 f195 l2 l21 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l21,wC] at *
  linarith only [d.l 3,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 5 34 0,d.m 7 35 3,d.m 24 41 8,d.m 29 59 25,d.m 31 58 26,z 4,z 6,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 28,z 30,z 32,z 33,z 40,z 42,z 43,z 48,z 49,z 50,z 51,z 56,z 57,p 0,p 1,p 2,p 24,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el28_1_0: BP f57 f152 l4 l18 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  by_cases h0: v 61 = 0
  ·
    simp only [l4,l18,wB] at *
    linarith only [d.l 12,d.l 13,d.l 20,d.l 21,d.l 24,d.l 25,d.l 28,d.l 29,d.m 3 33 1,d.m 5 33 1,d.m 7 44 4,d.m 11 56 8,d.m 14 37 4,d.m 15 45 13,d.m 18 49 16,d.m 19 52 16,d.m 22 37 4,d.m 23 53 21,d.m 26 41 8,d.m 26 49 16,d.m 27 57 25,d.m 30 41 8,d.m 31 45 13,d.m 31 53 21,d.m 31 57 25,z 2,z 6,z 10,z 14,z 26,z 32,z 36,z 40,z 44,z 48,z 52,z 56,z 60,p 0,p 1,p 5,p 9,p 17,ngC,bad,h0]
  ·
    have h0one: v 61 = 1 := by have := d.low 61; have := d.high 61; omega
    simp only [l4,l18,wB] at *
    linarith only [d.u 11,d.l 12,d.u 19,d.l 20,d.l 24,d.l 28,d.m 3 5 1,d.m 5 30 4,d.m 7 14 6,d.m 9 10 8,d.m 15 61 13,d.m 17 18 16,d.m 23 61 21,d.m 27 61 25,d.m 31 61 29,z 2,z 6,z 22,z 26,p 0,p 5,p 9,p 17,ngC,h0one]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el28_2_0: BP f57 f170 l2 l13 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  by_cases h0: v 59 = 0
  ·
    simp only [l2,l13,wC] at *
    linarith only [d.l 10,d.l 11,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 5 33 1,d.m 7 42 2,d.m 7 50 2,d.m 7 58 2,d.m 12 41 8,d.m 13 42 8,d.m 14 35 2,d.m 15 43 11,d.m 20 49 16,d.m 21 50 16,d.m 22 35 2,d.m 23 51 19,d.m 29 57 25,d.m 30 41 8,d.m 30 49 16,d.m 31 43 11,d.m 31 51 19,d.m 31 57 25,z 4,z 6,z 14,z 20,z 28,z 32,z 34,z 40,z 48,z 56,z 58,p 0,p 1,p 3,p 5,p 9,p 17,ngC,bad,h0]
  ·
    have h0one: v 59 = 1 := by have := d.low 59; have := d.high 59; omega
    simp only [l2,l13,wC] at *
    linarith only [d.l 8,d.l 10,d.l 18,d.l 24,d.l 26,d.l 58,d.m 5 33 1,d.m 7 58 2,d.m 13 30 12,d.m 14 21 4,d.m 15 59 11,d.m 17 20 16,d.m 23 59 19,d.m 29 59 25,d.m 31 59 27,z 4,z 6,z 12,z 22,z 28,p 0,p 33,p 3,p 9,p 17,ngC,h0one]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el28_3_0: BP f57 f172 l1 l11 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  by_cases h0: v 55 = 0
  ·
    simp only [l1,l11,wD] at *
    linarith only [d.l 6,d.l 7,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 5 33 1,d.m 9 33 1,d.m 10 35 2,d.m 11 50 2,d.m 12 37 4,d.m 13 38 4,d.m 15 39 7,d.m 25 50 16,d.m 25 54 16,d.m 26 35 2,d.m 26 49 16,d.m 27 51 19,d.m 29 53 21,d.m 30 37 4,d.m 30 49 16,d.m 31 39 7,d.m 31 51 19,d.m 31 53 21,z 8,z 14,z 24,z 28,z 32,z 34,z 36,z 38,z 48,z 52,z 54,p 0,p 1,p 3,p 5,p 17,ngC,bad,h0]
  ·
    have h0one: v 55 = 1 := by have := d.low 55; have := d.high 55; omega
    simp only [l1,l11,wD] at *
    linarith only [d.l 6,d.u 9,d.l 16,d.l 20,d.l 22,d.l 54,d.m 5 25 1,d.m 5 28 4,d.m 11 54 2,d.m 13 30 12,d.m 15 55 7,d.m 26 55 18,d.m 27 55 19,d.m 29 55 21,d.m 31 55 23,z 8,z 10,z 12,z 14,z 24,p 0,p 3,p 5,p 17,ngC,h0one]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el28_4_0: BP f57 f198 l0 l7 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  by_cases h0: v 47 = 0
  ·
    simp only [l0,l7,wE] at *
    linarith only [d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 5 33 1,d.m 17 33 1,d.m 18 35 2,d.m 19 42 2,d.m 20 37 4,d.m 21 38 4,d.m 22 35 2,d.m 23 39 7,d.m 25 42 8,d.m 25 46 8,d.m 26 41 8,d.m 27 43 11,d.m 29 45 13,d.m 30 37 4,d.m 30 41 8,d.m 31 39 7,d.m 31 43 11,d.m 31 45 13,z 16,z 22,z 24,z 26,z 28,z 32,z 34,z 36,z 38,z 40,z 44,z 46,p 0,p 1,p 3,p 5,p 9,ngC,bad,h0]
  ·
    have h0one: v 47 = 1 := by have := d.low 47; have := d.high 47; omega
    simp only [l0,l7,wE] at *
    linarith only [d.l 6,d.l 8,d.l 10,d.l 12,d.l 14,d.m 3 30 2,d.m 5 17 1,d.m 5 28 4,d.m 5 30 4,d.m 10 19 2,d.m 17 20 16,d.m 18 25 16,d.m 19 20 16,d.m 21 28 20,d.m 21 33 1,d.m 23 47 7,d.m 27 47 11,d.m 29 47 13,d.m 31 47 15,z 16,z 22,z 24,z 26,p 0,p 33,p 3,p 5,p 9,ngC,h0one]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el29_1_0: BP f45 f155 l4 l18 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,l18,wB] at *
  linarith only [d.l 9,d.l 12,d.l 13,d.l 17,d.l 20,d.l 21,d.l 25,d.l 28,d.l 29,d.m 3 33 1,d.m 7 36 4,d.m 10 24 8,d.m 14 24 8,d.m 18 24 16,d.m 22 37 4,d.m 24 52 16,d.m 27 57 25,d.m 31 61 29,z 2,z 6,z 11,z 15,z 19,z 23,z 26,z 30,z 32,z 40,z 41,z 44,z 45,z 48,z 49,z 53,z 56,z 60,p 0,p 1,p 5,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el29_2_0: BP f45 f126 l2 l13 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l13,wC] at *
  linarith only [d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 5 33 1,d.m 7 34 2,d.m 12 24 8,d.m 14 24 8,d.m 20 24 16,d.m 22 35 2,d.m 24 50 16,d.m 29 57 25,d.m 31 59 27,z 4,z 6,z 13,z 15,z 21,z 23,z 28,z 30,z 32,z 40,z 41,z 42,z 43,z 48,z 49,z 51,z 56,z 58,p 0,p 1,p 3,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem el30_1_0: BP f53 f138 l4 l18 (0) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,l18,wB] at *
  linarith only [d.l 5,d.l 8,d.l 9,d.l 13,d.l 16,d.l 17,d.l 20,d.l 21,d.l 25,d.l 29,d.m 3 33 1,d.m 7 28 4,d.m 10 28 8,d.m 27 28 24,d.m 28 36 4,d.m 28 44 12,d.m 28 45 12,d.m 28 57 24,d.m 31 61 29,z 2,z 6,z 11,z 14,z 15,z 18,z 19,z 22,z 23,z 26,z 30,z 32,z 37,z 40,z 41,z 48,z 49,z 52,z 53,z 56,z 60,p 0,p 1,p 28,ngC,bad]
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
abbrev f86: Finset ℕ := {0,4,24,36}
abbrev f154: Finset ℕ := {1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,29,30,31,32,33,34,35,37,38,39,48,49,50,51,52,53,54,55}
abbrev f147: Finset ℕ := {1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47}
abbrev f90: Finset ℕ := {0,2,4,24,34}
abbrev f177: Finset ℕ := {1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,29,31,32,33,35,36,37,39,48,49,50,51,52,53,54,55}
abbrev f101: Finset ℕ := {0,2,4,24,36}
abbrev f180: Finset ℕ := {1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,29,31,32,33,34,35,37,39,48,49,50,51,52,53,54,55}
abbrev f112: Finset ℕ := {1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,29,31,32,33,35,36,37,39,40,41,42,43,44,45,46,47}
abbrev f173: Finset ℕ := {1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,29,31,32,33,34,35,37,39,40,41,42,43,44,45,46,47}
abbrev f175: Finset ℕ := {1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,28,29,31,32,33,35,36,37,39,48,49,50,51,52,53,54,55}
abbrev f130: Finset ℕ := {1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,28,29,31,32,33,35,36,37,39,40,41,42,43,44,45,46,47}
abbrev f65: Finset ℕ := {0,2,28,34}
abbrev f161: Finset ℕ := {1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,31,32,33,35,40,41,42,43,48,49,50,51,56,57,58,59}
abbrev f128: Finset ℕ := {1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,31,32,33,35,36,37,38,39,48,49,50,51,52,53,54,55}
abbrev f159: Finset ℕ := {1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,31,32,33,35,36,37,38,39,40,41,42,43,44,45,46,47}
abbrev f97: Finset ℕ := {0,1,2,4,24,33}
abbrev f183: Finset ℕ := {8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,34,36,38,48,49,50,51,52,53,54,55}
abbrev f99: Finset ℕ := {0,1,2,4,24,34}
abbrev f179: Finset ℕ := {8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,33,36,37,48,49,50,51,52,53,54,55}
abbrev f83: Finset ℕ := {0,1,2,4,24,36}
abbrev f114: Finset ℕ := {8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,33,34,35,48,49,50,51,52,53,54,55}
abbrev f115: Finset ℕ := {8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,34,36,38,40,41,42,43,44,45,46,47}
abbrev f142: Finset ℕ := {8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,33,36,37,40,41,42,43,44,45,46,47}
abbrev f206: Finset ℕ := {8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,33,34,35,40,41,42,43,44,45,46,47}
abbrev f190: Finset ℕ := {4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,28,30,32,34,36,38,48,49,50,51,52,53,54,55}
abbrev f149: Finset ℕ := {4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,28,30,32,33,36,37,38,48,49,50,51,52,53,54,55}
abbrev f125: Finset ℕ := {4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,28,30,32,34,36,38,40,41,42,43,44,45,46,47}
abbrev f148: Finset ℕ := {4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,28,30,32,33,36,37,38,40,41,42,43,44,45,46,47}
abbrev f75: Finset ℕ := {0,1,2,28,33}
abbrev f129: Finset ℕ := {4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,32,34,40,41,42,43,48,49,50,51,56,57,58,59}
abbrev f77: Finset ℕ := {0,1,2,28,34}
abbrev f199: Finset ℕ := {4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,32,33,40,41,42,43,48,49,50,51,56,57,58,59}
abbrev f111: Finset ℕ := {4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,32,34,36,37,38,39,48,49,50,51,52,53,54,55}
abbrev f133: Finset ℕ := {4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,32,33,36,37,38,39,48,49,50,51,52,53,54,55}
abbrev f141: Finset ℕ := {4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,32,34,36,37,38,39,40,41,42,43,44,45,46,47}
abbrev f171: Finset ℕ := {4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,32,33,36,37,38,39,40,41,42,43,44,45,46,47}
abbrev f162: Finset ℕ := {2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,28,30,32,34,36,38,48,49,50,51,52,53,54,55}
abbrev f131: Finset ℕ := {2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,28,30,32,34,36,38,40,41,42,43,44,45,46,47}
abbrev f191: Finset ℕ := {2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,30,32,34,40,41,42,43,48,49,50,51,56,57,58,59}
abbrev f156: Finset ℕ := {2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,30,32,34,36,37,38,39,48,49,50,51,52,53,54,55}
abbrev f185: Finset ℕ := {2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,30,32,34,36,37,38,39,40,41,42,43,44,45,46,47}
abbrev f63: Finset ℕ := {0,1,6,24,33}
abbrev f157: Finset ℕ := {2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,27,28,29,32,36,37,40,41,44,45,48,49,52,53,56,60,61}
abbrev f139: Finset ℕ := {2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,27,28,29,32,34,35,40,41,42,43,48,49,50,51,56,58,59}
abbrev f134: Finset ℕ := {2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,27,28,29,32,34,35,36,37,38,48,49,50,51,52,53,54,55}
abbrev f145: Finset ℕ := {2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,26,27,28,29,32,34,35,36,37,38,40,41,42,43,44,45,46,47}
abbrev l3 (v: ℕ → ℤ) := 0+3*v 0+3*v 1+3*v 2+3*v 3+3*v 4+3*v 5+3*v 6+3*v 7-v 8-v 9-v 10-v 11-v 12-v 13-v 14-v 15+3*v 16+3*v 17+3*v 18+3*v 19+3*v 20+3*v 21+3*v 22+3*v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31-2*v 32-2*v 33-2*v 34-2*v 35-2*v 36-2*v 37-2*v 38-2*v 39-2*v 48-2*v 49-2*v 50-2*v 51-2*v 52-2*v 53-2*v 54-2*v 55
abbrev l5 (v: ℕ → ℤ) := 0+3*v 0+3*v 1+3*v 2+3*v 3+3*v 4+3*v 5+3*v 6+3*v 7+3*v 8+3*v 9+3*v 10+3*v 11+3*v 12+3*v 13+3*v 14+3*v 15-v 16-v 17-v 18-v 19-v 20-v 21-v 22-v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31-2*v 32-2*v 33-2*v 34-2*v 35-2*v 36-2*v 37-2*v 38-2*v 39-2*v 40-2*v 41-2*v 42-2*v 43-2*v 44-2*v 45-2*v 46-2*v 47
abbrev l16 (v: ℕ → ℤ) := 0+3*v 0+3*v 1+3*v 2+3*v 3-v 4-v 5-v 6-v 7+3*v 8+3*v 9+3*v 10+3*v 11-v 12-v 13-v 14-v 15+3*v 16+3*v 17+3*v 18+3*v 19-v 20-v 21-v 22-v 23+3*v 24+3*v 25+3*v 26+3*v 27-v 28-v 29-v 30-v 31-2*v 32-2*v 33-2*v 34-2*v 35-2*v 40-2*v 41-2*v 42-2*v 43-2*v 48-2*v 49-2*v 50-2*v 51-2*v 56-2*v 57-2*v 58-2*v 59
abbrev l92 (v: ℕ → ℤ) := 0+3*v 0+3*v 1-v 2-v 3+3*v 4+3*v 5-v 6-v 7+3*v 8+3*v 9-v 10-v 11+3*v 12+3*v 13-v 14-v 15+3*v 16+3*v 17-v 18-v 19+3*v 20+3*v 21-v 22-v 23+3*v 24+3*v 25-v 26-v 27+3*v 28+3*v 29-v 30-v 31-2*v 32-2*v 33-2*v 36-2*v 37-2*v 40-2*v 41-2*v 44-2*v 45-2*v 48-2*v 49-2*v 52-2*v 53-2*v 56-2*v 57-2*v 60-2*v 61
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep8_3_2: BP f86 f154 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 24 36 0,d.m 24 49 16,d.m 24 50 16,d.m 24 53 16,d.m 24 54 16,d.m 28 48 16,d.m 28 51 16,d.m 28 52 20,d.m 28 54 20,d.m 28 55 20,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 26,z 27,z 29,z 30,z 31,z 32,z 33,z 34,z 35,z 37,z 38,z 39,p 0,p 4,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep8_4_2: BP f86 f147 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 1,d.l 2,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 24 36 0,d.m 24 41 8,d.m 24 42 8,d.m 24 45 8,d.m 24 46 8,d.m 28 40 8,d.m 28 43 8,d.m 28 44 12,d.m 28 46 12,d.m 28 47 12,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 26,z 27,z 29,z 30,z 31,z 32,z 33,z 34,z 35,z 37,z 38,z 39,p 0,p 4,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep14_3_1: BP f90 f177 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 24 53 16,d.m 26 50 18,d.m 28 55 20,d.m 30 38 6,d.m 34 49 32,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 27,z 29,z 31,z 32,z 33,z 35,z 36,z 37,z 39,z 48,z 51,z 52,z 54,p 0,p 2,p 4,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep14_3_2: BP f101 f180 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 24 53 16,d.m 26 50 18,d.m 28 55 20,d.m 30 38 6,d.m 36 49 32,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 27,z 29,z 31,z 32,z 33,z 34,z 35,z 37,z 39,z 48,z 51,z 52,z 54,p 0,p 2,p 4,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep14_4_1: BP f90 f112 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 24 45 8,d.m 26 47 10,d.m 28 42 8,d.m 30 38 6,d.m 34 41 32,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 27,z 29,z 31,z 32,z 33,z 35,z 36,z 37,z 39,z 40,z 43,z 44,z 46,p 0,p 2,p 4,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep14_4_2: BP f101 f173 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 24 45 8,d.m 26 47 10,d.m 28 42 8,d.m 30 38 6,d.m 36 41 32,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 27,z 29,z 31,z 32,z 33,z 34,z 35,z 37,z 39,z 40,z 43,z 44,z 46,p 0,p 2,p 4,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep16_3_1: BP f74 f175 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 6 29 4,d.m 12 38 4,d.m 24 48 16,d.m 24 49 16,d.m 24 52 16,d.m 24 54 16,d.m 26 34 2,d.m 26 50 18,d.m 26 51 18,d.m 26 53 16,d.m 26 54 18,d.m 30 34 2,d.m 30 36 4,d.m 30 37 4,d.m 30 55 22,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 25,z 27,z 28,z 29,z 31,z 32,z 33,z 35,z 39,p 0,p 2,p 6,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep16_4_1: BP f74 f130 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 1,d.l 3,d.l 5,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 6 20 4,d.m 21 38 4,d.m 24 40 8,d.m 24 41 8,d.m 24 42 8,d.m 24 46 8,d.m 24 47 8,d.m 26 34 2,d.m 26 40 8,d.m 26 42 10,d.m 26 43 10,d.m 26 45 8,d.m 30 36 4,d.m 30 37 4,d.m 30 44 12,d.m 30 45 12,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 25,z 27,z 28,z 29,z 31,z 32,z 33,z 35,z 39,p 0,p 2,p 6,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep17_2_1: BP f65 f161 l2 l16 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l16,wC] at *
  linarith only [d.l 1,d.l 3,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 28 40 8,d.m 28 42 8,d.m 28 43 8,d.m 28 51 16,d.m 28 56 24,d.m 28 57 24,d.m 28 59 24,d.m 30 34 2,d.m 30 41 8,d.m 30 48 16,d.m 30 49 16,d.m 30 50 18,d.m 30 57 24,d.m 30 58 26,z 4,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 29,z 31,z 32,z 33,z 35,p 0,p 2,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep17_3_1: BP f65 f128 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 1,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 28 36 4,d.m 28 38 4,d.m 28 39 4,d.m 28 51 16,d.m 28 52 20,d.m 28 54 20,d.m 28 55 20,d.m 30 34 2,d.m 30 37 4,d.m 30 48 16,d.m 30 49 16,d.m 30 50 18,d.m 30 53 20,d.m 30 54 22,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 24,z 25,z 26,z 27,z 29,z 31,z 32,z 33,z 35,p 0,p 2,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep17_4_1: BP f65 f159 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 1,d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 28 36 4,d.m 28 38 4,d.m 28 39 4,d.m 28 42 8,d.m 28 43 8,d.m 28 44 12,d.m 28 47 12,d.m 30 34 2,d.m 30 37 4,d.m 30 40 8,d.m 30 41 8,d.m 30 42 10,d.m 30 45 12,d.m 30 46 14,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 29,z 31,z 32,z 33,z 35,p 0,p 2,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep23_3_0: BP f97 f183 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 24 33 0,d.m 24 54 16,d.m 25 55 17,d.m 26 51 18,d.m 26 52 16,d.m 27 35 3,d.m 28 51 16,d.m 28 55 20,d.m 29 37 5,d.m 29 39 5,d.m 30 39 6,d.m 31 35 3,d.m 31 37 5,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 32,z 34,z 36,z 38,z 48,z 49,z 50,z 52,z 53,p 0,p 1,p 2,p 4,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep23_3_1: BP f99 f179 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 24 34 0,d.m 24 54 16,d.m 25 55 17,d.m 26 51 18,d.m 26 52 16,d.m 27 35 3,d.m 28 51 16,d.m 28 55 20,d.m 29 39 5,d.m 30 38 6,d.m 31 35 3,d.m 31 38 6,d.m 31 39 7,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 32,z 33,z 36,z 37,z 48,z 49,z 50,z 52,z 53,p 0,p 1,p 2,p 4,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep23_3_2: BP f83 f114 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 1 36 0,d.m 24 49 16,d.m 24 54 16,d.m 25 55 17,d.m 26 51 18,d.m 27 39 3,d.m 28 36 4,d.m 28 55 20,d.m 29 37 5,d.m 29 39 5,d.m 30 38 6,d.m 31 37 5,d.m 31 38 6,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 32,z 33,z 34,z 35,z 48,z 49,z 50,z 51,z 52,z 53,p 0,p 1,p 2,p 4,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep23_4_0: BP f97 f115 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 24 33 0,d.m 24 46 8,d.m 25 47 9,d.m 26 43 10,d.m 26 44 8,d.m 27 35 3,d.m 28 43 8,d.m 28 47 12,d.m 29 37 5,d.m 29 39 5,d.m 30 39 6,d.m 31 35 3,d.m 31 37 5,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 32,z 34,z 36,z 38,z 40,z 41,z 42,z 44,z 45,p 0,p 1,p 2,p 4,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep23_4_1: BP f99 f142 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 24 34 0,d.m 24 41 8,d.m 24 46 8,d.m 25 47 9,d.m 26 43 10,d.m 27 35 3,d.m 28 34 0,d.m 28 43 8,d.m 28 47 12,d.m 29 39 5,d.m 30 38 6,d.m 31 35 3,d.m 31 38 6,d.m 31 39 7,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 32,z 33,z 36,z 37,z 40,z 41,z 42,z 44,z 45,p 0,p 1,p 2,p 4,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep23_4_2: BP f83 f206 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 3,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 1 36 0,d.m 24 46 8,d.m 25 47 9,d.m 26 43 10,d.m 27 39 3,d.m 28 36 4,d.m 28 47 12,d.m 29 37 5,d.m 29 39 5,d.m 30 38 6,d.m 31 37 5,d.m 31 38 6,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 32,z 33,z 34,z 35,z 40,z 41,z 42,z 43,z 44,z 45,p 0,p 1,p 2,p 4,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep26_3_0: BP f76 f190 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 3,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 5 14 4,d.m 24 54 16,d.m 25 49 17,d.m 26 33 0,d.m 27 35 3,d.m 28 37 4,d.m 29 53 21,d.m 31 39 7,z 8,z 9,z 10,z 11,z 12,z 13,z 15,z 30,z 32,z 34,z 36,z 38,z 48,z 50,z 51,z 52,z 55,p 0,p 1,p 2,p 5,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep26_3_1: BP f66 f149 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 4,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.u 34,d.m 5 12 4,d.m 24 50 16,d.m 24 52 16,d.m 25 55 17,d.m 26 54 18,d.m 27 39 3,d.m 29 53 21,d.m 31 35 3,z 8,z 9,z 10,z 11,z 13,z 14,z 15,z 28,z 30,z 32,z 33,z 36,z 37,z 38,z 48,z 49,z 51,p 0,p 1,p 2,p 5,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep26_4_0: BP f76 f125 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 3,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 5 30 4,d.m 24 41 8,d.m 25 42 8,d.m 26 33 0,d.m 27 35 3,d.m 28 37 4,d.m 29 46 12,d.m 31 39 7,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 32,z 34,z 36,z 38,z 40,z 43,z 44,z 45,z 47,p 0,p 1,p 2,p 5,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep26_4_1: BP f66 f148 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 4,d.l 6,d.l 7,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 5 20 4,d.m 24 42 8,d.m 24 44 8,d.m 25 45 9,d.m 26 47 10,d.m 27 39 3,d.m 29 43 9,d.m 31 35 3,d.m 34 40 32,z 16,z 17,z 18,z 19,z 21,z 22,z 23,z 28,z 30,z 32,z 33,z 36,z 37,z 38,z 41,z 46,p 0,p 1,p 2,p 5,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep27_2_0: BP f75 f129 l2 l16 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l16,wC] at *
  linarith only [d.l 3,d.l 8,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 28 48 16,d.m 28 50 16,d.m 28 57 24,d.m 28 59 24,d.m 29 49 17,d.m 30 43 10,d.m 31 35 3,d.m 33 56 32,z 4,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 32,z 34,z 40,z 41,z 42,z 51,z 58,p 0,p 1,p 2,p 28,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep27_2_1: BP f77 f199 l2 l16 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l16,wC] at *
  linarith only [d.l 3,d.l 8,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 28 48 16,d.m 28 50 16,d.m 28 57 24,d.m 28 59 24,d.m 29 49 17,d.m 30 43 10,d.m 31 35 3,d.m 34 56 32,z 4,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 32,z 33,z 40,z 41,z 42,z 51,z 58,p 0,p 1,p 2,p 28,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep27_3_0: BP f75 f111 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 21,d.l 22,d.l 23,d.m 28 48 16,d.m 28 50 16,d.m 28 53 20,d.m 28 55 20,d.m 29 49 17,d.m 30 39 6,d.m 31 35 3,d.m 33 52 32,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 24,z 25,z 26,z 27,z 32,z 34,z 36,z 37,z 38,z 51,z 54,p 0,p 1,p 2,p 28,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep27_3_1: BP f77 f133 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 21,d.l 22,d.l 23,d.m 28 48 16,d.m 28 50 16,d.m 28 53 20,d.m 28 55 20,d.m 29 49 17,d.m 30 39 6,d.m 31 35 3,d.m 34 52 32,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 24,z 25,z 26,z 27,z 32,z 33,z 36,z 37,z 38,z 51,z 54,p 0,p 1,p 2,p 28,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep27_4_0: BP f75 f141 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 13,d.l 14,d.l 15,d.m 28 40 8,d.m 28 42 8,d.m 28 45 12,d.m 28 47 12,d.m 29 41 9,d.m 30 39 6,d.m 31 35 3,d.m 33 38 32,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 32,z 34,z 36,z 37,z 43,z 44,z 46,p 0,p 1,p 2,p 28,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep27_4_1: BP f77 f171 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 3,d.l 4,d.l 5,d.l 6,d.l 7,d.l 9,d.l 10,d.l 11,d.l 13,d.l 14,d.l 15,d.m 28 40 8,d.m 28 42 8,d.m 28 45 12,d.m 28 47 12,d.m 29 41 9,d.m 30 39 6,d.m 31 35 3,d.m 34 44 32,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 32,z 33,z 36,z 37,z 38,z 43,z 46,p 0,p 1,p 2,p 28,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep29_3_0: BP f45 f162 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 6,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 3 38 2,d.m 5 12 4,d.m 24 33 0,d.m 24 51 16,d.m 24 52 16,d.m 25 49 17,d.m 26 35 2,d.m 27 54 18,d.m 28 37 4,d.m 29 53 21,d.m 31 39 7,z 8,z 9,z 10,z 11,z 13,z 14,z 15,z 30,z 32,z 34,z 36,z 48,z 50,z 55,p 0,p 1,p 3,p 5,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep29_4_0: BP f45 f131 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 6,d.l 7,d.l 8,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 3 18 2,d.m 5 36 4,d.m 20 37 4,d.m 24 33 0,d.m 25 41 9,d.m 26 35 2,d.m 27 46 10,d.m 29 43 9,d.m 31 39 7,z 16,z 17,z 19,z 21,z 22,z 23,z 28,z 30,z 32,z 34,z 38,z 40,z 42,z 44,z 45,z 47,p 0,p 1,p 3,p 5,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep30_2_0: BP f53 f191 l2 l16 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l16,wC] at *
  linarith only [d.l 2,d.l 8,d.l 9,d.l 10,d.l 11,d.l 16,d.l 17,d.l 18,d.l 19,d.l 24,d.l 25,d.l 26,d.l 27,d.m 6 35 2,d.m 28 48 16,d.m 28 49 16,d.m 28 50 16,d.m 28 57 24,d.m 28 59 24,d.m 29 33 1,d.m 29 40 8,d.m 29 41 9,d.m 29 43 9,d.m 29 58 24,d.m 31 33 1,d.m 31 34 2,d.m 31 42 10,d.m 31 48 16,d.m 31 51 19,d.m 31 56 24,z 4,z 5,z 6,z 7,z 12,z 13,z 14,z 15,z 20,z 21,z 22,z 23,z 30,z 32,p 0,p 1,p 3,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep30_3_0: BP f53 f156 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 2,d.l 4,d.l 5,d.l 6,d.l 7,d.l 16,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 14 35 2,d.m 28 37 4,d.m 28 39 4,d.m 28 48 16,d.m 28 49 16,d.m 28 50 16,d.m 28 51 16,d.m 29 33 1,d.m 29 36 4,d.m 29 37 5,d.m 29 53 21,d.m 29 55 21,d.m 31 34 2,d.m 31 38 6,d.m 31 51 19,d.m 31 52 20,d.m 31 54 22,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 24,z 25,z 26,z 27,z 30,z 32,p 0,p 1,p 3,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep30_4_0: BP f53 f185 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 2,d.l 4,d.l 5,d.l 6,d.l 7,d.l 8,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 26 35 2,d.m 28 39 4,d.m 28 40 8,d.m 28 41 8,d.m 28 42 8,d.m 28 43 8,d.m 28 45 12,d.m 29 36 4,d.m 29 37 5,d.m 29 39 5,d.m 29 46 12,d.m 29 47 13,d.m 31 33 1,d.m 31 34 2,d.m 31 38 6,d.m 31 40 8,d.m 31 44 12,z 16,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 30,z 32,p 0,p 1,p 3,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep31_1_0: BP f63 f157 l4 l92 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l4,l92,wB] at *
  linarith only [d.l 5,d.l 9,d.l 12,d.l 13,d.l 17,d.l 20,d.l 21,d.l 25,d.l 28,d.l 29,d.m 6 36 4,d.m 6 61 4,d.m 7 45 5,d.m 19 24 16,d.m 24 40 8,d.m 24 41 8,d.m 24 49 16,d.m 30 53 20,d.m 31 57 25,d.m 33 44 32,z 2,z 3,z 10,z 11,z 14,z 15,z 18,z 22,z 23,z 26,z 27,z 32,z 37,z 48,z 52,z 56,z 60,p 0,p 1,p 6,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep31_2_0: BP f63 f139 l2 l16 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l2,l16,wC] at *
  linarith only [d.l 2,d.l 3,d.l 9,d.l 10,d.l 11,d.l 17,d.l 18,d.l 19,d.l 25,d.l 26,d.l 27,d.m 6 59 2,d.m 7 43 3,d.m 20 24 16,d.m 21 24 16,d.m 24 40 8,d.m 24 41 8,d.m 30 51 18,d.m 31 57 25,d.m 33 42 32,z 4,z 5,z 12,z 13,z 14,z 15,z 22,z 23,z 28,z 29,z 32,z 34,z 35,z 48,z 49,z 50,z 56,z 58,p 0,p 1,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep31_3_0: BP f63 f134 l1 l3 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l1,l3,wD] at *
  linarith only [d.l 3,d.l 5,d.l 7,d.l 17,d.l 18,d.l 19,d.l 20,d.l 21,d.l 22,d.l 23,d.m 6 11 2,d.m 6 29 4,d.m 6 34 2,d.m 6 36 4,d.m 24 49 16,d.m 24 53 16,d.m 25 55 17,d.m 30 52 20,d.m 31 39 7,d.m 33 38 32,z 8,z 9,z 10,z 12,z 13,z 14,z 15,z 26,z 27,z 28,z 32,z 35,z 37,z 48,z 50,z 51,z 54,p 0,p 1,p 6,p 24,ngC,bad]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ep31_4_0: BP f63 f145 l0 l5 (1) := by
  intro v d p z ngC
  by_contra! ctC
  have bad := vB ctC
  simp only [l0,l5,wE] at *
  linarith only [d.l 2,d.l 3,d.l 5,d.l 7,d.l 9,d.l 10,d.l 11,d.l 12,d.l 13,d.l 14,d.l 15,d.m 6 20 4,d.m 6 34 2,d.m 6 36 4,d.m 24 41 8,d.m 24 45 8,d.m 25 47 9,d.m 30 44 12,d.m 31 39 7,d.m 33 38 32,z 16,z 17,z 18,z 19,z 21,z 22,z 23,z 26,z 27,z 28,z 29,z 32,z 35,z 37,z 40,z 42,z 43,z 46,p 0,p 1,p 6,p 24,ngC,bad]
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
structure LeafShape (M: Fin 5 → ℕ) (k: Fin 5): Prop where
  active: ∀ i, cell (M i) = {i} ∨ i ∈ lIndices M
  foreignCap: (foreign M k).card ≤ 1
  ownCap: (foreign M k).Nonempty → (siblings M k).card ≤ 2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
structure PureShape (M: Fin 5 → ℕ): Prop where
  cap: (possible M).card ≤ 2
  double: (possible M).card = 2 →
    (∀ i ∈ possible M, i ∈ lIndices M) ∧ ∀ i ∈ possible M, ∀ j ∈ possible M, rCell M i = rCell M j
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem delta5eq0 (v: ℕ → ℤ): delta5 v 0 = 0+v 0-v 1+v 2-v 3+v 4-v 5+v 6-v 7+v 8-v 9+v 10-v 11+v 12-v 13+v 14-v 15+v 16-v 17+v 18-v 19+v 20-v 21+v 22-v 23+v 24-v 25+v 26-v 27+v 28-v 29+v 30-v 31 := by
  simp only [delta5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(-v 1+(v 2+(-v 3+(v 4+(-v 5+(v 6+(-v 7+(v 8+(-v 9+(v 10+(-v 11+(v 12+(-v 13+(v 14+(-v 15+(v 16+(-v 17+(v 18+(-v 19+(v 20+(-v 21+(v 22+(-v 23+(v 24+(-v 25+(v 26+(-v 27+(v 28+(-v 29+(v 30+(-v 31))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem low5eq0 (v: ℕ → ℤ): low5 v 0 = 0+v 0+v 2+v 4+v 6+v 8+v 10+v 12+v 14+v 16+v 18+v 20+v 22+v 24+v 26+v 28+v 30 := by
  simp only [low5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(0+(v 2+(0+(v 4+(0+(v 6+(0+(v 8+(0+(v 10+(0+(v 12+(0+(v 14+(0+(v 16+(0+(v 18+(0+(v 20+(0+(v 22+(0+(v 24+(0+(v 26+(0+(v 28+(0+(v 30+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem high6eq0 (v: ℕ → ℤ): high6 v 0 = 0+v 32+v 34+v 36+v 38+v 40+v 42+v 44+v 46+v 48+v 50+v 52+v 54+v 56+v 58+v 60+v 62 := by
  simp only [high6, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 32+(0+(v 34+(0+(v 36+(0+(v 38+(0+(v 40+(0+(v 42+(0+(v 44+(0+(v 46+(0+(v 48+(0+(v 50+(0+(v 52+(0+(v 54+(0+(v 56+(0+(v 58+(0+(v 60+(0+(v 62+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem delta5eq1 (v: ℕ → ℤ): delta5 v 1 = 0+v 0+v 1-v 2-v 3+v 4+v 5-v 6-v 7+v 8+v 9-v 10-v 11+v 12+v 13-v 14-v 15+v 16+v 17-v 18-v 19+v 20+v 21-v 22-v 23+v 24+v 25-v 26-v 27+v 28+v 29-v 30-v 31 := by
  simp only [delta5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(v 1+(-v 2+(-v 3+(v 4+(v 5+(-v 6+(-v 7+(v 8+(v 9+(-v 10+(-v 11+(v 12+(v 13+(-v 14+(-v 15+(v 16+(v 17+(-v 18+(-v 19+(v 20+(v 21+(-v 22+(-v 23+(v 24+(v 25+(-v 26+(-v 27+(v 28+(v 29+(-v 30+(-v 31))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem low5eq1 (v: ℕ → ℤ): low5 v 1 = 0+v 0+v 1+v 4+v 5+v 8+v 9+v 12+v 13+v 16+v 17+v 20+v 21+v 24+v 25+v 28+v 29 := by
  simp only [low5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(v 1+(0+(0+(v 4+(v 5+(0+(0+(v 8+(v 9+(0+(0+(v 12+(v 13+(0+(0+(v 16+(v 17+(0+(0+(v 20+(v 21+(0+(0+(v 24+(v 25+(0+(0+(v 28+(v 29+(0+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem high6eq1 (v: ℕ → ℤ): high6 v 1 = 0+v 32+v 33+v 36+v 37+v 40+v 41+v 44+v 45+v 48+v 49+v 52+v 53+v 56+v 57+v 60+v 61 := by
  simp only [high6, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 32+(v 33+(0+(0+(v 36+(v 37+(0+(0+(v 40+(v 41+(0+(0+(v 44+(v 45+(0+(0+(v 48+(v 49+(0+(0+(v 52+(v 53+(0+(0+(v 56+(v 57+(0+(0+(v 60+(v 61+(0+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem delta5eq2 (v: ℕ → ℤ): delta5 v 2 = 0+v 0+v 1+v 2+v 3-v 4-v 5-v 6-v 7+v 8+v 9+v 10+v 11-v 12-v 13-v 14-v 15+v 16+v 17+v 18+v 19-v 20-v 21-v 22-v 23+v 24+v 25+v 26+v 27-v 28-v 29-v 30-v 31 := by
  simp only [delta5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(v 1+(v 2+(v 3+(-v 4+(-v 5+(-v 6+(-v 7+(v 8+(v 9+(v 10+(v 11+(-v 12+(-v 13+(-v 14+(-v 15+(v 16+(v 17+(v 18+(v 19+(-v 20+(-v 21+(-v 22+(-v 23+(v 24+(v 25+(v 26+(v 27+(-v 28+(-v 29+(-v 30+(-v 31))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem low5eq2 (v: ℕ → ℤ): low5 v 2 = 0+v 0+v 1+v 2+v 3+v 8+v 9+v 10+v 11+v 16+v 17+v 18+v 19+v 24+v 25+v 26+v 27 := by
  simp only [low5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(v 1+(v 2+(v 3+(0+(0+(0+(0+(v 8+(v 9+(v 10+(v 11+(0+(0+(0+(0+(v 16+(v 17+(v 18+(v 19+(0+(0+(0+(0+(v 24+(v 25+(v 26+(v 27+(0+(0+(0+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem high6eq2 (v: ℕ → ℤ): high6 v 2 = 0+v 32+v 33+v 34+v 35+v 40+v 41+v 42+v 43+v 48+v 49+v 50+v 51+v 56+v 57+v 58+v 59 := by
  simp only [high6, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 32+(v 33+(v 34+(v 35+(0+(0+(0+(0+(v 40+(v 41+(v 42+(v 43+(0+(0+(0+(0+(v 48+(v 49+(v 50+(v 51+(0+(0+(0+(0+(v 56+(v 57+(v 58+(v 59+(0+(0+(0+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem delta5eq3 (v: ℕ → ℤ): delta5 v 3 = 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7-v 8-v 9-v 10-v 11-v 12-v 13-v 14-v 15+v 16+v 17+v 18+v 19+v 20+v 21+v 22+v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31 := by
  simp only [delta5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(v 6+(v 7+(-v 8+(-v 9+(-v 10+(-v 11+(-v 12+(-v 13+(-v 14+(-v 15+(v 16+(v 17+(v 18+(v 19+(v 20+(v 21+(v 22+(v 23+(-v 24+(-v 25+(-v 26+(-v 27+(-v 28+(-v 29+(-v 30+(-v 31))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem low5eq3 (v: ℕ → ℤ): low5 v 3 = 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 16+v 17+v 18+v 19+v 20+v 21+v 22+v 23 := by
  simp only [low5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(v 6+(v 7+(0+(0+(0+(0+(0+(0+(0+(0+(v 16+(v 17+(v 18+(v 19+(v 20+(v 21+(v 22+(v 23+(0+(0+(0+(0+(0+(0+(0+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem high6eq3 (v: ℕ → ℤ): high6 v 3 = 0+v 32+v 33+v 34+v 35+v 36+v 37+v 38+v 39+v 48+v 49+v 50+v 51+v 52+v 53+v 54+v 55 := by
  simp only [high6, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 32+(v 33+(v 34+(v 35+(v 36+(v 37+(v 38+(v 39+(0+(0+(0+(0+(0+(0+(0+(0+(v 48+(v 49+(v 50+(v 51+(v 52+(v 53+(v 54+(v 55+(0+(0+(0+(0+(0+(0+(0+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem delta5eq4 (v: ℕ → ℤ): delta5 v 4 = 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10+v 11+v 12+v 13+v 14+v 15-v 16-v 17-v 18-v 19-v 20-v 21-v 22-v 23-v 24-v 25-v 26-v 27-v 28-v 29-v 30-v 31 := by
  simp only [delta5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(v 6+(v 7+(v 8+(v 9+(v 10+(v 11+(v 12+(v 13+(v 14+(v 15+(-v 16+(-v 17+(-v 18+(-v 19+(-v 20+(-v 21+(-v 22+(-v 23+(-v 24+(-v 25+(-v 26+(-v 27+(-v 28+(-v 29+(-v 30+(-v 31))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem low5eq4 (v: ℕ → ℤ): low5 v 4 = 0+v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10+v 11+v 12+v 13+v 14+v 15 := by
  simp only [low5, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(v 6+(v 7+(v 8+(v 9+(v 10+(v 11+(v 12+(v 13+(v 14+(v 15+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem high6eq4 (v: ℕ → ℤ): high6 v 4 = 0+v 32+v 33+v 34+v 35+v 36+v 37+v 38+v 39+v 40+v 41+v 42+v 43+v 44+v 45+v 46+v 47 := by
  simp only [high6, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change v 32+(v 33+(v 34+(v 35+(v 36+(v 37+(v 38+(v 39+(v 40+(v 41+(v 42+(v 43+(v 44+(v 45+(v 46+(v 47+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0+(0))))))))))))))))))))))))))))))) = _
  ring
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem intrinsicLeaf (d: Cores G U) (u: Fin 5 ↪ α) (r: Fin reps.size) (k: Fin 5)
    (f: Fits d u (repr reps[r.val])) (empty: ∅ ∈ G) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    (role: k ∈ lIndices (repr reps[r.val]) )
    (neg: delta5 (marked u G) k ≤ -1) :
    LeafShape (repr reps[r.val]) k ∧ 5 ≤ low5 (marked u G) k ∧ -3 ≤ delta5 (marked u G) k ∧
      ((foreign (repr reps[r.val]) k).Nonempty → -1 ≤ delta5 (marked u G) k) := by
  have data := actual_marks u G closed
  fin_cases r <;> fin_cases k <;> try (exfalso; revert role; decide)
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl3_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl6_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl7_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl7_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl11_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl12_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl12_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl13_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl13_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hl15_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l2,wC] at n0
    omega
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl15_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl15_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hl16_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l2,wC] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl20_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l17] at n0
    have n1 := hl20_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18092097) 4), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq4] using n0: 5 ≤ low5 (marked u G) 4)
    · change -3 ≤ delta5 _ 4; rw [delta5eq4]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18092097) 4).Nonempty) h).elim
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl21_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l15] at n0
    have n1 := hl21_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18124865) 3), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq3] using n0: 5 ≤ low5 (marked u G) 3)
    · change -3 ≤ delta5 _ 3; rw [delta5eq3]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18124865) 3).Nonempty) h).elim
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl21_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l17] at n0
    have n1 := hl21_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18124865) 4), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq4] using n0: 5 ≤ low5 (marked u G) 4)
    · change -3 ≤ delta5 _ 4; rw [delta5eq4]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18124865) 4).Nonempty) h).elim
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl22_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l15] at n0
    have n1 := hl22_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 19173441) 3), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq3] using n0: 5 ≤ low5 (marked u G) 3)
    · change -3 ≤ delta5 _ 3; rw [delta5eq3]; omega
    · intro _; change -1 ≤ delta5 _ 3; rw [delta5eq3]; exact n1
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl22_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l17] at n0
    have n1 := hl22_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 19173441) 4), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq4] using n0: 5 ≤ low5 (marked u G) 4)
    · change -3 ≤ delta5 _ 4; rw [delta5eq4]; omega
    · intro _; change -1 ≤ delta5 _ 4; rw [delta5eq4]; exact n1
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hl24_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l19] at n0
    have n1 := hl24_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l2,wC] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18125889) 2), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq2] using n0: 5 ≤ low5 (marked u G) 2)
    · change -3 ≤ delta5 _ 2; rw [delta5eq2]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18125889) 2).Nonempty) h).elim
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl24_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l15] at n0
    have n1 := hl24_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18125889) 3), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq3] using n0: 5 ≤ low5 (marked u G) 3)
    · change -3 ≤ delta5 _ 3; rw [delta5eq3]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18125889) 3).Nonempty) h).elim
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl24_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l17] at n0
    have n1 := hl24_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18125889) 4), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq4] using n0: 5 ≤ low5 (marked u G) 4)
    · change -3 ≤ delta5 _ 4; rw [delta5eq4]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18125889) 4).Nonempty) h).elim
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hl25_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l19] at n0
    have n1 := hl25_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l2,wC] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 19174465) 2), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq2] using n0: 5 ≤ low5 (marked u G) 2)
    · change -3 ≤ delta5 _ 2; rw [delta5eq2]; omega
    · intro _; change -1 ≤ delta5 _ 2; rw [delta5eq2]; exact n1
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl25_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l15] at n0
    have n1 := hl25_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 19174465) 3), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq3] using n0: 5 ≤ low5 (marked u G) 3)
    · change -3 ≤ delta5 _ 3; rw [delta5eq3]; omega
    · intro _; change -1 ≤ delta5 _ 3; rw [delta5eq3]; exact n1
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl25_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hl26_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l2,wC] at n0
    omega
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    have n0 := hl28_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l62] at n0
    have n1 := hl28_1_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l4,wB] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18125921) 1), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq1] using n0: 5 ≤ low5 (marked u G) 1)
    · change -3 ≤ delta5 _ 1; rw [delta5eq1]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18125921) 1).Nonempty) h).elim
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hl28_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l19] at n0
    have n1 := hl28_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l2,wC] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18125921) 2), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq2] using n0: 5 ≤ low5 (marked u G) 2)
    · change -3 ≤ delta5 _ 2; rw [delta5eq2]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18125921) 2).Nonempty) h).elim
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hl28_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l15] at n0
    have n1 := hl28_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18125921) 3), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq3] using n0: 5 ≤ low5 (marked u G) 3)
    · change -3 ≤ delta5 _ 3; rw [delta5eq3]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18125921) 3).Nonempty) h).elim
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hl28_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l17] at n0
    have n1 := hl28_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n1
    refine ⟨(by constructor <;> decide: LeafShape (repr 18125921) 4), ?_, ?_, ?_⟩
    · exact (by simpa only [low5eq4] using n0: 5 ≤ low5 (marked u G) 4)
    · change -3 ≤ delta5 _ 4; rw [delta5eq4]; omega
    · intro h; exact ((by decide: ¬ (foreign (repr 18125921) 4).Nonempty) h).elim
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    have n0 := hl29_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l4,wB] at n0
    omega
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hl29_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l2,wC] at n0
    omega
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    have n0 := hl30_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l4,wB] at n0
    omega
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem intrinsicPure (d: Cores G U) (u: Fin 5 ↪ α) (r: Fin reps.size) (k: Fin 5)
    (f: Fits d u (repr reps[r.val])) (empty: ∅ ∈ G) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    (role: k ∉ lIndices (repr reps[r.val]) ∧ 2 ≤ (cell (repr reps[r.val] k)).card )
    (neg: delta5 (marked u G) k ≤ -1) :
    PureShape (repr reps[r.val]) ∧ 1 ≤ 2 * low5 (marked u G) k + delta5 (marked u G) k := by
  have data := actual_marks u G closed
  fin_cases r <;> fin_cases k <;> try (exfalso; revert role; decide)
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp4_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp4_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp8_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp8_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hp9_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l2,wC] at n0
    omega
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp9_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp9_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp14_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25956416)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp14_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25956416)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp16_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l1,wD] at n0
    omega
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp16_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l0,wE] at n0
    omega
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hp17_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l14] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306368)),?_⟩
    change 1 ≤ 2 * low5 _ 2 + delta5 _ 2
    rw [low5eq2,delta5eq2]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp17_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306368)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp17_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306368)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    have n0 := hp18_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l20] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25958592)),?_⟩
    change 1 ≤ 2 * low5 _ 1 + delta5 _ 1
    rw [low5eq1,delta5eq1]; linarith only [n0]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hp18_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l14] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25958592)),?_⟩
    change 1 ≤ 2 * low5 _ 2 + delta5 _ 2
    rw [low5eq2,delta5eq2]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp18_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25958592)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp18_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25958592)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp23_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25956417)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp23_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25956417)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp26_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25957441)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp26_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25957441)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hp27_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l14] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306369)),?_⟩
    change 1 ≤ 2 * low5 _ 2 + delta5 _ 2
    rw [low5eq2,delta5eq2]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp27_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306369)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp27_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306369)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp29_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25957473)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp29_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25957473)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hp30_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l14] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306401)),?_⟩
    change 1 ≤ 2 * low5 _ 2 + delta5 _ 2
    rw [low5eq2,delta5eq2]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp30_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306401)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp30_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306401)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    have n0 := hp31_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l20] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25958593)),?_⟩
    change 1 ≤ 2 * low5 _ 1 + delta5 _ 1
    rw [low5eq1,delta5eq1]; linarith only [n0]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hp31_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l14] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25958593)),?_⟩
    change 1 ≤ 2 * low5 _ 2 + delta5 _ 2
    rw [low5eq2,delta5eq2]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp31_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25958593)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp31_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 25958593)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
  · change delta5 _ 0 ≤ -1 at neg
    rw [delta5eq0] at neg
    have n0 := hp32_0_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l96] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306403)),?_⟩
    change 1 ≤ 2 * low5 _ 0 + delta5 _ 0
    rw [low5eq0,delta5eq0]; linarith only [n0]
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    have n0 := hp32_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l20] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306403)),?_⟩
    change 1 ≤ 2 * low5 _ 1 + delta5 _ 1
    rw [low5eq1,delta5eq1]; linarith only [n0]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    have n0 := hp32_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l14] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306403)),?_⟩
    change 1 ≤ 2 * low5 _ 2 + delta5 _ 2
    rw [low5eq2,delta5eq2]; linarith only [n0]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    have n0 := hp32_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l9] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306403)),?_⟩
    change 1 ≤ 2 * low5 _ 3 + delta5 _ 3
    rw [low5eq3,delta5eq3]; linarith only [n0]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    have n0 := hp32_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
    simp only [l10] at n0
    refine ⟨(by constructor <;> decide: PureShape (repr 30306403)),?_⟩
    change 1 ≤ 2 * low5 _ 4 + delta5 _ 4
    rw [low5eq4,delta5eq4]; linarith only [n0]
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
def leafCharge (M: Fin 5 → ℕ) (k j: Fin 5) (d: ℤ): ℤ :=
  if rCell M k = {j} then (if (foreign M k).Nonempty then 3 else 0) else -d
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem extensionLeaf (d: Cores G U) (v: Fin 6 ↪ α) (r: Fin reps.size) (k j: Fin 5)
    (f: Fits d v (Fin.snoc (α := fun _ => ℕ) (repr reps[r.val]) (32+2^j.val)))
    (empty: ∅ ∈ G) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    (role: k ∈ lIndices (repr reps[r.val])) (root: cell (repr reps[r.val] j) = {j})
    (neg: delta5 (marked v G) k ≤ -1) :
    leafCharge (repr reps[r.val]) k j (delta5 (marked v G) k) ≤ low5 (marked v G) k - high6 (marked v G) k := by
  have data := actual_marks v G closed
  fin_cases r <;> fin_cases k <;> try (exfalso; revert role; decide)
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el3_4_3 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 25427968) 4 3 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 25427968) 4 = {3}),if_neg (by decide: ¬ (foreign (repr 25427968) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el6_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 21237760) 4 2 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 21237760) 4 = {2}),if_neg (by decide: ¬ (foreign (repr 21237760) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el6_4_3 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 21237760) 4 3 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 21237760) 4 ≠ {3})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el7_3_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 21368832) 3 2 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 21368832) 3 = {2}),if_neg (by decide: ¬ (foreign (repr 21368832) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el7_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 21368832) 4 2 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 21368832) 4 = {2}),if_neg (by decide: ¬ (foreign (repr 21368832) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el11_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 19140672) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 19140672) 4 = {1}),if_neg (by decide: ¬ (foreign (repr 19140672) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el11_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 19140672) 4 2 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 19140672) 4 ≠ {2})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el11_4_3 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 19140672) 4 3 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 19140672) 4 ≠ {3})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el12_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 19206208) 3 1 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 19206208) 3 = {1}),if_neg (by decide: ¬ (foreign (repr 19206208) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := el12_3_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l12] at h
      change leafCharge (repr 19206208) 3 2 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_neg (by decide: rCell (repr 19206208) 3 ≠ {2})]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el12_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 19206208) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 19206208) 4 = {1}),if_neg (by decide: ¬ (foreign (repr 19206208) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el12_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 19206208) 4 2 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 19206208) 4 ≠ {2})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el13_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 21303360) 3 1 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 21303360) 3 = {1}),if_pos (by decide: (foreign (repr 21303360) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := el13_3_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l12] at h
      change leafCharge (repr 21303360) 3 2 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_neg (by decide: rCell (repr 21303360) 3 ≠ {2})]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el13_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 21303360) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 21303360) 4 ≠ {1})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el13_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 21303360) 4 2 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 21303360) 4 = {2}),if_pos (by decide: (foreign (repr 21303360) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el15_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l13] at h
      change leafCharge (repr 19208256) 2 1 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_pos (by decide: rCell (repr 19208256) 2 = {1}),if_neg (by decide: ¬ (foreign (repr 19208256) 2).Nonempty)]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el15_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 19208256) 3 1 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 19208256) 3 = {1}),if_neg (by decide: ¬ (foreign (repr 19208256) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el15_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 19208256) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 19208256) 4 = {1}),if_neg (by decide: ¬ (foreign (repr 19208256) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el16_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l13] at h
      change leafCharge (repr 25958464) 2 1 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_pos (by decide: rCell (repr 25958464) 2 = {1}),if_neg (by decide: ¬ (foreign (repr 25958464) 2).Nonempty)]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el20_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 18092097) 4 0 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 18092097) 4 = {0}),if_neg (by decide: ¬ (foreign (repr 18092097) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el20_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 18092097) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 18092097) 4 ≠ {1})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el20_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 18092097) 4 2 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 18092097) 4 ≠ {2})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el20_4_3 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 18092097) 4 3 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 18092097) 4 ≠ {3})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el21_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 18124865) 3 0 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 18124865) 3 = {0}),if_neg (by decide: ¬ (foreign (repr 18124865) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := el21_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l12] at h
      change leafCharge (repr 18124865) 3 1 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_neg (by decide: rCell (repr 18124865) 3 ≠ {1})]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := el21_3_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l12] at h
      change leafCharge (repr 18124865) 3 2 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_neg (by decide: rCell (repr 18124865) 3 ≠ {2})]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el21_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 18124865) 4 0 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 18124865) 4 = {0}),if_neg (by decide: ¬ (foreign (repr 18124865) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el21_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 18124865) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 18124865) 4 ≠ {1})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el21_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 18124865) 4 2 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 18124865) 4 ≠ {2})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el22_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 19173441) 3 0 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 19173441) 3 = {0}),if_pos (by decide: (foreign (repr 19173441) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := el22_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l12] at h
      change leafCharge (repr 19173441) 3 1 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_neg (by decide: rCell (repr 19173441) 3 ≠ {1})]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := el22_3_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l12] at h
      change leafCharge (repr 19173441) 3 2 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_neg (by decide: rCell (repr 19173441) 3 ≠ {2})]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el22_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 19173441) 4 0 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 19173441) 4 ≠ {0})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el22_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 19173441) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 19173441) 4 = {1}),if_pos (by decide: (foreign (repr 19173441) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el22_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 19173441) 4 2 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 19173441) 4 ≠ {2})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el24_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l13] at h
      change leafCharge (repr 18125889) 2 0 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_pos (by decide: rCell (repr 18125889) 2 = {0}),if_neg (by decide: ¬ (foreign (repr 18125889) 2).Nonempty)]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
    · have h := el24_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l21] at h
      change leafCharge (repr 18125889) 2 1 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_neg (by decide: rCell (repr 18125889) 2 ≠ {1})]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el24_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 18125889) 3 0 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 18125889) 3 = {0}),if_neg (by decide: ¬ (foreign (repr 18125889) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := el24_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l12] at h
      change leafCharge (repr 18125889) 3 1 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_neg (by decide: rCell (repr 18125889) 3 ≠ {1})]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el24_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 18125889) 4 0 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 18125889) 4 = {0}),if_neg (by decide: ¬ (foreign (repr 18125889) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el24_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 18125889) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 18125889) 4 ≠ {1})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el25_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l13] at h
      change leafCharge (repr 19174465) 2 0 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_pos (by decide: rCell (repr 19174465) 2 = {0}),if_pos (by decide: (foreign (repr 19174465) 2).Nonempty)]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
    · have h := el25_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l21] at h
      change leafCharge (repr 19174465) 2 1 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_neg (by decide: rCell (repr 19174465) 2 ≠ {1})]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el25_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 19174465) 3 0 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 19174465) 3 = {0}),if_pos (by decide: (foreign (repr 19174465) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := el25_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l12] at h
      change leafCharge (repr 19174465) 3 1 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_neg (by decide: rCell (repr 19174465) 3 ≠ {1})]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el25_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l6] at h
      change leafCharge (repr 19174465) 4 0 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_neg (by decide: rCell (repr 19174465) 4 ≠ {0})]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := el25_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 19174465) 4 1 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 19174465) 4 = {1}),if_pos (by decide: (foreign (repr 19174465) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el26_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l13] at h
      change leafCharge (repr 25957441) 2 0 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_pos (by decide: rCell (repr 25957441) 2 = {0}),if_neg (by decide: ¬ (foreign (repr 25957441) 2).Nonempty)]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
    · have h := el26_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l21] at h
      change leafCharge (repr 25957441) 2 1 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_neg (by decide: rCell (repr 25957441) 2 ≠ {1})]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el28_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l18] at h
      change leafCharge (repr 18125921) 1 0 (delta5 (marked v G) 1) ≤ low5 _ 1 - high6 _ 1
      rw [leafCharge,if_pos (by decide: rCell (repr 18125921) 1 = {0}),if_neg (by decide: ¬ (foreign (repr 18125921) 1).Nonempty)]
      simp only [low5eq1,high6eq1,delta5eq1]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el28_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l13] at h
      change leafCharge (repr 18125921) 2 0 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_pos (by decide: rCell (repr 18125921) 2 = {0}),if_neg (by decide: ¬ (foreign (repr 18125921) 2).Nonempty)]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el28_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l11] at h
      change leafCharge (repr 18125921) 3 0 (delta5 (marked v G) 3) ≤ low5 _ 3 - high6 _ 3
      rw [leafCharge,if_pos (by decide: rCell (repr 18125921) 3 = {0}),if_neg (by decide: ¬ (foreign (repr 18125921) 3).Nonempty)]
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el28_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l7] at h
      change leafCharge (repr 18125921) 4 0 (delta5 (marked v G) 4) ≤ low5 _ 4 - high6 _ 4
      rw [leafCharge,if_pos (by decide: rCell (repr 18125921) 4 = {0}),if_neg (by decide: ¬ (foreign (repr 18125921) 4).Nonempty)]
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el29_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l18] at h
      change leafCharge (repr 25957473) 1 0 (delta5 (marked v G) 1) ≤ low5 _ 1 - high6 _ 1
      rw [leafCharge,if_pos (by decide: rCell (repr 25957473) 1 = {0}),if_neg (by decide: ¬ (foreign (repr 25957473) 1).Nonempty)]
      simp only [low5eq1,high6eq1,delta5eq1]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el29_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l13] at h
      change leafCharge (repr 25957473) 2 0 (delta5 (marked v G) 2) ≤ low5 _ 2 - high6 _ 2
      rw [leafCharge,if_pos (by decide: rCell (repr 25957473) 2 = {0}),if_neg (by decide: ¬ (foreign (repr 25957473) 2).Nonempty)]
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := el30_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l18] at h
      change leafCharge (repr 30306401) 1 0 (delta5 (marked v G) 1) ≤ low5 _ 1 - high6 _ 1
      rw [leafCharge,if_pos (by decide: rCell (repr 30306401) 1 = {0}),if_neg (by decide: ¬ (foreign (repr 30306401) 1).Nonempty)]
      simp only [low5eq1,high6eq1,delta5eq1]; linarith only [h]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem extensionPure (d: Cores G U) (v: Fin 6 ↪ α) (r: Fin reps.size) (k j: Fin 5)
    (f: Fits d v (Fin.snoc (α := fun _ => ℕ) (repr reps[r.val]) (32+2^j.val)))
    (empty: ∅ ∈ G) (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    (role: k ∉ lIndices (repr reps[r.val]) ∧ 2 ≤ (cell (repr reps[r.val] k)).card) (root: cell (repr reps[r.val] j) = {j})
    (neg: delta5 (marked v G) k ≤ -1) :
    1 ≤ 2*(low5 (marked v G) k-high6 (marked v G) k)+delta5 (marked v G) k := by
  have data := actual_marks v G closed
  fin_cases r <;> fin_cases k <;> try (exfalso; revert role; decide)
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep8_3_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep8_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep14_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := ep14_3_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep14_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := ep14_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep16_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep16_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep17_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l16] at h
      change 1 ≤ 2*(low5 _ 2 - high6 _ 2)+delta5 _ 2
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep17_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep17_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep23_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := ep23_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := ep23_3_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep23_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := ep23_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := ep23_4_2 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep26_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := ep26_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep26_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := ep26_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep27_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l16] at h
      change 1 ≤ 2*(low5 _ 2 - high6 _ 2)+delta5 _ 2
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
    · have h := ep27_2_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l16] at h
      change 1 ≤ 2*(low5 _ 2 - high6 _ 2)+delta5 _ 2
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep27_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
    · have h := ep27_3_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep27_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
    · have h := ep27_4_1 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep29_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep29_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep30_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l16] at h
      change 1 ≤ 2*(low5 _ 2 - high6 _ 2)+delta5 _ 2
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep30_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep30_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep31_1_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l92] at h
      change 1 ≤ 2*(low5 _ 1 - high6 _ 1)+delta5 _ 1
      simp only [low5eq1,high6eq1,delta5eq1]; linarith only [h]
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep31_2_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l16] at h
      change 1 ≤ 2*(low5 _ 2 - high6 _ 2)+delta5 _ 2
      simp only [low5eq2,high6eq2,delta5eq2]; linarith only [h]
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep31_3_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l3] at h
      change 1 ≤ 2*(low5 _ 3 - high6 _ 3)+delta5 _ 3
      simp only [low5eq3,high6eq3,delta5eq3]; linarith only [h]
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
    · have h := ep31_4_0 _ data (f.present empty _ (by decide)) (f.absent _ (by decide)) neg
      simp only [l5] at h
      change 1 ≤ 2*(low5 _ 4 - high6 _ 4)+delta5 _ 4
      simp only [low5eq4,high6eq4,delta5eq4]; linarith only [h]
  · change delta5 _ 0 ≤ -1 at neg
    rw [delta5eq0] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 1 ≤ -1 at neg
    rw [delta5eq1] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 2 ≤ -1 at neg
    rw [delta5eq2] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 3 ≤ -1 at neg
    rw [delta5eq3] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
  · change delta5 _ 4 ≤ -1 at neg
    rw [delta5eq4] at neg
    fin_cases j <;> try (exfalso; revert root; decide)
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
theorem negative_chart (d: Cores G U) (tr: TriplePure d) {S: Finset α} (su: S ⊆ U) (s4: S.card=4)
    {k: α} (ku: k∈U) (ks: k∉S) (neg: inc G S k < 0) :
    ∃ (u: Fin 5 ↪ α) (r: Fin reps.size) (a: Fin 5),
      univ.map u = insert k S ∧ u a=k ∧ Fits d u (repr reps[r.val]) ∧
      cell (repr reps[r.val] a)≠∅ ∧ delta5 (marked u G) a ≤ -1 := by
  obtain ⟨u,r,ut,f⟩ := normalized_fits d tr (insert k S) (insert_subset ku su) (by simp [ks,s4])
  obtain ⟨a,_,ua⟩ := mem_map.mp (show k ∈ univ.map u from ut ▸ mem_insert_self _ _)
  have incl: d.M k ⊆ insert k S := by
    by_contra miss
    have eq := absent_fiber d ku ks miss
    rw [eq] at neg
    exact (Nat.cast_nonneg _).not_gt neg
  have act := (f.active_iff a).mpr (show d.M (u a) ⊆ univ.map u by rw [ua,ut]; exact incl)
  have eq := delta_actual G u a
  rw [ut,ua] at eq
  have h: ((delta5 (marked u G) a:ℤ):ℝ)<0 := eq ▸ neg
  have h': delta5 (marked u G) a < 0 := by exact_mod_cast h
  exact ⟨u,r,a,ut,ua,f,act,by omega⟩
theorem same_root {d: Cores G U} (tr: TriplePure d) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ}
    (f: Fits d u M) {a b: Fin 5} (ah: a∈lIndices M) (bh: b∈lIndices M) :
    rCell M a=rCell M b ↔ owner d (u a)=owner d (u b) := by
  rw [← Finset.singleton_inj (α := α),← f.root_of_leaf tr ah,← f.root_of_leaf tr bh]
  exact ⟨congrArg (fun A: Finset (Fin 5) => A.map u),fun h => map_injective u h⟩
theorem leaf_geometry {d: Cores G U} (tr: TriplePure d) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ}
    (f: Fits d u M) {a: Fin 5} (ah: a∈lIndices M) (shape: LeafShape M a) :
    (∀ i ∈ univ.map u, IsLeaf d i ∨ d.M i={i}) ∧
    (foreign M a).map u = extras d (u a) ∩ univ.map u ∧
    (siblings M a).map u = leaves d (owner d (u a)) ∩ univ.map u := by
  have active (i: Fin 5): cell (M i) ≠ ∅ :=
    (shape.active i).elim (fun s => s ▸ singleton_ne_empty _) (fun h => ((f.leaf_iff tr i).mp h).2)
  have leaf (i: Fin 5): i∈lIndices M ↔ IsLeaf d (u i) :=
    ⟨fun h => ((f.leaf_iff tr i).mp h).1,fun h => (f.leaf_iff tr i).mpr ⟨h,active i⟩⟩
  have ao := owner_spec d ((leaf a).mp ah)
  refine ⟨?_,?_,?_⟩
  · intro j jj
    obtain ⟨i,_,rfl⟩ := mem_map.mp jj
    rcases shape.active i with eq | lf
    · right
      have e: (cell (M i)).map u = d.M (u i) := f.active i ((f.active_iff i).mp (active i))
      rw [eq,map_singleton] at e; exact e.symm
    · exact Or.inl ((leaf i).mp lf)
  · ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      have ⟨lf,ne⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_strict d).mpr ((leaf i).mp lf),mt (same_root tr f lf ah).mpr ne⟩,mem_map_of_mem u (mem_univ _)⟩
    · intro h
      obtain ⟨extra,hj⟩ := mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      have ⟨kl,ne⟩ := mem_filter.mp extra
      have lf := (leaf i).mpr ((mem_strict d).mp kl)
      exact mem_map_of_mem u (mem_filter.mpr ⟨lf,mt (same_root tr f lf ah).mp ne⟩)
  · ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      have ⟨lf,eq⟩ := mem_filter.mp hi
      have same := (same_root tr f lf ah).mp eq
      exact mem_inter.mpr ⟨same ▸ (owner_spec d ((leaf i).mp lf)).2.2,mem_map_of_mem u (mem_univ _)⟩
    · intro h
      obtain ⟨sib,hj⟩ := mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      have lf: IsLeaf d (u i) := ⟨_,ao.1,ao.2.1,sib⟩
      have il := (leaf i).mpr lf
      exact mem_map_of_mem u (mem_filter.mpr ⟨il,(same_root tr f il ah).mpr (owner_unique d lf sib)⟩)
theorem pure_geometry {d: Cores G U} (tr: TriplePure d) {u: Fin 5 ↪ α} {M: Fin 5 → ℕ}
    (f: Fits d u M) {S: Finset α} (sub: S ⊆ univ.map u) (shape: PureShape M) :
    (strictLeaves d ∩ S).card ≤ 2 ∧ ((strictLeaves d ∩ S).card=2 →
    ∀ i∈strictLeaves d∩S, ∀ j∈strictLeaves d∩S, owner d i=owner d j) := by
  have incl: strictLeaves d ∩ S ⊆ (possible M).map u := by
    intro i hi
    have ⟨lf,is⟩ := mem_inter.mp hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp (sub is)
    apply mem_map_of_mem
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases zero: cell (M j)=∅
    · exact Or.inr zero
    · exact Or.inl ((f.leaf_iff tr j).mpr ⟨(mem_strict d).mp lf,zero⟩)
  have cards := card_le_card incl
  rw [card_map] at cards
  refine ⟨cards.trans shape.cap,?_⟩
  intro two i hi j hj
  have p2: (possible M).card=2 := le_antisymm shape.cap (two ▸ cards)
  obtain ⟨a,ha,ua⟩ := mem_map.mp (incl hi)
  obtain ⟨b,hb,ub⟩ := mem_map.mp (incl hj)
  have ⟨ls,common⟩ := shape.double p2
  rw [← ua,←ub]
  exact (same_root tr f (ls a ha) (ls b hb)).mp (common a ha b hb)
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
lemma ptr_missing (d: Cores G U) {l: α} (lf: IsLeaf d l) {S: Finset α}
    (ls: l ∉ S) (no: owner d l ∉ S): inc G S l = (lower G S).card := by
  obtain ⟨lu,ne,core⟩ := leaf_core d lf
  apply absent_fiber d lu ls
  intro sub
  rw [core] at sub
  exact no ((mem_insert.mp (sub (mem_insert_self _ _))).resolve_left ne.symm)
lemma ext_values (u: Fin 5 ↪ α) (a: Fin 5) {S: Finset α} (ut: univ.map u=insert (u a) S)
    (as: u a ∉ S) {l: α} (hl: l ∉ univ.map u) :
    let v := appendLabel u l hl
    delta5 (marked v G) a = delta5 (marked u G) a ∧
    ((delta5 (marked v G) a:ℤ):ℝ)=inc G S (u a) ∧
    (((low5 (marked v G) a-high6 (marked v G) a):ℤ):ℝ)=inc G S l := by
  let v := appendLabel u l hl
  have eq (b: Fin 32): marked v G b.val = marked u G b.val := marked_agree G u hl b
  have D: delta5 (marked v G) a = delta5 (marked u G) a := by
    unfold delta5; apply sum_congr rfl; intro b _; rw [eq b]
  have low: low5 (marked v G) a = low5 (marked u G) a := by
    unfold low5; apply sum_congr rfl; intro b _; rw [eq b]
  have base: (univ.map u).erase (u a)=S := by rw [ut,erase_insert as]
  have ls: l ∉ S := fun e => hl (ut ▸ mem_insert_of_mem e)
  refine ⟨D,?_,?_⟩
  · rw [D,delta_actual,ut]; rfl
  · rw [Int.cast_sub,low,low_actual,high_actual,base,inc,delta_insert ls]
    push_cast; rfl
lemma extended_input (d: Cores G U) (tr: TriplePure d)
    {u: Fin 5 ↪ α} (r: Fin reps.size) (f: Fits d u (repr reps[r.val]))
    {l: α} (lf: IsLeaf d l) (hl: l ∉ univ.map u) (visible: owner d l ∈ univ.map u) :
    ∃ j: Fin 5, u j=owner d l ∧ cell (repr reps[r.val] j)={j} ∧
      Fits d (appendLabel u l hl) (Fin.snoc (α := fun _ => ℕ) (repr reps[r.val]) (32+2^j.val)) := by
  obtain ⟨j,_,uj⟩ := mem_map.mp visible
  exact ⟨j,uj,f.singleton (by rw [uj]; exact (owner_spec d lf).2.1),
    extended_fits d tr f (fun _ => Nat.mod_lt _ (by decide)) lf hl uj⟩
theorem leaf_credit (d: Cores G U) (tr: TriplePure d) (empty: ∅ ∈ G)
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    {u: Fin 5 ↪ α} (r: Fin reps.size) {a: Fin 5} (f: Fits d u (repr reps[r.val]))
    (role: a∈lIndices (repr reps[r.val])) {S: Finset α}
    (ut: univ.map u=insert (u a) S) (as: u a∉S) (neg: delta5 (marked u G) a ≤ -1)
    (h5: (5:ℝ) ≤ (lower G S).card) (hd: -3 ≤ inc G S (u a))
    {l: α} (lf: IsLeaf d l) (hl: l∉univ.map u) :
    0 ≤ inc G S l ∧ (owner d l ≠ owner d (u a) → 0 ≤ inc G S (u a)+inc G S l) ∧
      (owner d l=owner d (u a) → (foreign (repr reps[r.val]) a).Nonempty → 3 ≤ inc G S l) := by
  have ls: l∉S := fun e => hl (ut ▸ mem_insert_of_mem e)
  by_cases visible: owner d l ∈ S
  swap
  · rw [ptr_missing d lf ls visible]
    exact ⟨by linarith,fun _ => by linarith,fun _ _ => by linarith⟩
  obtain ⟨j,uj,root,ext⟩ := extended_input d tr r f lf hl (ut ▸ mem_insert_of_mem visible)
  let v := appendLabel u l hl
  have ⟨dv,dEq,gEq⟩ := ext_values (G := G) u a ut as hl
  have neg6: delta5 (marked v G) a ≤ -1 := dv ▸ neg
  have E := extensionLeaf d v r a j ext empty closed role root neg6
  have cmp: rCell (repr reps[r.val]) a={j} ↔ owner d l=owner d (u a) := by
    have rootEq := f.root_of_leaf tr role
    constructor
    · intro s; rw [s,map_singleton,singleton_inj] at rootEq; exact uj.symm.trans rootEq
    · intro s; apply map_injective u; rw [rootEq,map_singleton,uj,s]
  by_cases same: owner d l=owner d (u a)
  · rw [leafCharge,if_pos (cmp.mpr same)] at E
    by_cases fr: (foreign (repr reps[r.val]) a).Nonempty
    · rw [if_pos fr] at E
      have pay: (3:ℝ) ≤ (((low5 (marked v G) a-high6 (marked v G) a):ℤ):ℝ) := by exact_mod_cast E
      rw [gEq] at pay
      exact ⟨by linarith,fun n => (n same).elim,fun _ _ => pay⟩
    · rw [if_neg fr] at E
      have pay: (0:ℝ) ≤ (((low5 (marked v G) a-high6 (marked v G) a):ℤ):ℝ) := by exact_mod_cast E
      rw [gEq] at pay
      exact ⟨pay,fun n => (n same).elim,fun _ n => (fr n).elim⟩
  · rw [leafCharge,if_neg (mt cmp.mp same)] at E
    have pay: -(((delta5 (marked v G) a):ℤ):ℝ) ≤ (((low5 (marked v G) a-high6 (marked v G) a):ℤ):ℝ) := by exact_mod_cast E
    have negR: (((delta5 (marked v G) a):ℤ):ℝ) ≤ -1 := by exact_mod_cast neg6
    rw [dEq,gEq] at pay; rw [dEq] at negR
    exact ⟨by linarith,fun _ => by linarith,fun n => (same n).elim⟩
theorem pure_credit (d: Cores G U) (tr: TriplePure d) (empty: ∅ ∈ G)
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    {u: Fin 5 ↪ α} (r: Fin reps.size) {a: Fin 5} (f: Fits d u (repr reps[r.val]))
    (role: a∉lIndices (repr reps[r.val]) ∧ 2≤(cell (repr reps[r.val] a)).card)
    {S: Finset α} (ut: univ.map u=insert (u a) S) (as: u a∉S) (neg: delta5 (marked u G) a ≤ -1)
    (hd: (1:ℝ)≤2*(lower G S).card + inc G S (u a)) {l: α} (lf: IsLeaf d l) (hl: l∉univ.map u) :
    0 ≤ 2*inc G S l+inc G S (u a) := by
  have ls: l∉S := fun e => hl (ut ▸ mem_insert_of_mem e)
  by_cases visible: owner d l ∈ S
  swap
  · rw [ptr_missing d lf ls visible]; linarith
  obtain ⟨j,_,root,ext⟩ := extended_input d tr r f lf hl (ut ▸ mem_insert_of_mem visible)
  let v := appendLabel u l hl
  have ⟨dv,dEq,gEq⟩ := ext_values (G := G) u a ut as hl
  have E := extensionPure d v r a j ext empty closed role root (dv ▸ neg)
  have pay: (1:ℝ) ≤ 2*((low5 (marked v G) a-high6 (marked v G) a:ℤ):ℝ)+((delta5 (marked v G) a:ℤ):ℝ) := by exact_mod_cast E
  rw [dEq,gEq] at pay; linarith
end WFrankl.TraceCert
namespace WFrankl.TraceCert
open Finset
variable {α: Type*} [DecidableEq α] {G: Finset (Finset α)} {U: Finset α}
theorem negative_facts (d: Cores G U) (tr: TriplePure d) (empty: ∅ ∈ G)
    (closed: ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G): NegativeFacts d := by
  constructor
  · intro S su s4 k kl ks neg
    have lf := (mem_strict d).mp kl
    obtain ⟨u,r,a,ut,ua,f,act,dn⟩ := negative_chart d tr su s4 (leaf_core d lf).1 ks neg
    subst k
    let M := repr reps[r.val]
    change Fits d u M at f
    have role: a ∈ lIndices M := (f.leaf_iff tr a).mpr ⟨lf,act⟩
    obtain ⟨shape,low,deficit,strong⟩ := intrinsicLeaf d u r a f empty closed role dn
    obtain ⟨clean,foreignEq,ownEq⟩ := leaf_geometry tr f role shape
    rw [ut] at foreignEq ownEq clean
    have erase: (univ.map u).erase (u a)=S := by rw [ut,erase_insert ks]
    have lowEq: low5 (marked u G) a = (lower G S).card := (low_actual G u a).trans (by rw [erase])
    have dEq: ((delta5 (marked u G) a:ℤ):ℝ)=inc G S (u a) := (delta_actual G u a).trans (by rw [ut]; rfl)
    rw [lowEq] at low
    have h5: (5:ℝ) ≤ (lower G S).card := by exact_mod_cast low
    have hd: (-3:ℝ) ≤ inc G S (u a) := by rw [← dEq]; exact_mod_cast deficit
    have fr: (foreign M a).Nonempty ↔ (extras d (u a) ∩ insert (u a) S).Nonempty := by
      rw [← foreignEq]; exact Finset.map_nonempty.symm
    have credit (l: α) (hl: IsLeaf d l) (out: l ∉ insert (u a) S) :=
      leaf_credit d tr empty closed r f role ut ks dn h5 hd hl (ut ▸ out)
    refine ⟨fun i hi => clean i (mem_insert_of_mem hi),?_,?_,h5,hd,?_,?_,?_,?_⟩
    · rw [← foreignEq,card_map]; exact shape.foreignCap
    · intro h; rw [← ownEq,card_map]; exact shape.ownCap (fr.mpr h)
    · intro h; rw [←dEq]; exact_mod_cast strong (fr.mpr h)
    · intro l ll ls ne
      exact (credit l ((mem_strict d).mp ll) (by simp [ls,ne])).1
    · intro l ll ls
      have ⟨ll,ne⟩ := mem_filter.mp ll
      have neq: l ≠ u a := fun e => ne (congrArg (owner d) e)
      exact (credit l ((mem_strict d).mp ll) (by simp [ls,neq])).2.1 ne
    · intro h l ll out
      have o := owner_spec d lf
      have hl: IsLeaf d l := ⟨_,o.1,o.2.1,ll⟩
      exact (credit l hl out).2.2 (owner_unique d hl ll) (fr.mpr h)
  · intro S su s4 k ku ks non big neg
    obtain ⟨u,r,a,ut,ua,f,act,dn⟩ := negative_chart d tr su s4 ku ks neg
    subst k
    let M := repr reps[r.val]
    change Fits d u M at f
    have role: a ∉ lIndices M ∧ 2 ≤ (cell (M a)).card :=
      ⟨fun h => non ((f.leaf_iff tr a).mp h).1,by rw [f.size act]; exact big⟩
    obtain ⟨shape,lb⟩ := intrinsicPure d u r a f empty closed role dn
    have ⟨cap,tie⟩ := pure_geometry tr f (S := S) (ut ▸ subset_insert _ _) shape
    have erase: (univ.map u).erase (u a)=S := by rw [ut,erase_insert ks]
    have lowEq: low5 (marked u G) a = (lower G S).card := (low_actual G u a).trans (by rw [erase])
    have dEq: ((delta5 (marked u G) a:ℤ):ℝ)=inc G S (u a) := (delta_actual G u a).trans (by rw [ut]; rfl)
    have hd: (1:ℝ)≤2*(lower G S).card+inc G S (u a) := by
      rw [lowEq] at lb
      rw [←dEq]; exact_mod_cast lb
    refine ⟨cap,tie,?_⟩
    intro l ll ls
    have lf := (mem_strict d).mp ll
    have ne: l ≠ u a := fun e => non (e ▸ lf)
    exact pure_credit d tr empty closed r f role ut ks dn hd lf (by rw [ut]; simp [ne,ls])
end WFrankl.TraceCert
theorem OMA.solution: OMA.R_mo_514705_R2_H2_R1.H1 :=
  WFrankl.canonical_of_negative_facts (fun d => WFrankl.TraceCert.negative_facts d)
