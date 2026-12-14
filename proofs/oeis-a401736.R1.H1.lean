import OMAReductions.R_oeis_a401736_R1
import Mathlib

open OMA.S_oeis_a401736 OMA.R_oeis_a401736_R1

def SQ : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (1, 1)}

theorem gw_bounded (κ : Type) [Finite κ] : ∃ n : ℕ, ∀ C : ℕ × ℕ → κ,
    ∃ (a : ℕ) (b : ℕ × ℕ) (c : κ), 0 < a ∧ b.1 + a ≤ n ∧ b.2 + a ≤ n ∧
      ∀ s ∈ SQ, C (a • s + b) = c := by
  classical
  obtain ⟨ι, _inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension SQ κ
  refine ⟨Fintype.card ι, fun C => ?_⟩
  obtain ⟨l, c, hl⟩ := hι fun v => C (∑ i, (v i : ℕ × ℕ))
  set T : Finset ι := {i | l.idxFun i = none} with hT
  have hTpos : 0 < T.card := by
    apply Finset.card_pos.mpr
    refine ⟨l.proper.choose, ?_⟩
    rw [hT, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, l.proper.choose_spec⟩
  have hb : ∀ o : Option ↥SQ, (((o.map (fun m : ↥SQ => (m : ℕ × ℕ))).getD 0).1 ≤ 1 ∧
      ((o.map (fun m : ↥SQ => (m : ℕ × ℕ))).getD 0).2 ≤ 1) := by
    intro o
    rcases o with _ | ⟨⟨⟨p, q⟩, hm⟩⟩
    · simp
    · simp only [SQ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      simp only [Option.map_some, Option.getD_some]
      omega
  have hcomp : T.card + Tᶜ.card = Fintype.card ι := by
    rw [hT]; exact Finset.card_add_card_compl _
  refine ⟨T.card, ∑ i ∈ Tᶜ, ((l.idxFun i).map (fun m : ↥SQ => (m : ℕ × ℕ))).getD 0, c,
    hTpos, ?_, ?_, ?_⟩
  · have : (∑ i ∈ Tᶜ, ((l.idxFun i).map (fun m : ↥SQ => (m : ℕ × ℕ))).getD 0).1 ≤ Tᶜ.card := by
      rw [Prod.fst_sum]
      calc _ ≤ ∑ i ∈ Tᶜ, 1 := Finset.sum_le_sum (fun i _ => (hb _).1)
        _ = _ := by simp
    omega
  · have : (∑ i ∈ Tᶜ, ((l.idxFun i).map (fun m : ↥SQ => (m : ℕ × ℕ))).getD 0).2 ≤ Tᶜ.card := by
      rw [Prod.snd_sum]
      calc _ ≤ ∑ i ∈ Tᶜ, 1 := Finset.sum_le_sum (fun i _ => (hb _).2)
        _ = _ := by simp
    omega
  · intro x xs
    rw [← hl ⟨x, xs⟩]
    congr 1
    rw [← Finset.sum_add_sum_compl T]
    congr 1
    · rw [← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hT, Finset.mem_filter] at hi
      rw [l.apply_none _ _ hi.right]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hT, Finset.compl_filter, Finset.mem_filter] at hi
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hi.right
      simp [← hy, Option.map_some, Option.getD]

theorem band_unbounded (B : ℕ) : ∃ u v : ℕ, u ≤ v ∧ v < 2 * u ∧ B ≤ color u v := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨n, hn⟩ := gw_bounded (Fin (B + 1))
  have hwin : ∀ u w : ℕ, n + 1 ≤ u → u ≤ 2 * n + 1 → n + 1 ≤ w → w ≤ 2 * n + 1 →
      color u w < B := by
    intro u w h1 h2 h3 h4
    rcases le_total u w with h | h
    · exact hcon u w h (by omega)
    · rw [color_symm]; exact hcon w u h (by omega)
  let C : ℕ × ℕ → Fin (B + 1) := fun p => ⟨min (color (n + 1 + p.1) (n + 1 + p.2)) B, by omega⟩
  obtain ⟨a, b, c, ha, hb1, hb2, hmono⟩ := hn C
  have hval : ∀ s ∈ SQ, (color (n + 1 + (a * s.1 + b.1)) (n + 1 + (a * s.2 + b.2))) = c.val := by
    intro s hs
    have h := congrArg Fin.val (hmono s hs)
    simp only [C, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h
    have hs' : s.1 ≤ 1 ∧ s.2 ≤ 1 := by
      simp only [SQ, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp
    have hlt : color (n + 1 + (a * s.1 + b.1)) (n + 1 + (a * s.2 + b.2)) < B := by
      apply hwin
      · omega
      · nlinarith [hs'.1]
      · omega
      · nlinarith [hs'.2]
    rw [← h]; omega
  have h00 := hval (0, 0) (by simp [SQ])
  have h10 := hval (1, 0) (by simp [SQ])
  have h01 := hval (0, 1) (by simp [SQ])
  have h11 := hval (1, 1) (by simp [SQ])
  simp only [mul_zero, mul_one, zero_add] at h00 h10 h01 h11
  have := color_spec (n + 1 + (a + b.1)) (n + 1 + (a + b.2)) a ha (by omega) (by omega)
  apply this
  have e1 : n + 1 + (a + b.1) - a = n + 1 + b.1 := by omega
  have e2 : n + 1 + (a + b.2) - a = n + 1 + b.2 := by omega
  rw [e1, e2]
  refine ⟨?_, ?_, ?_⟩
  · rw [h01, h11]
  · rw [h10, h11]
  · rw [h00, h11]

theorem OMA.solution : OMA.R_oeis_a401736_R1.H1 := by
  intro x y _
  by_cases h0 : color x y = 0
  · exact ⟨1, 1, le_rfl, by omega, by omega⟩
  · obtain ⟨u, v, huv, hv, hc⟩ := band_unbounded (color x y)
    exact ⟨u, v, huv, hv, hc⟩
