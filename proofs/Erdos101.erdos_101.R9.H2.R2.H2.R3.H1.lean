import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R3
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Count ordered pairs of anchors by their common bucket points. -/

open scoped Matrix
open Finset

private abbrev Point := Fin 3 → ℝ

private def incident (w v : Point) := w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0

private lemma perp_multiple {w z p : Point} (hn : w ⨯₃ z ≠ 0)
    (hw : incident w p) (hz : incident z p) : ∃ t : ℝ, t • (w ⨯₃ z) = p := by
  have hw' : w ⬝ᵥ p = 0 := by simpa [dotProduct, Fin.sum_univ_three, incident] using hw
  have hz' : z ⬝ᵥ p = 0 := by simpa [dotProduct, Fin.sum_univ_three, incident] using hz
  by_contra! h
  have hne := crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hn).mpr h)
  exact hne (by rw [cross_cross_eq_smul_sub_smul, hw', hz', zero_smul, zero_smul, sub_self])

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3.H1 := by
  classical
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  refine ⟨c ^ 3 / 4, by positivity, N, ?_⟩
  intro V W B D hn hv hi hw hj hBV hB hD hdeg
  change ∀ w ∈ W, w ≠ 0 ∧ (V.filter (incident w)).card = 4 at hw
  have hlarge : 2 < c * V.card := by
    have h := (div_lt_iff₀ hc).mp (hN.trans_le (show (N : ℝ) ≤ V.card by exact_mod_cast hn))
    linarith
  let R (s : Point) (p : Point × Point) := s ≠ p.1 ∧ s ≠ p.2 ∧
    ∃ w ∈ W, ∃ z ∈ W, w ≠ z ∧ incident w s ∧ incident w p.1 ∧ incident z s ∧ incident z p.2
  have lower (s : Point) (hs : s ∈ B) :
      (c * V.card) ^ 2 / 2 ≤ ((V.offDiag.bipartiteAbove R s).card : ℝ) := by
    let F := W.filter (fun w => incident w s)
    have hd : D ≤ F.card := hdeg s hs
    have pick (w) (hwF : w ∈ F) : ∃ a ∈ V, s ≠ a ∧ incident w a := by
      have hfour := (hw w (mem_filter.mp hwF).1).2
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (V.filter (incident w)).card)
      by_cases he : s = a
      · exact ⟨b, (mem_filter.mp hb).1, he ▸ hab, (mem_filter.mp hb).2⟩
      · exact ⟨a, (mem_filter.mp ha).1, he, (mem_filter.mp ha).2⟩
    choose! f hf using pick
    have inj : (F : Set Point).InjOn f := by
      intro w hwF z hzF he
      by_contra hne
      have ww := mem_filter.mp hwF
      have zz := mem_filter.mp hzF
      have hnz : w ⨯₃ z ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr
        ((LinearIndependent.pair_iff' (hw w ww.1).1).mpr
          (fun t => (hj z zz.1 w ww.1 (Ne.symm hne) t).symm))
      obtain ⟨k, hk⟩ := perp_multiple hnz ww.2 zz.2
      obtain ⟨l, hl⟩ := perp_multiple hnz (hf w hwF).2.2 ((he.symm ▸ (hf z hzF).2.2))
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hv s (hBV hs) (by simpa using hk.symm)
      apply hi (f w) (hf w hwF).1 s (hBV hs) (hf w hwF).2.1.symm (l / k)
      rw [← hk, ← hl, smul_smul, div_mul_cancel₀ _ hk0]
    have bound : F.offDiag.card ≤ (V.offDiag.bipartiteAbove R s).card := by
      apply card_le_card_of_injOn (fun p : Point × Point => (f p.1, f p.2))
      · intro p hp
        obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
        exact (mem_bipartiteAbove R).mpr ⟨mem_offDiag.mpr
          ⟨(hf _ ha).1, (hf _ hb).1, fun h => hab (inj ha hb h)⟩,
          (hf _ ha).2.1, (hf _ hb).2.1, _, (mem_filter.mp ha).1, _, (mem_filter.mp hb).1,
          hab, (mem_filter.mp ha).2, (hf _ ha).2.2, (mem_filter.mp hb).2, (hf _ hb).2.2⟩
      · intro p hp q hq he
        have a := mem_offDiag.mp hp
        have b := mem_offDiag.mp hq
        exact Prod.ext (inj a.1 b.1 (congrArg Prod.fst he)) (inj a.2.1 b.2.1 (congrArg Prod.snd he))
    have hd' : c * V.card ≤ F.card := hD.trans (by exact_mod_cast hd)
    have hpos : 1 ≤ F.card := by
      by_contra! h
      have : F.card = 0 := by omega
      rw [this] at hd'
      norm_num at hd'
      linarith
    rw [offDiag_card, ← Nat.mul_sub_one] at bound
    have hr := (show (F.card : ℝ) * (↑(F.card - 1) : ℝ) ≤
        ((V.offDiag.bipartiteAbove R s).card : ℝ) by exact_mod_cast bound)
    rw [Nat.cast_sub hpos, Nat.cast_one] at hr
    have hm := mul_le_mul hd' (show c * V.card / 2 ≤ (F.card : ℝ) - 1 by linarith)
      (by positivity) (by positivity)
    nlinarith
  by_contra h
  have upper (p : Point × Point) (hp : p ∈ V.offDiag) :
      ((B.bipartiteBelow R p).card : ℝ) ≤ c ^ 3 / 4 * V.card := by
    by_contra! hgt
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
    exact h ⟨_, ha, _, hb, hab, B.bipartiteBelow R p, filter_subset _ _, hgt.le,
      fun s hs => ((mem_bipartiteBelow R).mp hs).2⟩
  have total := card_nsmul_le_card_nsmul R lower upper
  have size : V.offDiag.card ≤ V.card * V.card := by rw [offDiag_card]; omega
  have hh := mul_le_mul_of_nonneg_right (show (V.offDiag.card : ℝ) ≤ (V.card : ℝ) * V.card by exact_mod_cast size)
    (show 0 ≤ c ^ 3 / 4 * V.card by positivity)
  simp only [nsmul_eq_mul] at total
  have hh' := mul_le_mul_of_nonneg_right hB (show 0 ≤ (c * V.card) ^ 2 / 2 by positivity)
  nlinarith only [hh'.trans (total.trans hh), pow_pos (show 0 < c * V.card by linarith) 3]
