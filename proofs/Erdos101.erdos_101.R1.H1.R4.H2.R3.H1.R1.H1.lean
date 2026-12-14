import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1

-- Step Erdos101.erdos_101.R1.H1.R4.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R4.H2.R3.H1.R1
-- H1 := some 4-colouring leaves kappa |S| centres of colour 0 with kappa |S| colour-1 neighbours whose
-- secant carries colours 2 and 3.
-- Proof (averaging over all colourings of S): every rich line L through a centre p has three further
-- points q, r, s of S, and L = line p q. The colourings with p, q, r, s coloured 0, 1, 2, 3 are at least
-- a 1/256 share (overwriting four values is at most 256-to-1). Double counting gives a colouring with
-- sum over p of good lines >= eta^2 |S|^2 / 256; good lines at p give distinct q, at most |S| per p,
-- so with kappa = eta^2/512 at least kappa |S| centres keep kappa |S| good lines.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101E1F

lemma four_line (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) (hpS : p ∈ S) (hpL : p ∈ L) :
    ∃ q r s : ℝ², q ∈ S ∧ r ∈ S ∧ s ∈ S ∧ q ≠ p ∧ r ≠ p ∧ s ≠ p ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      line[ℝ, p, q] = L ∧ r ∈ L ∧ s ∈ L := by
  obtain ⟨⟨a, ha, b, hb, hab, hLab⟩, hc⟩ := hL
  let tr := S.filter (fun x => x ∈ L)
  have hco : ((tr : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [tr, and_comm]
  have h4 : tr.card = 4 := by
    rw [← Set.ncard_coe_finset, hco]; exact hc
  have hptr : p ∈ tr := Finset.mem_filter.2 ⟨hpS, hpL⟩
  have h3 : (tr.erase p).card = 3 := by rw [Finset.card_erase_of_mem hptr, h4]
  obtain ⟨q, r, s, hqr, hqs, hrs, heq⟩ := Finset.card_eq_three.1 h3
  have hq : q ∈ tr.erase p := by rw [heq]; simp
  have hr : r ∈ tr.erase p := by rw [heq]; simp
  have hs : s ∈ tr.erase p := by rw [heq]; simp
  simp only [Finset.mem_erase, tr, Finset.mem_filter] at hq hr hs
  refine ⟨q, r, s, hq.2.1, hr.2.1, hs.2.1, hq.1, hr.1, hs.1, hqr, hqs, hrs, ?_, hr.2.2, hs.2.2⟩
  rw [← hLab] at hpL ⊢
  have hqL : q ∈ line[ℝ, a, b] := by rw [hLab]; exact hq.2.2
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hq.1.symm

lemma count4 {ι : Type} [Fintype ι] [DecidableEq ι] (a b c d : ι)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Finset.univ : Finset (ι → Fin 4)).card ≤ 256 *
      ((Finset.univ : Finset (ι → Fin 4)).filter
        (fun g => g a = 0 ∧ g b = 1 ∧ g c = 2 ∧ g d = 3)).card := by
  let φ : (ι → Fin 4) → (ι → Fin 4) := fun g =>
    Function.update (Function.update (Function.update (Function.update g a 0) b 1) c 2) d 3
  have ha : ∀ g, φ g a = 0 := by intro g; simp [φ, Function.update_apply, hab, hac, had]
  have hb : ∀ g, φ g b = 1 := by intro g; simp [φ, Function.update_apply, hbc, hbd]
  have hc : ∀ g, φ g c = 2 := by intro g; simp [φ, Function.update_apply, hcd]
  have hd : ∀ g, φ g d = 3 := by intro g; simp [φ, Function.update_apply]
  have ho : ∀ g t, t ≠ a → t ≠ b → t ≠ c → t ≠ d → φ g t = g t := by
    intro g t h1 h2 h3 h4; simp [φ, Function.update_apply, h1, h2, h3, h4]
  refine Finset.card_le_mul_card_image_of_maps_to (f := φ) ?_ _ ?_
  · intro g _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha g, hb g, hc g, hd g⟩
  · intro h _
    have hsub : ∀ g ∈ (Finset.univ : Finset (ι → Fin 4)).filter (fun g => φ g = h),
        (fun g : ι → Fin 4 => (g a, g b, g c, g d)) g ∈
          (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)) := fun _ _ => Finset.mem_univ _
    refine (Finset.card_le_card_of_injOn _ hsub ?_).trans (by simp)
    intro g hg g' hg' hgg
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hg hg'
    simp only [Prod.mk.injEq] at hgg
    obtain ⟨e1, e2, e3, e4⟩ := hgg
    funext t
    by_cases h1 : t = a
    · rw [h1]; exact e1
    by_cases h2 : t = b
    · rw [h2]; exact e2
    by_cases h3 : t = c
    · rw [h3]; exact e3
    by_cases h4 : t = d
    · rw [h4]; exact e4
    have := congrFun (hg.trans hg'.symm) t
    rwa [ho g t h1 h2 h3 h4, ho g' t h1 h2 h3 h4] at this

end OMA.E101E1F

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1.H1 := by
  intro η hη
  refine ⟨η ^ 2 / 512, by positivity, ?_⟩
  intro S W hWS hW hstar
  set n : ℕ := S.card with hn
  choose! A hAcard hAprop using hstar
  have hgeo : ∀ p ∈ W, ∀ L ∈ A p, ∃ q r s : ℝ², q ∈ S ∧ r ∈ S ∧ s ∈ S ∧ q ≠ p ∧ r ≠ p ∧ s ≠ p ∧
      q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ line[ℝ, p, q] = L ∧ r ∈ L ∧ s ∈ L := fun p hp L hL =>
    OMA.E101E1F.four_line S L (hAprop p hp L hL).2 p (hWS hp) (hAprop p hp L hL).1
  choose! q r s hqS hrS hsS hqp hrp hsp hqr hqs hrs hline hrL hsL using hgeo
  -- colourings
  let ext : (↥S → Fin 4) → ℝ² → Fin 4 := fun g x => if h : x ∈ S then g ⟨x, h⟩ else 0
  let good : ℝ² → AffineSubspace ℝ ℝ² → (↥S → Fin 4) → Prop := fun p L g =>
    ext g p = 0 ∧ ext g (q p L) = 1 ∧ ext g (r p L) = 2 ∧ ext g (s p L) = 3
  let Ω := (Finset.univ : Finset (↥S → Fin 4))
  let cnt : (↥S → Fin 4) → ℝ² → ℕ := fun g p => ((A p).filter (fun L => good p L g)).card
  have hcount : ∀ p ∈ W, ∀ L ∈ A p, Ω.card ≤ 256 * (Ω.filter (fun g => good p L g)).card := by
    intro p hp L hL
    have hpS := hWS hp
    have key := OMA.E101E1F.count4 (ι := ↥S) ⟨p, hpS⟩ ⟨q p L, hqS p hp L hL⟩ ⟨r p L, hrS p hp L hL⟩
      ⟨s p L, hsS p hp L hL⟩
      (fun h => hqp p hp L hL (congrArg Subtype.val h).symm)
      (fun h => hrp p hp L hL (congrArg Subtype.val h).symm)
      (fun h => hsp p hp L hL (congrArg Subtype.val h).symm)
      (fun h => hqr p hp L hL (congrArg Subtype.val h))
      (fun h => hqs p hp L hL (congrArg Subtype.val h))
      (fun h => hrs p hp L hL (congrArg Subtype.val h))
    refine key.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro g hg
    obtain ⟨-, h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · simp only [ext, dif_pos hpS]; exact h0
    · simp only [ext, dif_pos (hqS p hp L hL)]; exact h1
    · simp only [ext, dif_pos (hrS p hp L hL)]; exact h2
    · simp only [ext, dif_pos (hsS p hp L hL)]; exact h3
  -- double counting
  have hswap : ∑ g ∈ Ω, ∑ p ∈ W, cnt g p = ∑ p ∈ W, ∑ L ∈ A p, (Ω.filter (fun g => good p L g)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [cnt, Finset.card_filter]
    rw [Finset.sum_comm]
  have hlow : ∑ p ∈ W, ∑ _L ∈ A p, Ω.card ≤ 256 * ∑ g ∈ Ω, ∑ p ∈ W, cnt g p := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun L hL => hcount p hp L hL
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlowR : (η * n) * (η * n) * Ω.card ≤ 256 * ∑ g ∈ Ω, ((∑ p ∈ W, cnt g p : ℕ) : ℝ) := by
    have h1 : ((∑ p ∈ W, ∑ _L ∈ A p, Ω.card : ℕ) : ℝ) ≤
        ((256 * ∑ g ∈ Ω, ∑ p ∈ W, cnt g p : ℕ) : ℝ) := by exact_mod_cast hlow
    push_cast at h1
    have h2 : (η * n) * (η * n) * Ω.card ≤ ∑ p ∈ W, ∑ _L ∈ A p, (Ω.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h3 : ∑ p ∈ W, ((A p).card : ℝ) * Ω.card ≥ ∑ _p ∈ W, (η * n) * Ω.card :=
        Finset.sum_le_sum fun p hp => by
          have := hAcard p hp
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      have h4 : (η * n) * (η * n) * Ω.card ≤ (W.card : ℝ) * ((η * n) * Ω.card) := by
        have := mul_le_mul_of_nonneg_right hW (by positivity : (0 : ℝ) ≤ (η * n) * Ω.card)
        nlinarith
      linarith
    push_cast
    linarith
  have hΩne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le hΩne
    (f := fun _ => (η * n) * (η * n) / 256) (g := fun g => ((∑ p ∈ W, cnt g p : ℕ) : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith)
  -- the colouring
  let f := ext g
  have hcntle : ∀ p ∈ W, cnt g p ≤ (S.filter fun x => f x = 1 ∧
      (∃ y ∈ S, f y = 2 ∧ y ∈ line[ℝ, p, x]) ∧ (∃ z ∈ S, f z = 3 ∧ z ∈ line[ℝ, p, x])).card := by
    intro p hp
    refine Finset.card_le_card_of_injOn (fun L => q p L) ?_ ?_
    · intro L hL
      obtain ⟨hLA, h0, h1, h2, h3⟩ := Finset.mem_filter.1 hL
      refine Finset.mem_filter.2 ⟨hqS p hp L hLA, h1, ⟨r p L, hrS p hp L hLA, h2, ?_⟩,
        ⟨s p L, hsS p hp L hLA, h3, ?_⟩⟩
      · rw [hline p hp L hLA]; exact hrL p hp L hLA
      · rw [hline p hp L hLA]; exact hsL p hp L hLA
    · intro L hL L' hL' hqq
      have hLA := (Finset.mem_filter.1 hL).1
      have hLA' := (Finset.mem_filter.1 hL').1
      rw [← hline p hp L hLA, ← hline p hp L' hLA']
      simp only at hqq
      rw [hqq]
  have hcntS : ∀ p ∈ W, cnt g p ≤ n := fun p hp =>
    (hcntle p hp).trans (Finset.card_filter_le _ _)
  have hpos0 : ∀ p ∈ W, 0 < cnt g p → f p = 0 := by
    intro p hp h
    obtain ⟨L, hL⟩ := Finset.card_pos.1 h
    exact (Finset.mem_filter.1 hL).2.1
  have hgW : (η * n) * (η * n) / 256 ≤ ∑ p ∈ W, (cnt g p : ℝ) := by
    have h := hg
    push_cast at h
    exact h
  clear_value f cnt
  clear hg hlowR hlow hswap hcount
  let U := W.filter (fun p => η ^ 2 / 512 * n ≤ (cnt g p : ℝ) ∧ f p = 0)
  refine ⟨f, U, Finset.filter_subset _ _, ?_, ?_⟩
  · -- size of U
    have hsplit := Finset.sum_filter_add_sum_filter_not W
      (fun p => η ^ 2 / 512 * n ≤ (cnt g p : ℝ) ∧ f p = 0) (fun p => (cnt g p : ℝ))
    have hin : ∑ p ∈ U, (cnt g p : ℝ) ≤ U.card * n := by
      calc ∑ p ∈ U, (cnt g p : ℝ) ≤ ∑ _p ∈ U, (n : ℝ) :=
            Finset.sum_le_sum fun p hp => by exact_mod_cast hcntS p (Finset.mem_filter.1 hp).1
        _ = U.card * n := by rw [Finset.sum_const, nsmul_eq_mul]
    have hout : ∑ p ∈ W.filter (fun p => ¬ (η ^ 2 / 512 * n ≤ (cnt g p : ℝ) ∧ f p = 0)),
        (cnt g p : ℝ) ≤ W.card * (η ^ 2 / 512 * n) := by
      calc _ ≤ ∑ _p ∈ W.filter (fun p => ¬ (η ^ 2 / 512 * n ≤ (cnt g p : ℝ) ∧ f p = 0)),
            η ^ 2 / 512 * (n : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpW, hnot⟩ := Finset.mem_filter.1 hp
            by_contra hbig
            push_neg at hbig
            apply hnot
            refine ⟨hbig.le, hpos0 p hpW ?_⟩
            have : (0 : ℝ) < cnt g p := lt_of_le_of_lt (by positivity) hbig
            exact_mod_cast this
        _ = (W.filter _).card * (η ^ 2 / 512 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ W.card * (η ^ 2 / 512 * n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    have hWn : (W.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card hWS
    have htot : (η * n) * (η * n) / 256 ≤ U.card * n + n * (η ^ 2 / 512 * n) := by
      have h1 : W.card * (η ^ 2 / 512 * n) ≤ n * (η ^ 2 / 512 * n) :=
        mul_le_mul_of_nonneg_right hWn (by positivity)
      have : ∑ p ∈ W, (cnt g p : ℝ) = ∑ p ∈ U, (cnt g p : ℝ) + ∑ p ∈ W.filter
          (fun p => ¬ (η ^ 2 / 512 * n ≤ (cnt g p : ℝ) ∧ f p = 0)), (cnt g p : ℝ) := hsplit.symm
      linarith
    rcases hnR.lt_or_eq with hpos | hzero
    · have h2 : (η ^ 2 / 512 * n) * n ≤ U.card * n := by nlinarith
      exact le_of_mul_le_mul_right h2 hpos
    · rw [← hzero]; simp
  · intro p hp
    obtain ⟨hpW, hbig, hf0⟩ := Finset.mem_filter.1 hp
    exact ⟨hf0, hbig.trans (by exact_mod_cast hcntle p hpW)⟩
