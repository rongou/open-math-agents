import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R6.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R6.H2.R3.H2.R1
-- H1 := a block-constant 4-colouring keeps delta |S| centres with delta |S| rainbow rich lines.
-- Proof (averaging over colourings of block labels): label a point by its block w if it lies in some
-- Q w (blocks are disjoint) and by itself otherwise. A rich line through a centre p meets each block at
-- most once, so its 4 points p, q, r, s carry 4 distinct labels; colourings giving them 0, 1, 2, 3 are a
-- >= 1/256 share. Double counting and thresholding (delta = min(eta, eta^2/512)) as in the
-- unblocked version; distinct rainbow lines through p have distinct second points, so at most |S|.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101E1G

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

end OMA.E101E1G

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3_H2_R1.H1 := by
  intro η hη
  set δ : ℝ := min η (η ^ 2 / 512) with hδ
  have hδpos : 0 < δ := lt_min hη (by positivity)
  have hδη : δ ≤ η := min_le_left _ _
  have hδ2 : δ ≤ η ^ 2 / 512 := min_le_right _ _
  refine ⟨δ, hδpos, hδη, ?_⟩
  intro S M U Q hMS hM hQ hstar
  set n : ℕ := S.card with hn
  choose! A hAcard hAprop using hstar
  have hgeo : ∀ p ∈ M, ∀ L ∈ A p, ∃ q r s : ℝ², q ∈ S ∧ r ∈ S ∧ s ∈ S ∧ q ≠ p ∧ r ≠ p ∧ s ≠ p ∧
      q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ line[ℝ, p, q] = L ∧ r ∈ L ∧ s ∈ L := fun p hp L hL =>
    OMA.E101E1G.four_line S L (hAprop p hp L hL).2.1 p (hMS hp) (hAprop p hp L hL).1
  choose! q r s hqS hrS hsS hqp hrp hsp hqr hqs hrs hline hrL hsL using hgeo
  have hqL : ∀ p ∈ M, ∀ L ∈ A p, q p L ∈ L := by
    intro p hp L hL
    have h := right_mem_affineSpan_pair ℝ p (q p L)
    rwa [hline p hp L hL] at h
  -- block labels
  let lab : ℝ² → ℝ² ⊕ ℝ² := fun x =>
    if h : ∃ w ∈ U, x ∈ Q w then Sum.inl (Classical.choose h) else Sum.inr x
  have lab_blk : ∀ w ∈ U, ∀ x ∈ Q w, lab x = Sum.inl w := by
    intro w hw x hx
    have h : ∃ w ∈ U, x ∈ Q w := ⟨w, hw, hx⟩
    simp only [lab, dif_pos h]
    congr 1
    obtain ⟨hw', hx'⟩ := Classical.choose_spec h
    by_contra hne
    exact Finset.disjoint_left.1 (hQ _ hw' w hw hne) hx' hx
  have lab_inj : ∀ p ∈ M, ∀ L ∈ A p, ∀ x ∈ S, ∀ y ∈ S, x ∈ L → y ∈ L → x ≠ y → lab x ≠ lab y := by
    intro p hp L hL x hxS y hyS hxL hyL hne hxy
    by_cases hx : ∃ w ∈ U, x ∈ Q w
    · obtain ⟨w, hw, hxw⟩ := hx
      have hlx := lab_blk w hw x hxw
      by_cases hy : ∃ w ∈ U, y ∈ Q w
      · obtain ⟨w', hw', hyw⟩ := hy
        have hly := lab_blk w' hw' y hyw
        have hww : w = w' := by rw [hlx, hly] at hxy; exact Sum.inl_injective hxy
        rw [← hww] at hyw
        have h1 := (hAprop p hp L hL).2.2 w hw
        have h2 : ({x, y} : Finset ℝ²) ⊆ (Q w).filter (fun z => z ∈ L) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz
          · rw [hz]; exact Finset.mem_filter.2 ⟨hxw, hxL⟩
          · rw [hz]; exact Finset.mem_filter.2 ⟨hyw, hyL⟩
        have h3 := (Finset.card_le_card h2).trans h1
        rw [Finset.card_pair hne] at h3
        omega
      · have hly : lab y = Sum.inr y := by simp only [lab, dif_neg hy]
        rw [hlx, hly] at hxy; exact Sum.inl_ne_inr hxy
    · have hlx : lab x = Sum.inr x := by simp only [lab, dif_neg hx]
      by_cases hy : ∃ w ∈ U, y ∈ Q w
      · obtain ⟨w', hw', hyw⟩ := hy
        rw [hlx, lab_blk w' hw' y hyw] at hxy; exact Sum.inr_ne_inl hxy
      · have hly : lab y = Sum.inr y := by simp only [lab, dif_neg hy]
        rw [hlx, hly] at hxy; exact hne (Sum.inr_injective hxy)
  let K : Finset (ℝ² ⊕ ℝ²) := S.image lab
  have hK : ∀ x ∈ S, lab x ∈ K := fun x hx => Finset.mem_image_of_mem _ hx
  let ext : (↥K → Fin 4) → ℝ² → Fin 4 := fun g x => if h : lab x ∈ K then g ⟨lab x, h⟩ else 0
  let good : ℝ² → AffineSubspace ℝ ℝ² → (↥K → Fin 4) → Prop := fun p L g =>
    ext g p = 0 ∧ ext g (q p L) = 1 ∧ ext g (r p L) = 2 ∧ ext g (s p L) = 3
  let Ω := (Finset.univ : Finset (↥K → Fin 4))
  let cnt : (↥K → Fin 4) → ℝ² → ℕ := fun g p => ((A p).filter (fun L => good p L g)).card
  have hcount : ∀ p ∈ M, ∀ L ∈ A p, Ω.card ≤ 256 * (Ω.filter (fun g => good p L g)).card := by
    intro p hp L hL
    have hpS := hMS hp
    have hpL := (hAprop p hp L hL).1
    have hq := hqS p hp L hL
    have hr := hrS p hp L hL
    have hs := hsS p hp L hL
    have hql := hqL p hp L hL
    have hrl := hrL p hp L hL
    have hsl := hsL p hp L hL
    have ne : ∀ x (hx : x ∈ S) y (hy : y ∈ S), x ∈ L → y ∈ L → x ≠ y →
        (⟨lab x, hK x hx⟩ : ↥K) ≠ ⟨lab y, hK y hy⟩ := by
      intro x hx y hy hxL hyL hxy h
      exact lab_inj p hp L hL x hx y hy hxL hyL hxy (congrArg Subtype.val h)
    have key := OMA.E101E1G.count4 (ι := ↥K) ⟨lab p, hK p hpS⟩ ⟨lab (q p L), hK _ hq⟩
      ⟨lab (r p L), hK _ hr⟩ ⟨lab (s p L), hK _ hs⟩
      (ne p hpS _ hq hpL hql (hqp p hp L hL).symm)
      (ne p hpS _ hr hpL hrl (hrp p hp L hL).symm)
      (ne p hpS _ hs hpL hsl (hsp p hp L hL).symm)
      (ne _ hq _ hr hql hrl (hqr p hp L hL))
      (ne _ hq _ hs hql hsl (hqs p hp L hL))
      (ne _ hr _ hs hrl hsl (hrs p hp L hL))
    refine key.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro g hg
    obtain ⟨-, h0, h1, h2, h3⟩ := Finset.mem_filter.1 hg
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · simp only [ext, dif_pos (hK p hpS)]; exact h0
    · simp only [ext, dif_pos (hK _ hq)]; exact h1
    · simp only [ext, dif_pos (hK _ hr)]; exact h2
    · simp only [ext, dif_pos (hK _ hs)]; exact h3
  have hswap : ∑ g ∈ Ω, ∑ p ∈ M, cnt g p =
      ∑ p ∈ M, ∑ L ∈ A p, (Ω.filter (fun g => good p L g)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [cnt, Finset.card_filter]
    rw [Finset.sum_comm]
  have hlow : ∑ p ∈ M, ∑ _L ∈ A p, Ω.card ≤ 256 * ∑ g ∈ Ω, ∑ p ∈ M, cnt g p := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun L hL => hcount p hp L hL
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlowR : (η * n) * (η * n) * Ω.card ≤ 256 * ∑ g ∈ Ω, ((∑ p ∈ M, cnt g p : ℕ) : ℝ) := by
    have h1 : ((∑ p ∈ M, ∑ _L ∈ A p, Ω.card : ℕ) : ℝ) ≤
        ((256 * ∑ g ∈ Ω, ∑ p ∈ M, cnt g p : ℕ) : ℝ) := by exact_mod_cast hlow
    push_cast at h1
    have h2 : (η * n) * (η * n) * Ω.card ≤ ∑ p ∈ M, ∑ _L ∈ A p, (Ω.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h3 : ∑ p ∈ M, ((A p).card : ℝ) * Ω.card ≥ ∑ _p ∈ M, (η * n) * Ω.card :=
        Finset.sum_le_sum fun p hp => by
          have := hAcard p hp
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      have h4 : (η * n) * (η * n) * Ω.card ≤ (M.card : ℝ) * ((η * n) * Ω.card) := by
        have := mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℝ) ≤ (η * n) * Ω.card)
        nlinarith
      linarith
    push_cast
    linarith
  have hΩne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le hΩne
    (f := fun _ => (η * n) * (η * n) / 256) (g := fun g => ((∑ p ∈ M, cnt g p : ℕ) : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith)
  let χ := ext g
  have hχblk : ∀ w ∈ U, ∀ x ∈ Q w, ∀ y ∈ Q w, χ x = χ y := by
    intro w hw x hx y hy
    have e : lab x = lab y := (lab_blk w hw x hx).trans (lab_blk w hw y hy).symm
    simp only [χ, ext, e]
  have hcntle : ∀ p ∈ M, cnt g p ≤ n := by
    intro p hp
    refine (Finset.card_le_card_of_injOn (fun L => q p L) ?_ ?_).trans (le_refl S.card)
    · intro L hL
      exact hqS p hp L (Finset.mem_filter.1 hL).1
    · intro L hL L' hL' hqq
      have hLA := (Finset.mem_filter.1 hL).1
      have hLA' := (Finset.mem_filter.1 hL').1
      rw [← hline p hp L hLA, ← hline p hp L' hLA']
      simp only at hqq
      rw [hqq]
  have hrain : ∀ p ∈ M, ∀ L ∈ (A p).filter (fun L => good p L g),
      ((S.filter (fun x => x ∈ L)).image χ).card = 4 := by
    intro p hp L hL
    obtain ⟨hLA, h0, h1, h2, h3⟩ := Finset.mem_filter.1 hL
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ (S.filter (fun x => x ∈ L)).image χ := by
      intro i _
      fin_cases i
      · exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hMS hp, (hAprop p hp L hLA).1⟩, h0⟩
      · exact Finset.mem_image.2 ⟨q p L, Finset.mem_filter.2 ⟨hqS p hp L hLA, hqL p hp L hLA⟩, h1⟩
      · exact Finset.mem_image.2 ⟨r p L, Finset.mem_filter.2 ⟨hrS p hp L hLA, hrL p hp L hLA⟩, h2⟩
      · exact Finset.mem_image.2 ⟨s p L, Finset.mem_filter.2 ⟨hsS p hp L hLA, hsL p hp L hLA⟩, h3⟩
    have hle := Finset.card_le_card hsub
    have hge := Finset.card_le_univ ((S.filter (fun x => x ∈ L)).image χ)
    simp only [Finset.card_univ, Fintype.card_fin] at hle hge
    omega
  have hgW : (η * n) * (η * n) / 256 ≤ ∑ p ∈ M, (cnt g p : ℝ) := by
    have h := hg
    push_cast at h
    exact h
  have hcntdef : ∀ p, cnt g p = ((A p).filter (fun L => good p L g)).card := fun p => rfl
  clear_value χ cnt
  clear hg hlowR hlow hswap hcount
  let T := M.filter (fun p => δ * n ≤ (cnt g p : ℝ))
  refine ⟨χ, hχblk, T, Finset.filter_subset _ _, ?_, ?_⟩
  · have hsplit := Finset.sum_filter_add_sum_filter_not M
      (fun p => δ * n ≤ (cnt g p : ℝ)) (fun p => (cnt g p : ℝ))
    have hin : ∑ p ∈ T, (cnt g p : ℝ) ≤ T.card * n := by
      calc ∑ p ∈ T, (cnt g p : ℝ) ≤ ∑ _p ∈ T, (n : ℝ) :=
            Finset.sum_le_sum fun p hp => by exact_mod_cast hcntle p (Finset.mem_filter.1 hp).1
        _ = T.card * n := by rw [Finset.sum_const, nsmul_eq_mul]
    have hout : ∑ p ∈ M.filter (fun p => ¬ (δ * n ≤ (cnt g p : ℝ))), (cnt g p : ℝ) ≤
        M.card * (δ * n) := by
      calc _ ≤ ∑ _p ∈ M.filter (fun p => ¬ (δ * n ≤ (cnt g p : ℝ))), δ * (n : ℝ) :=
            Finset.sum_le_sum fun p hp => (not_le.1 (Finset.mem_filter.1 hp).2).le
        _ = (M.filter _).card * (δ * n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M.card * (δ * n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    have hMn : (M.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card hMS
    have htot : (η * n) * (η * n) / 256 ≤ T.card * n + n * (δ * n) := by
      have h1 : M.card * (δ * n) ≤ n * (δ * n) := mul_le_mul_of_nonneg_right hMn (by positivity)
      linarith
    rcases hnR.lt_or_eq with hpos | hzero
    · have h2 : (δ * n) * n ≤ T.card * n := by nlinarith
      exact le_of_mul_le_mul_right h2 hpos
    · rw [← hzero]; simp
  · intro p hp
    obtain ⟨hpM, hbig⟩ := Finset.mem_filter.1 hp
    refine ⟨(A p).filter (fun L => good p L g), (hcntdef p) ▸ hbig, fun L hL => ?_⟩
    have hLA := (Finset.mem_filter.1 hL).1
    exact ⟨(hAprop p hpM L hLA).1, (hAprop p hpM L hLA).2.1, hrain p hpM L hL⟩
