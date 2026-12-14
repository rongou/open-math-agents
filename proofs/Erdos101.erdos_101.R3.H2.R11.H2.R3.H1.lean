import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R3

open scoped Classical

private lemma support_mono {ι τ : Type} [DecidableEq τ] (U : ι → Finset τ)
    {G F : Finset ι} (h : G ⊆ F) : G.biUnion U ⊆ F.biUnion U := by
  intro x hx
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨e, h he, hx⟩

private lemma support_loss {ι τ : Type} [DecidableEq τ] (F : Finset ι)
    (U : ι → Finset τ) {x : τ} (hx : x ∈ F.biUnion U) :
    ((F.filter fun e => x ∉ U e).biUnion U).card < (F.biUnion U).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨support_mono U (Finset.filter_subset _ _), ?_⟩
  intro he
  rw [← he] at hx
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp he).2 hx

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3.H1 := by
  intro α β γ _ _ _ P B E V W n s C hP hB hV hW hd
  classical
  let U (e : γ) := (V e).biUnion W
  let k : ℤ := 4 * (s : ℤ) * (C + 1)
  let b : ℤ := n * (B.card : ℤ)
  let score (G : Finset γ) : ℤ :=
    k * G.card - n * ((G.biUnion V).card : ℤ) - b * (G.biUnion U).card
  obtain ⟨F, hF, hmax⟩ := E.powerset.exists_max_image score ⟨E, Finset.mem_powerset_self _⟩
  have sub := Finset.mem_powerset.mp hF
  have points : E.biUnion V ⊆ P := by
    intro p hp
    obtain ⟨e, he, hp⟩ := Finset.mem_biUnion.mp hp
    exact hV e he hp
  have anchors : E.biUnion U ⊆ B := by
    intro a ha
    obtain ⟨e, he, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.mp ha
    exact hW p (hV e he hp) ha
  refine ⟨F.biUnion V, F.biUnion U, F, (support_mono V sub).trans points,
    (support_mono U sub).trans anchors, sub, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun e he p hp => Finset.mem_biUnion.mpr ⟨e, he, hp⟩
  · intro p hp a ha
    obtain ⟨e, he, hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr ⟨p, hp, ha⟩⟩
  · have best := hmax E (Finset.mem_powerset_self _)
    dsimp only [score, k, b] at best
    have pc := (Finset.card_le_card points).trans hP
    have ac := Finset.card_le_card anchors
    zify at pc ac hB hd ⊢
    have cp := mul_le_mul_of_nonneg_left pc (Int.natCast_nonneg n)
    have ca := mul_le_mul_of_nonneg_left ac (show 0 ≤ (n : ℤ) * B.card by positivity)
    have cb := mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg n)
    have cd := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * ((C : ℤ) + 1) by positivity)
    have result : ((C : ℤ) + 1) * (n : ℤ)^2 ≤
        ((C : ℤ) + 1) * (4 * s * (F.card : ℤ)) := by
      nlinarith [mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg (F.biUnion V).card),
        mul_nonneg (show 0 ≤ (n : ℤ) * B.card by positivity) (Int.natCast_nonneg (F.biUnion U).card)]
    exact le_of_mul_le_mul_left result (by positivity)
  · intro p hp
    let G := F.filter fun e => p ∉ V e
    have best := hmax G (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans sub))
    have loss := support_loss F V hp
    change (G.biUnion V).card < _ at loss
    have keep := Finset.card_le_card (support_mono U (show G ⊆ F from Finset.filter_subset _ _))
    have split := Finset.card_filter_add_card_filter_not (s := F) (p := fun e => p ∈ V e)
    change _ + G.card = F.card at split
    zify at loss keep split ⊢
    dsimp only [score] at best
    change (n : ℤ) ≤ k * _ 
    have cost := mul_le_mul_of_nonneg_left (show ((G.biUnion V).card : ℤ) + 1 ≤ _ from loss)
      (Int.natCast_nonneg n)
    have other := mul_le_mul_of_nonneg_left keep (show 0 ≤ b by dsimp [b]; positivity)
    linarith only [best, cost, other, congrArg (k * ·) split]
  · intro a ha
    let G := F.filter fun e => a ∉ U e
    have best := hmax G (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans sub))
    have loss := support_loss F U ha
    change (G.biUnion U).card < _ at loss
    have keep := Finset.card_le_card (support_mono V (show G ⊆ F from Finset.filter_subset _ _))
    have split := Finset.card_filter_add_card_filter_not (s := F) (p := fun e => a ∈ U e)
    change _ + G.card = F.card at split
    suffices h : b ≤ k * ((F.filter fun e => a ∈ U e).card : ℤ) by
      dsimp only [k, b] at h
      simpa only [U, Finset.mem_biUnion] using (show n * B.card ≤ 4 * s * (C + 1) *
        (F.filter fun e => a ∈ U e).card by exact_mod_cast h)
    zify at loss keep split
    dsimp only [score] at best
    have cost := mul_le_mul_of_nonneg_left (show ((G.biUnion U).card : ℤ) + 1 ≤ _ from loss)
      (show 0 ≤ b by dsimp [b]; positivity)
    have other := mul_le_mul_of_nonneg_left keep (Int.natCast_nonneg n)
    linarith only [best, cost, other, congrArg (k * ·) split]
