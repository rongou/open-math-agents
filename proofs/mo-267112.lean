import OMAStatements.S_mo_267112

namespace OMA.P_mo_267112

open OMA.S_mo_267112

/-! ### Section 1: Core combinatorial game theory algebra on `HForest` -/

private theorem edgeCount_lt_of_mem_leftMoves :
    ∀ {G G' : HForest}, G' ∈ leftMoves G → edgeCount G' < edgeCount G
  | .zero, _, h => by simp [leftMoves] at h
  | .add G H, _, h => by
    simp only [leftMoves, List.mem_append, List.mem_map] at h
    rcases h with ⟨G', hG', rfl⟩ | ⟨H', hH', rfl⟩
    · have := edgeCount_lt_of_mem_leftMoves hG'
      simp only [edgeCount]; omega
    · have := edgeCount_lt_of_mem_leftMoves hH'
      simp only [edgeCount]; omega
  | .green G, _, h => by
    simp only [leftMoves, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨G', hG', rfl⟩
    · simp [edgeCount]
    · have := edgeCount_lt_of_mem_leftMoves hG'
      simp only [edgeCount]; omega
  | .blue G, _, h => by
    simp only [leftMoves, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨G', hG', rfl⟩
    · simp [edgeCount]
    · have := edgeCount_lt_of_mem_leftMoves hG'
      simp only [edgeCount]; omega
  | .red G, _, h => by
    simp only [leftMoves, List.mem_map] at h
    rcases h with ⟨G', hG', rfl⟩
    have := edgeCount_lt_of_mem_leftMoves hG'
    simp only [edgeCount]; omega

private theorem edgeCount_lt_of_mem_rightMoves :
    ∀ {G G' : HForest}, G' ∈ rightMoves G → edgeCount G' < edgeCount G
  | .zero, _, h => by simp [rightMoves] at h
  | .add G H, _, h => by
    simp only [rightMoves, List.mem_append, List.mem_map] at h
    rcases h with ⟨G', hG', rfl⟩ | ⟨H', hH', rfl⟩
    · have := edgeCount_lt_of_mem_rightMoves hG'
      simp only [edgeCount]; omega
    · have := edgeCount_lt_of_mem_rightMoves hH'
      simp only [edgeCount]; omega
  | .green G, _, h => by
    simp only [rightMoves, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨G', hG', rfl⟩
    · simp [edgeCount]
    · have := edgeCount_lt_of_mem_rightMoves hG'
      simp only [edgeCount]; omega
  | .blue G, _, h => by
    simp only [rightMoves, List.mem_map] at h
    rcases h with ⟨G', hG', rfl⟩
    have := edgeCount_lt_of_mem_rightMoves hG'
    simp only [edgeCount]; omega
  | .red G, _, h => by
    simp only [rightMoves, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨G', hG', rfl⟩
    · simp [edgeCount]
    · have := edgeCount_lt_of_mem_rightMoves hG'
      simp only [edgeCount]; omega

private theorem mem_left_add_left {G G' H : HForest} (h : G' ∈ leftMoves G) :
    HForest.add G' H ∈ leftMoves (.add G H) := by
  simp [leftMoves, h]

private theorem mem_left_add_right {G H H' : HForest} (h : H' ∈ leftMoves H) :
    HForest.add G H' ∈ leftMoves (.add G H) := by
  simp [leftMoves, h]

private theorem mem_right_add_left {G G' H : HForest} (h : G' ∈ rightMoves G) :
    HForest.add G' H ∈ rightMoves (.add G H) := by
  simp [rightMoves, h]

private theorem mem_right_add_right {G H H' : HForest} (h : H' ∈ rightMoves H) :
    HForest.add G H' ∈ rightMoves (.add G H) := by
  simp [rightMoves, h]

private theorem mem_left_green {G G' : HForest} (h : G' ∈ leftMoves G) :
    HForest.green G' ∈ leftMoves (.green G) := by
  simp [leftMoves, h]

private theorem mem_right_green {G G' : HForest} (h : G' ∈ rightMoves G) :
    HForest.green G' ∈ rightMoves (.green G) := by
  simp [rightMoves, h]

private theorem mem_left_blue {G G' : HForest} (h : G' ∈ leftMoves G) :
    HForest.blue G' ∈ leftMoves (.blue G) := by
  simp [leftMoves, h]

private theorem mem_right_blue {G G' : HForest} (h : G' ∈ rightMoves G) :
    HForest.blue G' ∈ rightMoves (.blue G) := by
  simp [rightMoves, h]

private theorem leAux_congr :
    ∀ (k₁ k₂ : Nat) (G H : HForest),
      edgeCount G + edgeCount H + 1 ≤ k₁ →
      edgeCount G + edgeCount H + 1 ≤ k₂ →
      (LeAux k₁ G H ↔ LeAux k₂ G H)
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | k₁ + 1, k₂ + 1, G, H, h1, h2 => by
    simp only [LeAux]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun G' hG' => ?_, fun H' hH' => ?_⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hG'
        rw [← leAux_congr k₁ k₂ H G' (by omega) (by omega)]
        exact hL G' hG'
      · have hlt := edgeCount_lt_of_mem_rightMoves hH'
        rw [← leAux_congr k₁ k₂ H' G (by omega) (by omega)]
        exact hR H' hH'
    · rintro ⟨hL, hR⟩
      refine ⟨fun G' hG' => ?_, fun H' hH' => ?_⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hG'
        rw [leAux_congr k₁ k₂ H G' (by omega) (by omega)]
        exact hL G' hG'
      · have hlt := edgeCount_lt_of_mem_rightMoves hH'
        rw [leAux_congr k₁ k₂ H' G (by omega) (by omega)]
        exact hR H' hH'

private theorem le_iff (G H : HForest) :
    Le G H ↔ (∀ G' ∈ leftMoves G, ¬ Le H G') ∧ (∀ H' ∈ rightMoves H, ¬ Le H' G) := by
  change LeAux (edgeCount G + edgeCount H + 1) G H ↔ _
  rw [LeAux]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun G' hG' => ?_, fun H' hH' => ?_⟩
    · have hlt := edgeCount_lt_of_mem_leftMoves hG'
      change ¬ LeAux (edgeCount H + edgeCount G' + 1) H G'
      rw [leAux_congr (edgeCount H + edgeCount G' + 1) (edgeCount G + edgeCount H) H G'
        (by omega) (by omega)]
      exact hL G' hG'
    · have hlt := edgeCount_lt_of_mem_rightMoves hH'
      change ¬ LeAux (edgeCount H' + edgeCount G + 1) H' G
      rw [leAux_congr (edgeCount H' + edgeCount G + 1) (edgeCount G + edgeCount H) H' G
        (by omega) (by omega)]
      exact hR H' hH'
  · rintro ⟨hL, hR⟩
    refine ⟨fun G' hG' => ?_, fun H' hH' => ?_⟩
    · have hlt := edgeCount_lt_of_mem_leftMoves hG'
      rw [← leAux_congr (edgeCount H + edgeCount G' + 1) (edgeCount G + edgeCount H) H G'
        (by omega) (by omega)]
      exact hL G' hG'
    · have hlt := edgeCount_lt_of_mem_rightMoves hH'
      rw [← leAux_congr (edgeCount H' + edgeCount G + 1) (edgeCount G + edgeCount H) H' G
        (by omega) (by omega)]
      exact hR H' hH'

private theorem le_refl_aux : ∀ (n : Nat) (G : HForest), edgeCount G ≤ n → Le G G
  | 0, G, hn => by
    rw [le_iff]
    refine ⟨fun G' hG' => ?_, fun G' hG' => ?_⟩
    · have := edgeCount_lt_of_mem_leftMoves hG'; omega
    · have := edgeCount_lt_of_mem_rightMoves hG'; omega
  | n + 1, G, hn => by
    rw [le_iff]
    refine ⟨fun G' hG' hle => ?_, fun G' hG' hle => ?_⟩
    · have hlt := edgeCount_lt_of_mem_leftMoves hG'
      have h1 := (le_iff G G').mp hle
      exact h1.1 G' hG' (le_refl_aux n G' (by omega))
    · have hlt := edgeCount_lt_of_mem_rightMoves hG'
      have h1 := (le_iff G' G).mp hle
      exact h1.2 G' hG' (le_refl_aux n G' (by omega))

private theorem le_refl (G : HForest) : Le G G :=
  le_refl_aux (edgeCount G) G (Nat.le_refl _)

private theorem le_trans_aux :
    ∀ (n : Nat) (G H K : HForest),
      edgeCount G + edgeCount H + edgeCount K ≤ n →
      Le G H → Le H K → Le G K
  | 0, G, H, K, hn, _, _ => by
    rw [le_iff]
    refine ⟨fun G' hG' => ?_, fun K' hK' => ?_⟩
    · have := edgeCount_lt_of_mem_leftMoves hG'; omega
    · have := edgeCount_lt_of_mem_rightMoves hK'; omega
  | n + 1, G, H, K, hn, hGH, hHK => by
    rw [le_iff]
    refine ⟨fun G' hG' hKG' => ?_, fun K' hK' hK'G => ?_⟩
    · have hlt := edgeCount_lt_of_mem_leftMoves hG'
      have hHG' : Le H G' := le_trans_aux n H K G' (by omega) hHK hKG'
      exact ((le_iff G H).mp hGH).1 G' hG' hHG'
    · have hlt := edgeCount_lt_of_mem_rightMoves hK'
      have hK'H : Le K' H := le_trans_aux n K' G H (by omega) hK'G hGH
      exact ((le_iff H K).mp hHK).2 K' hK' hK'H

private theorem le_trans {G H K : HForest} (h1 : Le G H) (h2 : Le H K) : Le G K :=
  le_trans_aux (edgeCount G + edgeCount H + edgeCount K) G H K (Nat.le_refl _) h1 h2

private theorem equiv_refl (G : HForest) : Equiv G G := ⟨le_refl G, le_refl G⟩
private theorem equiv_symm {G H : HForest} (h : Equiv G H) : Equiv H G := ⟨h.2, h.1⟩
private theorem equiv_trans {G H K : HForest} (h1 : Equiv G H) (h2 : Equiv H K) : Equiv G K :=
  ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

private theorem not_le_of_leftMove {G H G' : HForest} (hG' : G' ∈ leftMoves G) (h : Le H G') :
    ¬ Le G H :=
  fun hGH => ((le_iff G H).mp hGH).1 G' hG' h

private theorem not_le_of_rightMove {G H H' : HForest} (hH' : H' ∈ rightMoves H) (h : Le H' G) :
    ¬ Le G H :=
  fun hGH => ((le_iff G H).mp hGH).2 H' hH' h

private theorem not_le_iff (G H : HForest) :
    ¬ Le G H ↔ (∃ G' ∈ leftMoves G, Le H G') ∨ (∃ H' ∈ rightMoves H, Le H' G) := by
  rw [le_iff]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    exact h hcon
  · rintro (⟨G', hG', h⟩ | ⟨H', hH', h⟩) ⟨hL, hR⟩
    · exact hL G' hG' h
    · exact hR H' hH' h

/-- Negation of a Hackenbush forest (swapping blue and red edges). -/
private def neg : HForest → HForest
  | .zero => .zero
  | .add G H => .add (neg G) (neg H)
  | .green G => .green (neg G)
  | .blue G => .red (neg G)
  | .red G => .blue (neg G)

private theorem edgeCount_neg : ∀ G : HForest, edgeCount (neg G) = edgeCount G
  | .zero => rfl
  | .add G H => by simp [neg, edgeCount, edgeCount_neg G, edgeCount_neg H]
  | .green G => by simp [neg, edgeCount, edgeCount_neg G]
  | .blue G => by simp [neg, edgeCount, edgeCount_neg G]
  | .red G => by simp [neg, edgeCount, edgeCount_neg G]

private theorem neg_neg : ∀ G : HForest, neg (neg G) = G
  | .zero => rfl
  | .add G H => by simp [neg, neg_neg G, neg_neg H]
  | .green G => by simp [neg, neg_neg G]
  | .blue G => by simp [neg, neg_neg G]
  | .red G => by simp [neg, neg_neg G]

private theorem leftMoves_neg : ∀ G : HForest, leftMoves (neg G) = (rightMoves G).map neg
  | .zero => rfl
  | .add G H => by
    simp [neg, leftMoves, rightMoves, leftMoves_neg G, leftMoves_neg H, List.map_map]
    rfl
  | .green G => by simp [neg, leftMoves, rightMoves, leftMoves_neg G, List.map_map]
  | .blue G => by simp [neg, leftMoves, rightMoves, leftMoves_neg G, List.map_map]
  | .red G => by simp [neg, leftMoves, rightMoves, leftMoves_neg G, List.map_map]

private theorem rightMoves_neg : ∀ G : HForest, rightMoves (neg G) = (leftMoves G).map neg
  | .zero => rfl
  | .add G H => by
    simp [neg, leftMoves, rightMoves, rightMoves_neg G, rightMoves_neg H, List.map_map]
    rfl
  | .green G => by simp [neg, leftMoves, rightMoves, rightMoves_neg G, List.map_map]
  | .blue G => by simp [neg, leftMoves, rightMoves, rightMoves_neg G, List.map_map]
  | .red G => by simp [neg, leftMoves, rightMoves, rightMoves_neg G, List.map_map]

private theorem le_neg_aux :
    ∀ (n : Nat) (G H : HForest),
      edgeCount G + edgeCount H ≤ n → (Le (neg H) (neg G) ↔ Le G H)
  | 0, G, H, hn => by
    rw [le_iff, le_iff]
    constructor <;> intro _
    · refine ⟨fun G' hG' => ?_, fun H' hH' => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hG'; omega
      · have := edgeCount_lt_of_mem_rightMoves hH'; omega
    · refine ⟨fun H' hH' => ?_, fun G' hG' => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hH'; rw [edgeCount_neg] at this; omega
      · have := edgeCount_lt_of_mem_rightMoves hG'; rw [edgeCount_neg] at this; omega
  | n + 1, G, H, hn => by
    rw [le_iff, le_iff, leftMoves_neg, rightMoves_neg]
    simp only [List.mem_map]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun G' hG' hHG' => ?_, fun H' hH' hH'G => ?_⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hG'
        exact hR (neg G') ⟨G', hG', rfl⟩ ((le_neg_aux n H G' (by omega)).mpr hHG')
      · have hlt := edgeCount_lt_of_mem_rightMoves hH'
        exact hL (neg H') ⟨H', hH', rfl⟩ ((le_neg_aux n H' G (by omega)).mpr hH'G)
    · rintro ⟨hL, hR⟩
      refine ⟨fun X ⟨H', hH', hX⟩ hle => ?_, fun Y ⟨G', hG', hY⟩ hle => ?_⟩
      · subst hX
        have hlt := edgeCount_lt_of_mem_rightMoves hH'
        exact hR H' hH' ((le_neg_aux n H' G (by omega)).mp hle)
      · subst hY
        have hlt := edgeCount_lt_of_mem_leftMoves hG'
        exact hL G' hG' ((le_neg_aux n H G' (by omega)).mp hle)

private theorem le_neg_iff (G H : HForest) : Le (neg H) (neg G) ↔ Le G H :=
  le_neg_aux (edgeCount G + edgeCount H) G H (Nat.le_refl _)

private theorem equiv_neg {G H : HForest} (h : Equiv G H) : Equiv (neg G) (neg H) :=
  ⟨(le_neg_iff H G).mpr h.2, (le_neg_iff G H).mpr h.1⟩

private theorem le_add_aux :
    ∀ (n : Nat) (G₁ G₂ H₁ H₂ : HForest),
      edgeCount G₁ + edgeCount G₂ + edgeCount H₁ + edgeCount H₂ ≤ n →
      Le G₁ G₂ → Le H₁ H₂ → Le (.add G₁ H₁) (.add G₂ H₂)
  | 0, G₁, G₂, H₁, H₂, hn, _, _ => by
    rw [le_iff]
    refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
    · have := edgeCount_lt_of_mem_leftMoves hX; simp [edgeCount] at this; omega
    · have := edgeCount_lt_of_mem_rightMoves hY; simp [edgeCount] at this; omega
  | n + 1, G₁, G₂, H₁, H₂, hn, hG, hH => by
    rw [le_iff]
    refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
    · simp only [leftMoves, List.mem_append, List.mem_map] at hX
      rcases hX with ⟨G₁', hG₁', rfl⟩ | ⟨H₁', hH₁', rfl⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hG₁'
        have hnot : ¬ Le G₂ G₁' := ((le_iff G₁ G₂).mp hG).1 G₁' hG₁'
        rcases (not_le_iff G₂ G₁').mp hnot with ⟨G₂', hG₂', hle'⟩ | ⟨G₁'', hG₁'', hle'⟩
        · have hlt2 := edgeCount_lt_of_mem_leftMoves hG₂'
          exact not_le_of_leftMove (mem_left_add_left hG₂')
            (le_add_aux n G₁' G₂' H₁ H₂ (by omega) hle' hH) hle
        · have hlt2 := edgeCount_lt_of_mem_rightMoves hG₁''
          exact not_le_of_rightMove (mem_right_add_left hG₁'')
            (le_add_aux n G₁'' G₂ H₁ H₂ (by omega) hle' hH) hle
      · have hlt := edgeCount_lt_of_mem_leftMoves hH₁'
        have hnot : ¬ Le H₂ H₁' := ((le_iff H₁ H₂).mp hH).1 H₁' hH₁'
        rcases (not_le_iff H₂ H₁').mp hnot with ⟨H₂', hH₂', hle'⟩ | ⟨H₁'', hH₁'', hle'⟩
        · have hlt2 := edgeCount_lt_of_mem_leftMoves hH₂'
          exact not_le_of_leftMove (mem_left_add_right hH₂')
            (le_add_aux n G₁ G₂ H₁' H₂' (by omega) hG hle') hle
        · have hlt2 := edgeCount_lt_of_mem_rightMoves hH₁''
          exact not_le_of_rightMove (mem_right_add_right hH₁'')
            (le_add_aux n G₁ G₂ H₁'' H₂ (by omega) hG hle') hle
    · simp only [rightMoves, List.mem_append, List.mem_map] at hY
      rcases hY with ⟨G₂', hG₂', rfl⟩ | ⟨H₂', hH₂', rfl⟩
      · have hlt := edgeCount_lt_of_mem_rightMoves hG₂'
        have hnot : ¬ Le G₂' G₁ := ((le_iff G₁ G₂).mp hG).2 G₂' hG₂'
        rcases (not_le_iff G₂' G₁).mp hnot with ⟨G₂'', hG₂'', hle'⟩ | ⟨G₁', hG₁', hle'⟩
        · have hlt2 := edgeCount_lt_of_mem_leftMoves hG₂''
          exact not_le_of_leftMove (mem_left_add_left hG₂'')
            (le_add_aux n G₁ G₂'' H₁ H₂ (by omega) hle' hH) hle
        · have hlt2 := edgeCount_lt_of_mem_rightMoves hG₁'
          exact not_le_of_rightMove (mem_right_add_left hG₁')
            (le_add_aux n G₁' G₂' H₁ H₂ (by omega) hle' hH) hle
      · have hlt := edgeCount_lt_of_mem_rightMoves hH₂'
        have hnot : ¬ Le H₂' H₁ := ((le_iff H₁ H₂).mp hH).2 H₂' hH₂'
        rcases (not_le_iff H₂' H₁).mp hnot with ⟨H₂'', hH₂'', hle'⟩ | ⟨H₁', hH₁', hle'⟩
        · have hlt2 := edgeCount_lt_of_mem_leftMoves hH₂''
          exact not_le_of_leftMove (mem_left_add_right hH₂'')
            (le_add_aux n G₁ G₂ H₁ H₂'' (by omega) hG hle') hle
        · have hlt2 := edgeCount_lt_of_mem_rightMoves hH₁'
          exact not_le_of_rightMove (mem_right_add_right hH₁')
            (le_add_aux n G₁ G₂ H₁' H₂' (by omega) hG hle') hle

private theorem le_add {G₁ G₂ H₁ H₂ : HForest} (h1 : Le G₁ G₂) (h2 : Le H₁ H₂) :
    Le (.add G₁ H₁) (.add G₂ H₂) :=
  le_add_aux (edgeCount G₁ + edgeCount G₂ + edgeCount H₁ + edgeCount H₂) G₁ G₂ H₁ H₂
    (Nat.le_refl _) h1 h2

private theorem equiv_add {G₁ G₂ H₁ H₂ : HForest} (h1 : Equiv G₁ G₂) (h2 : Equiv H₁ H₂) :
    Equiv (.add G₁ H₁) (.add G₂ H₂) :=
  ⟨le_add h1.1 h2.1, le_add h1.2 h2.2⟩

private theorem equiv_add_zero_aux :
    ∀ (n : Nat) (G : HForest), edgeCount G ≤ n → Equiv (.add G .zero) G
  | 0, G, hn => by
    constructor <;> rw [le_iff]
    · refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hX; simp [edgeCount] at this; omega
      · have := edgeCount_lt_of_mem_rightMoves hY; omega
    · refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hX; omega
      · have := edgeCount_lt_of_mem_rightMoves hY; simp [edgeCount] at this; omega
  | n + 1, G, hn => by
    constructor
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp only [leftMoves, List.mem_append, List.mem_map, List.not_mem_nil, false_and,
          exists_false, or_false] at hX
        rcases hX with ⟨G', hG', rfl⟩
        have hlt := edgeCount_lt_of_mem_leftMoves hG'
        exact not_le_of_leftMove hG' (le_trans hle (equiv_add_zero_aux n G' (by omega)).1) (le_refl G)
      · have hlt := edgeCount_lt_of_mem_rightMoves hY
        exact not_le_of_rightMove (mem_right_add_left hY)
          (le_trans (equiv_add_zero_aux n Y (by omega)).1 hle) (le_refl (.add G .zero))
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hX
        exact not_le_of_leftMove (mem_left_add_left hX)
          (le_trans hle (equiv_add_zero_aux n X (by omega)).2) (le_refl (.add G .zero))
      · simp only [rightMoves, List.mem_append, List.mem_map, List.not_mem_nil, false_and,
          exists_false, or_false] at hY
        rcases hY with ⟨G', hG', rfl⟩
        have hlt := edgeCount_lt_of_mem_rightMoves hG'
        exact not_le_of_rightMove hG' (le_trans (equiv_add_zero_aux n G' (by omega)).2 hle) (le_refl G)

private theorem equiv_add_zero (G : HForest) : Equiv (.add G .zero) G :=
  equiv_add_zero_aux (edgeCount G) G (Nat.le_refl _)

private theorem equiv_add_comm_aux :
    ∀ (n : Nat) (G H : HForest), edgeCount G + edgeCount H ≤ n → Le (.add G H) (.add H G)
  | 0, G, H, hn => by
    rw [le_iff]
    refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
    · have := edgeCount_lt_of_mem_leftMoves hX; simp [edgeCount] at this; omega
    · have := edgeCount_lt_of_mem_rightMoves hY; simp [edgeCount] at this; omega
  | n + 1, G, H, hn => by
    rw [le_iff]
    refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
    · simp only [leftMoves, List.mem_append, List.mem_map] at hX
      rcases hX with ⟨G', hG', rfl⟩ | ⟨H', hH', rfl⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hG'
        exact not_le_of_leftMove (mem_left_add_right hG')
          (equiv_add_comm_aux n G' H (by omega)) hle
      · have hlt := edgeCount_lt_of_mem_leftMoves hH'
        exact not_le_of_leftMove (mem_left_add_left hH')
          (equiv_add_comm_aux n G H' (by omega)) hle
    · simp only [rightMoves, List.mem_append, List.mem_map] at hY
      rcases hY with ⟨H', hH', rfl⟩ | ⟨G', hG', rfl⟩
      · have hlt := edgeCount_lt_of_mem_rightMoves hH'
        exact not_le_of_rightMove (mem_right_add_right hH')
          (equiv_add_comm_aux n G H' (by omega)) hle
      · have hlt := edgeCount_lt_of_mem_rightMoves hG'
        exact not_le_of_rightMove (mem_right_add_left hG')
          (equiv_add_comm_aux n G' H (by omega)) hle

private theorem equiv_add_comm (G H : HForest) : Equiv (.add G H) (.add H G) :=
  ⟨equiv_add_comm_aux (edgeCount G + edgeCount H) G H (Nat.le_refl _),
   equiv_add_comm_aux (edgeCount H + edgeCount G) H G (Nat.le_refl _)⟩

private theorem equiv_zero_add (G : HForest) : Equiv (.add .zero G) G :=
  equiv_trans (equiv_add_comm .zero G) (equiv_add_zero G)

private theorem equiv_add_assoc_aux :
    ∀ (n : Nat) (F G H : HForest),
      edgeCount F + edgeCount G + edgeCount H ≤ n →
      Equiv (.add (.add F G) H) (.add F (.add G H))
  | 0, F, G, H, hn => by
    constructor <;> rw [le_iff]
    · refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hX; simp [edgeCount] at this; omega
      · have := edgeCount_lt_of_mem_rightMoves hY; simp [edgeCount] at this; omega
    · refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hX; simp [edgeCount] at this; omega
      · have := edgeCount_lt_of_mem_rightMoves hY; simp [edgeCount] at this; omega
  | n + 1, F, G, H, hn => by
    constructor
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp only [leftMoves, List.mem_append, List.mem_map] at hX
        rcases hX with ⟨FG', hFG', rfl⟩ | ⟨H', hH', rfl⟩
        · rcases hFG' with ⟨F', hF', rfl⟩ | ⟨G', hG', rfl⟩
          · have hlt := edgeCount_lt_of_mem_leftMoves hF'
            exact not_le_of_leftMove (mem_left_add_left hF')
              (equiv_add_assoc_aux n F' G H (by omega)).1 hle
          · have hlt := edgeCount_lt_of_mem_leftMoves hG'
            exact not_le_of_leftMove (mem_left_add_right (mem_left_add_left hG'))
              (equiv_add_assoc_aux n F G' H (by omega)).1 hle
        · have hlt := edgeCount_lt_of_mem_leftMoves hH'
          exact not_le_of_leftMove (mem_left_add_right (mem_left_add_right hH'))
            (equiv_add_assoc_aux n F G H' (by omega)).1 hle
      · simp only [rightMoves, List.mem_append, List.mem_map] at hY
        rcases hY with ⟨F', hF', rfl⟩ | ⟨GH', hGH', rfl⟩
        · have hlt := edgeCount_lt_of_mem_rightMoves hF'
          exact not_le_of_rightMove (mem_right_add_left (mem_right_add_left hF'))
            (equiv_add_assoc_aux n F' G H (by omega)).1 hle
        · rcases hGH' with ⟨G', hG', rfl⟩ | ⟨H', hH', rfl⟩
          · have hlt := edgeCount_lt_of_mem_rightMoves hG'
            exact not_le_of_rightMove (mem_right_add_left (mem_right_add_right hG'))
              (equiv_add_assoc_aux n F G' H (by omega)).1 hle
          · have hlt := edgeCount_lt_of_mem_rightMoves hH'
            exact not_le_of_rightMove (mem_right_add_right hH')
              (equiv_add_assoc_aux n F G H' (by omega)).1 hle
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp only [leftMoves, List.mem_append, List.mem_map] at hX
        rcases hX with ⟨F', hF', rfl⟩ | ⟨GH', hGH', rfl⟩
        · have hlt := edgeCount_lt_of_mem_leftMoves hF'
          exact not_le_of_leftMove (mem_left_add_left (mem_left_add_left hF'))
            (equiv_add_assoc_aux n F' G H (by omega)).2 hle
        · rcases hGH' with ⟨G', hG', rfl⟩ | ⟨H', hH', rfl⟩
          · have hlt := edgeCount_lt_of_mem_leftMoves hG'
            exact not_le_of_leftMove (mem_left_add_left (mem_left_add_right hG'))
              (equiv_add_assoc_aux n F G' H (by omega)).2 hle
          · have hlt := edgeCount_lt_of_mem_leftMoves hH'
            exact not_le_of_leftMove (mem_left_add_right hH')
              (equiv_add_assoc_aux n F G H' (by omega)).2 hle
      · simp only [rightMoves, List.mem_append, List.mem_map] at hY
        rcases hY with ⟨FG', hFG', rfl⟩ | ⟨H', hH', rfl⟩
        · rcases hFG' with ⟨F', hF', rfl⟩ | ⟨G', hG', rfl⟩
          · have hlt := edgeCount_lt_of_mem_rightMoves hF'
            exact not_le_of_rightMove (mem_right_add_left hF')
              (equiv_add_assoc_aux n F' G H (by omega)).2 hle
          · have hlt := edgeCount_lt_of_mem_rightMoves hG'
            exact not_le_of_rightMove (mem_right_add_right (mem_right_add_left hG'))
              (equiv_add_assoc_aux n F G' H (by omega)).2 hle
        · have hlt := edgeCount_lt_of_mem_rightMoves hH'
          exact not_le_of_rightMove (mem_right_add_right (mem_right_add_right hH'))
            (equiv_add_assoc_aux n F G H' (by omega)).2 hle

private theorem equiv_add_assoc (F G H : HForest) :
    Equiv (.add (.add F G) H) (.add F (.add G H)) :=
  equiv_add_assoc_aux (edgeCount F + edgeCount G + edgeCount H) F G H (Nat.le_refl _)

private theorem equiv_add_neg_aux :
    ∀ (n : Nat) (G : HForest), edgeCount G ≤ n → Equiv (.add G (neg G)) .zero
  | 0, G, hn => by
    constructor <;> rw [le_iff]
    · refine ⟨fun X hX => ?_, fun Y hY => by simp [rightMoves] at hY⟩
      have := edgeCount_lt_of_mem_leftMoves hX; simp [edgeCount, edgeCount_neg] at this; omega
    · refine ⟨fun X hX => by simp [leftMoves] at hX, fun Y hY => ?_⟩
      have := edgeCount_lt_of_mem_rightMoves hY; simp [edgeCount, edgeCount_neg] at this; omega
  | n + 1, G, hn => by
    constructor
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY => by simp [rightMoves] at hY⟩
      simp only [leftMoves, List.mem_append, List.mem_map, leftMoves_neg] at hX
      rcases hX with ⟨G', hG', rfl⟩ | ⟨_, ⟨G', hG', rfl⟩, rfl⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hG'
        have hmem : HForest.add G' (neg G') ∈ rightMoves (.add G' (neg G)) :=
          mem_right_add_right (by rw [rightMoves_neg]; exact List.mem_map_of_mem hG')
        exact not_le_of_rightMove hmem (equiv_add_neg_aux n G' (by omega)).1 hle
      · have hlt := edgeCount_lt_of_mem_rightMoves hG'
        exact not_le_of_rightMove (mem_right_add_left hG')
          (equiv_add_neg_aux n G' (by omega)).1 hle
    · rw [le_iff]
      refine ⟨fun X hX => by simp [leftMoves] at hX, fun Y hY hle => ?_⟩
      simp only [rightMoves, List.mem_append, List.mem_map, rightMoves_neg] at hY
      rcases hY with ⟨G', hG', rfl⟩ | ⟨_, ⟨G', hG', rfl⟩, rfl⟩
      · have hlt := edgeCount_lt_of_mem_rightMoves hG'
        have hmem : HForest.add G' (neg G') ∈ leftMoves (.add G' (neg G)) :=
          mem_left_add_right (by rw [leftMoves_neg]; exact List.mem_map_of_mem hG')
        exact not_le_of_leftMove hmem (equiv_add_neg_aux n G' (by omega)).2 hle
      · have hlt := edgeCount_lt_of_mem_leftMoves hG'
        exact not_le_of_leftMove (mem_left_add_left hG')
          (equiv_add_neg_aux n G' (by omega)).2 hle

private theorem equiv_add_neg (G : HForest) : Equiv (.add G (neg G)) .zero :=
  equiv_add_neg_aux (edgeCount G) G (Nat.le_refl _)

/-! ### Section 2: Part 1 (Colon Principle) & Part 2 (Green-Splitting / Flower Theorem) -/

private theorem not_le_green_zero (G : HForest) : ¬ Le (.green G) .zero :=
  not_le_of_leftMove (by simp [leftMoves]) (le_refl .zero)

private theorem not_le_zero_green (G : HForest) : ¬ Le .zero (.green G) :=
  not_le_of_rightMove (by simp [rightMoves]) (le_refl .zero)

private theorem not_le_blue_zero (G : HForest) : ¬ Le (.blue G) .zero :=
  not_le_of_leftMove (by simp [leftMoves]) (le_refl .zero)

private theorem le_zero_blue (G : HForest) : Le .zero (.blue G) := by
  rw [le_iff]
  refine ⟨fun X hX => by simp [leftMoves] at hX, fun Y hY => ?_⟩
  simp only [rightMoves, List.mem_map] at hY
  rcases hY with ⟨G', _, rfl⟩
  exact not_le_blue_zero G'

private theorem le_green_iff_aux :
    ∀ (n : Nat) (G H : HForest),
      edgeCount G + edgeCount H ≤ n → (Le (.green G) (.green H) ↔ Le G H)
  | 0, G, H, hn => by
    constructor <;> intro _ <;> rw [le_iff]
    · refine ⟨fun G' hG' => ?_, fun H' hH' => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hG'; omega
      · have := edgeCount_lt_of_mem_rightMoves hH'; omega
    · refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
      · simp only [leftMoves, List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | ⟨G', hG', rfl⟩
        · exact not_le_green_zero H
        · have := edgeCount_lt_of_mem_leftMoves hG'; omega
      · simp only [rightMoves, List.mem_cons, List.mem_map] at hY
        rcases hY with rfl | ⟨H', hH', rfl⟩
        · exact not_le_zero_green G
        · have := edgeCount_lt_of_mem_rightMoves hH'; omega
  | n + 1, G, H, hn => by
    rw [le_iff (.green G), le_iff G H]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun G' hG' hle => ?_, fun H' hH' hle => ?_⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hG'
        exact hL _ (mem_left_green hG') ((le_green_iff_aux n H G' (by omega)).mpr hle)
      · have hlt := edgeCount_lt_of_mem_rightMoves hH'
        exact hR _ (mem_right_green hH') ((le_green_iff_aux n H' G (by omega)).mpr hle)
    · rintro ⟨hL, hR⟩
      refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
      · simp only [leftMoves, List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | ⟨G', hG', rfl⟩
        · exact not_le_green_zero H
        · have hlt := edgeCount_lt_of_mem_leftMoves hG'
          intro hle
          exact hL G' hG' ((le_green_iff_aux n H G' (by omega)).mp hle)
      · simp only [rightMoves, List.mem_cons, List.mem_map] at hY
        rcases hY with rfl | ⟨H', hH', rfl⟩
        · exact not_le_zero_green G
        · have hlt := edgeCount_lt_of_mem_rightMoves hH'
          intro hle
          exact hR H' hH' ((le_green_iff_aux n H' G (by omega)).mp hle)

private theorem le_green_iff (G H : HForest) : Le (.green G) (.green H) ↔ Le G H :=
  le_green_iff_aux (edgeCount G + edgeCount H) G H (Nat.le_refl _)

private theorem le_blue_iff_aux :
    ∀ (n : Nat) (G H : HForest),
      edgeCount G + edgeCount H ≤ n → (Le (.blue G) (.blue H) ↔ Le G H)
  | 0, G, H, hn => by
    constructor <;> intro _ <;> rw [le_iff]
    · refine ⟨fun G' hG' => ?_, fun H' hH' => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hG'; omega
      · have := edgeCount_lt_of_mem_rightMoves hH'; omega
    · refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
      · simp only [leftMoves, List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | ⟨G', hG', rfl⟩
        · exact not_le_blue_zero H
        · have := edgeCount_lt_of_mem_leftMoves hG'; omega
      · simp only [rightMoves, List.mem_map] at hY
        rcases hY with ⟨H', hH', rfl⟩
        have := edgeCount_lt_of_mem_rightMoves hH'; omega
  | n + 1, G, H, hn => by
    rw [le_iff (.blue G), le_iff G H]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun G' hG' hle => ?_, fun H' hH' hle => ?_⟩
      · have hlt := edgeCount_lt_of_mem_leftMoves hG'
        exact hL _ (mem_left_blue hG') ((le_blue_iff_aux n H G' (by omega)).mpr hle)
      · have hlt := edgeCount_lt_of_mem_rightMoves hH'
        exact hR _ (mem_right_blue hH') ((le_blue_iff_aux n H' G (by omega)).mpr hle)
    · rintro ⟨hL, hR⟩
      refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
      · simp only [leftMoves, List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | ⟨G', hG', rfl⟩
        · exact not_le_blue_zero H
        · have hlt := edgeCount_lt_of_mem_leftMoves hG'
          intro hle
          exact hL G' hG' ((le_blue_iff_aux n H G' (by omega)).mp hle)
      · simp only [rightMoves, List.mem_map] at hY
        rcases hY with ⟨H', hH', rfl⟩
        have hlt := edgeCount_lt_of_mem_rightMoves hH'
        intro hle
        exact hR H' hH' ((le_blue_iff_aux n H' G (by omega)).mp hle)

private theorem le_blue_iff (G H : HForest) : Le (.blue G) (.blue H) ↔ Le G H :=
  le_blue_iff_aux (edgeCount G + edgeCount H) G H (Nat.le_refl _)

private theorem le_red_iff (G H : HForest) : Le (.red G) (.red H) ↔ Le G H := by
  have h1 : Le (neg (.red H)) (neg (.red G)) ↔ Le (.red G) (.red H) := le_neg_iff (.red G) (.red H)
  rw [← h1]
  change Le (.blue (neg H)) (.blue (neg G)) ↔ Le G H
  rw [le_blue_iff, le_neg_iff]

private theorem part1_colon (G H : HForest) (h : Le G H) :
    Le (.green G) (.green H) ∧ Le (.blue G) (.blue H) ∧ Le (.red G) (.red H) :=
  ⟨(le_green_iff G H).mpr h, (le_blue_iff G H).mpr h, (le_red_iff G H).mpr h⟩

private theorem equiv_green {G H : HForest} (h : Equiv G H) : Equiv (.green G) (.green H) :=
  ⟨(le_green_iff G H).mpr h.1, (le_green_iff H G).mpr h.2⟩

private theorem equiv_blue {G H : HForest} (h : Equiv G H) : Equiv (.blue G) (.blue H) :=
  ⟨(le_blue_iff G H).mpr h.1, (le_blue_iff H G).mpr h.2⟩

private theorem equiv_red {G H : HForest} (h : Equiv G H) : Equiv (.red G) (.red H) :=
  ⟨(le_red_iff G H).mpr h.1, (le_red_iff H G).mpr h.2⟩

private theorem equiv_blue_add_green_aux :
    ∀ (n : Nat) (G H : HForest),
      edgeCount G + edgeCount H ≤ n →
      Equiv (.blue (.add (.green G) H)) (.add (.blue H) (.green G))
  | 0, G, H, hn => by
    constructor
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp only [leftMoves, List.mem_cons, List.mem_map, List.mem_append] at hX
        rcases hX with rfl | ⟨Z, hZ, rfl⟩
        · have hmem : HForest.add (.blue H) .zero ∈ leftMoves (.add (.blue H) (.green G)) :=
            mem_left_add_right (by simp [leftMoves])
          exact not_le_of_leftMove hmem
            (le_trans (le_zero_blue H) (equiv_add_zero (.blue H)).2) hle
        · rcases hZ with ⟨G1, hG1, rfl⟩ | ⟨H', hH', rfl⟩
          · rcases hG1 with rfl | ⟨G', hG', rfl⟩
            · have hmem : HForest.add (.blue H) .zero ∈ leftMoves (.add (.blue H) (.green G)) :=
                mem_left_add_right (by simp [leftMoves])
              exact not_le_of_leftMove hmem
                (le_trans (equiv_blue (equiv_zero_add H)).1 (equiv_add_zero (.blue H)).2) hle
            · have := edgeCount_lt_of_mem_leftMoves hG'; omega
          · have := edgeCount_lt_of_mem_leftMoves hH'; omega
      · simp only [rightMoves, List.mem_append, List.mem_map, List.mem_cons] at hY
        rcases hY with ⟨B', ⟨H', hH', rfl⟩, rfl⟩ | ⟨G1, hG1, rfl⟩
        · have := edgeCount_lt_of_mem_rightMoves hH'; omega
        · rcases hG1 with rfl | ⟨G', hG', rfl⟩
          · have hmem : HForest.blue (.add .zero H) ∈ rightMoves (.blue (.add (.green G) H)) :=
              mem_right_blue (mem_right_add_left (by simp [rightMoves]))
            exact not_le_of_rightMove hmem
              (le_trans (equiv_blue (equiv_zero_add H)).1 (equiv_add_zero (.blue H)).2) hle
          · have := edgeCount_lt_of_mem_rightMoves hG'; omega
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp only [leftMoves, List.mem_append, List.mem_map, List.mem_cons] at hX
        rcases hX with ⟨B', hB', rfl⟩ | ⟨G1, hG1, rfl⟩
        · rcases hB' with rfl | ⟨H', hH', rfl⟩
          · have hmem : HForest.add .zero .zero ∈ rightMoves (.add .zero (.green G)) :=
              mem_right_add_right (by simp [rightMoves])
            have h1 : Le (.add .zero .zero) (.blue (.add (.green G) H)) :=
              le_trans (equiv_add_zero .zero).1 (le_zero_blue _)
            exact not_le_of_rightMove hmem h1 hle
          · have := edgeCount_lt_of_mem_leftMoves hH'; omega
        · rcases hG1 with rfl | ⟨G', hG', rfl⟩
          · have hmem : HForest.blue (.add .zero H) ∈ leftMoves (.blue (.add (.green G) H)) :=
              mem_left_blue (mem_left_add_left (by simp [leftMoves]))
            exact not_le_of_leftMove hmem
              (le_trans (equiv_add_zero (.blue H)).1 (equiv_blue (equiv_zero_add H)).2) hle
          · have := edgeCount_lt_of_mem_leftMoves hG'; omega
      · simp only [rightMoves, List.mem_map, List.mem_append, List.mem_cons] at hY
        rcases hY with ⟨Z, hZ, rfl⟩
        rcases hZ with ⟨G1, hG1, rfl⟩ | ⟨H', hH', rfl⟩
        · rcases hG1 with rfl | ⟨G', hG', rfl⟩
          · have hmem : HForest.add (.blue H) .zero ∈ rightMoves (.add (.blue H) (.green G)) :=
              mem_right_add_right (by simp [rightMoves])
            exact not_le_of_rightMove hmem
              (le_trans (equiv_add_zero (.blue H)).1 (equiv_blue (equiv_zero_add H)).2) hle
          · have := edgeCount_lt_of_mem_rightMoves hG'; omega
        · have := edgeCount_lt_of_mem_rightMoves hH'; omega
  | n + 1, G, H, hn => by
    constructor
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp only [leftMoves, List.mem_cons, List.mem_map, List.mem_append] at hX
        rcases hX with rfl | ⟨Z, hZ, rfl⟩
        · have hmem : HForest.add (.blue H) .zero ∈ leftMoves (.add (.blue H) (.green G)) :=
            mem_left_add_right (by simp [leftMoves])
          exact not_le_of_leftMove hmem
            (le_trans (le_zero_blue H) (equiv_add_zero (.blue H)).2) hle
        · rcases hZ with ⟨G1, hG1, rfl⟩ | ⟨H', hH', rfl⟩
          · rcases hG1 with rfl | ⟨G', hG', rfl⟩
            · have hmem : HForest.add (.blue H) .zero ∈ leftMoves (.add (.blue H) (.green G)) :=
                mem_left_add_right (by simp [leftMoves])
              exact not_le_of_leftMove hmem
                (le_trans (equiv_blue (equiv_zero_add H)).1 (equiv_add_zero (.blue H)).2) hle
            · have hlt := edgeCount_lt_of_mem_leftMoves hG'
              exact not_le_of_leftMove (mem_left_add_right (mem_left_green hG'))
                (equiv_blue_add_green_aux n G' H (by omega)).1 hle
          · have hlt := edgeCount_lt_of_mem_leftMoves hH'
            exact not_le_of_leftMove (mem_left_add_left (mem_left_blue hH'))
              (equiv_blue_add_green_aux n G H' (by omega)).1 hle
      · simp only [rightMoves, List.mem_append, List.mem_map, List.mem_cons] at hY
        rcases hY with ⟨B', ⟨H', hH', rfl⟩, rfl⟩ | ⟨G1, hG1, rfl⟩
        · have hlt := edgeCount_lt_of_mem_rightMoves hH'
          exact not_le_of_rightMove (mem_right_blue (mem_right_add_right hH'))
            (equiv_blue_add_green_aux n G H' (by omega)).1 hle
        · rcases hG1 with rfl | ⟨G', hG', rfl⟩
          · have hmem : HForest.blue (.add .zero H) ∈ rightMoves (.blue (.add (.green G) H)) :=
              mem_right_blue (mem_right_add_left (by simp [rightMoves]))
            exact not_le_of_rightMove hmem
              (le_trans (equiv_blue (equiv_zero_add H)).1 (equiv_add_zero (.blue H)).2) hle
          · have hlt := edgeCount_lt_of_mem_rightMoves hG'
            exact not_le_of_rightMove (mem_right_blue (mem_right_add_left (mem_right_green hG')))
              (equiv_blue_add_green_aux n G' H (by omega)).1 hle
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp only [leftMoves, List.mem_append, List.mem_map, List.mem_cons] at hX
        rcases hX with ⟨B', hB', rfl⟩ | ⟨G1, hG1, rfl⟩
        · rcases hB' with rfl | ⟨H', hH', rfl⟩
          · have hmem : HForest.add .zero .zero ∈ rightMoves (.add .zero (.green G)) :=
              mem_right_add_right (by simp [rightMoves])
            have h1 : Le (.add .zero .zero) (.blue (.add (.green G) H)) :=
              le_trans (equiv_add_zero .zero).1 (le_zero_blue _)
            exact not_le_of_rightMove hmem h1 hle
          · have hlt := edgeCount_lt_of_mem_leftMoves hH'
            exact not_le_of_leftMove (mem_left_blue (mem_left_add_right hH'))
              (equiv_blue_add_green_aux n G H' (by omega)).2 hle
        · rcases hG1 with rfl | ⟨G', hG', rfl⟩
          · have hmem : HForest.blue (.add .zero H) ∈ leftMoves (.blue (.add (.green G) H)) :=
              mem_left_blue (mem_left_add_left (by simp [leftMoves]))
            exact not_le_of_leftMove hmem
              (le_trans (equiv_add_zero (.blue H)).1 (equiv_blue (equiv_zero_add H)).2) hle
          · have hlt := edgeCount_lt_of_mem_leftMoves hG'
            exact not_le_of_leftMove (mem_left_blue (mem_left_add_left (mem_left_green hG')))
              (equiv_blue_add_green_aux n G' H (by omega)).2 hle
      · simp only [rightMoves, List.mem_map, List.mem_append, List.mem_cons] at hY
        rcases hY with ⟨Z, hZ, rfl⟩
        rcases hZ with ⟨G1, hG1, rfl⟩ | ⟨H', hH', rfl⟩
        · rcases hG1 with rfl | ⟨G', hG', rfl⟩
          · have hmem : HForest.add (.blue H) .zero ∈ rightMoves (.add (.blue H) (.green G)) :=
              mem_right_add_right (by simp [rightMoves])
            exact not_le_of_rightMove hmem
              (le_trans (equiv_add_zero (.blue H)).1 (equiv_blue (equiv_zero_add H)).2) hle
          · have hlt := edgeCount_lt_of_mem_rightMoves hG'
            exact not_le_of_rightMove (mem_right_add_right (mem_right_green hG'))
              (equiv_blue_add_green_aux n G' H (by omega)).2 hle
        · have hlt := edgeCount_lt_of_mem_rightMoves hH'
          exact not_le_of_rightMove (mem_right_add_left (mem_right_blue hH'))
            (equiv_blue_add_green_aux n G H' (by omega)).2 hle

private theorem equiv_blue_add_green (G H : HForest) :
    Equiv (.blue (.add (.green G) H)) (.add (.blue H) (.green G)) :=
  equiv_blue_add_green_aux (edgeCount G + edgeCount H) G H (Nat.le_refl _)

private theorem equiv_red_add_green (G H : HForest) :
    Equiv (.red (.add (.green G) H)) (.add (.red H) (.green G)) := by
  have h := equiv_neg (equiv_blue_add_green (neg G) (neg H))
  simpa [neg, neg_neg] using h

private theorem part2_flower (G H : HForest) :
    Equiv (.blue (.add (.green G) H)) (.add (.blue H) (.green G)) ∧
    Equiv (.red (.add (.green G) H)) (.add (.red H) (.green G)) :=
  ⟨equiv_blue_add_green G H, equiv_red_add_green G H⟩

/-! ### Section 3: Part 3 (Two-Layer Normal Form Reduction) -/

private theorem isTwoLayer_of_isRedBlue : ∀ {R : HForest}, IsRedBlue R → IsTwoLayer R
  | .zero, _ => trivial
  | .add _ _, ⟨hG, hH⟩ => ⟨isTwoLayer_of_isRedBlue hG, isTwoLayer_of_isRedBlue hH⟩
  | .green _, h => False.elim h
  | .blue _, h => h
  | .red _, h => h

private theorem isTwoLayer_of_isGreenBase : ∀ {T : HForest}, IsGreenBaseTwoLayer T → IsTwoLayer T
  | .zero, _ => trivial
  | .add _ _, ⟨hG, hH⟩ => ⟨isTwoLayer_of_isGreenBase hG, isTwoLayer_of_isGreenBase hH⟩
  | .green _, h => h
  | .blue _, h => False.elim h
  | .red _, h => False.elim h

private theorem equiv_blue_add_greenBase :
    ∀ {T : HForest}, IsGreenBaseTwoLayer T → ∀ R : HForest,
      Equiv (.blue (.add R T)) (.add (.blue R) T)
  | .zero, _, R =>
    equiv_trans (equiv_blue (equiv_add_zero R)) (equiv_symm (equiv_add_zero (.blue R)))
  | .green G, _, R =>
    equiv_trans (equiv_blue (equiv_add_comm R (.green G))) (equiv_blue_add_green G R)
  | .add T₁ T₂, ⟨h1, h2⟩, R => by
    have e1 := equiv_blue (equiv_symm (equiv_add_assoc R T₁ T₂))
    have e2 := equiv_blue_add_greenBase h2 (.add R T₁)
    have e3 := equiv_add (equiv_blue_add_greenBase h1 R) (equiv_refl T₂)
    have e4 := equiv_add_assoc (.blue R) T₁ T₂
    exact equiv_trans e1 (equiv_trans e2 (equiv_trans e3 e4))
  | .blue _, h, _ => False.elim h
  | .red _, h, _ => False.elim h

private theorem equiv_red_add_greenBase :
    ∀ {T : HForest}, IsGreenBaseTwoLayer T → ∀ R : HForest,
      Equiv (.red (.add R T)) (.add (.red R) T)
  | .zero, _, R =>
    equiv_trans (equiv_red (equiv_add_zero R)) (equiv_symm (equiv_add_zero (.red R)))
  | .green G, _, R =>
    equiv_trans (equiv_red (equiv_add_comm R (.green G))) (equiv_red_add_green G R)
  | .add T₁ T₂, ⟨h1, h2⟩, R => by
    have e1 := equiv_red (equiv_symm (equiv_add_assoc R T₁ T₂))
    have e2 := equiv_red_add_greenBase h2 (.add R T₁)
    have e3 := equiv_add (equiv_red_add_greenBase h1 R) (equiv_refl T₂)
    have e4 := equiv_add_assoc (.red R) T₁ T₂
    exact equiv_trans e1 (equiv_trans e2 (equiv_trans e3 e4))
  | .blue _, h, _ => False.elim h
  | .red _, h, _ => False.elim h

private theorem part3_two_layer :
    ∀ F : HForest, ∃ R T : HForest, IsRedBlue R ∧ IsGreenBaseTwoLayer T ∧ Equiv F (.add R T)
  | .zero => ⟨.zero, .zero, trivial, trivial, equiv_symm (equiv_add_zero .zero)⟩
  | .add F₁ F₂ => by
    rcases part3_two_layer F₁ with ⟨R₁, T₁, hR₁, hT₁, e₁⟩
    rcases part3_two_layer F₂ with ⟨R₂, T₂, hR₂, hT₂, e₂⟩
    refine ⟨.add R₁ R₂, .add T₁ T₂, ⟨hR₁, hR₂⟩, ⟨hT₁, hT₂⟩, ?_⟩
    have h1 := equiv_add e₁ e₂
    have h2 : Equiv (.add (.add R₁ T₁) (.add R₂ T₂)) (.add (.add R₁ R₂) (.add T₁ T₂)) := by
      have a1 := equiv_add_assoc R₁ T₁ (.add R₂ T₂)
      have a2 := equiv_add (equiv_refl R₁) (equiv_symm (equiv_add_assoc T₁ R₂ T₂))
      have a3 := equiv_add (equiv_refl R₁) (equiv_add (equiv_add_comm T₁ R₂) (equiv_refl T₂))
      have a4 := equiv_add (equiv_refl R₁) (equiv_add_assoc R₂ T₁ T₂)
      have a5 := equiv_symm (equiv_add_assoc R₁ R₂ (.add T₁ T₂))
      exact equiv_trans a1 (equiv_trans a2 (equiv_trans a3 (equiv_trans a4 a5)))
    exact equiv_trans h1 h2
  | .green F => by
    rcases part3_two_layer F with ⟨R, T, hR, hT, e⟩
    refine ⟨.zero, .green (.add R T), trivial,
      ⟨isTwoLayer_of_isRedBlue hR, isTwoLayer_of_isGreenBase hT⟩, ?_⟩
    exact equiv_trans (equiv_green e) (equiv_symm (equiv_zero_add _))
  | .blue F => by
    rcases part3_two_layer F with ⟨R, T, hR, hT, e⟩
    exact ⟨.blue R, T, hR, hT, equiv_trans (equiv_blue e) (equiv_blue_add_greenBase hT R)⟩
  | .red F => by
    rcases part3_two_layer F with ⟨R, T, hR, hT, e⟩
    exact ⟨.red R, T, hR, hT, equiv_trans (equiv_red e) (equiv_red_add_greenBase hT R)⟩

/-! ### Section 4a: Exact Evaluation of Pure Green Forests (`nimVal`) -/

private theorem neg_of_isPureGreen : ∀ {G : HForest}, IsPureGreen G → neg G = G
  | .zero, _ => rfl
  | .add G H, ⟨h1, h2⟩ => by simp [neg, neg_of_isPureGreen (G := G) h1, neg_of_isPureGreen (G := H) h2]
  | .green G, h => by simp [neg, neg_of_isPureGreen (G := G) h]
  | .blue _, h => False.elim h
  | .red _, h => False.elim h

private theorem equiv_add_self_of_isPureGreen {G : HForest} (h : IsPureGreen G) :
    Equiv (.add G G) .zero := by
  have h1 := equiv_add_neg G
  rw [neg_of_isPureGreen h] at h1
  exact h1

private theorem mem_leftMoves_greenStalk_iff :
    ∀ (n : Nat) (X : HForest), X ∈ leftMoves (greenStalk n) ↔ ∃ k < n, X = greenStalk k
  | 0, X => by simp [greenStalk, leftMoves]
  | n + 1, X => by
    simp only [greenStalk, leftMoves, List.mem_cons, List.mem_map, mem_leftMoves_greenStalk_iff n]
    constructor
    · rintro (rfl | ⟨Y, ⟨k, hk, rfl⟩, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ n, rfl⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => left; rfl
      | succ k' =>
        right
        exact ⟨greenStalk k', ⟨k', Nat.lt_of_succ_lt_succ hk, rfl⟩, rfl⟩

private theorem rightMoves_greenStalk_eq :
    ∀ n : Nat, rightMoves (greenStalk n) = leftMoves (greenStalk n)
  | 0 => rfl
  | n + 1 => by simp [greenStalk, rightMoves, leftMoves, rightMoves_greenStalk_eq n]

private theorem mem_rightMoves_greenStalk_iff (n : Nat) (X : HForest) :
    X ∈ rightMoves (greenStalk n) ↔ ∃ k < n, X = greenStalk k := by
  rw [rightMoves_greenStalk_eq]
  exact mem_leftMoves_greenStalk_iff n X

private theorem xor_div_two (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  have hdiv (x : Nat) : x / 2 = x >>> 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [hdiv, Nat.testBit_shiftRight, Nat.testBit_xor]

private theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h (x : Nat) : x % 2 = if x.testBit 0 then 1 else 0 := by
    simp [Nat.testBit_zero]
    split_ifs <;> omega
  rw [h (a ^^^ b), Nat.testBit_xor, h a, h b]
  cases a.testBit 0 <;> cases b.testBit 0 <;> decide

private theorem xor_lt_imp_aux :
    ∀ (m a b c : Nat), a + b + c ≤ m → c < (a ^^^ b) → (c ^^^ b) < a ∨ (a ^^^ c) < b
  | 0, a, b, c, hm, hlt => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp at hlt
  | m + 1, a, b, c, hm, hlt => by
    have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := xor_div_two a b
    have hmod : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := xor_mod_two a b
    have hle : c / 2 ≤ (a ^^^ b) / 2 := Nat.div_le_div_right (Nat.le_of_lt hlt)
    rw [hdiv] at hle
    rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
    · have hsum : a / 2 + b / 2 + c / 2 ≤ m := by omega
      rcases xor_lt_imp_aux m (a / 2) (b / 2) (c / 2) hsum hlt2 with h1 | h2
      · left
        have hd : (c ^^^ b) / 2 = (c / 2) ^^^ (b / 2) := xor_div_two c b
        omega
      · right
        have hd : (a ^^^ c) / 2 = (a / 2) ^^^ (c / 2) := xor_div_two a c
        omega
    · have hcm : c % 2 < (a ^^^ b) % 2 := by omega
      rw [hmod] at hcm
      have hcb_d : (c ^^^ b) / 2 = a / 2 := by
        rw [xor_div_two, heq2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hac_d : (a ^^^ c) / 2 = b / 2 := by
        rw [xor_div_two, heq2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hcb_m : (c ^^^ b) % 2 = (c % 2) ^^^ (b % 2) := xor_mod_two c b
      have hac_m : (a ^^^ c) % 2 = (a % 2) ^^^ (c % 2) := xor_mod_two a c
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1 <;> rcases hc2 with hc0 | hc1
      all_goals simp_all
      all_goals try omega

private theorem xor_lt_imp {a b c : Nat} (h : c < (a ^^^ b)) : (c ^^^ b) < a ∨ (a ^^^ c) < b :=
  xor_lt_imp_aux (a + b + c) a b c (Nat.le_refl _) h

private theorem equiv_add_greenStalk_aux :
    ∀ (m a b : Nat), a + b ≤ m →
      Equiv (.add (greenStalk a) (greenStalk b)) (greenStalk (a ^^^ b))
  | 0, a, b, hm => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact equiv_add_zero .zero
  | m + 1, a, b, hm => by
    constructor
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp only [leftMoves, List.mem_append, List.mem_map, mem_leftMoves_greenStalk_iff] at hX
        rcases hX with ⟨_, ⟨a', ha', rfl⟩, rfl⟩ | ⟨_, ⟨b', hb', rfl⟩, rfl⟩
        · have heq := equiv_add_greenStalk_aux m a' b (by omega)
          have h1 : Le (greenStalk (a ^^^ b)) (greenStalk (a' ^^^ b)) := le_trans hle heq.1
          have hne : a' ^^^ b ≠ a ^^^ b := by
            intro he
            have : a' = a := by
              calc a' = (a' ^^^ b) ^^^ b := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                _ = (a ^^^ b) ^^^ b := by rw [he]
                _ = a := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            omega
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : greenStalk (a' ^^^ b) ∈ leftMoves (greenStalk (a ^^^ b)) :=
              (mem_leftMoves_greenStalk_iff _ _).mpr ⟨a' ^^^ b, hlt, rfl⟩
            exact not_le_of_leftMove hmem (le_refl _) h1
          · have hmem : greenStalk (a ^^^ b) ∈ rightMoves (greenStalk (a' ^^^ b)) :=
              (mem_rightMoves_greenStalk_iff _ _).mpr ⟨a ^^^ b, hgt, rfl⟩
            exact not_le_of_rightMove hmem (le_refl _) h1
        · have heq := equiv_add_greenStalk_aux m a b' (by omega)
          have h1 : Le (greenStalk (a ^^^ b)) (greenStalk (a ^^^ b')) := le_trans hle heq.1
          have hne : a ^^^ b' ≠ a ^^^ b := by
            intro he
            have : b' = b := by
              calc b' = a ^^^ (a ^^^ b') := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                _ = a ^^^ (a ^^^ b) := by rw [he]
                _ = b := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            omega
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : greenStalk (a ^^^ b') ∈ leftMoves (greenStalk (a ^^^ b)) :=
              (mem_leftMoves_greenStalk_iff _ _).mpr ⟨a ^^^ b', hlt, rfl⟩
            exact not_le_of_leftMove hmem (le_refl _) h1
          · have hmem : greenStalk (a ^^^ b) ∈ rightMoves (greenStalk (a ^^^ b')) :=
              (mem_rightMoves_greenStalk_iff _ _).mpr ⟨a ^^^ b, hgt, rfl⟩
            exact not_le_of_rightMove hmem (le_refl _) h1
      · rcases (mem_rightMoves_greenStalk_iff _ _).mp hY with ⟨c, hc, rfl⟩
        rcases xor_lt_imp hc with ha' | hb'
        · have heq := equiv_add_greenStalk_aux m (c ^^^ b) b (by omega)
          have hcb : (c ^^^ b) ^^^ b = c := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [hcb] at heq
          have hmem : HForest.add (greenStalk (c ^^^ b)) (greenStalk b) ∈
              rightMoves (.add (greenStalk a) (greenStalk b)) :=
            mem_right_add_left ((mem_rightMoves_greenStalk_iff a _).mpr ⟨c ^^^ b, ha', rfl⟩)
          exact not_le_of_rightMove hmem heq.1 hle
        · have heq := equiv_add_greenStalk_aux m a (a ^^^ c) (by omega)
          have hac : a ^^^ (a ^^^ c) = c := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [hac] at heq
          have hmem : HForest.add (greenStalk a) (greenStalk (a ^^^ c)) ∈
              rightMoves (.add (greenStalk a) (greenStalk b)) :=
            mem_right_add_right ((mem_rightMoves_greenStalk_iff b _).mpr ⟨a ^^^ c, hb', rfl⟩)
          exact not_le_of_rightMove hmem heq.1 hle
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · rcases (mem_leftMoves_greenStalk_iff _ _).mp hX with ⟨c, hc, rfl⟩
        rcases xor_lt_imp hc with ha' | hb'
        · have heq := equiv_add_greenStalk_aux m (c ^^^ b) b (by omega)
          have hcb : (c ^^^ b) ^^^ b = c := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [hcb] at heq
          have hmem : HForest.add (greenStalk (c ^^^ b)) (greenStalk b) ∈
              leftMoves (.add (greenStalk a) (greenStalk b)) :=
            mem_left_add_left ((mem_leftMoves_greenStalk_iff a _).mpr ⟨c ^^^ b, ha', rfl⟩)
          exact not_le_of_leftMove hmem heq.2 hle
        · have heq := equiv_add_greenStalk_aux m a (a ^^^ c) (by omega)
          have hac : a ^^^ (a ^^^ c) = c := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [hac] at heq
          have hmem : HForest.add (greenStalk a) (greenStalk (a ^^^ c)) ∈
              leftMoves (.add (greenStalk a) (greenStalk b)) :=
            mem_left_add_right ((mem_leftMoves_greenStalk_iff b _).mpr ⟨a ^^^ c, hb', rfl⟩)
          exact not_le_of_leftMove hmem heq.2 hle
      · simp only [rightMoves, List.mem_append, List.mem_map, mem_rightMoves_greenStalk_iff] at hY
        rcases hY with ⟨_, ⟨a', ha', rfl⟩, rfl⟩ | ⟨_, ⟨b', hb', rfl⟩, rfl⟩
        · have heq := equiv_add_greenStalk_aux m a' b (by omega)
          have h1 : Le (greenStalk (a' ^^^ b)) (greenStalk (a ^^^ b)) := le_trans heq.2 hle
          have hne : a' ^^^ b ≠ a ^^^ b := by
            intro he
            have : a' = a := by
              calc a' = (a' ^^^ b) ^^^ b := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                _ = (a ^^^ b) ^^^ b := by rw [he]
                _ = a := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            omega
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : greenStalk (a' ^^^ b) ∈ rightMoves (greenStalk (a ^^^ b)) :=
              (mem_rightMoves_greenStalk_iff _ _).mpr ⟨a' ^^^ b, hlt, rfl⟩
            exact not_le_of_rightMove hmem (le_refl _) h1
          · have hmem : greenStalk (a ^^^ b) ∈ leftMoves (greenStalk (a' ^^^ b)) :=
              (mem_leftMoves_greenStalk_iff _ _).mpr ⟨a ^^^ b, hgt, rfl⟩
            exact not_le_of_leftMove hmem (le_refl _) h1
        · have heq := equiv_add_greenStalk_aux m a b' (by omega)
          have h1 : Le (greenStalk (a ^^^ b')) (greenStalk (a ^^^ b)) := le_trans heq.2 hle
          have hne : a ^^^ b' ≠ a ^^^ b := by
            intro he
            have : b' = b := by
              calc b' = a ^^^ (a ^^^ b') := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                _ = a ^^^ (a ^^^ b) := by rw [he]
                _ = b := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            omega
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : greenStalk (a ^^^ b') ∈ rightMoves (greenStalk (a ^^^ b)) :=
              (mem_rightMoves_greenStalk_iff _ _).mpr ⟨a ^^^ b', hlt, rfl⟩
            exact not_le_of_rightMove hmem (le_refl _) h1
          · have hmem : greenStalk (a ^^^ b) ∈ leftMoves (greenStalk (a ^^^ b')) :=
              (mem_leftMoves_greenStalk_iff _ _).mpr ⟨a ^^^ b, hgt, rfl⟩
            exact not_le_of_leftMove hmem (le_refl _) h1

private theorem equiv_add_greenStalk (a b : Nat) :
    Equiv (.add (greenStalk a) (greenStalk b)) (greenStalk (a ^^^ b)) :=
  equiv_add_greenStalk_aux (a + b) a b (Nat.le_refl _)

private theorem part4a_green : ∀ G : HForest, IsPureGreen G → Equiv G (greenStalk (nimVal G))
  | .zero, _ => equiv_refl .zero
  | .add G H, ⟨hG, hH⟩ =>
    equiv_trans (equiv_add (part4a_green G hG) (part4a_green H hH))
      (equiv_add_greenStalk (nimVal G) (nimVal H))
  | .green G, hG => equiv_green (part4a_green G hG)
  | .blue _, h => False.elim h
  | .red _, h => False.elim h

/-! ### Section 4b: Exact Evaluation of Pure Red-Blue Forests (`rbVal`) -/

private def IsDyadic (q : ℚ) : Prop := ∃ k : Nat, q.den = 2 ^ k

private theorem two_pow_pos_rat (n : Nat) : (0 : ℚ) < (2 : ℚ) ^ n :=
  pow_pos (by decide : (0 : ℚ) < 2) n

private theorem two_pow_ne_zero_rat (n : Nat) : ((2 : ℚ) ^ n) ≠ 0 :=
  ne_of_gt (two_pow_pos_rat n)

private theorem dvd_two_pow : ∀ {k d : Nat}, d ∣ 2 ^ k → ∃ m, d = 2 ^ m
  | 0, d, h => ⟨0, Nat.eq_one_of_dvd_one h⟩
  | k + 1, d, h => by
    by_cases hd1 : d = 1
    · exact ⟨0, hd1⟩
    · have hd2 : 2 ∣ d := by
        rcases Nat.eq_zero_or_pos (d % 2) with h0 | hpos
        · exact Nat.dvd_of_mod_eq_zero h0
        · have hcop : Nat.Coprime d 2 := by
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
            have : d % 2 = 1 := by omega
            rw [this]; rfl
          have hd_pow : d ∣ 2 ^ k := by
            rw [pow_succ, mul_comm] at h
            exact hcop.dvd_of_dvd_mul_left h
          rcases dvd_two_pow hd_pow with ⟨m, rfl⟩
          cases m with
          | zero => exact absurd rfl hd1
          | succ m' => rw [pow_succ]; exact dvd_mul_left 2 _
      rcases hd2 with ⟨d', rfl⟩
      have hd' : d' ∣ 2 ^ k := by
        rw [pow_succ, mul_comm (2 ^ k) 2] at h
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp h
      rcases dvd_two_pow hd' with ⟨m, rfl⟩
      exact ⟨m + 1, by rw [pow_succ, mul_comm]⟩

private theorem rat_eq_num_div_pow {q : ℚ} {k : Nat} (hk : q.den = 2 ^ k) :
    q = (q.num : ℚ) / (2 : ℚ) ^ k := by
  have h := (Rat.num_div_den q).symm
  rw [hk] at h
  simpa using h

private theorem rat_eq_div_pow_den_dvd {a : Int} {k : Nat} :
    IsDyadic ((a : ℚ) / (2 : ℚ) ^ k) := by
  set q : ℚ := (a : ℚ) / (2 : ℚ) ^ k
  have hmul : q * (2 : ℚ) ^ k = (a : ℚ) := div_mul_cancel₀ (a : ℚ) (two_pow_ne_zero_rat k)
  have hden : q.den ∣ 2 ^ k := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) * (2 : ℚ) ^ k = (a : ℚ) := by
      rw [Rat.num_div_den]; exact hmul
    have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h2 : (q.num : ℚ) * (2 : ℚ) ^ k = (a : ℚ) * (q.den : ℚ) := by
      calc (q.num : ℚ) * (2 : ℚ) ^ k
          = ((q.num : ℚ) / (q.den : ℚ) * (2 : ℚ) ^ k) * (q.den : ℚ) := by
            rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hq0]
        _ = (a : ℚ) * (q.den : ℚ) := by rw [h1]
    have h3 : q.num * (2 : Int) ^ k = a * (q.den : Int) := by
      exact_mod_cast h2
    have h4 : (q.den : Int) ∣ q.num * (2 : Int) ^ k := ⟨a, by rw [h3, mul_comm]⟩
    have h5 : q.den ∣ q.num.natAbs * 2 ^ k := by
      rw [← Int.natAbs_dvd_natAbs] at h4
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h4
    exact (Nat.Coprime.symm q.reduced).dvd_of_dvd_mul_left h5
  exact dvd_two_pow hden

private theorem isDyadic_zero : IsDyadic 0 := ⟨0, by decide⟩

private theorem isDyadic_neg {q : ℚ} (hq : IsDyadic q) : IsDyadic (-q) := by
  rcases hq with ⟨k, hk⟩
  exact ⟨k, by simpa using hk⟩

private theorem isDyadic_add {q r : ℚ} (hq : IsDyadic q) (hr : IsDyadic r) :
    IsDyadic (q + r) := by
  rcases hq with ⟨k, hk⟩
  rcases hr with ⟨m, hm⟩
  set a := q.num
  set b := r.num
  have hq' : q = (a : ℚ) / (2 : ℚ) ^ k := rat_eq_num_div_pow hk
  have hr' : r = (b : ℚ) / (2 : ℚ) ^ m := rat_eq_num_div_pow hm
  have hsum : (a : ℚ) / (2 : ℚ) ^ k + (b : ℚ) / (2 : ℚ) ^ m =
      (((a * (2 : Int) ^ m + b * (2 : Int) ^ k : Int) : ℚ) / (2 : ℚ) ^ (k + m)) := by
    rw [pow_add, div_add_div _ _ (two_pow_ne_zero_rat k) (two_pow_ne_zero_rat m)]
    push_cast
    rw [mul_comm ((2 : ℚ) ^ k) (b : ℚ)]
  rw [hq', hr', hsum]
  exact rat_eq_div_pow_den_dvd

private theorem berlekampBlue_eq_interval {v : ℚ} {n : Nat} (hn : 1 ≤ n)
    (hlo : -(n : ℚ) ≤ v) (hhi : v ≤ -(n : ℚ) + 1) :
    berlekampBlue v = (v + (n : ℚ) + 1) / (2 : ℚ) ^ n := by
  by_cases hv0 : 0 ≤ v
  · have hn1 : n = 1 := by
      have : (n : ℚ) ≤ 1 := by linarith
      have : n ≤ 1 := by exact_mod_cast this
      omega
    subst hn1
    have hv : v = 0 := by push_cast at hhi; linarith
    subst hv
    simp [berlekampBlue]
  · simp only [berlekampBlue, hv0, ↓reduceIte]
    by_cases hveq : v = -(n : ℚ)
    · subst hveq
      have hfl : ((-( -(n : ℚ))).floor) = (n : Int) := by
        rw [_root_.neg_neg]
        have h1 : (n : Int) ≤ (n : ℚ).floor := Int.le_floor.mpr (show ((n : Int) : ℚ) ≤ (n : ℚ) by push_cast; exact _root_.le_refl _)
        have h2 : (n : ℚ).floor < (n : Int) + 1 := Int.floor_lt.mpr (show (n : ℚ) < (((n : Int) + 1 : Int) : ℚ) by push_cast; exact lt_add_one (n : ℚ))
        omega
      have hto : ((-( -(n : ℚ))).floor.toNat) = n := by
        rw [hfl]; simp
      rw [hto]
      have h2ne : (2 : ℚ) ^ n ≠ 0 := two_pow_ne_zero_rat n
      calc (-(n : ℚ) + ((n + 1 : Nat) : ℚ) + 1) / (2 : ℚ) ^ (n + 1)
          = (2 : ℚ) / ((2 : ℚ) ^ n * 2) := by
            rw [pow_succ]; push_cast; ring_nf
        _ = (1 : ℚ) / (2 : ℚ) ^ n := by
            rw [mul_comm ((2 : ℚ) ^ n) 2, ← div_div, div_self (by decide : (2 : ℚ) ≠ 0)]
        _ = (-(n : ℚ) + (n : ℚ) + 1) / (2 : ℚ) ^ n := by
            rw [neg_add_cancel, zero_add]
    · have hlt_lo : -(n : ℚ) < v := lt_of_le_of_ne hlo (Ne.symm hveq)
      have h1 : ((n - 1 : Nat) : ℚ) ≤ -v := by
        have hcast : ((n - 1 : Nat) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub hn, Nat.cast_one]
        linarith
      have h2 : -v < (n : ℚ) := neg_lt.mpr hlt_lo
      have hfl_ge : ((n - 1 : Nat) : Int) ≤ (-v).floor :=
        Int.le_floor.mpr (by exact_mod_cast h1)
      have hfl_lt : (-v).floor < (n : Int) :=
        Int.floor_lt.mpr (by exact_mod_cast h2)
      have hfl_eq : (-v).floor = ((n - 1 : Nat) : Int) := by omega
      have hto : (-v).floor.toNat + 1 = n := by
        rw [hfl_eq]; simp; omega
      rw [hto]

private theorem berlekampBlue_pos (v : ℚ) : 0 < berlekampBlue v := by
  by_cases hv : 0 ≤ v
  · simp only [berlekampBlue, hv, ↓reduceIte]
    linarith
  · simp only [berlekampBlue, hv, ↓reduceIte]
    have hneg : 0 < -v := neg_pos.mpr (lt_of_not_ge hv)
    have hfl_nonneg : 0 ≤ (-v).floor := Int.floor_nonneg.mpr (le_of_lt hneg)
    have hfl_cast : (((-v).floor.toNat : Nat) : ℚ) = ((-v).floor : ℚ) := by
      have : ((-v).floor.toNat : Int) = (-v).floor := Int.toNat_of_nonneg hfl_nonneg
      exact_mod_cast this
    have h1 : -v < ((-v).floor : ℚ) + 1 := Int.lt_floor_add_one (-v)
    have hnum : 0 < v + (((-v).floor.toNat + 1 : Nat) : ℚ) + 1 := by
      push_cast; rw [hfl_cast]; linarith
    exact div_pos hnum (two_pow_pos_rat _)

private theorem berlekampBlue_lt_one_of_neg {v : ℚ} (hv : v < 0) : berlekampBlue v < 1 := by
  have hneg : 0 < -v := neg_pos.mpr hv
  have hfl_nonneg : 0 ≤ (-v).floor := Int.floor_nonneg.mpr (le_of_lt hneg)
  set n : Nat := (-v).floor.toNat + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hfl_cast : (((-v).floor.toNat : Nat) : ℚ) = ((-v).floor : ℚ) := by
    have : ((-v).floor.toNat : Int) = (-v).floor := Int.toNat_of_nonneg hfl_nonneg
    exact_mod_cast this
  have hlo : -(n : ℚ) ≤ v := by
    have h1 : -v < ((-v).floor : ℚ) + 1 := Int.lt_floor_add_one (-v)
    have h2 : (n : ℚ) = ((-v).floor : ℚ) + 1 := by simp only [n]; push_cast; rw [hfl_cast]
    linarith
  have hhi : v ≤ -(n : ℚ) + 1 := by
    have h1 : ((-v).floor : ℚ) ≤ -v := Int.floor_le (-v)
    have h2 : (n : ℚ) - 1 = ((-v).floor : ℚ) := by
      simp only [n]; push_cast; rw [hfl_cast]; ring
    linarith
  rw [berlekampBlue_eq_interval hn1 hlo hhi, div_lt_one (two_pow_pos_rat n)]
  by_cases hn2 : n = 1
  · rw [hn2]; norm_num; linarith
  · have hn_ge2 : 2 ≤ n := by omega
    have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ n := by
      have : 4 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hn_ge2
        simpa using this
      exact_mod_cast this
    linarith

private theorem berlekampBlue_strictMono {u v : ℚ} (h : u < v) :
    berlekampBlue u < berlekampBlue v := by
  by_cases hu : 0 ≤ u
  · have hv : 0 ≤ v := le_of_lt (lt_of_le_of_lt hu h)
    simp only [berlekampBlue, hu, hv, ↓reduceIte]
    linarith
  · by_cases hv : 0 ≤ v
    · have hu_lt : berlekampBlue u < 1 := berlekampBlue_lt_one_of_neg (lt_of_not_ge hu)
      have hv_ge : 1 ≤ berlekampBlue v := by
        simp only [berlekampBlue, hv, ↓reduceIte]; linarith
      linarith
    · have hu0 : u < 0 := lt_of_not_ge hu
      have hv0 : v < 0 := lt_of_not_ge hv
      set m : Nat := (-u).floor.toNat + 1
      set n : Nat := (-v).floor.toNat + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
      have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
      have hfl_u : (((-u).floor.toNat : Nat) : ℚ) = ((-u).floor : ℚ) := by
        have : ((-u).floor.toNat : Int) = (-u).floor :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr (le_of_lt (neg_pos.mpr hu0)))
        exact_mod_cast this
      have hfl_v : (((-v).floor.toNat : Nat) : ℚ) = ((-v).floor : ℚ) := by
        have : ((-v).floor.toNat : Int) = (-v).floor :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr (le_of_lt (neg_pos.mpr hv0)))
        exact_mod_cast this
      have hu_lo : -(m : ℚ) < u := by
        have h1 : -u < ((-u).floor : ℚ) + 1 := Int.lt_floor_add_one (-u)
        have h2 : (m : ℚ) = ((-u).floor : ℚ) + 1 := by simp only [m]; push_cast; rw [hfl_u]
        linarith
      have hu_hi : u ≤ -(m : ℚ) + 1 := by
        have h1 : ((-u).floor : ℚ) ≤ -u := Int.floor_le (-u)
        have h2 : (m : ℚ) - 1 = ((-u).floor : ℚ) := by
          simp only [m]; push_cast; rw [hfl_u]; ring
        linarith
      have hv_lo : -(n : ℚ) < v := by
        have h1 : -v < ((-v).floor : ℚ) + 1 := Int.lt_floor_add_one (-v)
        have h2 : (n : ℚ) = ((-v).floor : ℚ) + 1 := by simp only [n]; push_cast; rw [hfl_v]
        linarith
      have hv_hi : v ≤ -(n : ℚ) + 1 := by
        have h1 : ((-v).floor : ℚ) ≤ -v := Int.floor_le (-v)
        have h2 : (n : ℚ) - 1 = ((-v).floor : ℚ) := by
          simp only [n]; push_cast; rw [hfl_v]; ring
        linarith
      have hnm : n ≤ m := by
        have h1 : (-v).floor ≤ (-u).floor := Int.floor_mono (neg_le_neg (le_of_lt h))
        have h2 : (-v).floor.toNat ≤ (-u).floor.toNat := Int.toNat_le_toNat h1
        omega
      rw [berlekampBlue_eq_interval hm1 (le_of_lt hu_lo) hu_hi,
          berlekampBlue_eq_interval hn1 (le_of_lt hv_lo) hv_hi]
      rcases Nat.eq_or_lt_of_le hnm with heq_nm | hlt_nm
      · rw [heq_nm]
        exact div_lt_div_of_pos_right (by linarith) (two_pow_pos_rat m)
      · have h_u_le : (u + (m : ℚ) + 1) / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ n := by
          have hu_num : u + (m : ℚ) + 1 ≤ 2 := by linarith
          have hpow : (2 : ℚ) ^ (n + 1) ≤ (2 : ℚ) ^ m := by
            have : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hlt_nm
            exact_mod_cast this
          have h1 : (u + (m : ℚ) + 1) / (2 : ℚ) ^ m ≤ 2 / (2 : ℚ) ^ (n + 1) :=
            _root_.le_trans (div_le_div_of_nonneg_right hu_num (le_of_lt (two_pow_pos_rat m)))
              (div_le_div_of_nonneg_left (by decide : (0 : ℚ) ≤ 2) (two_pow_pos_rat (n + 1)) hpow)
          have h2 : (2 : ℚ) / (2 : ℚ) ^ (n + 1) = 1 / (2 : ℚ) ^ n := by
            rw [pow_succ, mul_comm ((2 : ℚ) ^ n) 2, ← div_div, div_self (by decide : (2 : ℚ) ≠ 0)]
          exact h2 ▸ h1
        have h_v_gt : 1 / (2 : ℚ) ^ n < (v + (n : ℚ) + 1) / (2 : ℚ) ^ n :=
          div_lt_div_of_pos_right (by linarith) (two_pow_pos_rat n)
        exact lt_of_le_of_lt h_u_le h_v_gt

private theorem berlekampBlue_isDyadic {v : ℚ} (hv : IsDyadic v) :
    IsDyadic (berlekampBlue v) := by
  rcases hv with ⟨k, hk⟩
  set a := v.num
  have hv' : v = (a : ℚ) / (2 : ℚ) ^ k := rat_eq_num_div_pow hk
  by_cases h0 : 0 ≤ v
  · simp only [berlekampBlue, h0, ↓reduceIte]
    exact isDyadic_add ⟨k, hk⟩ ⟨0, by decide⟩
  · simp only [berlekampBlue, h0, ↓reduceIte]
    set n : Nat := (-v).floor.toNat + 1
    have hsum : ((a : ℚ) / (2 : ℚ) ^ k + (n : ℚ) + 1) / (2 : ℚ) ^ n =
        (((a + ((n : Int) + 1) * (2 : Int) ^ k : Int) : ℚ) / (2 : ℚ) ^ (k + n)) := by
      have h2k : (2 : ℚ) ^ k ≠ 0 := two_pow_ne_zero_rat k
      have h2n : (2 : ℚ) ^ n ≠ 0 := two_pow_ne_zero_rat n
      have hpow : (2 : ℚ) ^ (k + n) = (2 : ℚ) ^ k * (2 : ℚ) ^ n := pow_add 2 k n
      rw [hpow]
      field_simp [h2k, h2n]
      push_cast
      ring
    rw [hv', hsum]
    exact rat_eq_div_pow_den_dvd

private theorem rbVal_neg : ∀ G : HForest, IsRedBlue G → rbVal (neg G) = -rbVal G
  | .zero, _ => by simp [neg, rbVal]
  | .add G H, ⟨hG, hH⟩ => by
    simp [neg, rbVal, rbVal_neg G hG, rbVal_neg H hH]; ring
  | .green _, h => False.elim h
  | .blue G, hG => by
    simp [neg, rbVal, rbVal_neg G hG]
  | .red G, hG => by
    simp [neg, rbVal, rbVal_neg G hG]

private theorem isRedBlue_neg : ∀ {G : HForest}, IsRedBlue G → IsRedBlue (neg G)
  | .zero, _ => trivial
  | .add G H, ⟨hG, hH⟩ => ⟨isRedBlue_neg (G := G) hG, isRedBlue_neg (G := H) hH⟩
  | .green _, h => False.elim h
  | .blue G, hG => isRedBlue_neg (G := G) hG
  | .red G, hG => isRedBlue_neg (G := G) hG

private theorem isRedBlue_of_mem_leftMoves :
    ∀ {G G' : HForest}, IsRedBlue G → G' ∈ leftMoves G → IsRedBlue G'
  | .zero, _, _, h => by simp [leftMoves] at h
  | .add G H, _, ⟨hG, hH⟩, h => by
    simp only [leftMoves, List.mem_append, List.mem_map] at h
    rcases h with ⟨G', hG', rfl⟩ | ⟨H', hH', rfl⟩
    · exact ⟨isRedBlue_of_mem_leftMoves (G := G) hG hG', hH⟩
    · exact ⟨hG, isRedBlue_of_mem_leftMoves (G := H) hH hH'⟩
  | .green _, _, h, _ => False.elim h
  | .blue G, _, hG, h => by
    simp only [leftMoves, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨G', hG', rfl⟩
    · trivial
    · exact isRedBlue_of_mem_leftMoves (G := G) (G' := G') hG hG'
  | .red G, _, hG, h => by
    simp only [leftMoves, List.mem_map] at h
    rcases h with ⟨G', hG', rfl⟩
    exact isRedBlue_of_mem_leftMoves (G := G) (G' := G') hG hG'

private theorem isRedBlue_of_mem_rightMoves {G G' : HForest} (hG : IsRedBlue G)
    (h : G' ∈ rightMoves G) : IsRedBlue G' := by
  have h1 : neg G' ∈ leftMoves (neg G) := by
    rw [leftMoves_neg]; exact List.mem_map_of_mem h
  have h2 := isRedBlue_neg (isRedBlue_of_mem_leftMoves (isRedBlue_neg hG) h1)
  rwa [neg_neg] at h2

private def RBSpec (G : HForest) : Prop :=
  IsDyadic (rbVal G) ∧
  (∀ G' ∈ leftMoves G, rbVal G' < rbVal G) ∧
  (∀ G' ∈ rightMoves G, rbVal G < rbVal G') ∧
  (∀ k : Nat, (rbVal G).den = 2 ^ (k + 1) →
    (∃ G' ∈ leftMoves G, rbVal G - 1 / (2 : ℚ) ^ (k + 1) ≤ rbVal G') ∧
    (∃ G' ∈ rightMoves G, rbVal G' ≤ rbVal G + 1 / (2 : ℚ) ^ (k + 1))) ∧
  ((rbVal G).den = 1 →
    (0 < rbVal G → ∃ G' ∈ leftMoves G, rbVal G - 1 ≤ rbVal G') ∧
    (rbVal G < 0 → ∃ G' ∈ rightMoves G, rbVal G' ≤ rbVal G + 1))

private theorem rbSpec_neg {G : HForest} (hG : IsRedBlue G) (hs : RBSpec G) : RBSpec (neg G) := by
  rcases hs with ⟨hdy, hL, hR, hfrac, hint⟩
  have hv : rbVal (neg G) = -rbVal G := rbVal_neg G hG
  have hden : (rbVal (neg G)).den = (rbVal G).den := by rw [hv]; simp
  refine ⟨hv ▸ isDyadic_neg hdy, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rw [leftMoves_neg] at hX
    rcases List.mem_map.mp hX with ⟨G', hG', rfl⟩
    rw [rbVal_neg G' (isRedBlue_of_mem_rightMoves hG hG'), hv]
    exact neg_lt_neg (hR G' hG')
  · intro X hX
    rw [rightMoves_neg] at hX
    rcases List.mem_map.mp hX with ⟨G', hG', rfl⟩
    rw [rbVal_neg G' (isRedBlue_of_mem_leftMoves hG hG'), hv]
    exact neg_lt_neg (hL G' hG')
  · intro k hk
    rw [hden] at hk
    rcases hfrac k hk with ⟨⟨G₁, hG₁, hle₁⟩, ⟨G₂, hG₂, hle₂⟩⟩
    refine ⟨⟨neg G₂, ?_, ?_⟩, ⟨neg G₁, ?_, ?_⟩⟩
    · rw [leftMoves_neg]; exact List.mem_map_of_mem hG₂
    · rw [rbVal_neg G₂ (isRedBlue_of_mem_rightMoves hG hG₂), hv]; linarith
    · rw [rightMoves_neg]; exact List.mem_map_of_mem hG₁
    · rw [rbVal_neg G₁ (isRedBlue_of_mem_leftMoves hG hG₁), hv]; linarith
  · intro h1
    rw [hden] at h1
    rcases hint h1 with ⟨hpos, hneg⟩
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · have hlt : rbVal G < 0 := by rw [hv] at hp; exact neg_pos.mp hp
      rcases hneg hlt with ⟨G', hG', hle⟩
      refine ⟨neg G', ?_, ?_⟩
      · rw [leftMoves_neg]; exact List.mem_map_of_mem hG'
      · rw [rbVal_neg G' (isRedBlue_of_mem_rightMoves hG hG'), hv]; linarith
    · have hgt : 0 < rbVal G := by rw [hv] at hn; exact neg_lt_zero.mp hn
      rcases hpos hgt with ⟨G', hG', hle⟩
      refine ⟨neg G', ?_, ?_⟩
      · rw [rightMoves_neg]; exact List.mem_map_of_mem hG'
      · rw [rbVal_neg G' (isRedBlue_of_mem_leftMoves hG hG'), hv]; linarith

private theorem rat_den_eq_pow_of_odd {a : Int} {k : Nat} (hodd : a % 2 ≠ 0) :
    ((a : ℚ) / (2 : ℚ) ^ k).den = 2 ^ k := by
  set q : ℚ := (a : ℚ) / (2 : ℚ) ^ k
  have hdy : IsDyadic q := rat_eq_div_pow_den_dvd
  rcases hdy with ⟨m, hm⟩
  have hq : q = (q.num : ℚ) / (2 : ℚ) ^ m := rat_eq_num_div_pow hm
  have hmul : (q.num : ℚ) / (2 : ℚ) ^ m = (a : ℚ) / (2 : ℚ) ^ k := hq.symm
  have hcross : (q.num : ℚ) * (2 : ℚ) ^ k = (a : ℚ) * (2 : ℚ) ^ m := by
    have h2m := two_pow_ne_zero_rat m
    have h2k := two_pow_ne_zero_rat k
    field_simp [h2m, h2k] at hmul
    linarith
  have hint : q.num * (2 : Int) ^ k = a * (2 : Int) ^ m := by exact_mod_cast hcross
  by_cases hmk : m = k
  · rw [hm, hmk]
  · exfalso
    rcases Nat.lt_or_gt_of_ne hmk with hlt | hgt
    · have hdvd : (2 : Int) ∣ a := by
        have h1 : (2 : Int) ^ (m + 1) ∣ (2 : Int) ^ k := pow_dvd_pow 2 hlt
        rcases h1 with ⟨c, hc⟩
        have h2 : q.num * ((2 : Int) ^ m * 2 * c) = a * (2 : Int) ^ m := by
          rw [← pow_succ, ← hc]; exact hint
        have h3 : (q.num * 2 * c) * (2 : Int) ^ m = a * (2 : Int) ^ m := by
          calc (q.num * 2 * c) * (2 : Int) ^ m = q.num * ((2 : Int) ^ m * 2 * c) := by ring
            _ = a * (2 : Int) ^ m := h2
        have h4 : q.num * 2 * c = a :=
          mul_right_cancel₀ (pow_ne_zero m (by decide : (2 : Int) ≠ 0)) h3
        exact ⟨q.num * c, by rw [← h4]; ring⟩
      exact hodd (Int.emod_eq_zero_of_dvd hdvd)
    · have hm1 : 1 ≤ m := by omega
      have hcop : Nat.Coprime q.num.natAbs (2 ^ m) := by rw [← hm]; exact q.reduced
      have hnot2 : ¬ 2 ∣ q.num.natAbs := by
        intro h2
        have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
        have := Nat.dvd_gcd h2 h2m
        rw [hcop.gcd_eq_one] at this
        omega
      have hdvd : (2 : Int) ∣ q.num := by
        have h1 : (2 : Int) ^ (k + 1) ∣ (2 : Int) ^ m := pow_dvd_pow 2 hgt
        rcases h1 with ⟨c, hc⟩
        have h2 : q.num * (2 : Int) ^ k = a * ((2 : Int) ^ k * 2 * c) := by
          rw [← pow_succ, ← hc]; exact hint
        have h3 : q.num * (2 : Int) ^ k = (a * 2 * c) * (2 : Int) ^ k := by
          rw [h2]; ring
        have h4 : q.num = a * 2 * c :=
          mul_right_cancel₀ (pow_ne_zero k (by decide : (2 : Int) ≠ 0)) h3
        exact ⟨a * c, by rw [h4]; ring⟩
      have : 2 ∣ q.num.natAbs := by
        rw [← Int.natAbs_dvd_natAbs] at hdvd
        simpa using hdvd
      exact hnot2 this

private theorem rbSpec_blue {G : HForest} (hs : RBSpec G) : RBSpec (.blue G) := by
  rcases hs with ⟨hdy, hL, hR, hfrac, hint⟩
  refine ⟨berlekampBlue_isDyadic hdy, ?_, ?_, ?_, ?_⟩
  · intro X hX
    simp only [leftMoves, List.mem_cons, List.mem_map] at hX
    rcases hX with rfl | ⟨G', hG', rfl⟩
    · exact berlekampBlue_pos (rbVal G)
    · exact berlekampBlue_strictMono (hL G' hG')
  · intro X hX
    simp only [rightMoves, List.mem_map] at hX
    rcases hX with ⟨G', hG', rfl⟩
    exact berlekampBlue_strictMono (hR G' hG')
  · intro k hk
    change (berlekampBlue (rbVal G)).den = 2 ^ (k + 1) at hk
    by_cases h0 : 0 ≤ rbVal G
    · have hbb : berlekampBlue (rbVal G) = rbVal G + 1 := by simp [berlekampBlue, h0]
      rw [hbb] at hk
      have hdenG : (rbVal G).den = 2 ^ (k + 1) := by
        have : (rbVal G + 1).den = (rbVal G).den := by
          rcases hdy with ⟨m, hm⟩
          set a := (rbVal G).num
          have hGeq : rbVal G = (a : ℚ) / (2 : ℚ) ^ m := rat_eq_num_div_pow hm
          cases m with
          | zero =>
            have h1 : rbVal G = (a : ℚ) := by simpa using hGeq
            have h2 : (rbVal G + 1).den = 1 := by
              rw [h1]; exact_mod_cast Rat.den_intCast (a + 1)
            rw [h2, hm]; rfl
          | succ m' =>
            have hcop : Nat.Coprime a.natAbs (2 ^ (m' + 1)) := by
              rw [← hm]; exact (rbVal G).reduced
            have hodd : a % 2 ≠ 0 := by
              intro h2
              have hd2 : 2 ∣ a.natAbs := by
                have : (2 : Int) ∣ a := Int.dvd_of_emod_eq_zero h2
                rw [← Int.natAbs_dvd_natAbs] at this; simpa using this
              have := Nat.dvd_gcd hd2 (dvd_pow_self 2 (Nat.succ_ne_zero m'))
              rw [hcop.gcd_eq_one] at this; omega
            have hodd' : (a + (2 : Int) ^ (m' + 1)) % 2 ≠ 0 := by
              have hev : ((2 : Int) ^ (m' + 1)) % 2 = 0 := by rw [pow_succ]; omega
              omega
            have hsum : (a : ℚ) / (2 : ℚ) ^ (m' + 1) + 1 =
                (((a + (2 : Int) ^ (m' + 1) : Int) : ℚ) / (2 : ℚ) ^ (m' + 1)) := by
              have h2m := two_pow_ne_zero_rat (m' + 1)
              field_simp [h2m]; push_cast; ring
            rw [hm, hGeq, hsum, rat_den_eq_pow_of_odd hodd']
        rw [← this]; exact hk
      rcases hfrac k hdenG with ⟨⟨G₁, hG₁, hle₁⟩, ⟨G₂, hG₂, hle₂⟩⟩
      have hG₁_nonneg : 0 ≤ rbVal G₁ := by
        have hposG : 0 < rbVal G := by
          rcases lt_or_eq_of_le h0 with hp | heq
          · exact hp
          · exfalso; rw [← heq] at hdenG; simp at hdenG
            have : 2 ^ (k + 1) ≥ 2 := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
            omega
        have hnum1 : 1 ≤ (rbVal G).num := by
          have : (0 : Int) < (rbVal G).num := Rat.num_pos.mpr hposG
          omega
        have hge : 0 ≤ rbVal G - 1 / (2 : ℚ) ^ (k + 1) := by
          set a := (rbVal G).num
          have hGeq : rbVal G = (a : ℚ) / (2 : ℚ) ^ (k + 1) := rat_eq_num_div_pow hdenG
          rw [hGeq, ← sub_div]
          apply div_nonneg _ (le_of_lt (two_pow_pos_rat (k + 1)))
          have : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast hnum1
          linarith
        exact _root_.le_trans hge hle₁
      have hG₂_nonneg : 0 ≤ rbVal G₂ := le_of_lt (lt_of_le_of_lt h0 (hR G₂ hG₂))
      refine ⟨⟨.blue G₁, mem_left_blue hG₁, ?_⟩, ⟨.blue G₂, mem_right_blue hG₂, ?_⟩⟩
      · simp only [rbVal, berlekampBlue, h0, hG₁_nonneg, ↓reduceIte]; linarith
      · simp only [rbVal, berlekampBlue, h0, hG₂_nonneg, ↓reduceIte]; linarith
    · have hv0 : rbVal G < 0 := lt_of_not_ge h0
      rcases hdy with ⟨m, hm⟩
      cases m with
      | zero =>
        have hGint : rbVal G = ((rbVal G).num : ℚ) := by simpa using rat_eq_num_div_pow hm
        have hnum_neg : (rbVal G).num < 0 := Rat.num_neg.mpr hv0
        set n : Nat := (-(rbVal G).num).toNat
        have hn1 : 1 ≤ n := by omega
        have hGn : rbVal G = -(n : ℚ) := by
          rw [hGint]
          have : (rbVal G).num = -(n : Int) := by omega
          exact_mod_cast this
        have hbb : berlekampBlue (rbVal G) = 1 / (2 : ℚ) ^ n := by
          rw [berlekampBlue_eq_interval hn1 (le_of_eq hGn.symm) (by linarith)]
          rw [hGn, neg_add_cancel, zero_add]
        have hnk : n = k + 1 := by
          rw [hbb] at hk
          have h1 : (1 / (2 : ℚ) ^ n).den = 2 ^ n := by
            have : (1 : ℚ) / (2 : ℚ) ^ n = ((1 : Int) : ℚ) / (2 : ℚ) ^ n := by simp
            rw [this]; exact rat_den_eq_pow_of_odd (by decide)
          rw [h1] at hk
          exact Nat.pow_right_injective (by omega : 1 < 2) hk
        refine ⟨⟨.zero, by simp [leftMoves], ?_⟩, ?_⟩
        · simp only [rbVal, hbb, hnk, sub_self]; exact _root_.le_refl 0
        · rcases (hint (by simpa using hm)).2 hv0 with ⟨G₂, hG₂, hle₂⟩
          refine ⟨.blue G₂, mem_right_blue hG₂, ?_⟩
          change berlekampBlue (rbVal G₂) ≤ berlekampBlue (rbVal G) + 1 / (2 : ℚ) ^ (k + 1)
          rw [hbb, hnk]
          have hle_mono : berlekampBlue (rbVal G₂) ≤ berlekampBlue (-(n : ℚ) + 1) := by
            rcases lt_or_eq_of_le (hGn ▸ hle₂) with hlt | heq
            · exact le_of_lt (berlekampBlue_strictMono hlt)
            · rw [heq]
          refine _root_.le_trans hle_mono ?_
          rw [berlekampBlue_eq_interval hn1 (by linarith) (_root_.le_refl _)]
          rw [hnk, ← add_div]
          have : -((k + 1 : Nat) : ℚ) + 1 + ((k + 1 : Nat) : ℚ) + 1 = 1 + 1 := by ring
          rw [this]
      | succ m' =>
        set n : Nat := (-(rbVal G)).floor.toNat + 1
        have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
        have hfl_cast : (((-(rbVal G)).floor.toNat : Nat) : ℚ) = ((-(rbVal G)).floor : ℚ) := by
          have : ((-(rbVal G)).floor.toNat : Int) = (-(rbVal G)).floor :=
            Int.toNat_of_nonneg (Int.floor_nonneg.mpr (le_of_lt (neg_pos.mpr hv0)))
          exact_mod_cast this
        have hlo : -(n : ℚ) < rbVal G := by
          have h1 : -(rbVal G) < ((-(rbVal G)).floor : ℚ) + 1 := Int.lt_floor_add_one (-(rbVal G))
          have h2 : (n : ℚ) = ((-(rbVal G)).floor : ℚ) + 1 := by
            simp only [n]; push_cast; rw [hfl_cast]
          linarith
        have hhi : rbVal G < -(n : ℚ) + 1 := by
          have h1 : ((-(rbVal G)).floor : ℚ) ≤ -(rbVal G) := Int.floor_le (-(rbVal G))
          have h2 : (n : ℚ) - 1 = ((-(rbVal G)).floor : ℚ) := by
            simp only [n]; push_cast; rw [hfl_cast]; ring
          have h3 : rbVal G ≤ -(n : ℚ) + 1 := by linarith
          refine lt_of_le_of_ne h3 ?_
          intro heq
          have hden1 : (rbVal G).den = 1 := by
            rw [heq]
            have : -(n : ℚ) + 1 = (((-(n : Int) + 1 : Int) : ℚ)) := by push_cast; ring
            rw [this]; exact Rat.den_intCast _
          rw [hm] at hden1
          have : 2 ^ (m' + 1) ≥ 2 := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m'); omega
          omega
        have hbb : berlekampBlue (rbVal G) = (rbVal G + (n : ℚ) + 1) / (2 : ℚ) ^ n :=
          berlekampBlue_eq_interval hn1 (le_of_lt hlo) (le_of_lt hhi)
        set a := (rbVal G).num
        have hGeq : rbVal G = (a : ℚ) / (2 : ℚ) ^ (m' + 1) := rat_eq_num_div_pow hm
        have hcop : Nat.Coprime a.natAbs (2 ^ (m' + 1)) := by
          rw [← hm]; exact (rbVal G).reduced
        have hodd : a % 2 ≠ 0 := by
          intro h2
          have hd2 : 2 ∣ a.natAbs := by
            have : (2 : Int) ∣ a := Int.dvd_of_emod_eq_zero h2
            rw [← Int.natAbs_dvd_natAbs] at this; simpa using this
          have := Nat.dvd_gcd hd2 (dvd_pow_self 2 (Nat.succ_ne_zero m'))
          rw [hcop.gcd_eq_one] at this; omega
        have hodd' : (a + ((n : Int) + 1) * (2 : Int) ^ (m' + 1)) % 2 ≠ 0 := by
          have hev : (((n : Int) + 1) * (2 : Int) ^ (m' + 1)) % 2 = 0 :=
            Int.emod_eq_zero_of_dvd ⟨((n : Int) + 1) * (2 : Int) ^ m', by rw [pow_succ]; ring⟩
          omega
        have hbb_frac : berlekampBlue (rbVal G) =
            (((a + ((n : Int) + 1) * (2 : Int) ^ (m' + 1) : Int) : ℚ) /
              (2 : ℚ) ^ (m' + 1 + n)) := by
          have hpow : (2 : ℚ) ^ (m' + 1 + n) = (2 : ℚ) ^ (m' + 1) * (2 : ℚ) ^ n := pow_add 2 (m' + 1) n
          rw [hbb, hGeq, hpow]
          have h2m := two_pow_ne_zero_rat (m' + 1)
          have h2n := two_pow_ne_zero_rat n
          field_simp [h2m, h2n]; push_cast; ring
        have hk_eq : m' + 1 + n = k + 1 := by
          rw [hbb_frac, rat_den_eq_pow_of_odd hodd'] at hk
          exact Nat.pow_right_injective (by omega : 1 < 2) hk
        have hnum_lo : -(n : Int) * (2 : Int) ^ (m' + 1) + 1 ≤ a := by
          have hlt' : -(n : ℚ) * (2 : ℚ) ^ (m' + 1) < (a : ℚ) :=
            (lt_div_iff₀ (two_pow_pos_rat (m' + 1))).mp (hGeq ▸ hlo)
          have hint' : -(n : Int) * (2 : Int) ^ (m' + 1) < a := by exact_mod_cast hlt'
          omega
        have hnum_hi : a + 1 ≤ (-(n : Int) + 1) * (2 : Int) ^ (m' + 1) := by
          have hlt' : (a : ℚ) < (-(n : ℚ) + 1) * (2 : ℚ) ^ (m' + 1) :=
            (div_lt_iff₀ (two_pow_pos_rat (m' + 1))).mp (hGeq ▸ hhi)
          have hint' : a < (-(n : Int) + 1) * (2 : Int) ^ (m' + 1) := by exact_mod_cast hlt'
          omega
        have hlo_step : -(n : ℚ) ≤ rbVal G - 1 / (2 : ℚ) ^ (m' + 1) := by
          rw [hGeq, ← sub_div, le_div_iff₀ (two_pow_pos_rat (m' + 1))]
          have : -(n : ℚ) * (2 : ℚ) ^ (m' + 1) + 1 ≤ (a : ℚ) := by exact_mod_cast hnum_lo
          linarith
        have hhi_step : rbVal G + 1 / (2 : ℚ) ^ (m' + 1) ≤ -(n : ℚ) + 1 := by
          rw [hGeq, ← add_div, div_le_iff₀ (two_pow_pos_rat (m' + 1))]
          have : (a : ℚ) + 1 ≤ (-(n : ℚ) + 1) * (2 : ℚ) ^ (m' + 1) := by exact_mod_cast hnum_hi
          linarith
        rcases hfrac m' hm with ⟨⟨G₁, hG₁, hle₁⟩, ⟨G₂, hG₂, hle₂⟩⟩
        refine ⟨⟨.blue G₁, mem_left_blue hG₁, ?_⟩, ⟨.blue G₂, mem_right_blue hG₂, ?_⟩⟩
        · change berlekampBlue (rbVal G) - 1 / (2 : ℚ) ^ (k + 1) ≤ berlekampBlue (rbVal G₁)
          have hG₁_lo : -(n : ℚ) ≤ rbVal G₁ := _root_.le_trans hlo_step hle₁
          have hG₁_hi : rbVal G₁ ≤ -(n : ℚ) + 1 := le_of_lt (lt_trans (hL G₁ hG₁) hhi)
          have hpow_mn : (2 : ℚ) ^ (m' + 1 + n) = (2 : ℚ) ^ (m' + 1) * (2 : ℚ) ^ n := pow_add 2 (m' + 1) n
          rw [berlekampBlue_eq_interval hn1 hG₁_lo hG₁_hi, hbb, ← hk_eq, hpow_mn]
          have hdiv : ((rbVal G - 1 / (2 : ℚ) ^ (m' + 1)) + (n : ℚ) + 1) / (2 : ℚ) ^ n =
              (rbVal G + (n : ℚ) + 1) / (2 : ℚ) ^ n - 1 / ((2 : ℚ) ^ (m' + 1) * (2 : ℚ) ^ n) := by
            have h2m := two_pow_ne_zero_rat (m' + 1)
            have h2n := two_pow_ne_zero_rat n
            field_simp [h2m, h2n]; ring
          rw [← hdiv]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (two_pow_pos_rat n))
        · change berlekampBlue (rbVal G₂) ≤ berlekampBlue (rbVal G) + 1 / (2 : ℚ) ^ (k + 1)
          have hG₂_lo : -(n : ℚ) ≤ rbVal G₂ := le_of_lt (lt_trans hlo (hR G₂ hG₂))
          have hG₂_hi : rbVal G₂ ≤ -(n : ℚ) + 1 := _root_.le_trans hle₂ hhi_step
          have hpow_mn : (2 : ℚ) ^ (m' + 1 + n) = (2 : ℚ) ^ (m' + 1) * (2 : ℚ) ^ n := pow_add 2 (m' + 1) n
          rw [berlekampBlue_eq_interval hn1 hG₂_lo hG₂_hi, hbb, ← hk_eq, hpow_mn]
          have hdiv : ((rbVal G + 1 / (2 : ℚ) ^ (m' + 1)) + (n : ℚ) + 1) / (2 : ℚ) ^ n =
              (rbVal G + (n : ℚ) + 1) / (2 : ℚ) ^ n + 1 / ((2 : ℚ) ^ (m' + 1) * (2 : ℚ) ^ n) := by
            have h2m := two_pow_ne_zero_rat (m' + 1)
            have h2n := two_pow_ne_zero_rat n
            field_simp [h2m, h2n]; ring
          rw [← hdiv]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (two_pow_pos_rat n))
  · intro hden1
    refine ⟨fun _ => ?_, fun hlt => absurd (berlekampBlue_pos (rbVal G)) (not_lt_of_gt hlt)⟩
    by_cases h0 : 0 ≤ rbVal G
    · have hbb : berlekampBlue (rbVal G) = rbVal G + 1 := by simp [berlekampBlue, h0]
      rcases lt_or_eq_of_le h0 with hp | heq
      · have hdenG1 : (rbVal G).den = 1 := by
          rcases hdy with ⟨m, hm⟩
          cases m with
          | zero => simpa using hm
          | succ m' =>
            exfalso
            set a := (rbVal G).num
            have hGeq : rbVal G = (a : ℚ) / (2 : ℚ) ^ (m' + 1) := rat_eq_num_div_pow hm
            have hcop : Nat.Coprime a.natAbs (2 ^ (m' + 1)) := by
              rw [← hm]; exact (rbVal G).reduced
            have hodd : a % 2 ≠ 0 := by
              intro h2
              have hd2 : 2 ∣ a.natAbs := by
                have : (2 : Int) ∣ a := Int.dvd_of_emod_eq_zero h2
                rw [← Int.natAbs_dvd_natAbs] at this; simpa using this
              have := Nat.dvd_gcd hd2 (dvd_pow_self 2 (Nat.succ_ne_zero m'))
              rw [hcop.gcd_eq_one] at this; omega
            have hodd' : (a + (2 : Int) ^ (m' + 1)) % 2 ≠ 0 := by
              have hev : ((2 : Int) ^ (m' + 1)) % 2 = 0 := by rw [pow_succ]; omega
              omega
            have hsum : berlekampBlue (rbVal G) =
                (((a + (2 : Int) ^ (m' + 1) : Int) : ℚ) / (2 : ℚ) ^ (m' + 1)) := by
              have h2m := two_pow_ne_zero_rat (m' + 1)
              rw [hbb, hGeq]; field_simp [h2m]; push_cast; ring
            change (berlekampBlue (rbVal G)).den = 1 at hden1
            rw [hsum, rat_den_eq_pow_of_odd hodd'] at hden1
            have : 2 ^ (m' + 1) ≥ 2 := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m'); omega
            omega
        rcases (hint hdenG1).1 hp with ⟨G₁, hG₁, hle₁⟩
        have hG₁_nonneg : 0 ≤ rbVal G₁ := by
          have hnum1 : 1 ≤ (rbVal G).num := by
            have := Rat.num_pos.mpr hp; omega
          have hGint : rbVal G = ((rbVal G).num : ℚ) := by
            simpa [hdenG1] using (Rat.num_div_den (rbVal G)).symm
          have : (0 : ℚ) ≤ rbVal G - 1 := by
            rw [hGint]; have : (1 : ℚ) ≤ ((rbVal G).num : ℚ) := by exact_mod_cast hnum1
            linarith
          exact _root_.le_trans this hle₁
        refine ⟨.blue G₁, mem_left_blue hG₁, ?_⟩
        simp only [rbVal, berlekampBlue, h0, hG₁_nonneg, ↓reduceIte]
        linarith
      · refine ⟨.zero, by simp [leftMoves], ?_⟩
        change berlekampBlue (rbVal G) - 1 ≤ 0
        rw [hbb, ← heq]; norm_num
    · exfalso
      have hlt1 : berlekampBlue (rbVal G) < 1 := berlekampBlue_lt_one_of_neg (lt_of_not_ge h0)
      have hpos1 : 0 < berlekampBlue (rbVal G) := berlekampBlue_pos (rbVal G)
      change (berlekampBlue (rbVal G)).den = 1 at hden1
      have hEq : berlekampBlue (rbVal G) = ((berlekampBlue (rbVal G)).num : ℚ) := by
        simpa [hden1] using (Rat.num_div_den (berlekampBlue (rbVal G))).symm
      rw [hEq] at hpos1 hlt1
      have h1 : (0 : Int) < (berlekampBlue (rbVal G)).num := by exact_mod_cast hpos1
      have h2 : (berlekampBlue (rbVal G)).num < 1 := by exact_mod_cast hlt1
      omega

private theorem rbVal_spec : ∀ G : HForest, IsRedBlue G → RBSpec G
  | .zero, _ => by
    refine ⟨isDyadic_zero, fun _ h => by simp [leftMoves] at h,
      fun _ h => by simp [rightMoves] at h, ?_, ?_⟩
    · intro k hk
      simp [rbVal] at hk
      have : 2 ^ (k + 1) ≥ 2 := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      omega
    · intro _
      exact ⟨fun h => by simp [rbVal] at h, fun h => by simp [rbVal] at h⟩
  | .green _, h => False.elim h
  | .blue G, hG => rbSpec_blue (rbVal_spec G hG)
  | .red G, hG => by
    have h1 := rbSpec_neg (G := .blue (neg G)) (isRedBlue_neg hG)
      (rbSpec_blue (rbSpec_neg hG (rbVal_spec G hG)))
    simpa [neg, neg_neg] using h1
  | .add G H, ⟨hG, hH⟩ => by
    have hsG := rbVal_spec G hG
    have hsH := rbVal_spec H hH
    rcases hsG with ⟨hdyG, hLG, hRG, hfracG, hintG⟩
    rcases hsH with ⟨hdyH, hLH, hRH, hfracH, hintH⟩
    refine ⟨isDyadic_add hdyG hdyH, ?_, ?_, ?_, ?_⟩
    · intro X hX
      simp only [leftMoves, List.mem_append, List.mem_map] at hX
      rcases hX with ⟨G', hG', rfl⟩ | ⟨H', hH', rfl⟩
      · change rbVal G' + rbVal H < rbVal G + rbVal H; linarith [hLG G' hG']
      · change rbVal G + rbVal H' < rbVal G + rbVal H; linarith [hLH H' hH']
    · intro X hX
      simp only [rightMoves, List.mem_append, List.mem_map] at hX
      rcases hX with ⟨G', hG', rfl⟩ | ⟨H', hH', rfl⟩
      · change rbVal G + rbVal H < rbVal G' + rbVal H; linarith [hRG G' hG']
      · change rbVal G + rbVal H < rbVal G + rbVal H'; linarith [hRH H' hH']
    · intro k hk
      rcases hdyG with ⟨m₁, hm₁⟩
      rcases hdyH with ⟨m₂, hm₂⟩
      have hmax : k + 1 ≤ max m₁ m₂ := by
        have hsum_dy : (rbVal G + rbVal H).den ∣ 2 ^ (max m₁ m₂) := by
          set M := max m₁ m₂
          set a₁ := (rbVal G).num
          set a₂ := (rbVal H).num
          have hGeq : rbVal G = (a₁ : ℚ) / (2 : ℚ) ^ m₁ := rat_eq_num_div_pow hm₁
          have hHeq : rbVal H = (a₂ : ℚ) / (2 : ℚ) ^ m₂ := rat_eq_num_div_pow hm₂
          have h1 : rbVal G + rbVal H =
              (((a₁ * (2 : Int) ^ (M - m₁) + a₂ * (2 : Int) ^ (M - m₂) : Int) : ℚ) /
                (2 : ℚ) ^ M) := by
            rw [hGeq, hHeq]
            have hm1M : m₁ + (M - m₁) = M := Nat.add_sub_of_le (le_max_left _ _)
            have hm2M : m₂ + (M - m₂) = M := Nat.add_sub_of_le (le_max_right _ _)
            have p1 : (2 : ℚ) ^ M = (2 : ℚ) ^ m₁ * (2 : ℚ) ^ (M - m₁) := by rw [← pow_add, hm1M]
            have p2 : (2 : ℚ) ^ M = (2 : ℚ) ^ m₂ * (2 : ℚ) ^ (M - m₂) := by rw [← pow_add, hm2M]
            have h2a := two_pow_ne_zero_rat m₁
            have h2b := two_pow_ne_zero_rat m₂
            have h2M := two_pow_ne_zero_rat M
            field_simp [h2a, h2b, h2M]
            push_cast
            rw [add_mul]
            have t1 : (a₁ : ℚ) * (2 : ℚ) ^ m₂ * (2 : ℚ) ^ M =
                (2 : ℚ) ^ m₁ * (2 : ℚ) ^ m₂ * ((a₁ : ℚ) * (2 : ℚ) ^ (M - m₁)) := by rw [p1]; ring
            have t2 : (2 : ℚ) ^ m₁ * (a₂ : ℚ) * (2 : ℚ) ^ M =
                (2 : ℚ) ^ m₁ * (2 : ℚ) ^ m₂ * ((a₂ : ℚ) * (2 : ℚ) ^ (M - m₂)) := by rw [p2]; ring
            rw [t1, t2]; ring
          have hmul : (rbVal G + rbVal H) * (2 : ℚ) ^ M =
              (((a₁ * (2 : Int) ^ (M - m₁) + a₂ * (2 : Int) ^ (M - m₂) : Int) : ℚ)) := by
            rw [h1, div_mul_cancel₀ _ (two_pow_ne_zero_rat M)]
          set q := rbVal G + rbVal H
          set a : Int := a₁ * (2 : Int) ^ (M - m₁) + a₂ * (2 : Int) ^ (M - m₂)
          have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
          have h2 : (q.num : ℚ) * (2 : ℚ) ^ M = (a : ℚ) * (q.den : ℚ) := by
            calc (q.num : ℚ) * (2 : ℚ) ^ M
                = ((q.num : ℚ) / (q.den : ℚ) * (2 : ℚ) ^ M) * (q.den : ℚ) := by
                  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hq0]
              _ = (a : ℚ) * (q.den : ℚ) := by rw [Rat.num_div_den, hmul]
          have h3 : q.num * (2 : Int) ^ M = a * (q.den : Int) := by exact_mod_cast h2
          have h4 : q.den ∣ q.num.natAbs * 2 ^ M := by
            have : (q.den : Int) ∣ q.num * (2 : Int) ^ M := ⟨a, by rw [h3, mul_comm]⟩
            rw [← Int.natAbs_dvd_natAbs] at this
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          exact (Nat.Coprime.symm q.reduced).dvd_of_dvd_mul_left h4
        change (rbVal G + rbVal H).den = 2 ^ (k + 1) at hk
        rw [hk] at hsum_dy
        exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp hsum_dy
      rcases le_or_gt m₂ m₁ with hge | hlt
      · have hm1_pos : k + 1 ≤ m₁ := by rw [max_eq_left hge] at hmax; exact hmax
        cases m₁ with
        | zero => omega
        | succ r =>
          have hpow_le : 1 / (2 : ℚ) ^ (r + 1) ≤ 1 / (2 : ℚ) ^ (k + 1) := by
            apply one_div_le_one_div_of_le (two_pow_pos_rat (k + 1))
            have : 2 ^ (k + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) hm1_pos
            exact_mod_cast this
          rcases hfracG r hm₁ with ⟨⟨G₁, hG₁, hle₁⟩, ⟨G₂, hG₂, hle₂⟩⟩
          refine ⟨⟨.add G₁ H, mem_left_add_left hG₁, ?_⟩, ⟨.add G₂ H, mem_right_add_left hG₂, ?_⟩⟩
          · change rbVal G + rbVal H - 1 / (2 : ℚ) ^ (k + 1) ≤ rbVal G₁ + rbVal H; linarith
          · change rbVal G₂ + rbVal H ≤ rbVal G + rbVal H + 1 / (2 : ℚ) ^ (k + 1); linarith
      · have hm2_pos : k + 1 ≤ m₂ := by rw [max_eq_right (le_of_lt hlt)] at hmax; exact hmax
        cases m₂ with
        | zero => omega
        | succ r =>
          have hpow_le : 1 / (2 : ℚ) ^ (r + 1) ≤ 1 / (2 : ℚ) ^ (k + 1) := by
            apply one_div_le_one_div_of_le (two_pow_pos_rat (k + 1))
            have : 2 ^ (k + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) hm2_pos
            exact_mod_cast this
          rcases hfracH r hm₂ with ⟨⟨H₁, hH₁, hle₁⟩, ⟨H₂, hH₂, hle₂⟩⟩
          refine ⟨⟨.add G H₁, mem_left_add_right hH₁, ?_⟩, ⟨.add G H₂, mem_right_add_right hH₂, ?_⟩⟩
          · change rbVal G + rbVal H - 1 / (2 : ℚ) ^ (k + 1) ≤ rbVal G + rbVal H₁; linarith
          · change rbVal G + rbVal H₂ ≤ rbVal G + rbVal H + 1 / (2 : ℚ) ^ (k + 1); linarith
    · intro _
      rcases hdyG with ⟨m₁, hm₁⟩
      rcases hdyH with ⟨m₂, hm₂⟩
      cases m₁ with
      | succ r =>
        have hpow_le : 1 / (2 : ℚ) ^ (r + 1) ≤ 1 := by
          rw [div_le_one (two_pow_pos_rat (r + 1))]
          have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
          exact_mod_cast this
        rcases hfracG r hm₁ with ⟨⟨G₁, hG₁, hle₁⟩, ⟨G₂, hG₂, hle₂⟩⟩
        refine ⟨fun _ => ⟨.add G₁ H, mem_left_add_left hG₁, ?_⟩,
                fun _ => ⟨.add G₂ H, mem_right_add_left hG₂, ?_⟩⟩
        · change rbVal G + rbVal H - 1 ≤ rbVal G₁ + rbVal H; linarith
        · change rbVal G₂ + rbVal H ≤ rbVal G + rbVal H + 1; linarith
      | zero =>
        cases m₂ with
        | succ r =>
          have hpow_le : 1 / (2 : ℚ) ^ (r + 1) ≤ 1 := by
            rw [div_le_one (two_pow_pos_rat (r + 1))]
            have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
            exact_mod_cast this
          rcases hfracH r hm₂ with ⟨⟨H₁, hH₁, hle₁⟩, ⟨H₂, hH₂, hle₂⟩⟩
          refine ⟨fun _ => ⟨.add G H₁, mem_left_add_right hH₁, ?_⟩,
                  fun _ => ⟨.add G H₂, mem_right_add_right hH₂, ?_⟩⟩
          · change rbVal G + rbVal H - 1 ≤ rbVal G + rbVal H₁; linarith
          · change rbVal G + rbVal H₂ ≤ rbVal G + rbVal H + 1; linarith
        | zero =>
          have hm1 : (rbVal G).den = 1 := by simpa using hm₁
          have hm2 : (rbVal H).den = 1 := by simpa using hm₂
          refine ⟨fun hpos => ?_, fun hneg => ?_⟩
          · by_cases hGp : 0 < rbVal G
            · rcases (hintG hm1).1 hGp with ⟨G₁, hG₁, hle₁⟩
              exact ⟨.add G₁ H, mem_left_add_left hG₁, by change rbVal G + rbVal H - 1 ≤ rbVal G₁ + rbVal H; linarith⟩
            · have hHp : 0 < rbVal H := by change 0 < rbVal G + rbVal H at hpos; linarith
              rcases (hintH hm2).1 hHp with ⟨H₁, hH₁, hle₁⟩
              exact ⟨.add G H₁, mem_left_add_right hH₁, by change rbVal G + rbVal H - 1 ≤ rbVal G + rbVal H₁; linarith⟩
          · by_cases hGn : rbVal G < 0
            · rcases (hintG hm1).2 hGn with ⟨G₂, hG₂, hle₂⟩
              exact ⟨.add G₂ H, mem_right_add_left hG₂, by change rbVal G₂ + rbVal H ≤ rbVal G + rbVal H + 1; linarith⟩
            · have hHn : rbVal H < 0 := by change rbVal G + rbVal H < 0 at hneg; linarith
              rcases (hintH hm2).2 hHn with ⟨H₂, hH₂, hle₂⟩
              exact ⟨.add G H₂, mem_right_add_right hH₂, by change rbVal G + rbVal H₂ ≤ rbVal G + rbVal H + 1; linarith⟩

private theorem rbVal_eq_zero_of_edgeCount_zero :
    ∀ {G : HForest}, edgeCount G = 0 → rbVal G = 0
  | .zero, _ => rfl
  | .add G H, h => by
    simp [edgeCount] at h
    simp [rbVal, rbVal_eq_zero_of_edgeCount_zero h.1, rbVal_eq_zero_of_edgeCount_zero h.2]
  | .green _, h => by simp [edgeCount] at h
  | .blue _, h => by simp [edgeCount] at h
  | .red _, h => by simp [edgeCount] at h

private theorem part4b_redBlue_aux :
    ∀ (n : Nat) (G H : HForest),
      edgeCount G + edgeCount H ≤ n →
      IsRedBlue G → IsRedBlue H → (Le G H ↔ rbVal G ≤ rbVal H)
  | 0, G, H, hn, _, _ => by
    have hGz : rbVal G = 0 := rbVal_eq_zero_of_edgeCount_zero (by omega)
    have hHz : rbVal H = 0 := rbVal_eq_zero_of_edgeCount_zero (by omega)
    rw [hGz, hHz]
    constructor
    · intro _; exact _root_.le_refl 0
    · intro _
      rw [le_iff]
      refine ⟨fun G' hG' => ?_, fun H' hH' => ?_⟩
      · have := edgeCount_lt_of_mem_leftMoves hG'; omega
      · have := edgeCount_lt_of_mem_rightMoves hH'; omega
  | n + 1, G, H, hn, hG, hH => by
    rcases rbVal_spec G hG with ⟨⟨k, hk⟩, hLG, hRG, hfracG, hintG⟩
    rcases rbVal_spec H hH with ⟨⟨m, hm⟩, hLH, hRH, hfracH, hintH⟩
    constructor
    · intro hle
      by_contra hnot
      have hlt : rbVal H < rbVal G := lt_of_not_ge hnot
      have hstep : (∃ G' ∈ leftMoves G, rbVal H ≤ rbVal G') ∨
          (∃ H' ∈ rightMoves H, rbVal H' ≤ rbVal G) := by
        rcases lt_trichotomy m k with hmk | rfl | hkm
        · cases k with
          | zero => omega
          | succ k' =>
            have hle_diff : rbVal H ≤ rbVal G - 1 / (2 : ℚ) ^ (k' + 1) := by
              set aG := (rbVal G).num
              set aH := (rbVal H).num
              have hGeq : rbVal G = (aG : ℚ) / (2 : ℚ) ^ (k' + 1) := rat_eq_num_div_pow hk
              have hHeq : rbVal H = (aH : ℚ) / (2 : ℚ) ^ m := rat_eq_num_div_pow hm
              rw [hGeq, hHeq, ← sub_div]
              have hpow : (2 : ℚ) ^ (k' + 1) = (2 : ℚ) ^ m * (2 : ℚ) ^ (k' + 1 - m) := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hmk)]
              have hlt_int : aH * (2 : Int) ^ (k' + 1 - m) < aG := by
                have h1 : (aH : ℚ) / (2 : ℚ) ^ m < (aG : ℚ) / (2 : ℚ) ^ (k' + 1) := by
                  rwa [← hHeq, ← hGeq]
                have h2 : (aH : ℚ) * (2 : ℚ) ^ (k' + 1 - m) < (aG : ℚ) := by
                  rw [hpow, div_lt_div_iff₀ (two_pow_pos_rat m) (mul_pos (two_pow_pos_rat m) (two_pow_pos_rat _))] at h1
                  have hposm := two_pow_pos_rat m
                  nlinarith
                exact_mod_cast h2
              have hle_int : aH * (2 : Int) ^ (k' + 1 - m) ≤ aG - 1 := by omega
              have hle_q : (aH : ℚ) * (2 : ℚ) ^ (k' + 1 - m) ≤ (aG : ℚ) - 1 := by
                exact_mod_cast hle_int
              rw [hpow, div_le_div_iff₀ (two_pow_pos_rat m) (mul_pos (two_pow_pos_rat m) (two_pow_pos_rat _))]
              have hposm := two_pow_pos_rat m
              nlinarith
            rcases (hfracG k' hk).1 with ⟨G', hG', hG'le⟩
            exact Or.inl ⟨G', hG', _root_.le_trans hle_diff hG'le⟩
        · cases m with
          | zero =>
            have hG1 : (rbVal G).den = 1 := by simpa using hk
            have hH1 : (rbVal H).den = 1 := by simpa using hm
            have hGint : rbVal G = ((rbVal G).num : ℚ) := by simpa [hG1] using (Rat.num_div_den (rbVal G)).symm
            have hHint : rbVal H = ((rbVal H).num : ℚ) := by simpa [hH1] using (Rat.num_div_den (rbVal H)).symm
            have hlt_i : (rbVal H).num < (rbVal G).num := by
              rw [hGint, hHint] at hlt; exact_mod_cast hlt
            have hle_q : rbVal H ≤ rbVal G - 1 := by
              rw [hGint, hHint]; have : (rbVal H).num ≤ (rbVal G).num - 1 := by omega
              exact_mod_cast this
            by_cases hGp : 0 < rbVal G
            · rcases (hintG hG1).1 hGp with ⟨G', hG', hG'le⟩
              exact Or.inl ⟨G', hG', _root_.le_trans hle_q hG'le⟩
            · have hHn : rbVal H < 0 := by linarith
              rcases (hintH hH1).2 hHn with ⟨H', hH', hH'le⟩
              exact Or.inr ⟨H', hH', by linarith⟩
          | succ k' =>
            have hle_diff : rbVal H ≤ rbVal G - 1 / (2 : ℚ) ^ (k' + 1) := by
              set aG := (rbVal G).num
              set aH := (rbVal H).num
              have hGeq : rbVal G = (aG : ℚ) / (2 : ℚ) ^ (k' + 1) := rat_eq_num_div_pow hk
              have hHeq : rbVal H = (aH : ℚ) / (2 : ℚ) ^ (k' + 1) := rat_eq_num_div_pow hm
              rw [hGeq, hHeq, ← sub_div]
              have hlt_i : aH < aG := by
                have h1 : (aH : ℚ) / (2 : ℚ) ^ (k' + 1) < (aG : ℚ) / (2 : ℚ) ^ (k' + 1) := by
                  rwa [← hHeq, ← hGeq]
                have h2 := (div_lt_div_iff_of_pos_right (two_pow_pos_rat (k' + 1))).mp h1
                exact_mod_cast h2
              have hle_q : (aH : ℚ) ≤ (aG : ℚ) - 1 := by
                have : aH ≤ aG - 1 := by omega
                exact_mod_cast this
              exact div_le_div_of_nonneg_right hle_q (le_of_lt (two_pow_pos_rat (k' + 1)))
            rcases (hfracG k' hk).1 with ⟨G', hG', hG'le⟩
            exact Or.inl ⟨G', hG', _root_.le_trans hle_diff hG'le⟩
        · cases m with
          | zero => omega
          | succ m' =>
            have hle_diff : rbVal H + 1 / (2 : ℚ) ^ (m' + 1) ≤ rbVal G := by
              set aG := (rbVal G).num
              set aH := (rbVal H).num
              have hGeq : rbVal G = (aG : ℚ) / (2 : ℚ) ^ k := rat_eq_num_div_pow hk
              have hHeq : rbVal H = (aH : ℚ) / (2 : ℚ) ^ (m' + 1) := rat_eq_num_div_pow hm
              rw [hGeq, hHeq, ← add_div]
              have hpow : (2 : ℚ) ^ (m' + 1) = (2 : ℚ) ^ k * (2 : ℚ) ^ (m' + 1 - k) := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm)]
              have hlt_int : aH < aG * (2 : Int) ^ (m' + 1 - k) := by
                have h1 : (aH : ℚ) / (2 : ℚ) ^ (m' + 1) < (aG : ℚ) / (2 : ℚ) ^ k := by
                  rwa [← hHeq, ← hGeq]
                have h2 : (aH : ℚ) < (aG : ℚ) * (2 : ℚ) ^ (m' + 1 - k) := by
                  rw [hpow, div_lt_div_iff₀ (mul_pos (two_pow_pos_rat k) (two_pow_pos_rat _)) (two_pow_pos_rat k)] at h1
                  have hposk := two_pow_pos_rat k
                  nlinarith
                exact_mod_cast h2
              have hle_int : aH + 1 ≤ aG * (2 : Int) ^ (m' + 1 - k) := by omega
              have hle_q : (aH : ℚ) + 1 ≤ (aG : ℚ) * (2 : ℚ) ^ (m' + 1 - k) := by
                exact_mod_cast hle_int
              rw [hpow, div_le_div_iff₀ (mul_pos (two_pow_pos_rat k) (two_pow_pos_rat _)) (two_pow_pos_rat k)]
              have hposk := two_pow_pos_rat k
              nlinarith
            rcases (hfracH m' hm).2 with ⟨H', hH', hH'le⟩
            exact Or.inr ⟨H', hH', _root_.le_trans hH'le hle_diff⟩
      rcases hstep with ⟨G', hG', hle'⟩ | ⟨H', hH', hle'⟩
      · have hlt' := edgeCount_lt_of_mem_leftMoves hG'
        have hLe' : Le H G' :=
          (part4b_redBlue_aux n H G' (by omega) hH (isRedBlue_of_mem_leftMoves hG hG')).mpr hle'
        exact not_le_of_leftMove hG' hLe' hle
      · have hlt' := edgeCount_lt_of_mem_rightMoves hH'
        have hLe' : Le H' G :=
          (part4b_redBlue_aux n H' G (by omega) (isRedBlue_of_mem_rightMoves hH hH') hG).mpr hle'
        exact not_le_of_rightMove hH' hLe' hle
    · intro hval
      rw [le_iff]
      refine ⟨fun G' hG' hle' => ?_, fun H' hH' hle' => ?_⟩
      · have hlt' := edgeCount_lt_of_mem_leftMoves hG'
        have h1 : rbVal H ≤ rbVal G' :=
          (part4b_redBlue_aux n H G' (by omega) hH (isRedBlue_of_mem_leftMoves hG hG')).mp hle'
        have h2 := hLG G' hG'
        linarith
      · have hlt' := edgeCount_lt_of_mem_rightMoves hH'
        have h1 : rbVal H' ≤ rbVal G :=
          (part4b_redBlue_aux n H' G (by omega) (isRedBlue_of_mem_rightMoves hH hH') hG).mp hle'
        have h2 := hRH H' hH'
        linarith

private theorem part4b_redBlue (G H : HForest) (hG : IsRedBlue G) (hH : IsRedBlue H) :
    Le G H ↔ rbVal G ≤ rbVal H :=
  part4b_redBlue_aux (edgeCount G + edgeCount H) G H (Nat.le_refl _) hG hH

/-! ### Section 5: Strict Richness of Three-Color Forest Hackenbush (`up := *:1 + *`) -/

private theorem isRedBlue_redChain : ∀ n : Nat, IsRedBlue (redChain n)
  | 0 => trivial
  | n + 1 => isRedBlue_redChain n

private theorem isRedBlue_invPow2 (n : Nat) : IsRedBlue (invPow2 n) :=
  isRedBlue_redChain n

private theorem rbVal_redChain : ∀ n : Nat, rbVal (redChain n) = -(n : ℚ)
  | 0 => by simp [redChain, rbVal]
  | n + 1 => by
    simp only [redChain, rbVal]
    rw [rbVal_redChain n, _root_.neg_neg]
    have h0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    simp only [berlekampBlue, h0, ↓reduceIte]
    push_cast; ring

private theorem rbVal_invPow2 (n : Nat) : rbVal (invPow2 n) = 1 / (2 : ℚ) ^ n := by
  simp only [invPow2, rbVal, rbVal_redChain]
  cases n with
  | zero => simp [berlekampBlue]
  | succ k =>
    have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [berlekampBlue_eq_interval hn1 (_root_.le_refl _) (by linarith)]
    rw [neg_add_cancel, zero_add]

private theorem mem_rightMoves_redChain :
    ∀ {n : Nat} {X : HForest}, X ∈ rightMoves (redChain n) → ∃ k < n, X = redChain k
  | 0, X, h => by simp [redChain, rightMoves] at h
  | n + 1, X, h => by
    simp only [redChain, rightMoves, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨Y, hY, rfl⟩
    · exact ⟨0, Nat.zero_lt_succ n, rfl⟩
    · rcases mem_rightMoves_redChain hY with ⟨k, hk, rfl⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, rfl⟩

private theorem mem_rightMoves_invPow2 {n : Nat} {X : HForest} (h : X ∈ rightMoves (invPow2 n)) :
    ∃ k < n, X = invPow2 k := by
  simp only [invPow2, rightMoves, List.mem_map] at h
  rcases h with ⟨Y, hY, rfl⟩
  rcases mem_rightMoves_redChain hY with ⟨k, hk, rfl⟩
  exact ⟨k, hk, rfl⟩

private theorem lt_zero_up :
    Lt .zero (.add (.green (.blue .zero)) (.green .zero)) := by
  set up := HForest.add (.green (.blue .zero)) (.green .zero)
  constructor
  · rw [le_iff]
    refine ⟨fun X hX => by simp [leftMoves] at hX, fun Y hY hle => ?_⟩
    simp [up, rightMoves] at hY
    rcases hY with rfl | rfl
    · exact not_le_of_leftMove (mem_left_add_right (by simp [leftMoves]))
        (equiv_add_zero .zero).2 hle
    · exact not_le_of_leftMove (mem_left_add_left (by simp [leftMoves]))
        (equiv_add_zero .zero).2 hle
  · intro hle
    have hmem : HForest.add (.green .zero) (.green .zero) ∈ leftMoves up :=
      mem_left_add_left (mem_left_green (by simp [leftMoves]))
    exact not_le_of_leftMove hmem (equiv_add_self_of_isPureGreen (G := .green .zero) trivial).2 hle

private theorem lt_star_invPow2 :
    ∀ n : Nat, Lt (.green .zero) (invPow2 n)
  | n => by
    constructor
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp [leftMoves] at hX
        rcases hX with rfl
        exact not_le_blue_zero (redChain n) hle
      · rcases mem_rightMoves_invPow2 hY with ⟨k, _, rfl⟩
        exact not_le_of_rightMove (by simp [rightMoves]) (le_zero_blue (redChain k)) hle
    · intro hle
      exact not_le_of_rightMove (by simp [rightMoves]) (le_zero_blue (redChain n)) hle

private theorem lt_flower_invPow2 :
    ∀ n : Nat, Lt (.green (.blue .zero)) (invPow2 n)
  | n => by
    constructor
    · rw [le_iff]
      refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
      · simp [leftMoves] at hX
        rcases hX with rfl | rfl
        · exact not_le_blue_zero (redChain n) hle
        · exact (lt_star_invPow2 n).2 hle
      · rcases mem_rightMoves_invPow2 hY with ⟨k, _, rfl⟩
        exact not_le_of_rightMove (by simp [rightMoves]) (le_zero_blue (redChain k)) hle
    · intro hle
      exact not_le_of_rightMove (by simp [rightMoves]) (le_zero_blue (redChain n)) hle

private theorem lt_up_invPow2 :
    ∀ n : Nat, Lt (.add (.green (.blue .zero)) (.green .zero)) (invPow2 n)
  | n => by
    set up := HForest.add (.green (.blue .zero)) (.green .zero)
    have hnot : ∀ m : Nat, ¬ Le (invPow2 m) up := fun m hle => by
      have hmem : HForest.add .zero (.green .zero) ∈ rightMoves up :=
        mem_right_add_left (by simp [rightMoves])
      exact not_le_of_rightMove hmem
        (le_trans (equiv_zero_add (.green .zero)).1 (lt_star_invPow2 m).1) hle
    refine ⟨?_, hnot n⟩
    rw [le_iff]
    refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
    · simp [up, leftMoves] at hX
      rcases hX with rfl | rfl | rfl
      · exact (lt_star_invPow2 n).2 (le_trans hle (equiv_zero_add _).1)
      · exact not_le_blue_zero (redChain n)
          (le_trans hle (equiv_add_self_of_isPureGreen (G := .green .zero) trivial).1)
      · exact (lt_flower_invPow2 n).2 (le_trans hle (equiv_add_zero _).1)
    · rcases mem_rightMoves_invPow2 hY with ⟨k, _, rfl⟩
      exact hnot k hle

private theorem lt_up_add_flower_invPow2 :
    ∀ n : Nat,
      Lt (.add (.add (.green (.blue .zero)) (.green .zero)) (.green (.blue .zero))) (invPow2 n)
  | n => by
    set up := HForest.add (.green (.blue .zero)) (.green .zero)
    set fl := HForest.green (.blue .zero)
    have hnot : ∀ m : Nat, ¬ Le (invPow2 m) (.add up fl) := fun m hle => by
      have hmem : HForest.add up .zero ∈ rightMoves (.add up fl) :=
        mem_right_add_right (by simp [fl, rightMoves])
      exact not_le_of_rightMove hmem
        (le_trans (equiv_add_zero up).1 (lt_up_invPow2 m).1) hle
    refine ⟨?_, hnot n⟩
    rw [le_iff]
    refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
    · simp only [leftMoves, List.mem_append, List.mem_map] at hX
      rcases hX with ⟨U', hU', rfl⟩ | ⟨F', hF', rfl⟩
      · simp [up, leftMoves] at hU'
        rcases hU' with rfl | rfl | rfl
        · have heq : Equiv (.add (.add .zero (.green .zero)) fl) up :=
            equiv_trans (equiv_add (equiv_zero_add (.green .zero)) (equiv_refl fl))
              (equiv_add_comm (.green .zero) fl)
          exact (lt_up_invPow2 n).2 (le_trans hle heq.1)
        · have heq : Equiv (.add (.add (.green .zero) (.green .zero)) fl) fl :=
            equiv_trans (equiv_add (equiv_add_self_of_isPureGreen (G := .green .zero) trivial)
              (equiv_refl fl)) (equiv_zero_add fl)
          exact (lt_flower_invPow2 n).2 (le_trans hle heq.1)
        · have hmem : HForest.add (.add .zero .zero) fl ∈ rightMoves (.add (.add fl .zero) fl) :=
            mem_right_add_left (mem_right_add_left (by simp [fl, rightMoves]))
          have h1 : Le (.add (.add .zero .zero) fl) (invPow2 n) :=
            le_trans (equiv_trans (equiv_add (equiv_add_zero .zero) (equiv_refl fl))
              (equiv_zero_add fl)).1 (lt_flower_invPow2 n).1
          exact not_le_of_rightMove hmem h1 hle
      · simp [fl, leftMoves] at hF'
        rcases hF' with rfl | rfl
        · exact (lt_up_invPow2 n).2 (le_trans hle (equiv_add_zero up).1)
        · have heq : Equiv (.add up (.green .zero)) fl :=
            equiv_trans (equiv_add_assoc fl (.green .zero) (.green .zero))
              (equiv_trans (equiv_add (equiv_refl fl)
                (equiv_add_self_of_isPureGreen (G := .green .zero) trivial))
                (equiv_add_zero fl))
          exact (lt_flower_invPow2 n).2 (le_trans hle heq.1)
    · rcases mem_rightMoves_invPow2 hY with ⟨k, _, rfl⟩
      exact hnot k hle

private theorem lt_two_up_invPow2 :
    ∀ n : Nat,
      Lt (.add (.add (.green (.blue .zero)) (.green .zero))
               (.add (.green (.blue .zero)) (.green .zero))) (invPow2 n)
  | n => by
    set up := HForest.add (.green (.blue .zero)) (.green .zero)
    set fl := HForest.green (.blue .zero)
    have hnot : ∀ m : Nat, ¬ Le (invPow2 m) (.add up up) := fun m hle => by
      have hmem : HForest.add up (.add .zero (.green .zero)) ∈ rightMoves (.add up up) :=
        mem_right_add_right (mem_right_add_left (by simp [rightMoves]))
      have heq : Equiv (.add up (.add .zero (.green .zero))) fl :=
        equiv_trans (equiv_add (equiv_refl up) (equiv_zero_add (.green .zero)))
          (equiv_trans (equiv_add_assoc fl (.green .zero) (.green .zero))
            (equiv_trans (equiv_add (equiv_refl fl)
              (equiv_add_self_of_isPureGreen (G := .green .zero) trivial))
              (equiv_add_zero fl)))
      exact not_le_of_rightMove hmem (le_trans heq.1 (lt_flower_invPow2 m).1) hle
    refine ⟨?_, hnot n⟩
    rw [le_iff]
    refine ⟨fun X hX hle => ?_, fun Y hY hle => ?_⟩
    · simp only [leftMoves, List.mem_append, List.mem_map] at hX
      have hside : ∀ U' ∈ leftMoves up, ¬ Le (invPow2 n) (.add up U') := fun U' hU' hle' => by
        simp [up, leftMoves] at hU'
        rcases hU' with rfl | rfl | rfl
        · have heq : Equiv (.add up (.add .zero (.green .zero))) fl :=
            equiv_trans (equiv_add (equiv_refl up) (equiv_zero_add (.green .zero)))
              (equiv_trans (equiv_add_assoc fl (.green .zero) (.green .zero))
                (equiv_trans (equiv_add (equiv_refl fl)
                  (equiv_add_self_of_isPureGreen (G := .green .zero) trivial))
                  (equiv_add_zero fl)))
          exact (lt_flower_invPow2 n).2 (le_trans hle' heq.1)
        · have heq : Equiv (.add up (.add (.green .zero) (.green .zero))) up :=
            equiv_trans (equiv_add (equiv_refl up)
              (equiv_add_self_of_isPureGreen (G := .green .zero) trivial))
              (equiv_add_zero up)
          exact (lt_up_invPow2 n).2 (le_trans hle' heq.1)
        · have heq : Equiv (.add up (.add fl .zero)) (.add up fl) :=
            equiv_add (equiv_refl up) (equiv_add_zero fl)
          exact (lt_up_add_flower_invPow2 n).2 (le_trans hle' heq.1)
      rcases hX with ⟨U', hU', rfl⟩ | ⟨U', hU', rfl⟩
      · exact hside U' hU' (le_trans hle (equiv_add_comm U' up).1)
      · exact hside U' hU' hle
    · rcases mem_rightMoves_invPow2 hY with ⟨k, _, rfl⟩
      exact hnot k hle

private theorem part5_richness :
    let up := HForest.add (.green (.blue .zero)) (.green .zero)
    Lt .zero up ∧
    (∀ n : Nat, Lt up (invPow2 n)) ∧
    (∀ R G : HForest, IsRedBlue R → IsPureGreen G → ¬ Equiv up (.add R G)) := by
  dsimp only
  set up := HForest.add (.green (.blue .zero)) (.green .zero)
  refine ⟨lt_zero_up, lt_up_invPow2, fun R G hR hG heq => ?_⟩
  have h2up : Equiv (.add up up) (.add R R) := by
    have e1 := equiv_add heq heq
    have e2 : Equiv (.add (.add R G) (.add R G)) (.add (.add R R) (.add G G)) := by
      have a1 := equiv_add_assoc R G (.add R G)
      have a2 := equiv_add (equiv_refl R) (equiv_symm (equiv_add_assoc G R G))
      have a3 := equiv_add (equiv_refl R) (equiv_add (equiv_add_comm G R) (equiv_refl G))
      have a4 := equiv_add (equiv_refl R) (equiv_add_assoc R G G)
      have a5 := equiv_symm (equiv_add_assoc R R (.add G G))
      exact equiv_trans a1 (equiv_trans a2 (equiv_trans a3 (equiv_trans a4 a5)))
    have e3 := equiv_add (equiv_refl (.add R R)) (equiv_add_self_of_isPureGreen hG)
    have e4 := equiv_add_zero (.add R R)
    exact equiv_trans e1 (equiv_trans e2 (equiv_trans e3 e4))
  by_cases hpos : 0 < rbVal (.add R R)
  · set q := rbVal (.add R R)
    have hnum1 : 1 ≤ q.num := by have := Rat.num_pos.mpr hpos; omega
    have hden_le : (q.den : ℚ) ≤ (2 : ℚ) ^ q.den := by
      have : q.den ≤ 2 ^ q.den := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have hinv : rbVal (invPow2 q.den) ≤ q := by
      rw [rbVal_invPow2]
      calc 1 / (2 : ℚ) ^ q.den
          ≤ 1 / (q.den : ℚ) := one_div_le_one_div_of_le (Nat.cast_pos.mpr q.den_pos) hden_le
        _ ≤ (q.num : ℚ) / (q.den : ℚ) := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q.den)
            exact_mod_cast hnum1
        _ = q := Rat.num_div_den q
    have hle1 : Le (invPow2 q.den) (.add R R) :=
      (part4b_redBlue (invPow2 q.den) (.add R R) (isRedBlue_invPow2 q.den) ⟨hR, hR⟩).mpr hinv
    exact (lt_two_up_invPow2 q.den).2 (le_trans hle1 h2up.2)
  · have hle0 : rbVal (.add R R) ≤ rbVal .zero := by
      simpa [rbVal] using le_of_not_gt hpos
    have hle1 : Le (.add R R) .zero :=
      (part4b_redBlue (.add R R) .zero ⟨hR, hR⟩ trivial).mpr hle0
    have hle2 : Le (.add up up) .zero := le_trans h2up.1 hle1
    have hle3 : Le up .zero := by
      have h1 : Le (.add up .zero) (.add up up) := le_add (le_refl up) lt_zero_up.1
      exact le_trans (equiv_add_zero up).2 (le_trans h1 hle2)
    exact lt_zero_up.2 hle3

end OMA.P_mo_267112

theorem OMA.solution : type_of% @OMA.S_mo_267112.main :=
  ⟨OMA.P_mo_267112.part1_colon,
   OMA.P_mo_267112.part2_flower,
   OMA.P_mo_267112.part3_two_layer,
   OMA.P_mo_267112.part4a_green,
   OMA.P_mo_267112.part4b_redBlue,
   OMA.P_mo_267112.part5_richness⟩
