import OMAStatements.S_mo_136421

namespace OMA.P_mo_136421

open OMA.S_mo_136421

/-! ### Section 1: Basic `sumN`, `rangeSum`, `dpMat`, and `rectSum` lemmas -/

private lemma sumN_congr (f g : Nat → Int) (lo k : Nat)
    (h : ∀ i, i < k → f (lo + i) = g (lo + i)) :
    sumN f lo k = sumN g lo k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [sumN]
      rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private lemma sumN_eq_zero (f : Nat → Int) (lo k : Nat)
    (h : ∀ i, i < k → f (lo + i) = 0) :
    sumN f lo k = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [sumN]
      rw [ih (fun i hi => h i (by omega)), h m (by omega)]
      omega

private lemma sumN_add_fn (f g : Nat → Int) (lo k : Nat) :
    sumN (fun i => f i + g i) lo k = sumN f lo k + sumN g lo k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [sumN]
      rw [ih]
      omega

private lemma sumN_split (f : Nat → Int) (lo a b : Nat) :
    sumN f lo (a + b) = sumN f lo a + sumN f (lo + a) b := by
  induction b with
  | zero =>
      simp only [Nat.add_zero, sumN, Int.add_zero]
  | succ m ih =>
      have h1 : a + (m + 1) = (a + m) + 1 := by omega
      have h2 : lo + (a + m) = (lo + a) + m := by omega
      rw [h1]
      simp only [sumN]
      rw [ih, h2]
      omega

private lemma rangeSum_eq_zero_of_ge (f : Nat → Int) (lo hi : Nat) (h : hi ≤ lo) :
    rangeSum f lo hi = 0 := by
  unfold rangeSum
  have hsub : hi - lo = 0 := by omega
  rw [hsub]
  rfl

private lemma rangeSum_congr (f g : Nat → Int) (lo hi : Nat)
    (h : ∀ i, lo ≤ i → i < hi → f i = g i) :
    rangeSum f lo hi = rangeSum g lo hi := by
  unfold rangeSum
  apply sumN_congr
  intro i hi'
  exact h (lo + i) (by omega) (by omega)

private lemma rangeSum_eq_zero (f : Nat → Int) (lo hi : Nat)
    (h : ∀ i, lo ≤ i → i < hi → f i = 0) :
    rangeSum f lo hi = 0 := by
  unfold rangeSum
  apply sumN_eq_zero
  intro i hi'
  exact h (lo + i) (by omega) (by omega)

private lemma rangeSum_split (f : Nat → Int) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    rangeSum f lo hi = rangeSum f lo mid + rangeSum f mid hi := by
  unfold rangeSum
  have hsub : hi - lo = (mid - lo) + (hi - mid) := by omega
  have hadd : lo + (mid - lo) = mid := by omega
  rw [hsub, sumN_split, hadd]

private lemma rangeSum_single (f : Nat → Int) (a : Nat) :
    rangeSum f a (a + 1) = f a := by
  unfold rangeSum
  have hsub : a + 1 - a = 1 := by omega
  rw [hsub]
  simp only [sumN, Nat.add_zero, Int.zero_add]

private lemma dpMat_eval {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n) (i j : Nat) :
    dpMat d p i j =
      if h : i < n then (if (p ⟨i, h⟩).val = j then d ⟨i, h⟩ else 0) else 0 := by
  unfold dpMat
  by_cases hi : i < n
  · rw [dif_pos hi]
    rw [rangeSum_split _ 0 i n (Nat.zero_le i) (Nat.le_of_lt hi)]
    rw [rangeSum_split _ i (i + 1) n (by omega) hi]
    have hL : rangeSum (fun k => diagMat d i k * permMat p k j) 0 i = 0 := by
      apply rangeSum_eq_zero
      intro k _ hk
      unfold diagMat
      rw [dif_pos hi, if_neg (by omega)]
      simp
    have hR : rangeSum (fun k => diagMat d i k * permMat p k j) (i + 1) n = 0 := by
      apply rangeSum_eq_zero
      intro k hk _
      unfold diagMat
      rw [dif_pos hi, if_neg (by omega)]
      simp
    rw [hL, hR, rangeSum_single]
    unfold diagMat permMat
    rw [dif_pos hi, if_pos rfl, dif_pos hi]
    by_cases hp : (p ⟨i, hi⟩).val = j
    · rw [if_pos hp, if_pos hp]; omega
    · rw [if_neg hp, if_neg hp]; simp
  · rw [dif_neg hi]
    apply rangeSum_eq_zero
    intro k _ _
    unfold diagMat
    rw [dif_neg hi]
    simp

private lemma rowSum_eval {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (i c1 c2 : Nat) (_hc : c1 ≤ c2) :
    rangeSum (fun j => dpMat d p i j) c1 c2 =
      if h : i < n then
        (if c1 ≤ (p ⟨i, h⟩).val ∧ (p ⟨i, h⟩).val < c2 then d ⟨i, h⟩ else 0)
      else 0 := by
  by_cases hi : i < n
  · rw [dif_pos hi]
    let col := (p ⟨i, hi⟩).val
    by_cases hcol : c1 ≤ col ∧ col < c2
    · rw [if_pos hcol]
      rw [rangeSum_split _ c1 col c2 hcol.1 (Nat.le_of_lt hcol.2)]
      rw [rangeSum_split _ col (col + 1) c2 (by omega) hcol.2]
      have hL : rangeSum (fun j => dpMat d p i j) c1 col = 0 := by
        apply rangeSum_eq_zero
        intro j _ hj
        rw [dpMat_eval, dif_pos hi, if_neg (by omega)]
      have hR : rangeSum (fun j => dpMat d p i j) (col + 1) c2 = 0 := by
        apply rangeSum_eq_zero
        intro j hj _
        rw [dpMat_eval, dif_pos hi, if_neg (by omega)]
      rw [hL, hR, rangeSum_single, dpMat_eval, dif_pos hi, if_pos rfl]
      omega
    · rw [if_neg hcol]
      apply rangeSum_eq_zero
      intro j hj1 hj2
      rw [dpMat_eval, dif_pos hi, if_neg]
      intro heq
      exact hcol ⟨by omega, by omega⟩
  · rw [dif_neg hi]
    apply rangeSum_eq_zero
    intro j _ _
    rw [dpMat_eval, dif_neg hi]

private lemma rectSum_col_split {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (r1 r2 c1 cm c2 : Nat) (h1 : c1 ≤ cm) (h2 : cm ≤ c2) :
    rectSum d p r1 r2 c1 c2 = rectSum d p r1 r2 c1 cm + rectSum d p r1 r2 cm c2 := by
  unfold rectSum
  have hcongr : rangeSum (fun i => rangeSum (fun j => dpMat d p i j) c1 c2) r1 r2 =
      rangeSum (fun i => rangeSum (fun j => dpMat d p i j) c1 cm +
                         rangeSum (fun j => dpMat d p i j) cm c2) r1 r2 := by
    apply rangeSum_congr
    intro i _ _
    exact rangeSum_split _ c1 cm c2 h1 h2
  rw [hcongr]
  unfold rangeSum
  exact sumN_add_fn _ _ r1 (r2 - r1)

private lemma rectSum_empty_rows {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (r c1 c2 : Nat) :
    rectSum d p r r c1 c2 = 0 := by
  unfold rectSum
  exact rangeSum_eq_zero_of_ge _ r r (Nat.le_refl r)

private lemma rectSum_empty_cols {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (r1 r2 c : Nat) :
    rectSum d p r1 r2 c c = 0 := by
  unfold rectSum
  apply rangeSum_eq_zero
  intro i _ _
  exact rangeSum_eq_zero_of_ge _ c c (Nat.le_refl c)

/-! ### Section 2: Part 2 of `main` (non-empty equivalence for `n ≥ 2`) -/

private lemma exists_zero_cell {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (hn : 2 ≤ n) :
    ∃ j0, j0 < n ∧ rectSum d p 0 1 j0 (j0 + 1) = 0 := by
  have h0 : 0 < n := by omega
  let c0 := (p ⟨0, h0⟩).val
  by_cases hc : c0 = 0
  · refine ⟨1, by omega, ?_⟩
    unfold rectSum
    rw [rangeSum_single, rangeSum_single, dpMat_eval, dif_pos h0, if_neg (by omega)]
  · refine ⟨0, by omega, ?_⟩
    unfold rectSum
    rw [rangeSum_single, rangeSum_single, dpMat_eval, dif_pos h0, if_neg (by omega)]

private lemma nonempty_equiv {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (hn : 2 ≤ n) (ans : Int) :
    IsMaxRectSum d p ans ↔ IsMaxNonemptyRectSum d p ans := by
  obtain ⟨j0, hj0, hcell⟩ := exists_zero_cell d p hn
  constructor
  · rintro ⟨⟨r1, r2, c1, c2, hr1, hr2, hc1, hc2, hEq⟩, hMax⟩
    refine ⟨?_, fun r1' r2' c1' c2' hr1' hr2' hc1' hc2' =>
      hMax r1' r2' c1' c2' (Nat.le_of_lt hr1') hr2' (Nat.le_of_lt hc1') hc2'⟩
    by_cases hne : r1 < r2 ∧ c1 < c2
    · exact ⟨r1, r2, c1, c2, hne.1, hr2, hne.2, hc2, hEq⟩
    · have hzero : rectSum d p r1 r2 c1 c2 = 0 := by
        by_cases hr : r1 = r2
        · subst hr; exact rectSum_empty_rows d p r1 c1 c2
        · have hc : c1 = c2 := by omega
          subst hc; exact rectSum_empty_cols d p r1 r2 c1
      exact ⟨0, 1, j0, j0 + 1, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨⟨r1, r2, c1, c2, hr1, hr2, hc1, hc2, hEq⟩, hMax⟩
    refine ⟨⟨r1, r2, c1, c2, Nat.le_of_lt hr1, hr2, Nat.le_of_lt hc1, hc2, hEq⟩, ?_⟩
    intro r1' r2' c1' c2' hr1' hr2' hc1' hc2'
    by_cases hne : r1' < r2' ∧ c1' < c2'
    · exact hMax r1' r2' c1' c2' hne.1 hr2' hne.2 hc2'
    · have hzero : rectSum d p r1' r2' c1' c2' = 0 := by
        by_cases hr : r1' = r2'
        · subst hr; exact rectSum_empty_rows d p r1' c1' c2'
        · have hc : c1' = c2' := by omega
          subst hc; exact rectSum_empty_cols d p r1' r2' c1'
      have h0le : rectSum d p 0 1 j0 (j0 + 1) ≤ ans :=
        hMax 0 1 j0 (j0 + 1) (by omega) (by omega) (by omega) (by omega)
      omega

/-! ### Section 3: Straight-line program extension & wire preservation -/

private def Extends {n : Nat} (p1 p2 : List (Gate n)) : Prop :=
  ∃ extra : List (Gate n), p2 = extra ++ p1

private lemma extends_refl {n : Nat} (p : List (Gate n)) : Extends p p :=
  ⟨[], rfl⟩

private lemma extends_trans {n : Nat} {p1 p2 p3 : List (Gate n)}
    (h12 : Extends p1 p2) (h23 : Extends p2 p3) : Extends p1 p3 := by
  rcases h12 with ⟨e1, rfl⟩
  rcases h23 with ⟨e2, rfl⟩
  exact ⟨e2 ++ e1, by simp [List.append_assoc]⟩

private lemma extends_cons {n : Nat} (g : Gate n) (p : List (Gate n)) :
    Extends p (g :: p) :=
  ⟨[g], rfl⟩

private lemma extends_length_le {n : Nat} {p1 p2 : List (Gate n)}
    (h : Extends p1 p2) : p1.length ≤ p2.length := by
  rcases h with ⟨e, rfl⟩
  simp

private lemma evalWires_append_lt {n : Nat} (d : Fin n → Int)
    (extra p : List (Gate n)) (k : Nat) (hk : k < p.length) :
    evalWires d (extra ++ p) k = evalWires d p k := by
  induction extra with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, evalWires]
      have hne : k ≠ (gs ++ p).length := by simp; omega
      rw [if_neg hne]
      exact ih

private lemma extends_evalWires {n : Nat} (d : Fin n → Int)
    {p1 p2 : List (Gate n)} (h : Extends p1 p2) (k : Nat) (hk : k < p1.length) :
    evalWires d p2 k = evalWires d p1 k := by
  rcases h with ⟨e, rfl⟩
  exact evalWires_append_lt d e p1 k hk

private lemma evalWires_cons_self {n : Nat} (d : Fin n → Int)
    (g : Gate n) (gs : List (Gate n)) :
    evalWires d (g :: gs) gs.length = evalGate d (evalWires d gs) g := by
  simp only [evalWires, ↓reduceIte]

private lemma evalWires_cons_lt {n : Nat} (d : Fin n → Int)
    (g : Gate n) (gs : List (Gate n)) (k : Nat) (hk : k < gs.length) :
    evalWires d (g :: gs) k = evalWires d gs k := by
  simp only [evalWires, if_neg (by omega : k ≠ gs.length)]

/-! ### Section 4: The 4-tuple segment summary monoid -/

private def IsSegSummary {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (r1 r2 c1 c2 : Nat) (tot pref suff sub : Int) : Prop :=
  tot = rectSum d p r1 r2 c1 c2 ∧
  ((∃ c, c1 ≤ c ∧ c ≤ c2 ∧ rectSum d p r1 r2 c1 c = pref) ∧
   (∀ c, c1 ≤ c → c ≤ c2 → rectSum d p r1 r2 c1 c ≤ pref)) ∧
  ((∃ c, c1 ≤ c ∧ c ≤ c2 ∧ rectSum d p r1 r2 c c2 = suff) ∧
   (∀ c, c1 ≤ c → c ≤ c2 → rectSum d p r1 r2 c c2 ≤ suff)) ∧
  ((∃ a b, c1 ≤ a ∧ a ≤ b ∧ b ≤ c2 ∧ rectSum d p r1 r2 a b = sub) ∧
   (∀ a b, c1 ≤ a → a ≤ b → b ≤ c2 → rectSum d p r1 r2 a b ≤ sub))

private lemma isSegSummary_empty {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (r1 r2 c : Nat) :
    IsSegSummary d p r1 r2 c c 0 0 0 0 := by
  refine ⟨(rectSum_empty_cols d p r1 r2 c).symm, ?_, ?_, ?_⟩
  · refine ⟨⟨c, Nat.le_refl c, Nat.le_refl c, rectSum_empty_cols d p r1 r2 c⟩, ?_⟩
    intro x hx1 hx2
    have hx : x = c := by omega
    subst hx
    rw [rectSum_empty_cols]
    exact Int.le_refl 0
  · refine ⟨⟨c, Nat.le_refl c, Nat.le_refl c, rectSum_empty_cols d p r1 r2 c⟩, ?_⟩
    intro x hx1 hx2
    have hx : x = c := by omega
    subst hx
    rw [rectSum_empty_cols]
    exact Int.le_refl 0
  · refine ⟨⟨c, c, Nat.le_refl c, Nat.le_refl c, Nat.le_refl c, rectSum_empty_cols d p r1 r2 c⟩, ?_⟩
    intro a b ha hab hb
    have ha' : a = c := by omega
    have hb' : b = c := by omega
    subst ha'; subst hb'
    rw [rectSum_empty_cols]
    exact Int.le_refl 0

private lemma isSegSummary_single {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (r1 r2 c : Nat) :
    let v := rectSum d p r1 r2 c (c + 1)
    IsSegSummary d p r1 r2 c (c + 1) v (max 0 v) (max 0 v) (max 0 v) := by
  intro v
  have hv_le : v ≤ max 0 v := Int.le_max_right 0 v
  have h0_le : (0 : Int) ≤ max 0 v := Int.le_max_left 0 v
  have hmax_wit : 0 = max 0 v ∨ v = max 0 v := by
    by_cases h : (0 : Int) ≤ v
    · right; exact (Int.max_eq_right h).symm
    · left; exact (Int.max_eq_left (by omega)).symm
  refine ⟨rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rcases hmax_wit with h0 | hv
      · refine ⟨c, by omega, by omega, ?_⟩
        rw [rectSum_empty_cols]; exact h0
      · exact ⟨c + 1, by omega, by omega, hv⟩
    · intro x hx1 hx2
      by_cases hx : x = c
      · subst hx; rw [rectSum_empty_cols]; exact h0_le
      · have hx' : x = c + 1 := by omega
        subst hx'; exact hv_le
  · refine ⟨?_, ?_⟩
    · rcases hmax_wit with h0 | hv
      · refine ⟨c + 1, by omega, by omega, ?_⟩
        rw [rectSum_empty_cols]; exact h0
      · exact ⟨c, by omega, by omega, hv⟩
    · intro x hx1 hx2
      by_cases hx : x = c
      · subst hx; exact hv_le
      · have hx' : x = c + 1 := by omega
        subst hx'; rw [rectSum_empty_cols]; exact h0_le
  · refine ⟨?_, ?_⟩
    · rcases hmax_wit with h0 | hv
      · refine ⟨c, c, by omega, by omega, by omega, ?_⟩
        rw [rectSum_empty_cols]; exact h0
      · exact ⟨c, c + 1, by omega, by omega, by omega, hv⟩
    · intro a b ha hab hb
      by_cases heq : a = b
      · subst heq; rw [rectSum_empty_cols]; exact h0_le
      · have ha' : a = c := by omega
        have hb' : b = c + 1 := by omega
        subst ha'; subst hb'; exact hv_le

private lemma isSegSummary_merge {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (r1 r2 c1 cm c2 : Nat) (h1 : c1 ≤ cm) (h2 : cm ≤ c2)
    {lTot lPref lSuff lSub rTot rPref rSuff rSub : Int}
    (hL : IsSegSummary d p r1 r2 c1 cm lTot lPref lSuff lSub)
    (hR : IsSegSummary d p r1 r2 cm c2 rTot rPref rSuff rSub) :
    IsSegSummary d p r1 r2 c1 c2
      (lTot + rTot)
      (max lPref (lTot + rPref))
      (max rSuff (lSuff + rTot))
      (max (max lSub rSub) (lSuff + rPref)) := by
  rcases hL with ⟨hlTot, ⟨⟨cLP, hcLP1, hcLP2, hcLPeq⟩, hlPrefMax⟩,
                  ⟨⟨cLS, hcLS1, hcLS2, hcLSeq⟩, hlSuffMax⟩,
                  ⟨⟨aL, bL, haL1, haL2, hbL, habLeq⟩, hlSubMax⟩⟩
  rcases hR with ⟨hrTot, ⟨⟨cRP, hcRP1, hcRP2, hcRPeq⟩, hrPrefMax⟩,
                  ⟨⟨cRS, hcRS1, hcRS2, hcRSeq⟩, hrSuffMax⟩,
                  ⟨⟨aR, bR, haR1, haR2, hbR, habReq⟩, hrSubMax⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlTot, hrTot, ← rectSum_col_split d p r1 r2 c1 cm c2 h1 h2]
  · refine ⟨?_, ?_⟩
    · by_cases h : lPref ≤ lTot + rPref
      · refine ⟨cRP, by omega, hcRP2, ?_⟩
        rw [rectSum_col_split d p r1 r2 c1 cm cRP h1 hcRP1, ← hlTot, hcRPeq]
        exact (Int.max_eq_right h).symm
      · refine ⟨cLP, hcLP1, by omega, ?_⟩
        rw [hcLPeq]
        exact (Int.max_eq_left (by omega)).symm
    · intro c hc1 hc2
      by_cases hcm : c ≤ cm
      · exact Int.le_trans (hlPrefMax c hc1 hcm) (Int.le_max_left _ _)
      · have hcm' : cm ≤ c := by omega
        rw [rectSum_col_split d p r1 r2 c1 cm c h1 hcm', ← hlTot]
        have hr := hrPrefMax c hcm' hc2
        have hsum : lTot + rectSum d p r1 r2 cm c ≤ lTot + rPref := by omega
        exact Int.le_trans hsum (Int.le_max_right _ _)
  · refine ⟨?_, ?_⟩
    · by_cases h : rSuff ≤ lSuff + rTot
      · refine ⟨cLS, hcLS1, by omega, ?_⟩
        rw [rectSum_col_split d p r1 r2 cLS cm c2 hcLS2 h2, hcLSeq, ← hrTot]
        exact (Int.max_eq_right h).symm
      · refine ⟨cRS, by omega, hcRS2, ?_⟩
        rw [hcRSeq]
        exact (Int.max_eq_left (by omega)).symm
    · intro c hc1 hc2
      by_cases hcm : cm ≤ c
      · exact Int.le_trans (hrSuffMax c hcm hc2) (Int.le_max_left _ _)
      · have hcm' : c ≤ cm := by omega
        rw [rectSum_col_split d p r1 r2 c cm c2 hcm' h2, ← hrTot]
        have hl := hlSuffMax c hc1 hcm'
        have hsum : rectSum d p r1 r2 c cm + rTot ≤ lSuff + rTot := by omega
        exact Int.le_trans hsum (Int.le_max_right _ _)
  · refine ⟨?_, ?_⟩
    · by_cases hcross : max lSub rSub ≤ lSuff + rPref
      · refine ⟨cLS, cRP, hcLS1, by omega, hcRP2, ?_⟩
        rw [rectSum_col_split d p r1 r2 cLS cm cRP hcLS2 hcRP1, hcLSeq, hcRPeq]
        exact (Int.max_eq_right hcross).symm
      · by_cases hlr : lSub ≤ rSub
        · refine ⟨aR, bR, by omega, haR2, hbR, ?_⟩
          rw [habReq]
          have h1' : max lSub rSub = rSub := Int.max_eq_right hlr
          have h2' : max (max lSub rSub) (lSuff + rPref) = max lSub rSub :=
            Int.max_eq_left (by omega)
          rw [h2', h1']
        · refine ⟨aL, bL, haL1, haL2, by omega, ?_⟩
          rw [habLeq]
          have h1' : max lSub rSub = lSub := Int.max_eq_left (by omega)
          have h2' : max (max lSub rSub) (lSuff + rPref) = max lSub rSub :=
            Int.max_eq_left (by omega)
          rw [h2', h1']
    · intro a b ha hab hb
      by_cases hbcm : b ≤ cm
      · exact Int.le_trans (Int.le_trans (hlSubMax a b ha hab hbcm) (Int.le_max_left _ _))
          (Int.le_max_left _ _)
      · by_cases hacm : cm ≤ a
        · exact Int.le_trans (Int.le_trans (hrSubMax a b hacm hab hb) (Int.le_max_right _ _))
            (Int.le_max_left _ _)
        · have ha' : a ≤ cm := by omega
          have hb' : cm ≤ b := by omega
          rw [rectSum_col_split d p r1 r2 a cm b ha' hb']
          have hl := hlSuffMax a ha ha'
          have hr := hrPrefMax b hb' hb
          have hsum : rectSum d p r1 r2 a cm + rectSum d p r1 r2 cm b ≤ lSuff + rPref := by omega
          exact Int.le_trans hsum (Int.le_max_right _ _)

/-! ### Section 5: Constructive inverse, sorted active rows, and row compression -/

private def findPreimageAux {n : Nat} (p : Fin n → Fin n) (j : Fin n) : Nat → Fin n
  | 0 => j
  | k + 1 =>
      if h : k < n then
        if p ⟨k, h⟩ = j then ⟨k, h⟩ else findPreimageAux p j k
      else
        findPreimageAux p j k

private lemma findPreimageAux_spec {n : Nat} (p : Fin n → Fin n) (j : Fin n) (m : Nat)
    (hex : ∃ i : Fin n, i.val < m ∧ p i = j) :
    p (findPreimageAux p j m) = j := by
  induction m with
  | zero =>
      rcases hex with ⟨i, hi, _⟩
      omega
  | succ k ih =>
      unfold findPreimageAux
      by_cases hk : k < n
      · rw [dif_pos hk]
        by_cases hp : p ⟨k, hk⟩ = j
        · rw [if_pos hp]; exact hp
        · rw [if_neg hp]
          apply ih
          rcases hex with ⟨i, hi, hpi⟩
          refine ⟨i, ?_, hpi⟩
          by_cases heq : i.val = k
          · exfalso
            have hi' : i = ⟨k, hk⟩ := Fin.ext heq
            exact hp (hi' ▸ hpi)
          · omega
      · rw [dif_neg hk]
        apply ih
        rcases hex with ⟨i, hi, hpi⟩
        exact ⟨i, by omega, hpi⟩

private def findPreimage {n : Nat} (p : Fin n → Fin n) (j : Fin n) : Fin n :=
  findPreimageAux p j n

private lemma findPreimage_spec {n : Nat} (p : Fin n → Fin n)
    (hSurj : Function.Surjective p) (j : Fin n) :
    p (findPreimage p j) = j := by
  apply findPreimageAux_spec
  rcases hSurj j with ⟨i, hi⟩
  exact ⟨i, i.isLt, hi⟩

/-- Strictly sorted list of rows `i < n` whose unique nonzero entry lies in columns `[c1, c2)`. -/
private def activeRows {n : Nat} (p : Fin n → Fin n) (c1 c2 : Nat) : List Nat :=
  (List.range n).filter (fun i =>
    if h : i < n then decide (c1 ≤ (p ⟨i, h⟩).val ∧ (p ⟨i, h⟩).val < c2) else false)

private lemma mem_activeRows {n : Nat} (p : Fin n → Fin n) (c1 c2 i : Nat) :
    i ∈ activeRows p c1 c2 ↔
      ∃ h : i < n, c1 ≤ (p ⟨i, h⟩).val ∧ (p ⟨i, h⟩).val < c2 := by
  unfold activeRows
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hf⟩
    rw [dif_pos hi, decide_eq_true_eq] at hf
    exact ⟨hi, hf⟩
  · rintro ⟨hi, h1, h2⟩
    refine ⟨hi, ?_⟩
    rw [dif_pos hi, decide_eq_true_eq]
    exact ⟨h1, h2⟩

private lemma activeRows_pairwise_lt {n : Nat} (p : Fin n → Fin n) (c1 c2 : Nat) :
    (activeRows p c1 c2).Pairwise (· < ·) := by
  unfold activeRows
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma activeRows_empty {n : Nat} (p : Fin n → Fin n) (c : Nat) :
    activeRows p c c = [] := by
  cases h : activeRows p c c with
  | nil => rfl
  | cons x xs =>
      have hx : x ∈ activeRows p c c := by rw [h]; exact List.mem_cons_self
      rw [mem_activeRows] at hx
      rcases hx with ⟨_, h1, h2⟩
      omega

private lemma list_filter_disjoint_length {α : Type} (l : List α) (f g h : α → Bool)
    (hdisj : ∀ x ∈ l, ¬ (f x = true ∧ g x = true))
    (hunion : ∀ x ∈ l, h x = (f x || g x)) :
    (l.filter h).length = (l.filter f).length + (l.filter g).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have ih' := ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy))
                     (fun y hy => hunion y (List.mem_cons_of_mem x hy))
      have hx_disj := hdisj x List.mem_cons_self
      have hx_union := hunion x List.mem_cons_self
      simp only [List.filter_cons, hx_union]
      cases hf : f x <;> cases hg : g x
      · simp [ih']
      · simp [ih']; omega
      · simp [ih']; omega
      · exfalso; exact hx_disj ⟨hf, hg⟩

private lemma activeRows_length_split {n : Nat} (p : Fin n → Fin n)
    (c1 cm c2 : Nat) (h1 : c1 ≤ cm) (h2 : cm ≤ c2) :
    (activeRows p c1 c2).length =
      (activeRows p c1 cm).length + (activeRows p cm c2).length := by
  unfold activeRows
  apply list_filter_disjoint_length
  · intro x hx
    rw [List.mem_range] at hx
    simp only [dif_pos hx, decide_eq_true_eq]
    omega
  · intro x hx
    rw [List.mem_range] at hx
    simp only [dif_pos hx]
    by_cases hlt : (p ⟨x, hx⟩).val < cm
    · by_cases hge : c1 ≤ (p ⟨x, hx⟩).val
      · have hlt2 : (p ⟨x, hx⟩).val < c2 := by omega
        simp [hge, hlt, hlt2]
      · have hnot1 : ¬ (c1 ≤ (p ⟨x, hx⟩).val ∧ (p ⟨x, hx⟩).val < c2) := by omega
        have hnot2 : ¬ (c1 ≤ (p ⟨x, hx⟩).val ∧ (p ⟨x, hx⟩).val < cm) := by omega
        have hnot3 : ¬ (cm ≤ (p ⟨x, hx⟩).val ∧ (p ⟨x, hx⟩).val < c2) := by omega
        simp [hnot1, hnot2, hnot3]
    · by_cases hlt2 : (p ⟨x, hx⟩).val < c2
      · have hge1 : c1 ≤ (p ⟨x, hx⟩).val := by omega
        have hge2 : cm ≤ (p ⟨x, hx⟩).val := by omega
        simp [hge1, hge2, hlt2]
      · have hnot1 : ¬ (c1 ≤ (p ⟨x, hx⟩).val ∧ (p ⟨x, hx⟩).val < c2) := by omega
        have hnot2 : ¬ (c1 ≤ (p ⟨x, hx⟩).val ∧ (p ⟨x, hx⟩).val < cm) := by omega
        have hnot3 : ¬ (cm ≤ (p ⟨x, hx⟩).val ∧ (p ⟨x, hx⟩).val < c2) := by omega
        simp [hnot1, hnot2, hnot3]

private lemma list_filter_singleton_range (n a : Nat) (ha : a < n) (f : Nat → Bool)
    (hf : ∀ x, x < n → (f x = true ↔ x = a)) :
    (List.range n).filter f = [a] := by
  have hmem : a ∈ (List.range n).filter f := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨ha, (hf a ha).mpr rfl⟩
  have hpw : ((List.range n).filter f).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  cases h : (List.range n).filter f with
  | nil => rw [h] at hmem; cases hmem
  | cons x xs =>
      have hx_mem : x ∈ (List.range n).filter f := by rw [h]; exact List.mem_cons_self
      rw [List.mem_filter, List.mem_range] at hx_mem
      have hxa : x = a := (hf x hx_mem.1).mp hx_mem.2
      subst hxa
      cases xs with
      | nil => rfl
      | cons y ys =>
          have hy_mem : y ∈ (List.range n).filter f := by
            rw [h]; exact List.mem_cons_of_mem x List.mem_cons_self
          rw [List.mem_filter, List.mem_range] at hy_mem
          have hya : y = x := (hf y hy_mem.1).mp hy_mem.2
          rw [h] at hpw
          have hxy : x < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
          omega

private lemma activeRows_single {n : Nat} (p : Fin n → Fin n)
    (hBij : Function.Bijective p) (c : Nat) (hc : c < n) :
    activeRows p c (c + 1) = [(findPreimage p ⟨c, hc⟩).val] := by
  let i0 := findPreimage p ⟨c, hc⟩
  have hpi0 : p i0 = ⟨c, hc⟩ := findPreimage_spec p hBij.2 ⟨c, hc⟩
  unfold activeRows
  apply list_filter_singleton_range n i0.val i0.isLt
  intro x hx
  rw [dif_pos hx, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩
    have hpeq : p ⟨x, hx⟩ = p i0 := by
      apply Fin.ext
      rw [hpi0]
      dsimp only
      omega
    have hxeq : (⟨x, hx⟩ : Fin n) = i0 := hBij.1 hpeq
    exact congrArg Fin.val hxeq
  · intro hxeq
    have hi : (⟨x, hx⟩ : Fin n) = i0 := Fin.ext hxeq
    rw [hi, hpi0]
    dsimp only
    omega

private lemma activeRows_length {n : Nat} (p : Fin n → Fin n)
    (hBij : Function.Bijective p) (c1 c2 : Nat) (h1 : c1 ≤ c2) (h2 : c2 ≤ n) :
    (activeRows p c1 c2).length = c2 - c1 := by
  have hgen : ∀ k c1, c1 + k ≤ n → (activeRows p c1 (c1 + k)).length = k := by
    intro k
    induction k with
    | zero =>
        intro c1 _
        simp [activeRows_empty]
    | succ m ih =>
        intro c1 hle
        have hassoc : c1 + (m + 1) = c1 + m + 1 := by omega
        rw [hassoc]
        rw [activeRows_length_split p c1 (c1 + m) (c1 + m + 1) (by omega) (by omega)]
        rw [ih c1 (by omega), activeRows_single p hBij (c1 + m) (by omega)]
        rfl
  have h := hgen (c2 - c1) c1 (by omega)
  have heq : c1 + (c2 - c1) = c2 := by omega
  rw [heq] at h
  exact h

/-- Count of elements in a strictly sorted list `rows` that are strictly less than `r`. -/
private def countLess (rows : List Nat) (r : Nat) : Nat :=
  (rows.filter (fun x => decide (x < r))).length

private lemma countLess_le_length (rows : List Nat) (r : Nat) :
    countLess rows r ≤ rows.length :=
  List.length_filter_le _ _

private lemma list_getD_eq_getElem {l : List Nat} {k : Nat} (hk : k < l.length) :
    l.getD k 0 = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

private lemma pairwise_lt_getElem {l : List Nat} (hpw : l.Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              have hj' : j' < xs.length := by simp at hj; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact hhead xs[j'] (List.getElem_mem hj')
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [List.getElem_cons_succ]
              exact ih htail (by simpa using hi) (by simpa using hj) (by omega)

private lemma lt_iff_lt_countLess {rows : List Nat} (hpw : rows.Pairwise (· < ·))
    (r : Nat) {k : Nat} (hk : k < rows.length) :
    rows[k] < r ↔ k < countLess rows r := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
      unfold countLess
      by_cases hxr : x < r
      · have hlen : ((x :: xs).filter (fun y => decide (y < r))).length =
            (xs.filter (fun y => decide (y < r))).length + 1 := by
          simp [hxr]
        rw [hlen]
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero]
            exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => hxr⟩
        | succ k' =>
            simp only [List.getElem_cons_succ]
            have hih := ih htail (k := k') (by simpa using hk)
            unfold countLess at hih
            omega
      · have hzero : (xs.filter (fun y => decide (y < r))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy
          have hxy : x < y := hhead y hy
          simp only [decide_eq_true_eq]
          omega
        have hlen : ((x :: xs).filter (fun y => decide (y < r))).length = 0 := by
          simp [hxr, hzero]
        rw [hlen]
        constructor
        · intro hlt
          exfalso
          cases k with
          | zero => simp at hlt; omega
          | succ k' =>
              have hk' : k' < xs.length := by simp at hk; omega
              simp only [List.getElem_cons_succ] at hlt
              have hxy : x < xs[k'] := hhead xs[k'] (List.getElem_mem hk')
              omega
        · intro hk0; omega

private lemma countLess_mono {rows : List Nat} (hpw : rows.Pairwise (· < ·))
    {r1 r2 : Nat} (h : r1 ≤ r2) :
    countLess rows r1 ≤ countLess rows r2 := by
  by_cases hle : countLess rows r1 = 0
  · omega
  · have hlt : countLess rows r1 - 1 < rows.length := by
      have := countLess_le_length rows r1
      omega
    have h1 : rows[countLess rows r1 - 1] < r1 :=
      (lt_iff_lt_countLess hpw r1 hlt).mpr (by omega)
    have h2 : rows[countLess rows r1 - 1] < r2 := by omega
    have h3 : countLess rows r1 - 1 < countLess rows r2 :=
      (lt_iff_lt_countLess hpw r2 hlt).mp h2
    omega

/-- Canonical row bounds `[loRow rows a b, hiRow rows a b)` selecting indices `a ≤ k < b`
    from the strictly sorted list `rows`. -/
private def loRow (rows : List Nat) (a b : Nat) : Nat :=
  if a < b then rows.getD a 0 else 0

private def hiRow (rows : List Nat) (a b : Nat) : Nat :=
  if a < b then rows.getD (b - 1) 0 + 1 else 0

private lemma loRow_le_hiRow {rows : List Nat} (hpw : rows.Pairwise (· < ·))
    {a b : Nat} (_hab : a ≤ b) (hb : b ≤ rows.length) :
    loRow rows a b ≤ hiRow rows a b := by
  unfold loRow hiRow
  by_cases hlt : a < b
  · rw [if_pos hlt, if_pos hlt]
    rw [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega)]
    by_cases heq : a = b - 1
    · have hget : rows[a] = rows[b - 1] := by congr 1
      omega
    · have h := pairwise_lt_getElem hpw (i := a) (j := b - 1) (by omega) (by omega) (by omega)
      omega
  · rw [if_neg hlt, if_neg hlt]
    exact Nat.le_refl 0

private lemma hiRow_le_n {n : Nat} {rows : List Nat} (hbound : ∀ x ∈ rows, x < n)
    {a b : Nat} (hb : b ≤ rows.length) :
    hiRow rows a b ≤ n := by
  unfold hiRow
  by_cases hlt : a < b
  · rw [if_pos hlt, list_getD_eq_getElem (by omega)]
    have hmem : rows[b - 1] < n := hbound _ (List.getElem_mem _)
    omega
  · rw [if_neg hlt]; omega

private lemma canonical_interval_iff {rows : List Nat} (hpw : rows.Pairwise (· < ·))
    {a b k : Nat} (hab : a ≤ b) (hb : b ≤ rows.length) (hk : k < rows.length) :
    (loRow rows a b ≤ rows[k] ∧ rows[k] < hiRow rows a b) ↔ (a ≤ k ∧ k < b) := by
  unfold loRow hiRow
  by_cases hlt : a < b
  · rw [if_pos hlt, if_pos hlt]
    rw [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega)]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_cases hka : k < a
        · have := pairwise_lt_getElem hpw hk (by omega) hka
          omega
        · omega
      · by_cases hbk : b - 1 < k
        · have := pairwise_lt_getElem hpw (by omega) hk hbk
          omega
        · omega
    · rintro ⟨h1, h2⟩
      constructor
      · by_cases heq : a = k
        · have hget : rows[a] = rows[k] := by congr 1
          omega
        · have := pairwise_lt_getElem hpw (i := a) (j := k) (by omega) hk (by omega)
          omega
      · by_cases heq : k = b - 1
        · have hget : rows[k] = rows[b - 1] := by congr 1
          omega
        · have := pairwise_lt_getElem hpw (i := k) (j := b - 1) hk (by omega) (by omega)
          omega
  · rw [if_neg hlt, if_neg hlt]
    omega

/-- Fundamental Row-Compression Lemma: if two row intervals `[r1, r2)` and `[r1', r2')`
    contain the exact same active rows of `[c1, c2)`, then they have the exact same
    `rectSum` on EVERY column sub-interval `[x, y) ⊆ [c1, c2)`. -/
private lemma rectSum_eq_of_same_active_rows {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (c1 c2 r1 r2 r1' r2' x y : Nat)
    (hr1 : r1 ≤ r2) (hr2 : r2 ≤ n) (hr1' : r1' ≤ r2') (hr2' : r2' ≤ n)
    (hx : c1 ≤ x) (hxy : x ≤ y) (hy : y ≤ c2)
    (hsame : ∀ i, i ∈ activeRows p c1 c2 → ((r1 ≤ i ∧ i < r2) ↔ (r1' ≤ i ∧ i < r2'))) :
    rectSum d p r1 r2 x y = rectSum d p r1' r2' x y := by
  let f : Nat → Int := fun i => rangeSum (fun j => dpMat d p i j) x y
  have hzero : ∀ i, i < n → i ∉ activeRows p c1 c2 → f i = 0 := by
    intro i hi hnot
    dsimp [f]
    rw [rowSum_eval d p i x y hxy, dif_pos hi, if_neg]
    intro hmem
    exact hnot ((mem_activeRows p c1 c2 i).mpr ⟨hi, by omega, by omega⟩)
  have hfull : ∀ a b, a ≤ b → b ≤ n →
      rectSum d p a b x y = rangeSum (fun i => if a ≤ i ∧ i < b then f i else 0) 0 n := by
    intro a b hab hbn
    unfold rectSum
    rw [rangeSum_split _ 0 a n (Nat.zero_le a) (by omega)]
    rw [rangeSum_split _ a b n hab hbn]
    have hL : rangeSum (fun i => if a ≤ i ∧ i < b then f i else 0) 0 a = 0 := by
      apply rangeSum_eq_zero
      intro i _ hi
      rw [if_neg (by omega)]
    have hR : rangeSum (fun i => if a ≤ i ∧ i < b then f i else 0) b n = 0 := by
      apply rangeSum_eq_zero
      intro i hi _
      rw [if_neg (by omega)]
    have hM : rangeSum (fun i => if a ≤ i ∧ i < b then f i else 0) a b = rangeSum f a b := by
      apply rangeSum_congr
      intro i hi1 hi2
      rw [if_pos ⟨hi1, hi2⟩]
    dsimp only [f] at hM
    rw [hL, hR, hM]
    omega
  rw [hfull r1 r2 hr1 hr2, hfull r1' r2' hr1' hr2']
  apply rangeSum_congr
  intro i _ hi
  by_cases hmem : i ∈ activeRows p c1 c2
  · have hiff := hsame i hmem
    by_cases h1 : r1 ≤ i ∧ i < r2
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
  · have hf0 := hzero i hi hmem
    by_cases h1 : r1 ≤ i ∧ i < r2 <;> by_cases h2 : r1' ≤ i ∧ i < r2' <;> simp [h1, h2, hf0]

private lemma isSegSummary_of_same_active_rows {n : Nat} (d : Fin n → Int) (p : Fin n → Fin n)
    (c1 c2 r1 r2 r1' r2' : Nat)
    (hr1 : r1 ≤ r2) (hr2 : r2 ≤ n) (hr1' : r1' ≤ r2') (hr2' : r2' ≤ n)
    (hsame : ∀ i, i ∈ activeRows p c1 c2 → ((r1 ≤ i ∧ i < r2) ↔ (r1' ≤ i ∧ i < r2')))
    {tot pref suff sub : Int}
    (h : IsSegSummary d p r1' r2' c1 c2 tot pref suff sub) :
    IsSegSummary d p r1 r2 c1 c2 tot pref suff sub := by
  have heq : ∀ x y, c1 ≤ x → x ≤ y → y ≤ c2 →
      rectSum d p r1 r2 x y = rectSum d p r1' r2' x y :=
    fun x y hx hxy hy =>
      rectSum_eq_of_same_active_rows d p c1 c2 r1 r2 r1' r2' x y hr1 hr2 hr1' hr2' hx hxy hy hsame
  rcases h with ⟨htot, ⟨⟨cP, hcP1, hcP2, hcPeq⟩, hPmax⟩,
                 ⟨⟨cS, hcS1, hcS2, hcSeq⟩, hSmax⟩,
                 ⟨⟨a, b, ha, hab, hb, habeq⟩, hSubmax⟩⟩
  have hc12 : c1 ≤ c2 := Nat.le_trans hcP1 hcP2
  refine ⟨by rw [heq c1 c2 (Nat.le_refl c1) hc12 (Nat.le_refl c2)]; exact htot, ?_, ?_, ?_⟩
  · refine ⟨⟨cP, hcP1, hcP2, by rw [heq c1 cP (Nat.le_refl c1) hcP1 hcP2]; exact hcPeq⟩, ?_⟩
    intro c hc1 hc2
    rw [heq c1 c (Nat.le_refl c1) hc1 hc2]
    exact hPmax c hc1 hc2
  · refine ⟨⟨cS, hcS1, hcS2, by rw [heq cS c2 hcS1 hcS2 (Nat.le_refl c2)]; exact hcSeq⟩, ?_⟩
    intro c hc1 hc2
    rw [heq c c2 hc1 hc2 (Nat.le_refl c2)]
    exact hSmax c hc1 hc2
  · refine ⟨⟨a, b, ha, hab, hb, by rw [heq a b ha hab hb]; exact habeq⟩, ?_⟩
    intro a' b' ha' hab' hb'
    rw [heq a' b' ha' hab' hb']
    exact hSubmax a' b' ha' hab' hb'

private lemma same_active_rows_canonical {n : Nat} (p : Fin n → Fin n)
    (c1 c2 r1 r2 : Nat) (hr : r1 ≤ r2) :
    let rows := activeRows p c1 c2
    let a := countLess rows r1
    let b := countLess rows r2
    ∀ i, i ∈ rows →
      ((r1 ≤ i ∧ i < r2) ↔ (loRow rows a b ≤ i ∧ i < hiRow rows a b)) := by
  intro rows a b i hi
  have hpw := activeRows_pairwise_lt p c1 c2
  have hab : a ≤ b := countLess_mono hpw hr
  have hb : b ≤ rows.length := countLess_le_length rows r2
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi
  rw [← hget]
  rw [canonical_interval_iff hpw hab hb hk]
  have h1 : rows[k] < r1 ↔ k < a := lt_iff_lt_countLess hpw r1 hk
  have h2 : rows[k] < r2 ↔ k < b := lt_iff_lt_countLess hpw r2 hk
  omega

/-! ### Section 6: Circuit emitters & divide-and-conquer `O(n^2)` construction -/

/-- Four wire indices `(wTot, wPref, wSuff, wSub)` in a straight-line program. -/
private structure WireQuad where
  wTot : Nat
  wPref : Nat
  wSuff : Nat
  wSub : Nat

private def WireQuad.ValidIn {n : Nat} (q : WireQuad) (prog : List (Gate n)) : Prop :=
  q.wTot < prog.length ∧ q.wPref < prog.length ∧ q.wSuff < prog.length ∧ q.wSub < prog.length

private lemma WireQuad.validIn_extends {n : Nat} {q : WireQuad} {p1 p2 : List (Gate n)}
    (hq : q.ValidIn p1) (hext : Extends p1 p2) : q.ValidIn p2 := by
  have hle := extends_length_le hext
  rcases hq with ⟨h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

private def WireQuad.Holds {n : Nat} (q : WireQuad) (prog : List (Gate n))
    (d : Fin n → Int) (p : Fin n → Fin n) (r1 r2 c1 c2 : Nat) : Prop :=
  IsSegSummary d p r1 r2 c1 c2
    (evalWires d prog q.wTot)
    (evalWires d prog q.wPref)
    (evalWires d prog q.wSuff)
    (evalWires d prog q.wSub)

private lemma WireQuad.holds_extends {n : Nat} {q : WireQuad} {p1 p2 : List (Gate n)}
    {d : Fin n → Int} {p : Fin n → Fin n} {r1 r2 c1 c2 : Nat}
    (hq : q.ValidIn p1) (hholds : q.Holds p1 d p r1 r2 c1 c2) (hext : Extends p1 p2) :
    q.Holds p2 d p r1 r2 c1 c2 := by
  unfold WireQuad.Holds at *
  rw [extends_evalWires d hext q.wTot hq.1,
      extends_evalWires d hext q.wPref hq.2.1,
      extends_evalWires d hext q.wSuff hq.2.2.1,
      extends_evalWires d hext q.wSub hq.2.2.2]
  exact hholds

/-- Emit 8 gates to combine two `WireQuad`s `qL` and `qR`. -/
private def emitCombine {n : Nat} (prog : List (Gate n)) (qL qR : WireQuad) :
    WireQuad × List (Gate n) :=
  let w0 := prog.length
  let p1 := Gate.add qL.wTot qR.wTot :: prog             -- w0 = lTot + rTot
  let w1 := w0 + 1
  let p2 := Gate.add qL.wTot qR.wPref :: p1              -- w1 = lTot + rPref
  let w2 := w0 + 2
  let p3 := Gate.max qL.wPref w1 :: p2                   -- w2 = max lPref (lTot + rPref)
  let w3 := w0 + 3
  let p4 := Gate.add qL.wSuff qR.wTot :: p3              -- w3 = lSuff + rTot
  let w4 := w0 + 4
  let p5 := Gate.max qR.wSuff w3 :: p4                   -- w4 = max rSuff (lSuff + rTot)
  let w5 := w0 + 5
  let p6 := Gate.max qL.wSub qR.wSub :: p5               -- w5 = max lSub rSub
  let w6 := w0 + 6
  let p7 := Gate.add qL.wSuff qR.wPref :: p6             -- w6 = lSuff + rPref
  let w7 := w0 + 7
  let p8 := Gate.max w5 w6 :: p7                         -- w7 = max (max lSub rSub) (lSuff + rPref)
  ({ wTot := w0, wPref := w2, wSuff := w4, wSub := w7 }, p8)

private lemma emitCombine_spec {n : Nat} (prog : List (Gate n)) (qL qR : WireQuad)
    (hL : qL.ValidIn prog) (hR : qR.ValidIn prog) :
    let res := emitCombine prog qL qR
    Extends prog res.2 ∧
    res.2.length = prog.length + 8 ∧
    res.1.ValidIn res.2 ∧
    ∀ (d : Fin n → Int) (p : Fin n → Fin n) (r1 r2 c1 cm c2 : Nat),
      c1 ≤ cm → cm ≤ c2 →
      qL.Holds prog d p r1 r2 c1 cm →
      qR.Holds prog d p r1 r2 cm c2 →
      res.1.Holds res.2 d p r1 r2 c1 c2 := by
  dsimp only [emitCombine]
  let w0 := prog.length
  let p1 := Gate.add qL.wTot qR.wTot :: prog
  let p2 := Gate.add qL.wTot qR.wPref :: p1
  let p3 := Gate.max qL.wPref (w0 + 1) :: p2
  let p4 := Gate.add qL.wSuff qR.wTot :: p3
  let p5 := Gate.max qR.wSuff (w0 + 3) :: p4
  let p6 := Gate.max qL.wSub qR.wSub :: p5
  let p7 := Gate.add qL.wSuff qR.wPref :: p6
  let p8 := Gate.max (w0 + 5) (w0 + 6) :: p7
  have hlen1 : p1.length = w0 + 1 := by simp [p1, w0]
  have hlen2 : p2.length = w0 + 2 := by simp [p2, hlen1]
  have hlen3 : p3.length = w0 + 3 := by simp [p3, hlen2]
  have hlen4 : p4.length = w0 + 4 := by simp [p4, hlen3]
  have hlen5 : p5.length = w0 + 5 := by simp [p5, hlen4]
  have hlen6 : p6.length = w0 + 6 := by simp [p6, hlen5]
  have hlen7 : p7.length = w0 + 7 := by simp [p7, hlen6]
  have hlen8 : p8.length = w0 + 8 := by simp [p8, hlen7]
  have hext : Extends prog p8 :=
    ⟨[Gate.max (w0 + 5) (w0 + 6), Gate.add qL.wSuff qR.wPref,
      Gate.max qL.wSub qR.wSub, Gate.max qR.wSuff (w0 + 3),
      Gate.add qL.wSuff qR.wTot, Gate.max qL.wPref (w0 + 1),
      Gate.add qL.wTot qR.wPref, Gate.add qL.wTot qR.wTot], rfl⟩
  refine ⟨hext, hlen8, ⟨by simp; omega, by simp, by simp, by simp⟩, ?_⟩
  intro d p r1 r2 c1 cm c2 h1 h2 hHoldL hHoldR
  have hv0 : evalWires d p1 w0 = evalWires d prog qL.wTot + evalWires d prog qR.wTot :=
    evalWires_cons_self d _ prog
  have hv1 : evalWires d p2 (w0 + 1) = evalWires d prog qL.wTot + evalWires d prog qR.wPref := by
    have h := evalWires_cons_self d (Gate.add qL.wTot qR.wPref) p1
    rw [hlen1] at h
    rw [h]
    simp only [evalGate]
    rw [evalWires_cons_lt d _ prog qL.wTot hL.1, evalWires_cons_lt d _ prog qR.wPref hR.2.1]
  have hv2 : evalWires d p3 (w0 + 2) =
      max (evalWires d prog qL.wPref) (evalWires d prog qL.wTot + evalWires d prog qR.wPref) := by
    have h := evalWires_cons_self d (Gate.max qL.wPref (w0 + 1)) p2
    rw [hlen2] at h
    rw [h]
    simp only [evalGate]
    rw [evalWires_cons_lt d _ p1 qL.wPref (by have := hL.2.1; omega),
        evalWires_cons_lt d _ prog qL.wPref hL.2.1, hv1]
  have hv3 : evalWires d p4 (w0 + 3) = evalWires d prog qL.wSuff + evalWires d prog qR.wTot := by
    have h := evalWires_cons_self d (Gate.add qL.wSuff qR.wTot) p3
    rw [hlen3] at h
    rw [h]
    simp only [evalGate]
    have he3 : Extends prog p3 :=
      ⟨[Gate.max qL.wPref (w0 + 1), Gate.add qL.wTot qR.wPref, Gate.add qL.wTot qR.wTot], rfl⟩
    rw [extends_evalWires d he3 qL.wSuff hL.2.2.1, extends_evalWires d he3 qR.wTot hR.1]
  have hv4 : evalWires d p5 (w0 + 4) =
      max (evalWires d prog qR.wSuff) (evalWires d prog qL.wSuff + evalWires d prog qR.wTot) := by
    have h := evalWires_cons_self d (Gate.max qR.wSuff (w0 + 3)) p4
    rw [hlen4] at h
    rw [h]
    simp only [evalGate]
    have he4 : Extends prog p4 :=
      ⟨[Gate.add qL.wSuff qR.wTot, Gate.max qL.wPref (w0 + 1),
        Gate.add qL.wTot qR.wPref, Gate.add qL.wTot qR.wTot], rfl⟩
    rw [extends_evalWires d he4 qR.wSuff hR.2.2.1, hv3]
  have hv5 : evalWires d p6 (w0 + 5) =
      max (evalWires d prog qL.wSub) (evalWires d prog qR.wSub) := by
    have h := evalWires_cons_self d (Gate.max qL.wSub qR.wSub) p5
    rw [hlen5] at h
    rw [h]
    simp only [evalGate]
    have he5 : Extends prog p5 :=
      ⟨[Gate.max qR.wSuff (w0 + 3), Gate.add qL.wSuff qR.wTot,
        Gate.max qL.wPref (w0 + 1), Gate.add qL.wTot qR.wPref, Gate.add qL.wTot qR.wTot], rfl⟩
    rw [extends_evalWires d he5 qL.wSub hL.2.2.2, extends_evalWires d he5 qR.wSub hR.2.2.2]
  have hv6 : evalWires d p7 (w0 + 6) =
      evalWires d prog qL.wSuff + evalWires d prog qR.wPref := by
    have h := evalWires_cons_self d (Gate.add qL.wSuff qR.wPref) p6
    rw [hlen6] at h
    rw [h]
    simp only [evalGate]
    have he6 : Extends prog p6 :=
      ⟨[Gate.max qL.wSub qR.wSub, Gate.max qR.wSuff (w0 + 3), Gate.add qL.wSuff qR.wTot,
        Gate.max qL.wPref (w0 + 1), Gate.add qL.wTot qR.wPref, Gate.add qL.wTot qR.wTot], rfl⟩
    rw [extends_evalWires d he6 qL.wSuff hL.2.2.1, extends_evalWires d he6 qR.wPref hR.2.1]
  have hv7 : evalWires d p8 (w0 + 7) =
      max (max (evalWires d prog qL.wSub) (evalWires d prog qR.wSub))
          (evalWires d prog qL.wSuff + evalWires d prog qR.wPref) := by
    have h := evalWires_cons_self d (Gate.max (w0 + 5) (w0 + 6)) p7
    rw [hlen7] at h
    rw [h]
    simp only [evalGate]
    rw [evalWires_cons_lt d _ p6 (w0 + 5) (by omega), hv5, hv6]
  have he18 : Extends p1 p8 :=
    ⟨[Gate.max (w0 + 5) (w0 + 6), Gate.add qL.wSuff qR.wPref, Gate.max qL.wSub qR.wSub,
      Gate.max qR.wSuff (w0 + 3), Gate.add qL.wSuff qR.wTot, Gate.max qL.wPref (w0 + 1),
      Gate.add qL.wTot qR.wPref], rfl⟩
  have he38 : Extends p3 p8 :=
    ⟨[Gate.max (w0 + 5) (w0 + 6), Gate.add qL.wSuff qR.wPref, Gate.max qL.wSub qR.wSub,
      Gate.max qR.wSuff (w0 + 3), Gate.add qL.wSuff qR.wTot], rfl⟩
  have he58 : Extends p5 p8 :=
    ⟨[Gate.max (w0 + 5) (w0 + 6), Gate.add qL.wSuff qR.wPref, Gate.max qL.wSub qR.wSub], rfl⟩
  unfold WireQuad.Holds
  change IsSegSummary d p r1 r2 c1 c2
    (evalWires d p8 w0) (evalWires d p8 (w0 + 2)) (evalWires d p8 (w0 + 4)) (evalWires d p8 (w0 + 7))
  rw [extends_evalWires d he18 w0 (by omega), hv0,
      extends_evalWires d he38 (w0 + 2) (by omega), hv2,
      extends_evalWires d he58 (w0 + 4) (by omega), hv4, hv7]
  exact isSegSummary_merge d p r1 r2 c1 cm c2 h1 h2 hHoldL hHoldR

/-- Inner loop: populate merged table entries `(a, b)` for `a ≤ b ≤ a + k`. -/
private def fillRow {n : Nat} (p : Fin n → Fin n) (c1 cm c2 : Nat)
    (tblL tblR : Nat → Nat → WireQuad) (a : Nat) :
    Nat → List (Gate n) → (Nat → Nat → WireQuad) →
    List (Gate n) × (Nat → Nat → WireQuad)
  | 0, prog, tbl =>
      let rows := activeRows p c1 c2
      let rowsL := activeRows p c1 cm
      let rowsR := activeRows p cm c2
      let r1 := loRow rows a a
      let r2 := hiRow rows a a
      let qL := tblL (countLess rowsL r1) (countLess rowsL r2)
      let qR := tblR (countLess rowsR r1) (countLess rowsR r2)
      let (qNew, prog') := emitCombine prog qL qR
      (prog', fun a' b' => if a' = a ∧ b' = a then qNew else tbl a' b')
  | k + 1, prog, tbl =>
      let (prog1, tbl1) := fillRow p c1 cm c2 tblL tblR a k prog tbl
      let b := a + k + 1
      let rows := activeRows p c1 c2
      let rowsL := activeRows p c1 cm
      let rowsR := activeRows p cm c2
      let r1 := loRow rows a b
      let r2 := hiRow rows a b
      let qL := tblL (countLess rowsL r1) (countLess rowsL r2)
      let qR := tblR (countLess rowsR r1) (countLess rowsR r2)
      let (qNew, prog2) := emitCombine prog1 qL qR
      (prog2, fun a' b' => if a' = a ∧ b' = b then qNew else tbl1 a' b')

/-- Outer loop: populate merged table entries `(a, b)` for `0 ≤ a ≤ aLim` and `a ≤ b ≤ s`. -/
private def fillTable {n : Nat} (p : Fin n → Fin n) (c1 cm c2 s : Nat)
    (tblL tblR : Nat → Nat → WireQuad) :
    Nat → List (Gate n) → (Nat → Nat → WireQuad) →
    List (Gate n) × (Nat → Nat → WireQuad)
  | 0, prog, tbl =>
      fillRow p c1 cm c2 tblL tblR 0 s prog tbl
  | a + 1, prog, tbl =>
      let (prog1, tbl1) := fillTable p c1 cm c2 s tblL tblR a prog tbl
      fillRow p c1 cm c2 tblL tblR (a + 1) (s - (a + 1)) prog1 tbl1

private lemma fillRow_spec {n : Nat} (p : Fin n → Fin n) (hBij : Function.Bijective p)
    (c1 cm c2 : Nat) (h1 : c1 ≤ cm) (h2 : cm ≤ c2) (hc2 : c2 ≤ n)
    (tblL tblR : Nat → Nat → WireQuad)
    (prog0 : List (Gate n))
    (hLvalid : ∀ aL bL, aL ≤ bL → bL ≤ cm - c1 → (tblL aL bL).ValidIn prog0)
    (hRvalid : ∀ aR bR, aR ≤ bR → bR ≤ c2 - cm → (tblR aR bR).ValidIn prog0)
    (hLholds : ∀ d aL bL, aL ≤ bL → bL ≤ cm - c1 →
      (tblL aL bL).Holds prog0 d p
        (loRow (activeRows p c1 cm) aL bL) (hiRow (activeRows p c1 cm) aL bL) c1 cm)
    (hRholds : ∀ d aR bR, aR ≤ bR → bR ≤ c2 - cm →
      (tblR aR bR).Holds prog0 d p
        (loRow (activeRows p cm c2) aR bR) (hiRow (activeRows p cm c2) aR bR) cm c2)
    (a k : Nat) (hak : a + k ≤ c2 - c1)
    (prog : List (Gate n)) (hext0 : Extends prog0 prog)
    (tbl : Nat → Nat → WireQuad) :
    let res := fillRow p c1 cm c2 tblL tblR a k prog tbl
    Extends prog res.1 ∧
    res.1.length = prog.length + 8 * (k + 1) ∧
    (∀ a' b', ¬ (a' = a ∧ a ≤ b' ∧ b' ≤ a + k) → res.2 a' b' = tbl a' b') ∧
    (∀ b', a ≤ b' → b' ≤ a + k →
      (res.2 a b').ValidIn res.1 ∧
      ∀ d, (res.2 a b').Holds res.1 d p
        (loRow (activeRows p c1 c2) a b') (hiRow (activeRows p c1 c2) a b') c1 c2) := by
  have hlenM : (activeRows p c1 c2).length = c2 - c1 := activeRows_length p hBij c1 c2 (by omega) hc2
  have hlenL : (activeRows p c1 cm).length = cm - c1 := activeRows_length p hBij c1 cm h1 (by omega)
  have hlenR : (activeRows p cm c2).length = c2 - cm := activeRows_length p hBij cm c2 h2 hc2
  have hpwM := activeRows_pairwise_lt p c1 c2
  have hpwL := activeRows_pairwise_lt p c1 cm
  have hpwR := activeRows_pairwise_lt p cm c2
  have hboundM : ∀ x ∈ activeRows p c1 c2, x < n := fun x hx => ((mem_activeRows p c1 c2 x).mp hx).1
  have hboundL : ∀ x ∈ activeRows p c1 cm, x < n := fun x hx => ((mem_activeRows p c1 cm x).mp hx).1
  have hboundR : ∀ x ∈ activeRows p cm c2, x < n := fun x hx => ((mem_activeRows p cm c2 x).mp hx).1
  have hstep : ∀ (b : Nat) (pr : List (Gate n)) (he : Extends prog0 pr),
      a ≤ b → b ≤ c2 - c1 →
      let rows := activeRows p c1 c2
      let rowsL := activeRows p c1 cm
      let rowsR := activeRows p cm c2
      let r1 := loRow rows a b
      let r2 := hiRow rows a b
      let qL := tblL (countLess rowsL r1) (countLess rowsL r2)
      let qR := tblR (countLess rowsR r1) (countLess rowsR r2)
      let out := emitCombine pr qL qR
      Extends pr out.2 ∧ out.2.length = pr.length + 8 ∧ out.1.ValidIn out.2 ∧
      ∀ d, out.1.Holds out.2 d p r1 r2 c1 c2 := by
    intro b pr he hab hb
    let rows := activeRows p c1 c2
    let rowsL := activeRows p c1 cm
    let rowsR := activeRows p cm c2
    let r1 := loRow rows a b
    let r2 := hiRow rows a b
    have hr12 : r1 ≤ r2 := loRow_le_hiRow hpwM hab (by omega)
    have hr2n : r2 ≤ n := hiRow_le_n hboundM (by omega)
    let aL := countLess rowsL r1
    let bL := countLess rowsL r2
    let aR := countLess rowsR r1
    let bR := countLess rowsR r2
    have haLbL : aL ≤ bL := countLess_mono hpwL hr12
    have hbLle : bL ≤ cm - c1 := by rw [← hlenL]; exact countLess_le_length rowsL r2
    have haRbR : aR ≤ bR := countLess_mono hpwR hr12
    have hbRle : bR ≤ c2 - cm := by rw [← hlenR]; exact countLess_le_length rowsR r2
    have hqLv0 : (tblL aL bL).ValidIn prog0 := hLvalid aL bL haLbL hbLle
    have hqRv0 : (tblR aR bR).ValidIn prog0 := hRvalid aR bR haRbR hbRle
    have hqLv : (tblL aL bL).ValidIn pr := WireQuad.validIn_extends hqLv0 he
    have hqRv : (tblR aR bR).ValidIn pr := WireQuad.validIn_extends hqRv0 he
    rcases emitCombine_spec pr (tblL aL bL) (tblR aR bR) hqLv hqRv with
      ⟨hext', hlen', hval', hhold'⟩
    refine ⟨hext', hlen', hval', ?_⟩
    intro d
    apply hhold' d p r1 r2 c1 cm c2 h1 h2
    · have h0 := WireQuad.holds_extends hqLv0 (hLholds d aL bL haLbL hbLle) he
      exact isSegSummary_of_same_active_rows d p c1 cm r1 r2
        (loRow rowsL aL bL) (hiRow rowsL aL bL) hr12 hr2n
        (loRow_le_hiRow hpwL haLbL (by omega)) (hiRow_le_n hboundL (by omega))
        (same_active_rows_canonical p c1 cm r1 r2 hr12) h0
    · have h0 := WireQuad.holds_extends hqRv0 (hRholds d aR bR haRbR hbRle) he
      exact isSegSummary_of_same_active_rows d p cm c2 r1 r2
        (loRow rowsR aR bR) (hiRow rowsR aR bR) hr12 hr2n
        (loRow_le_hiRow hpwR haRbR (by omega)) (hiRow_le_n hboundR (by omega))
        (same_active_rows_canonical p cm c2 r1 r2 hr12) h0
  induction k with
  | zero =>
      dsimp only [fillRow]
      rcases hstep a prog hext0 (Nat.le_refl a) (by omega) with ⟨hext', hlen', hval', hhold'⟩
      refine ⟨hext', by omega, ?_, ?_⟩
      · intro a' b' hnot
        have hne : ¬ (a' = a ∧ b' = a) := by intro ⟨h1', h2'⟩; exact hnot ⟨h1', by omega, by omega⟩
        simp [hne]
      · intro b' hb1 hb2
        have hba : b' = a := by omega
        subst hba
        simp only [and_self, ↓reduceIte]
        exact ⟨hval', hhold'⟩
  | succ m ih =>
      rcases ih (by omega) with ⟨hext1, hlen1, hpres1, hnew1⟩
      dsimp only [fillRow]
      let res1 := fillRow p c1 cm c2 tblL tblR a m prog tbl
      have hext01 : Extends prog0 res1.1 := extends_trans hext0 hext1
      rcases hstep (a + m + 1) res1.1 hext01 (by omega) (by omega) with
        ⟨hext2, hlen2, hval2, hhold2⟩
      dsimp only [res1] at hlen2
      refine ⟨extends_trans hext1 hext2, by omega, ?_, ?_⟩
      · intro a' b' hnot
        have hne : ¬ (a' = a ∧ b' = a + m + 1) := by
          intro ⟨h1', h2'⟩; exact hnot ⟨h1', by omega, by omega⟩
        simp only [hne, ↓reduceIte]
        exact hpres1 a' b' (fun ⟨h1', h2', h3'⟩ => hnot ⟨h1', h2', by omega⟩)
      · intro b' hb1 hb2
        by_cases hlast : b' = a + m + 1
        · subst hlast
          simp only [and_self, ↓reduceIte]
          exact ⟨hval2, hhold2⟩
        · simp only [hlast, and_false, ↓reduceIte]
          rcases hnew1 b' hb1 (by omega) with ⟨hv1, hh1⟩
          exact ⟨WireQuad.validIn_extends hv1 hext2,
                 fun d => WireQuad.holds_extends hv1 (hh1 d) hext2⟩

private lemma fillTable_spec {n : Nat} (p : Fin n → Fin n) (hBij : Function.Bijective p)
    (c1 cm c2 : Nat) (h1 : c1 ≤ cm) (h2 : cm ≤ c2) (hc2 : c2 ≤ n)
    (tblL tblR : Nat → Nat → WireQuad)
    (prog0 : List (Gate n))
    (hLvalid : ∀ aL bL, aL ≤ bL → bL ≤ cm - c1 → (tblL aL bL).ValidIn prog0)
    (hRvalid : ∀ aR bR, aR ≤ bR → bR ≤ c2 - cm → (tblR aR bR).ValidIn prog0)
    (hLholds : ∀ d aL bL, aL ≤ bL → bL ≤ cm - c1 →
      (tblL aL bL).Holds prog0 d p
        (loRow (activeRows p c1 cm) aL bL) (hiRow (activeRows p c1 cm) aL bL) c1 cm)
    (hRholds : ∀ d aR bR, aR ≤ bR → bR ≤ c2 - cm →
      (tblR aR bR).Holds prog0 d p
        (loRow (activeRows p cm c2) aR bR) (hiRow (activeRows p cm c2) aR bR) cm c2)
    (aLim : Nat) (haLim : aLim ≤ c2 - c1)
    (prog : List (Gate n)) (hext0 : Extends prog0 prog)
    (tbl : Nat → Nat → WireQuad) :
    let s := c2 - c1
    let res := fillTable p c1 cm c2 s tblL tblR aLim prog tbl
    Extends prog res.1 ∧
    res.1.length ≤ prog.length + 8 * (aLim + 1) * (s + 1) ∧
    (∀ a' b', a' ≤ aLim → a' ≤ b' → b' ≤ s →
      (res.2 a' b').ValidIn res.1 ∧
      ∀ d, (res.2 a' b').Holds res.1 d p
        (loRow (activeRows p c1 c2) a' b') (hiRow (activeRows p c1 c2) a' b') c1 c2) := by
  let s := c2 - c1
  induction aLim with
  | zero =>
      dsimp only [fillTable]
      rcases fillRow_spec p hBij c1 cm c2 h1 h2 hc2 tblL tblR prog0
        hLvalid hRvalid hLholds hRholds 0 s (by omega) prog hext0 tbl with
        ⟨hext1, hlen1, _, hnew1⟩
      refine ⟨hext1, ?_, ?_⟩
      · dsimp only [s] at hlen1 ⊢
        have : 8 * (0 + 1) * (c2 - c1 + 1) = 8 * (c2 - c1 + 1) := by omega
        omega
      · intro a' b' ha' hab' hb'
        have ha0 : a' = 0 := by omega
        subst ha0
        exact hnew1 b' hab' (by omega)
  | succ m ih =>
      rcases ih (by omega) with ⟨hext1, hlen1, hnew1⟩
      dsimp only [fillTable]
      let res1 := fillTable p c1 cm c2 s tblL tblR m prog tbl
      have hext01 : Extends prog0 res1.1 := extends_trans hext0 hext1
      rcases fillRow_spec p hBij c1 cm c2 h1 h2 hc2 tblL tblR prog0
        hLvalid hRvalid hLholds hRholds (m + 1) (s - (m + 1)) (by omega) res1.1 hext01 res1.2 with
        ⟨hext2, hlen2, hpres2, hnew2⟩
      refine ⟨extends_trans hext1 hext2, ?_, ?_⟩
      · dsimp only [res1, s] at hlen2 ⊢
        have hle : c2 - c1 - (m + 1) + 1 ≤ c2 - c1 + 1 := by omega
        have hmul1 : 8 * (c2 - c1 - (m + 1) + 1) ≤ 8 * (c2 - c1 + 1) := Nat.mul_le_mul_left 8 hle
        have hmul2 : 8 * (m + 1) * (c2 - c1 + 1) + 8 * (c2 - c1 + 1) = 8 * (m + 1 + 1) * (c2 - c1 + 1) := by
          rw [Nat.mul_assoc 8 (m + 1), Nat.mul_assoc 8 (m + 1 + 1), ← Nat.mul_add]
          congr 1
          rw [Nat.add_mul (m + 1) 1 (c2 - c1 + 1), Nat.one_mul]
        omega
      · intro a' b' ha' hab' hb'
        by_cases hlast : a' = m + 1
        · subst hlast
          exact hnew2 b' hab' (by omega)
        · have hnot : ¬ (a' = m + 1 ∧ m + 1 ≤ b' ∧ b' ≤ m + 1 + (s - (m + 1))) := by
            intro ⟨h1', _, _⟩; exact hlast h1'
          rw [hpres2 a' b' hnot]
          rcases hnew1 a' b' (by omega) hab' hb' with ⟨hv1, hh1⟩
          exact ⟨WireQuad.validIn_extends hv1 hext2,
                 fun d => WireQuad.holds_extends hv1 (hh1 d) hext2⟩

/-- Recursive divide-and-conquer builder on column range `[c1, c1 + width)`. -/
private def buildNode {n : Nat} (p : Fin n → Fin n) :
    (width : Nat) → (c1 : Nat) → List (Gate n) → List (Gate n) × (Nat → Nat → WireQuad)
  | 0, _, prog =>
      let z := prog.length
      let prog' := Gate.zero :: prog
      let q : WireQuad := { wTot := z, wPref := z, wSuff := z, wSub := z }
      (prog', fun _ _ => q)
  | 1, c1, prog =>
      let z := prog.length
      let p1 := Gate.zero :: prog
      let qZero : WireQuad := { wTot := z, wPref := z, wSuff := z, wSub := z }
      if hc : c1 < n then
        let i0 := findPreimage p ⟨c1, hc⟩
        let wv := z + 1
        let p2 := Gate.input i0 :: p1
        let wm := z + 2
        let p3 := Gate.max z wv :: p2
        let qOne : WireQuad := { wTot := wv, wPref := wm, wSuff := wm, wSub := wm }
        (p3, fun a b => if a < b then qOne else qZero)
      else
        (p1, fun _ _ => qZero)
  | w + 2, c1, prog =>
      let width := w + 2
      let wL := width / 2
      let wR := width - wL
      let cm := c1 + wL
      let c2 := c1 + width
      let (prog1, tblL) := buildNode p wL c1 prog
      let (prog2, tblR) := buildNode p wR cm prog1
      let dummy : WireQuad := { wTot := 0, wPref := 0, wSuff := 0, wSub := 0 }
      fillTable p c1 cm c2 width tblL tblR width prog2 (fun _ _ => dummy)
termination_by width => width
decreasing_by
  all_goals omega

private lemma quad_bound_step (s : Nat) (hs : 2 ≤ s) :
    (60 * (s / 2) * (s / 2) + 1) + (60 * (s - s / 2) * (s - s / 2) + 1) +
      8 * (s + 1) * (s + 1) ≤ 60 * s * s + 1 := by
  let k := s / 2
  by_cases heven : s = 2 * k
  · have hsub : s - s / 2 = k := by omega
    have hdiv : s / 2 = k := rfl
    rw [hsub, hdiv, heven]
    have h1 : 60 * (2 * k) * (2 * k) = 240 * (k * k) := by
      have hkk : (2 * k) * (2 * k) = 4 * (k * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
      rw [Nat.mul_assoc, hkk, ← Nat.mul_assoc]
    have h2 : 60 * k * k = 60 * (k * k) := Nat.mul_assoc 60 k k
    have h3 : 8 * (2 * k + 1) * (2 * k + 1) = 32 * (k * k) + 32 * k + 8 := by
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hkk : (2 * k) * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
        omega
      rw [Nat.mul_assoc, this]
      omega
    have hk1 : 1 ≤ k := by omega
    have hk_le_kk : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
    rw [h1, h2, h3]
    omega
  · have hodd : s = 2 * k + 1 := by omega
    have hsub : s - s / 2 = k + 1 := by omega
    have hdiv : s / 2 = k := rfl
    rw [hsub, hdiv, hodd]
    have h1 : 60 * (2 * k + 1) * (2 * k + 1) = 240 * (k * k) + 240 * k + 60 := by
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hkk : (2 * k) * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
        omega
      rw [Nat.mul_assoc, this]
      omega
    have h2 : 60 * k * k = 60 * (k * k) := Nat.mul_assoc 60 k k
    have h3 : 60 * (k + 1) * (k + 1) = 60 * (k * k) + 120 * k + 60 := by
      have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [Nat.mul_assoc, this]
      omega
    have h4 : 8 * (2 * k + 1 + 1) * (2 * k + 1 + 1) = 32 * (k * k) + 64 * k + 32 := by
      have : (2 * k + 1 + 1) * (2 * k + 1 + 1) = 4 * (k * k) + 8 * k + 4 := by
        have h2k : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [h2k, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hkk : (2 * k) * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
        omega
      rw [Nat.mul_assoc, this]
      omega
    have hk1 : 1 ≤ k := by omega
    have hk_le_kk : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
    rw [h1, h2, h3, h4]
    omega

private lemma buildNode_spec {n : Nat} (p : Fin n → Fin n) (hBij : Function.Bijective p) :
    ∀ (width c1 : Nat) (prog : List (Gate n)),
      c1 + width ≤ n →
      let res := buildNode p width c1 prog
      Extends prog res.1 ∧
      res.1.length ≤ prog.length + 60 * width * width + 1 ∧
      (∀ a b, a ≤ b → b ≤ width →
        (res.2 a b).ValidIn res.1 ∧
        ∀ d, (res.2 a b).Holds res.1 d p
          (loRow (activeRows p c1 (c1 + width)) a b)
          (hiRow (activeRows p c1 (c1 + width)) a b)
          c1 (c1 + width)) := by
  intro width
  induction width using Nat.strongRecOn with
  | ind width ih =>
      intro c1 prog hle
      match width with
      | 0 =>
          unfold buildNode
          refine ⟨extends_cons Gate.zero prog, by simp, ?_⟩
          intro a b _ _
          refine ⟨⟨by simp, by simp, by simp, by simp⟩, ?_⟩
          intro d
          unfold WireQuad.Holds
          simp only [Nat.add_zero, evalWires_cons_self, evalGate]
          exact isSegSummary_empty d p _ _ c1
      | 1 =>
          unfold buildNode
          have hc : c1 < n := by omega
          rw [dif_pos hc]
          let z := prog.length
          let p1 := Gate.zero :: prog
          let i0 := findPreimage p ⟨c1, hc⟩
          let p2 := Gate.input i0 :: p1
          let p3 := Gate.max z (z + 1) :: p2
          have hlen1 : p1.length = z + 1 := by simp [p1, z]
          have hlen2 : p2.length = z + 2 := by simp [p2, hlen1]
          have hlen3 : p3.length = z + 3 := by simp [p3, hlen2]
          have hext : Extends prog p3 := ⟨[Gate.max z (z + 1), Gate.input i0, Gate.zero], rfl⟩
          refine ⟨hext, by simp, ?_⟩
          have hrows : activeRows p c1 (c1 + 1) = [i0.val] := activeRows_single p hBij c1 hc
          have hvz : ∀ d, evalWires d p3 z = 0 := by
            intro d
            have he13 : Extends p1 p3 := ⟨[Gate.max z (z + 1), Gate.input i0], rfl⟩
            rw [extends_evalWires d he13 z (by omega)]
            exact evalWires_cons_self d Gate.zero prog
          have hvv : ∀ d, evalWires d p3 (z + 1) = d i0 := by
            intro d
            rw [evalWires_cons_lt d _ p2 (z + 1) (by omega)]
            have h := evalWires_cons_self d (Gate.input i0) p1
            rw [hlen1] at h
            exact h
          have hvm : ∀ d, evalWires d p3 (z + 2) = max 0 (d i0) := by
            intro d
            have h := evalWires_cons_self d (Gate.max z (z + 1)) p2
            rw [hlen2] at h
            rw [h]
            simp only [evalGate]
            have he12 : Extends p1 p2 := ⟨[Gate.input i0], rfl⟩
            rw [extends_evalWires d he12 z (by omega), evalWires_cons_self d Gate.zero prog]
            have h2 := evalWires_cons_self d (Gate.input i0) p1
            rw [hlen1] at h2
            rw [h2]
            rfl
          intro a b hab hb
          by_cases hlt : a < b
          · simp only [hlt, ↓reduceIte]
            have ha0 : a = 0 := by omega
            have hb1 : b = 1 := by omega
            subst ha0; subst hb1
            refine ⟨⟨by simp, by simp, by simp, by simp⟩, ?_⟩
            intro d
            unfold WireQuad.Holds
            change IsSegSummary d p
              (loRow (activeRows p c1 (c1 + 1)) 0 1) (hiRow (activeRows p c1 (c1 + 1)) 0 1)
              c1 (c1 + 1)
              (evalWires d p3 (z + 1)) (evalWires d p3 (z + 2))
              (evalWires d p3 (z + 2)) (evalWires d p3 (z + 2))
            rw [hvv d, hvm d, hrows]
            have hlo : loRow [i0.val] 0 1 = i0.val := by
              unfold loRow; simp [List.getD]
            have hhi : hiRow [i0.val] 0 1 = i0.val + 1 := by
              unfold hiRow; simp [List.getD]
            rw [hlo, hhi]
            have hrect : rectSum d p i0.val (i0.val + 1) c1 (c1 + 1) = d i0 := by
              unfold rectSum
              rw [rangeSum_single, rangeSum_single, dpMat_eval, dif_pos i0.isLt]
              have hpi0 : p ⟨i0.val, i0.isLt⟩ = ⟨c1, hc⟩ := findPreimage_spec p hBij.2 ⟨c1, hc⟩
              rw [if_pos (congrArg Fin.val hpi0)]
            rw [← hrect]
            exact isSegSummary_single d p i0.val (i0.val + 1) c1
          · simp only [hlt, ↓reduceIte]
            refine ⟨⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, ?_⟩
            intro d
            unfold WireQuad.Holds
            change IsSegSummary d p
              (loRow (activeRows p c1 (c1 + 1)) a b) (hiRow (activeRows p c1 (c1 + 1)) a b)
              c1 (c1 + 1)
              (evalWires d p3 z) (evalWires d p3 z) (evalWires d p3 z) (evalWires d p3 z)
            rw [hvz d]
            have hlo : loRow (activeRows p c1 (c1 + 1)) a b = 0 := by
              unfold loRow; rw [if_neg hlt]
            have hhi : hiRow (activeRows p c1 (c1 + 1)) a b = 0 := by
              unfold hiRow; rw [if_neg hlt]
            rw [hlo, hhi]
            have hrect : rectSum d p 0 0 c1 (c1 + 1) = 0 := rectSum_empty_rows d p 0 c1 (c1 + 1)
            have hmax0 : max (0 : Int) 0 = 0 := Int.max_eq_left (Int.le_refl 0)
            have h := isSegSummary_single d p 0 0 c1
            dsimp only at h
            rw [hrect, hmax0] at h
            exact h
      | w + 2 =>
          unfold buildNode
          let s := w + 2
          let wL := s / 2
          let wR := s - wL
          let cm := c1 + wL
          let c2 := c1 + s
          have hL := ih wL (by omega) c1 prog (by omega)
          let resL := buildNode p wL c1 prog
          have hR := ih wR (by omega) cm resL.1 (by omega)
          let resR := buildNode p wR cm resL.1
          rcases hL with ⟨hextL, hlenL, htblL⟩
          rcases hR with ⟨hextR, hlenR, htblR⟩
          have hs_eq : c2 - c1 = s := by omega
          have hLvalid' : ∀ aL bL, aL ≤ bL → bL ≤ cm - c1 → (resL.2 aL bL).ValidIn resR.1 := by
            intro aL bL hab hb
            exact WireQuad.validIn_extends (htblL aL bL hab (by omega)).1 hextR
          have hRvalid' : ∀ aR bR, aR ≤ bR → bR ≤ c2 - cm → (resR.2 aR bR).ValidIn resR.1 := by
            intro aR bR hab hb
            exact (htblR aR bR hab (by omega)).1
          have hLholds' : ∀ d aL bL, aL ≤ bL → bL ≤ cm - c1 →
              (resL.2 aL bL).Holds resR.1 d p
                (loRow (activeRows p c1 cm) aL bL) (hiRow (activeRows p c1 cm) aL bL) c1 cm := by
            intro d aL bL hab hb
            have h := htblL aL bL hab (by omega)
            exact WireQuad.holds_extends h.1 (h.2 d) hextR
          have hRholds' : ∀ d aR bR, aR ≤ bR → bR ≤ c2 - cm →
              (resR.2 aR bR).Holds resR.1 d p
                (loRow (activeRows p cm c2) aR bR) (hiRow (activeRows p cm c2) aR bR) cm c2 := by
            intro d aR bR hab hb
            have h := htblR aR bR hab (by omega)
            have hcmR : cm + wR = c2 := by omega
            rw [hcmR] at h
            exact h.2 d
          have hFT := fillTable_spec p hBij c1 cm c2 (by omega) (by omega) (by omega)
            resL.2 resR.2 resR.1 hLvalid' hRvalid' hLholds' hRholds'
            s (by omega) resR.1 (extends_refl resR.1) (fun _ _ => { wTot := 0, wPref := 0, wSuff := 0, wSub := 0 })
          dsimp only at hFT
          rw [hs_eq] at hFT
          rcases hFT with ⟨hextFT, hlenFT, htblFT⟩
          refine ⟨extends_trans hextL (extends_trans hextR hextFT), ?_, ?_⟩
          · dsimp only [resL, resR, s, wL, wR, cm, c2] at hlenL hlenR hlenFT ⊢
            have hq := quad_bound_step (w + 2) (by omega)
            omega
          · intro a b hab hb
            exact htblFT a b (by omega) hab hb

/-! ### Section 7: Root maximum aggregation and final proof of `main` -/

/-- Fold `.max` gates over `(tbl a b).wSub` for `a ≤ b ≤ a + k`. -/
private def maxRow {n : Nat} (tbl : Nat → Nat → WireQuad) (a : Nat) :
    Nat → Nat → List (Gate n) → Nat × List (Gate n)
  | 0, acc, prog =>
      let w := prog.length
      (w, Gate.max acc (tbl a a).wSub :: prog)
  | k + 1, acc, prog =>
      let (acc1, prog1) := maxRow tbl a k acc prog
      let w := prog1.length
      (w, Gate.max acc1 (tbl a (a + k + 1)).wSub :: prog1)

/-- Fold `.max` gates over all `0 ≤ a ≤ aLim` and `a ≤ b ≤ n`. -/
private def maxTable {n : Nat} (tbl : Nat → Nat → WireQuad) :
    Nat → Nat → List (Gate n) → Nat × List (Gate n)
  | 0, acc, prog =>
      maxRow tbl 0 n acc prog
  | a + 1, acc, prog =>
      let (acc1, prog1) := maxTable tbl a acc prog
      maxRow tbl (a + 1) (n - (a + 1)) acc1 prog1

private lemma maxRow_spec {n : Nat} (tbl : Nat → Nat → WireQuad)
    (prog0 : List (Gate n)) (a k : Nat)
    (htbl : ∀ b, a ≤ b → b ≤ a + k → (tbl a b).ValidIn prog0)
    (acc : Nat) (prog : List (Gate n))
    (hext0 : Extends prog0 prog) (_hacc : acc < prog.length) :
    let res := maxRow tbl a k acc prog
    Extends prog res.2 ∧
    res.2.length = prog.length + (k + 1) ∧
    res.1 + 1 = res.2.length ∧
    (∀ d, evalWires d res.2 res.1 ≥ evalWires d prog acc ∧
      (∀ b, a ≤ b → b ≤ a + k → evalWires d res.2 res.1 ≥ evalWires d prog0 (tbl a b).wSub) ∧
      (evalWires d res.2 res.1 = evalWires d prog acc ∨
       ∃ b, a ≤ b ∧ b ≤ a + k ∧ evalWires d res.2 res.1 = evalWires d prog0 (tbl a b).wSub)) := by
  induction k with
  | zero =>
      dsimp only [maxRow]
      refine ⟨extends_cons _ prog, by simp, by simp, ?_⟩
      intro d
      rw [evalWires_cons_self]
      simp only [evalGate]
      have hwb : (tbl a a).wSub < prog0.length := (htbl a (Nat.le_refl a) (Nat.le_refl a)).2.2.2
      rw [extends_evalWires d hext0 (tbl a a).wSub hwb]
      refine ⟨Int.le_max_left _ _, ?_, ?_⟩
      · intro b hb1 hb2
        have hba : b = a := by omega
        subst hba
        exact Int.le_max_right _ _
      · by_cases h : evalWires d prog acc ≤ evalWires d prog0 (tbl a a).wSub
        · right; exact ⟨a, Nat.le_refl a, Nat.le_refl a, Int.max_eq_right h⟩
        · left; exact Int.max_eq_left (by omega)
  | succ m ih =>
      rcases ih (fun b hb1 hb2 => htbl b hb1 (by omega)) with
        ⟨hext1, hlen1, hw1, hval1⟩
      dsimp only [maxRow]
      let res1 := maxRow tbl a m acc prog
      refine ⟨extends_trans hext1 (extends_cons _ res1.2), by simp; omega, by simp, ?_⟩
      intro d
      rw [evalWires_cons_self]
      simp only [evalGate]
      have hwb : (tbl a (a + m + 1)).wSub < prog0.length :=
        (htbl (a + m + 1) (by omega) (by omega)).2.2.2
      rw [extends_evalWires d (extends_trans hext0 hext1) (tbl a (a + m + 1)).wSub hwb]
      rcases hval1 d with ⟨hgeAcc, hgePrev, hwitPrev⟩
      refine ⟨Int.le_trans hgeAcc (Int.le_max_left _ _), ?_, ?_⟩
      · intro b hb1 hb2
        by_cases hlast : b = a + m + 1
        · subst hlast; exact Int.le_max_right _ _
        · exact Int.le_trans (hgePrev b hb1 (by omega)) (Int.le_max_left _ _)
      · by_cases h : evalWires d (maxRow tbl a m acc prog).2 (maxRow tbl a m acc prog).1 ≤
            evalWires d prog0 (tbl a (a + m + 1)).wSub
        · right; exact ⟨a + m + 1, by omega, by omega, Int.max_eq_right h⟩
        · rw [Int.max_eq_left (by omega)]
          rcases hwitPrev with hacc' | ⟨b, hb1, hb2, hbeq⟩
          · left; exact hacc'
          · right; exact ⟨b, hb1, by omega, hbeq⟩

private lemma maxTable_spec {n : Nat} (tbl : Nat → Nat → WireQuad)
    (prog0 : List (Gate n))
    (htbl : ∀ a b, a ≤ b → b ≤ n → (tbl a b).ValidIn prog0)
    (aLim : Nat) (haLim : aLim ≤ n)
    (acc : Nat) (prog : List (Gate n))
    (hext0 : Extends prog0 prog) (hacc : acc < prog.length) :
    let res := maxTable tbl aLim acc prog
    Extends prog res.2 ∧
    res.2.length ≤ prog.length + (aLim + 1) * (n + 1) ∧
    res.1 + 1 = res.2.length ∧
    (∀ d, evalWires d res.2 res.1 ≥ evalWires d prog acc ∧
      (∀ a b, a ≤ aLim → a ≤ b → b ≤ n →
        evalWires d res.2 res.1 ≥ evalWires d prog0 (tbl a b).wSub) ∧
      (evalWires d res.2 res.1 = evalWires d prog acc ∨
       ∃ a b, a ≤ aLim ∧ a ≤ b ∧ b ≤ n ∧
         evalWires d res.2 res.1 = evalWires d prog0 (tbl a b).wSub)) := by
  induction aLim with
  | zero =>
      dsimp only [maxTable]
      rcases maxRow_spec tbl prog0 0 n (fun b hb1 hb2 => htbl 0 b hb1 (by omega)) acc prog hext0 hacc with
        ⟨hext1, hlen1, hw1, hval1⟩
      refine ⟨hext1, by simp; omega, hw1, ?_⟩
      intro d
      rcases hval1 d with ⟨hgeAcc, hgeB, hwitB⟩
      refine ⟨hgeAcc, ?_, ?_⟩
      · intro a b ha hab hb
        have ha0 : a = 0 := by omega
        subst ha0
        exact hgeB b hab (by omega)
      · rcases hwitB with hacc' | ⟨b, hb1, hb2, hbeq⟩
        · left; exact hacc'
        · right; exact ⟨0, b, Nat.le_refl 0, hb1, by omega, hbeq⟩
  | succ m ih =>
      rcases ih (by omega) with ⟨hext1, hlen1, hw1, hval1⟩
      dsimp only [maxTable]
      let res1 := maxTable tbl m acc prog
      have hacc1 : res1.1 < res1.2.length := by dsimp only [res1]; omega
      rcases maxRow_spec tbl prog0 (m + 1) (n - (m + 1))
        (fun b hb1 hb2 => htbl (m + 1) b hb1 (by omega))
        res1.1 res1.2 (extends_trans hext0 hext1) hacc1 with
        ⟨hext2, hlen2, hw2, hval2⟩
      refine ⟨extends_trans hext1 hext2, ?_, hw2, ?_⟩
      · dsimp only [res1] at hlen2 ⊢
        have hle : n - (m + 1) + 1 ≤ n + 1 := by omega
        have hmul : (m + 1) * (n + 1) + (n + 1) = (m + 1 + 1) * (n + 1) := by
          rw [Nat.add_mul (m + 1) 1 (n + 1), Nat.one_mul]
        omega
      · intro d
        rcases hval1 d with ⟨hgeAcc1, hgePrev1, hwitPrev1⟩
        rcases hval2 d with ⟨hgeAcc2, hgeRow2, hwitRow2⟩
        refine ⟨Int.le_trans hgeAcc1 hgeAcc2, ?_, ?_⟩
        · intro a b ha hab hb
          by_cases hlast : a = m + 1
          · subst hlast; exact hgeRow2 b hab (by rw [Nat.add_sub_cancel' haLim]; exact hb)
          · exact Int.le_trans (hgePrev1 a b (by omega) hab hb) hgeAcc2
        · rcases hwitRow2 with heq1 | ⟨b, hb1, hb2, hbeq⟩
          · rw [heq1]
            rcases hwitPrev1 with hacc' | ⟨a, b, ha, hab, hb, hbeq⟩
            · left; exact hacc'
            · right; exact ⟨a, b, by omega, hab, hb, hbeq⟩
          · right; exact ⟨m + 1, b, Nat.le_refl _, hb1, by omega, hbeq⟩

private lemma quadratic_solver (n : Nat) (p : Fin n → Fin n) (hBij : Function.Bijective p) :
    ∃ prog : List (Gate n),
      prog.length ≤ 65 * n * n + 65 ∧
      ∀ d : Fin n → Int, IsMaxRectSum d p (evalProg d prog) := by
  have hBN := buildNode_spec p hBij n 0 [] (by omega)
  let resNode := buildNode p n 0 []
  rcases hBN with ⟨_, hlenNode, htblNode⟩
  simp only [Nat.zero_add, List.length_nil] at hlenNode htblNode
  have hMT := maxTable_spec resNode.2 resNode.1
    (fun a b hab hb => (htblNode a b hab hb).1) n (Nat.le_refl n)
    (resNode.2 0 0).wSub resNode.1 (extends_refl resNode.1)
    (htblNode 0 0 (Nat.le_refl 0) (Nat.zero_le n)).1.2.2.2
  let resMax := maxTable resNode.2 n (resNode.2 0 0).wSub resNode.1
  rcases hMT with ⟨_, hlenMax, hwMax, hvalMax⟩
  refine ⟨resMax.2, ?_, ?_⟩
  · have hnn : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h60 : 60 * n * n = 60 * (n * n) := Nat.mul_assoc 60 n n
    have h65 : 65 * n * n = 65 * (n * n) := Nat.mul_assoc 65 n n
    have hn_le : 2 * n ≤ 2 * (n * n) + 2 := by
      cases n with
      | zero => omega
      | succ m =>
          have : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_of_pos_right (m + 1) (by omega)
          omega
    dsimp only [resNode, resMax] at hlenNode hlenMax ⊢
    rw [hnn] at hlenMax
    rw [h60] at hlenNode
    rw [h65]
    omega
  · intro d
    have hne : resMax.2 ≠ [] := by
      intro hnil; rw [hnil] at hwMax; simp at hwMax
    have heval : evalProg d resMax.2 = evalWires d resMax.2 resMax.1 := by
      cases h : resMax.2 with
      | nil => exact absurd h hne
      | cons g gs =>
          unfold evalProg
          have hlen : resMax.1 = gs.length := by rw [h] at hwMax; simp at hwMax; omega
          rw [hlen]
    rw [heval]
    rcases hvalMax d with ⟨_, hgeAll, hwit⟩
    have hrowsLen : (activeRows p 0 n).length = n := by
      have := activeRows_length p hBij 0 n (Nat.zero_le n) (Nat.le_refl n)
      omega
    have hpw := activeRows_pairwise_lt p 0 n
    have hbound : ∀ x ∈ activeRows p 0 n, x < n := fun x hx => ((mem_activeRows p 0 n x).mp hx).1
    constructor
    · have hexAB : ∃ a b, a ≤ b ∧ b ≤ n ∧
          evalWires d resMax.2 resMax.1 = evalWires d resNode.1 (resNode.2 a b).wSub := by
        rcases hwit with h00 | ⟨a, b, _, hab, hb, heq⟩
        · exact ⟨0, 0, Nat.le_refl 0, Nat.zero_le n, h00⟩
        · exact ⟨a, b, hab, hb, heq⟩
      rcases hexAB with ⟨a, b, hab, hb, heq⟩
      have hseg := (htblNode a b hab hb).2 d
      rcases hseg.2.2.2.1 with ⟨c1, c2, hc1, hc12, hc2, hrect⟩
      refine ⟨loRow (activeRows p 0 n) a b, hiRow (activeRows p 0 n) a b, c1, c2,
        loRow_le_hiRow hpw hab (by omega), hiRow_le_n hbound (by omega), hc12, hc2, ?_⟩
      rw [hrect, ← heq]
    · intro r1 r2 c1 c2 hr1 hr2 hc1 hc2
      let rows := activeRows p 0 n
      let a := countLess rows r1
      let b := countLess rows r2
      have hab : a ≤ b := countLess_mono hpw hr1
      have hb : b ≤ n := by rw [← hrowsLen]; exact countLess_le_length rows r2
      have hseg0 := (htblNode a b hab hb).2 d
      have hseg := isSegSummary_of_same_active_rows d p 0 n r1 r2
        (loRow rows a b) (hiRow rows a b) hr1 hr2
        (loRow_le_hiRow hpw hab (by omega)) (hiRow_le_n hbound (by omega))
        (same_active_rows_canonical p 0 n r1 r2 hr1) hseg0
      have hleSub := hseg.2.2.2.2 c1 c2 (Nat.zero_le c1) hc1 hc2
      have hleAns := hgeAll a b (by omega) hab hb
      exact Int.le_trans hleSub hleAns

theorem main :
    (∃ C : Nat,
      ∀ (n : Nat) (p : Fin n → Fin n),
        Function.Bijective p →
        ∃ prog : List (Gate n),
          prog.length ≤ C * n * n + C ∧
          ∀ d : Fin n → Int, IsMaxRectSum d p (evalProg d prog)) ∧
    (∀ (n : Nat) (d : Fin n → Int) (p : Fin n → Fin n),
      2 ≤ n →
      Function.Bijective p →
      ∀ ans : Int, IsMaxRectSum d p ans ↔ IsMaxNonemptyRectSum d p ans) :=
  ⟨⟨65, quadratic_solver⟩, fun _ d p hn _ ans => nonempty_equiv d p hn ans⟩

end OMA.P_mo_136421

theorem OMA.solution : type_of% @OMA.S_mo_136421.main :=
  OMA.P_mo_136421.main
