import OMAStatements.S_mo_327227

open OMA.S_mo_327227

namespace OMA.P_mo_327227

/-! ### Section 1: Basic Rational, Argmax/Argmin, and FinPoset Helpers -/

private theorem rat_lt_of_le_of_ne {a b : ℚ} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  lt_of_le_of_ne h1 h2

private theorem rat_le_of_lt {a b : ℚ} (h : a < b) : a ≤ b :=
  le_of_lt h

private theorem argMaxAux_ge {n : Nat} (L : Fin n → ℚ) :
    ∀ (k : Nat) (hk : k < n) (j : Fin n), j.val ≤ k → L j ≤ L (argMaxAux L k hk)
  | 0, hk, j, hj => by
    have hjeq : j = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
    rw [hjeq]; exact le_refl _
  | k + 1, hk, j, hj => by
    simp only [argMaxAux]
    set prev := argMaxAux L k (Nat.lt_of_succ_lt hk)
    set cur : Fin n := ⟨k + 1, hk⟩
    by_cases hcmp : L prev < L cur
    · rw [if_pos hcmp]
      by_cases hjk : j.val ≤ k
      · exact le_trans (argMaxAux_ge L k (Nat.lt_of_succ_lt hk) j hjk) (le_of_lt hcmp)
      · have hjeq : j = cur := Fin.ext (by dsimp only [cur]; omega)
        rw [hjeq]
    · rw [if_neg hcmp]
      by_cases hjk : j.val ≤ k
      · exact argMaxAux_ge L k (Nat.lt_of_succ_lt hk) j hjk
      · have hjeq : j = cur := Fin.ext (by dsimp only [cur]; omega)
        rw [hjeq]; exact not_lt.mp hcmp

private theorem argMax_ge {n : Nat} (hn : 0 < n) (L : Fin n → ℚ) (j : Fin n) :
    L j ≤ L (argMax hn L) :=
  argMaxAux_ge L (n - 1) (Nat.sub_lt hn Nat.one_pos) j (by have := j.isLt; omega)

private theorem argMax_eq_of_ge {n : Nat} (hn : 0 < n) {L : Fin n → ℚ}
    (hInj : ∀ x y, x ≠ y → L x ≠ L y) {x : Fin n} (hx : ∀ j, L j ≤ L x) :
    argMax hn L = x := by
  by_contra hne
  have h1 := argMax_ge hn L x
  have h2 := hx (argMax hn L)
  exact hInj _ _ hne (le_antisymm h2 h1)

private theorem argMinAux_le {n : Nat} (L : Fin n → ℚ) :
    ∀ (k : Nat) (hk : k < n) (j : Fin n), j.val ≤ k → L (argMinAux L k hk) ≤ L j
  | 0, hk, j, hj => by
    have hjeq : j = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
    rw [hjeq]; exact le_refl _
  | k + 1, hk, j, hj => by
    simp only [argMinAux]
    set prev := argMinAux L k (Nat.lt_of_succ_lt hk)
    set cur : Fin n := ⟨k + 1, hk⟩
    by_cases hcmp : L cur < L prev
    · rw [if_pos hcmp]
      by_cases hjk : j.val ≤ k
      · exact le_trans (le_of_lt hcmp) (argMinAux_le L k (Nat.lt_of_succ_lt hk) j hjk)
      · have hjeq : j = cur := Fin.ext (by dsimp only [cur]; omega)
        rw [hjeq]
    · rw [if_neg hcmp]
      by_cases hjk : j.val ≤ k
      · exact argMinAux_le L k (Nat.lt_of_succ_lt hk) j hjk
      · have hjeq : j = cur := Fin.ext (by dsimp only [cur]; omega)
        rw [hjeq]; exact not_lt.mp hcmp

private theorem argMin_le {n : Nat} (hn : 0 < n) (L : Fin n → ℚ) (j : Fin n) :
    L (argMin hn L) ≤ L j :=
  argMinAux_le L (n - 1) (Nat.sub_lt hn Nat.one_pos) j (by have := j.isLt; omega)

private theorem argMin_eq_of_le {n : Nat} (hn : 0 < n) {L : Fin n → ℚ}
    (hInj : ∀ x y, x ≠ y → L x ≠ L y) {x : Fin n} (hx : ∀ j, L x ≤ L j) :
    argMin hn L = x := by
  by_contra hne
  have h1 := argMin_le hn L x
  have h2 := hx (argMin hn L)
  exact hInj _ _ hne (le_antisymm h1 h2)

private theorem maxBelowAux_spec {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) (x : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      match maxBelowAux P L x k hk with
      | none => ∀ z : Fin n, z.val < k → ¬(P.le z x ∧ z ≠ x)
      | some y => P.le y x ∧ y ≠ x ∧ ∀ z : Fin n, z.val < k → P.le z x → z ≠ x → L z ≤ L y
  | 0, _ => by
    intro z hz; omega
  | k + 1, hk => by
    have ih := maxBelowAux_spec P L x k (Nat.le_of_succ_le hk)
    simp only [maxBelowAux]
    let _ := P.decLe
    set cur : Fin n := ⟨k, hk⟩
    by_cases hcur : P.le cur x ∧ cur ≠ x
    · rw [if_pos hcur]
      cases hprev : maxBelowAux P L x k (Nat.le_of_succ_le hk) with
      | none =>
        rw [hprev] at ih
        refine ⟨hcur.1, hcur.2, ?_⟩
        intro z hz hzx hne
        by_cases hzk : z.val < k
        · exact absurd ⟨hzx, hne⟩ (ih z hzk)
        · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
          rw [hzeq]
      | some p =>
        rw [hprev] at ih; dsimp only
        by_cases hcmp : L p < L cur
        · rw [if_pos hcmp]
          refine ⟨hcur.1, hcur.2, ?_⟩
          intro z hz hzx hne
          by_cases hzk : z.val < k
          · exact le_trans (ih.2.2 z hzk hzx hne) (le_of_lt hcmp)
          · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
            rw [hzeq]
        · rw [if_neg hcmp]
          refine ⟨ih.1, ih.2.1, ?_⟩
          intro z hz hzx hne
          by_cases hzk : z.val < k
          · exact ih.2.2 z hzk hzx hne
          · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
            rw [hzeq]; exact not_lt.mp hcmp
    · rw [if_neg hcur]
      cases hprev : maxBelowAux P L x k (Nat.le_of_succ_le hk) with
      | none =>
        rw [hprev] at ih
        intro z hz hzx
        by_cases hzk : z.val < k
        · exact ih z hzk hzx
        · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
          rw [hzeq] at hzx; exact hcur hzx
      | some p =>
        rw [hprev] at ih
        refine ⟨ih.1, ih.2.1, ?_⟩
        intro z hz hzx hne
        by_cases hzk : z.val < k
        · exact ih.2.2 z hzk hzx hne
        · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
          rw [hzeq] at hzx hne; exact absurd ⟨hzx, hne⟩ hcur

private theorem maxBelow_none_iff {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) (x : Fin n) :
    maxBelow P L x = none ↔ ∀ z : Fin n, P.le z x → z ≠ x → False := by
  have h := maxBelowAux_spec P L x n (Nat.le_refl n)
  unfold maxBelow
  cases hm : maxBelowAux P L x n (Nat.le_refl n) with
  | none =>
    rw [hm] at h
    exact ⟨fun _ z hzx hne => h z z.isLt ⟨hzx, hne⟩, fun _ => rfl⟩
  | some y =>
    rw [hm] at h
    exact ⟨fun hc => absurd hc (by simp), fun hall => absurd (hall y h.1 h.2.1) id⟩

private theorem maxBelow_some_spec {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) {x y : Fin n}
    (h : maxBelow P L x = some y) :
    P.le y x ∧ y ≠ x ∧ ∀ z : Fin n, P.le z x → z ≠ x → L z ≤ L y := by
  have hs := maxBelowAux_spec P L x n (Nat.le_refl n)
  unfold maxBelow at h
  rw [h] at hs
  exact ⟨hs.1, hs.2.1, fun z hzx hne => hs.2.2 z z.isLt hzx hne⟩

private theorem maxBelow_eq_some_of_spec {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hInj : ∀ a b, a ≠ b → L a ≠ L b) {x y : Fin n}
    (h1 : P.le y x) (h2 : y ≠ x) (h3 : ∀ z, P.le z x → z ≠ x → L z ≤ L y) :
    maxBelow P L x = some y := by
  cases hm : maxBelow P L x with
  | none => exact absurd ((maxBelow_none_iff P L x).1 hm y h1 h2) id
  | some w =>
    have hw := maxBelow_some_spec P L hm
    have hle1 := hw.2.2 y h1 h2
    have hle2 := h3 w hw.1 hw.2.1
    by_cases heq : w = y
    · rw [heq]
    · exact absurd (le_antisymm hle2 hle1) (hInj w y heq)

private theorem minAboveAux_spec {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) (x : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      match minAboveAux P L x k hk with
      | none => ∀ z : Fin n, z.val < k → ¬(P.le x z ∧ x ≠ z)
      | some y => P.le x y ∧ x ≠ y ∧ ∀ z : Fin n, z.val < k → P.le x z → x ≠ z → L y ≤ L z
  | 0, _ => by
    intro z hz; omega
  | k + 1, hk => by
    have ih := minAboveAux_spec P L x k (Nat.le_of_succ_le hk)
    simp only [minAboveAux]
    let _ := P.decLe
    set cur : Fin n := ⟨k, hk⟩
    by_cases hcur : P.le x cur ∧ x ≠ cur
    · rw [if_pos hcur]
      cases hprev : minAboveAux P L x k (Nat.le_of_succ_le hk) with
      | none =>
        rw [hprev] at ih
        refine ⟨hcur.1, hcur.2, ?_⟩
        intro z hz hxz hne
        by_cases hzk : z.val < k
        · exact absurd ⟨hxz, hne⟩ (ih z hzk)
        · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
          rw [hzeq]
      | some p =>
        rw [hprev] at ih; dsimp only
        by_cases hcmp : L cur < L p
        · rw [if_pos hcmp]
          refine ⟨hcur.1, hcur.2, ?_⟩
          intro z hz hxz hne
          by_cases hzk : z.val < k
          · exact le_trans (le_of_lt hcmp) (ih.2.2 z hzk hxz hne)
          · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
            rw [hzeq]
        · rw [if_neg hcmp]
          refine ⟨ih.1, ih.2.1, ?_⟩
          intro z hz hxz hne
          by_cases hzk : z.val < k
          · exact ih.2.2 z hzk hxz hne
          · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
            rw [hzeq]; exact not_lt.mp hcmp
    · rw [if_neg hcur]
      cases hprev : minAboveAux P L x k (Nat.le_of_succ_le hk) with
      | none =>
        rw [hprev] at ih
        intro z hz hxz
        by_cases hzk : z.val < k
        · exact ih z hzk hxz
        · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
          rw [hzeq] at hxz; exact hcur hxz
      | some p =>
        rw [hprev] at ih
        refine ⟨ih.1, ih.2.1, ?_⟩
        intro z hz hxz hne
        by_cases hzk : z.val < k
        · exact ih.2.2 z hzk hxz hne
        · have hzeq : z = cur := Fin.ext (by dsimp only [cur]; omega)
          rw [hzeq] at hxz hne; exact absurd ⟨hxz, hne⟩ hcur

private theorem minAbove_none_iff {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) (x : Fin n) :
    minAbove P L x = none ↔ ∀ z : Fin n, P.le x z → x ≠ z → False := by
  have h := minAboveAux_spec P L x n (Nat.le_refl n)
  unfold minAbove
  cases hm : minAboveAux P L x n (Nat.le_refl n) with
  | none =>
    rw [hm] at h
    exact ⟨fun _ z hxz hne => h z z.isLt ⟨hxz, hne⟩, fun _ => rfl⟩
  | some y =>
    rw [hm] at h
    exact ⟨fun hc => absurd hc (by simp), fun hall => absurd (hall y h.1 h.2.1) id⟩

private theorem minAbove_some_spec {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) {x y : Fin n}
    (h : minAbove P L x = some y) :
    P.le x y ∧ x ≠ y ∧ ∀ z : Fin n, P.le x z → x ≠ z → L y ≤ L z := by
  have hs := minAboveAux_spec P L x n (Nat.le_refl n)
  unfold minAbove at h
  rw [h] at hs
  exact ⟨hs.1, hs.2.1, fun z hxz hne => hs.2.2 z z.isLt hxz hne⟩

private theorem minAbove_eq_some_of_spec {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hInj : ∀ a b, a ≠ b → L a ≠ L b) {x y : Fin n}
    (h1 : P.le x y) (h2 : x ≠ y) (h3 : ∀ z, P.le x z → x ≠ z → L y ≤ L z) :
    minAbove P L x = some y := by
  cases hm : minAbove P L x with
  | none => exact absurd ((minAbove_none_iff P L x).1 hm y h1 h2) id
  | some w =>
    have hw := minAbove_some_spec P L hm
    have hle1 := hw.2.2 y h1 h2
    have hle2 := h3 w hw.1 hw.2.1
    by_cases heq : w = y
    · rw [heq]
    · exact absurd (le_antisymm hle1 hle2) (hInj w y heq)

private theorem isCover_of_maxBelow {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L) {x y : Fin n} (h : maxBelow P L x = some y) :
    IsCover P y x := by
  have hs := maxBelow_some_spec P L h
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro z hyz hzx
  by_cases hzx_eq : z = x
  · exact Or.inr hzx_eq
  · left
    have hle1 : L y ≤ L z := hO.1.2 y z hyz
    have hle2 : L z ≤ L y := hs.2.2 z hzx hzx_eq
    by_contra hne
    exact hO.2 z y hne (le_antisymm hle2 hle1)

private theorem isCover_of_minAbove {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L) {x y : Fin n} (h : minAbove P L x = some y) :
    IsCover P x y := by
  have hs := minAbove_some_spec P L h
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro z hxz hzy
  by_cases hxz_eq : z = x
  · exact Or.inl hxz_eq
  · right
    have hle1 : L z ≤ L y := hO.1.2 z y hzy
    have hle2 : L y ≤ L z := hs.2.2 z hxz (fun h' => hxz_eq h'.symm)
    by_contra hne
    exact hO.2 z y hne (le_antisymm hle1 hle2)

/-! ### Section 2: Counting Strictly Below / Above for Fuel Sufficiency -/

private def countPredAux {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => countPredAux p k (Nat.le_of_succ_le hk) + if p ⟨k, hk⟩ then 1 else 0

private def countPred {n : Nat} (p : Fin n → Prop) [DecidablePred p] : Nat :=
  countPredAux p n (Nat.le_refl n)

private theorem countPredAux_le_of_imp {n : Nat} {p q : Fin n → Prop}
    [DecidablePred p] [DecidablePred q] (himp : ∀ z, p z → q z) :
    ∀ (k : Nat) (hk : k ≤ n), countPredAux p k hk ≤ countPredAux q k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    simp only [countPredAux]
    have ih := countPredAux_le_of_imp himp k (Nat.le_of_succ_le hk)
    by_cases hp : p ⟨k, hk⟩
    · rw [if_pos hp, if_pos (himp _ hp)]; omega
    · rw [if_neg hp]; split_ifs <;> omega

private theorem countPredAux_lt_of_imp_witness {n : Nat} {p q : Fin n → Prop}
    [DecidablePred p] [DecidablePred q] (himp : ∀ z, p z → q z)
    {w : Fin n} (hwq : q w) (hwp : ¬p w) :
    ∀ (k : Nat) (hk : k ≤ n), w.val < k → countPredAux p k hk < countPredAux q k hk
  | 0, _, hlt => by omega
  | k + 1, hk, hlt => by
    simp only [countPredAux]
    by_cases hwk : w.val < k
    · have ih := countPredAux_lt_of_imp_witness himp hwq hwp k (Nat.le_of_succ_le hk) hwk
      by_cases hp : p ⟨k, hk⟩
      · rw [if_pos hp, if_pos (himp _ hp)]; omega
      · rw [if_neg hp]; split_ifs <;> omega
    · have hweq : w = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
      have hle := countPredAux_le_of_imp himp k (Nat.le_of_succ_le hk)
      rw [← hweq, if_neg hwp, if_pos hwq]; omega

private theorem countPredAux_le_k {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    ∀ (k : Nat) (hk : k ≤ n), countPredAux p k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    simp only [countPredAux]
    have ih := countPredAux_le_k p k (Nat.le_of_succ_le hk)
    split_ifs <;> omega

private theorem countPredAux_lt_of_not_all {n : Nat} (p : Fin n → Prop) [DecidablePred p]
    {w : Fin n} (hwp : ¬p w) :
    ∀ (k : Nat) (hk : k ≤ n), w.val < k → countPredAux p k hk < k
  | 0, _, hlt => by omega
  | k + 1, hk, hlt => by
    simp only [countPredAux]
    by_cases hwk : w.val < k
    · have ih := countPredAux_lt_of_not_all p hwp k (Nat.le_of_succ_le hk) hwk
      split_ifs <;> omega
    · have hweq : w = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
      have hle := countPredAux_le_k p k (Nat.le_of_succ_le hk)
      rw [← hweq, if_neg hwp]; omega

private def countBelow {n : Nat} (P : FinPoset n) (x : Fin n) : Nat :=
  letI := P.decLe
  countPred (fun z : Fin n => P.le z x ∧ z ≠ x)

private def countAbove {n : Nat} (P : FinPoset n) (x : Fin n) : Nat :=
  letI := P.decLe
  countPred (fun z : Fin n => P.le x z ∧ x ≠ z)

private theorem countBelow_lt_n {n : Nat} (P : FinPoset n) (x : Fin n) :
    countBelow P x < n := by
  let _ := P.decLe
  exact countPredAux_lt_of_not_all (fun z : Fin n => P.le z x ∧ z ≠ x)
    (fun h => h.2 rfl) n (Nat.le_refl n) x.isLt

private theorem countBelow_lt_of_lt {n : Nat} (P : FinPoset n) {x y : Fin n}
    (hle : P.le y x) (hne : y ≠ x) : countBelow P y < countBelow P x := by
  let _ := P.decLe
  refine countPredAux_lt_of_imp_witness ?_ ⟨hle, hne⟩ (fun h => h.2 rfl) n (Nat.le_refl n) y.isLt
  intro z ⟨hzy, hzne⟩
  refine ⟨P.le_trans z y x hzy hle, ?_⟩
  intro hzx
  rw [hzx] at hzy
  exact hne (P.le_antisymm y x hle hzy)

private theorem countAbove_lt_n {n : Nat} (P : FinPoset n) (x : Fin n) :
    countAbove P x < n := by
  let _ := P.decLe
  exact countPredAux_lt_of_not_all (fun z : Fin n => P.le x z ∧ x ≠ z)
    (fun h => h.2 rfl) n (Nat.le_refl n) x.isLt

private theorem countAbove_lt_of_lt {n : Nat} (P : FinPoset n) {x y : Fin n}
    (hle : P.le x y) (hne : x ≠ y) : countAbove P y < countAbove P x := by
  let _ := P.decLe
  refine countPredAux_lt_of_imp_witness ?_ ⟨hle, hne⟩ (fun h => h.2 rfl) n (Nat.le_refl n) y.isLt
  intro z ⟨hyz, hzne⟩
  refine ⟨P.le_trans x y z hle hyz, ?_⟩
  intro hxz
  rw [← hxz] at hyz
  exact hne (P.le_antisymm x y hle hyz)

/-! ### Section 3: Chain Properties, `applySlide`, and Part 1 (`σ` and `τ`) -/

private def IsStrictDown {n : Nat} (P : FinPoset n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => P.le y x ∧ y ≠ x ∧ IsStrictDown P (y :: rest)

private def IsStrictUp {n : Nat} (P : FinPoset n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => P.le x y ∧ x ≠ y ∧ IsStrictUp P (y :: rest)

private theorem isStrictDown_head_gt {n : Nat} (P : FinPoset n) :
    ∀ {a : Fin n} {rest : List (Fin n)}, IsStrictDown P (a :: rest) →
      ∀ z ∈ rest, P.le z a ∧ z ≠ a
  | _, [], _, _, hz => by simp at hz
  | a, b :: rest, ⟨hba, hbne, hrest⟩, z, hz => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨hba, hbne⟩
    · have hzb := isStrictDown_head_gt P hrest z hz
      refine ⟨P.le_trans z b a hzb.1 hba, ?_⟩
      intro hza; rw [hza] at hzb
      exact hbne (P.le_antisymm b a hba hzb.1)

private theorem isStrictUp_head_lt {n : Nat} (P : FinPoset n) :
    ∀ {a : Fin n} {rest : List (Fin n)}, IsStrictUp P (a :: rest) →
      ∀ z ∈ rest, P.le a z ∧ a ≠ z
  | _, [], _, _, hz => by simp at hz
  | a, b :: rest, ⟨hab, hane, hrest⟩, z, hz => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨hab, hane⟩
    · have hbz := isStrictUp_head_lt P hrest z hz
      refine ⟨P.le_trans a b z hab hbz.1, ?_⟩
      intro haz; rw [← haz] at hbz
      exact hane (P.le_antisymm a b hab hbz.1)

private theorem nodup_of_isStrictDown {n : Nat} (P : FinPoset n) :
    ∀ {c : List (Fin n)}, IsStrictDown P c → c.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
  | a :: b :: rest, h => by
    have hnd := nodup_of_isStrictDown P h.2.2
    refine List.nodup_cons.2 ⟨?_, hnd⟩
    intro hmem
    exact (isStrictDown_head_gt P h a hmem).2 rfl

private theorem nodup_of_isStrictUp {n : Nat} (P : FinPoset n) :
    ∀ {c : List (Fin n)}, IsStrictUp P c → c.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
  | a :: b :: rest, h => by
    have hnd := nodup_of_isStrictUp P h.2.2
    refine List.nodup_cons.2 ⟨?_, hnd⟩
    intro hmem
    exact (isStrictUp_head_lt P h a hmem).2 rfl

private def IsMaxBelowChain {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) : List (Fin n) → Prop
  | [] => False
  | [x] => maxBelow P L x = none
  | x :: y :: rest => maxBelow P L x = some y ∧ IsMaxBelowChain P L (y :: rest)

private def IsMinAboveChain {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) : List (Fin n) → Prop
  | [] => False
  | [x] => minAbove P L x = none
  | x :: y :: rest => minAbove P L x = some y ∧ IsMinAboveChain P L (y :: rest)

private theorem slideDownChainAux_spec {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) :
    ∀ (fuel : Nat) (x : Fin n), countBelow P x < fuel →
      (slideDownChainAux P L fuel x).head? = some x ∧
      IsMaxBelowChain P L (slideDownChainAux P L fuel x)
  | 0, x, h => by omega
  | fuel + 1, x, h => by
    simp only [slideDownChainAux]
    cases hm : maxBelow P L x with
    | none => exact ⟨rfl, hm⟩
    | some y =>
      have hs := maxBelow_some_spec P L hm
      have hcnt : countBelow P y < fuel := by
        have := countBelow_lt_of_lt P hs.1 hs.2.1; omega
      have ih := slideDownChainAux_spec P L fuel y hcnt
      cases hrest : slideDownChainAux P L fuel y with
      | nil => rw [hrest] at ih; cases ih.1
      | cons z zs =>
        dsimp only
        rw [hrest] at ih ⊢
        have hzy : z = y := Option.some.inj ih.1
        subst hzy
        exact ⟨rfl, hm, ih.2⟩

private theorem slideUpChainAux_spec {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) :
    ∀ (fuel : Nat) (x : Fin n), countAbove P x < fuel →
      (slideUpChainAux P L fuel x).head? = some x ∧
      IsMinAboveChain P L (slideUpChainAux P L fuel x)
  | 0, x, h => by omega
  | fuel + 1, x, h => by
    simp only [slideUpChainAux]
    cases hm : minAbove P L x with
    | none => exact ⟨rfl, hm⟩
    | some y =>
      have hs := minAbove_some_spec P L hm
      have hcnt : countAbove P y < fuel := by
        have := countAbove_lt_of_lt P hs.1 hs.2.1; omega
      have ih := slideUpChainAux_spec P L fuel y hcnt
      cases hrest : slideUpChainAux P L fuel y with
      | nil => rw [hrest] at ih; cases ih.1
      | cons z zs =>
        dsimp only
        rw [hrest] at ih ⊢
        have hzy : z = y := Option.some.inj ih.1
        subst hzy
        exact ⟨rfl, hm, ih.2⟩

private theorem isStrictDown_of_maxBelowChain {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) :
    ∀ {c : List (Fin n)}, IsMaxBelowChain P L c → IsStrictDown P c
  | [], h => absurd h id
  | [_], _ => trivial
  | _ :: y :: rest, ⟨hxy, hrest⟩ => by
    have hs := maxBelow_some_spec P L hxy
    exact ⟨hs.1, hs.2.1, isStrictDown_of_maxBelowChain P L hrest⟩

private theorem isCoverChainDown_of_maxBelowChain {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L) :
    ∀ {c : List (Fin n)}, IsMaxBelowChain P L c → IsCoverChainDown P c
  | [], h => absurd h id
  | [_], _ => trivial
  | _ :: _ :: _, ⟨hxy, hrest⟩ =>
    ⟨isCover_of_maxBelow P hO hxy, isCoverChainDown_of_maxBelowChain P hO hrest⟩

private theorem isStrictUp_of_minAboveChain {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) :
    ∀ {c : List (Fin n)}, IsMinAboveChain P L c → IsStrictUp P c
  | [], h => absurd h id
  | [_], _ => trivial
  | _ :: y :: rest, ⟨hxy, hrest⟩ => by
    have hs := minAbove_some_spec P L hxy
    exact ⟨hs.1, hs.2.1, isStrictUp_of_minAboveChain P L hrest⟩

private theorem isCoverChainUp_of_minAboveChain {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L) :
    ∀ {c : List (Fin n)}, IsMinAboveChain P L c → IsCoverChainUp P c
  | [], h => absurd h id
  | [_], _ => trivial
  | _ :: _ :: _, ⟨hxy, hrest⟩ =>
    ⟨isCover_of_minAbove P hO hxy, isCoverChainUp_of_minAboveChain P hO hrest⟩

private theorem applySlide_not_mem {n : Nat} (L : Fin n → ℚ) (endVal : ℚ) :
    ∀ (c : List (Fin n)) (x : Fin n), x ∉ c → applySlide L endVal c x = L x
  | [], _, _ => rfl
  | [a], x, hx => by
    simp only [applySlide]
    rw [if_neg (fun h => hx (by simp [h]))]
  | a :: b :: rest, x, hx => by
    simp only [applySlide]
    rw [if_neg (fun h => hx (by simp [h]))]
    exact applySlide_not_mem L endVal (b :: rest) x (fun h => hx (List.mem_cons_of_mem a h))

private theorem applySlide_last {n : Nat} (L : Fin n → ℚ) (endVal : ℚ) :
    ∀ (c : List (Fin n)) (hc : c ≠ []) (_hnd : c.Nodup),
      applySlide L endVal c (c.getLast hc) = endVal
  | [], hc, _ => absurd rfl hc
  | [a], _, _ => by simp [applySlide]
  | a :: b :: rest, _, hnd => by
    simp only [applySlide, List.getLast_cons (List.cons_ne_nil b rest)]
    have hne : (b :: rest).getLast (List.cons_ne_nil b rest) ≠ a := by
      intro heq
      have hmem := List.getLast_mem (List.cons_ne_nil b rest)
      rw [heq] at hmem
      exact (List.nodup_cons.1 hnd).1 hmem
    rw [if_neg hne]
    exact applySlide_last L endVal (b :: rest) (List.cons_ne_nil b rest) (List.nodup_cons.1 hnd).2

private theorem applySlide_le_down {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno0 : ¬InO0 P L) :
    ∀ (c : List (Fin n)), IsMaxBelowChain P L c → ∀ x, applySlide L 0 c x ≤ L x
  | [], h, _ => absurd h id
  | [a], _, x => by
    simp only [applySlide]
    by_cases hx : x = a
    · rw [if_pos hx]; exact (hO.1.1 x).1
    · rw [if_neg hx]
  | a :: b :: rest, ⟨hab, hrest⟩, x => by
    simp only [applySlide]
    by_cases hx : x = a
    · rw [if_pos hx, hx]; exact hO.1.2 b a (maxBelow_some_spec P L hab).1
    · rw [if_neg hx]; exact applySlide_le_down P hO hno0 (b :: rest) hrest x

private theorem applySlide_lt_of_mem_down {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno0 : ¬InO0 P L) :
    ∀ (c : List (Fin n)), IsMaxBelowChain P L c → ∀ x ∈ c, applySlide L 0 c x < L x
  | [], h, _, _ => absurd h id
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx; simp only [applySlide, ite_true]
    exact lt_of_le_of_ne (hO.1.1 x).1 (fun h0 => hno0 ⟨hO, x, h0.symm⟩)
  | a :: b :: rest, ⟨hab, hrest⟩, x, hx => by
    simp only [applySlide]
    by_cases hxa : x = a
    · rw [if_pos hxa, hxa]
      have hs := maxBelow_some_spec P L hab
      exact lt_of_le_of_ne (hO.1.2 b a hs.1) (hO.2 b a hs.2.1)
    · rw [if_neg hxa]
      simp only [List.mem_cons] at hx
      exact applySlide_lt_of_mem_down P hO hno0 (b :: rest) hrest x (List.mem_cons.2 (hx.resolve_left hxa))

private def slideSource {n : Nat} : List (Fin n) → Fin n → Option (Fin n)
  | [], x => some x
  | [a], x => if x = a then none else some x
  | a :: b :: rest, x => if x = a then some b else slideSource (b :: rest) x

private theorem applySlide_eq_slideSource {n : Nat} (L : Fin n → ℚ) (endVal : ℚ) :
    ∀ (c : List (Fin n)) (x : Fin n),
      applySlide L endVal c x =
        match slideSource c x with
        | none => endVal
        | some y => L y
  | [], _ => rfl
  | [a], x => by
    simp only [applySlide, slideSource]
    by_cases hx : x = a <;> simp [hx]
  | a :: b :: rest, x => by
    simp only [applySlide, slideSource]
    by_cases hx : x = a
    · simp [hx]
    · simp only [hx, ite_false]; exact applySlide_eq_slideSource L endVal (b :: rest) x

private theorem slideSource_not_mem {n : Nat} :
    ∀ (c : List (Fin n)) (x : Fin n), x ∉ c → slideSource c x = some x
  | [], _, _ => rfl
  | [a], x, hx => by simp [slideSource, show x ≠ a from fun h => hx (by simp [h])]
  | a :: b :: rest, x, hx => by
    have hxa : x ≠ a := fun h => hx (by simp [h])
    simp only [slideSource, hxa, ite_false]
    exact slideSource_not_mem (b :: rest) x (fun h => hx (List.mem_cons_of_mem a h))

private theorem slideSource_none_iff {n : Nat} :
    ∀ (c : List (Fin n)) (hc : c ≠ []) (_hnd : c.Nodup) (x : Fin n),
      slideSource c x = none ↔ x = c.getLast hc
  | [], hc, _, _ => absurd rfl hc
  | [a], _, _, x => by
    simp only [slideSource, List.getLast_singleton]
    by_cases hx : x = a <;> simp [hx]
  | a :: b :: rest, _, hnd, x => by
    simp only [slideSource, List.getLast_cons (List.cons_ne_nil b rest)]
    by_cases hx : x = a
    · rw [if_pos hx]
      have hne : a ≠ (b :: rest).getLast (List.cons_ne_nil b rest) := by
        intro heq
        have hmem := List.getLast_mem (List.cons_ne_nil b rest)
        rw [← heq] at hmem
        exact (List.nodup_cons.1 hnd).1 hmem
      simp [hx, hne]
    · rw [if_neg hx]
      exact slideSource_none_iff (b :: rest) (List.cons_ne_nil b rest) (List.nodup_cons.1 hnd).2 x

private theorem slideSource_ne_head {n : Nat} :
    ∀ (c : List (Fin n)) (hc : c ≠ []) (_hnd : c.Nodup) {x y : Fin n},
      slideSource c x = some y → y ≠ c.head hc
  | [], hc, _, _, _, _ => absurd rfl hc
  | [a], _, _, x, y, h => by
    simp only [slideSource, List.head_cons] at h ⊢
    by_cases hx : x = a
    · rw [if_pos hx] at h; cases h
    · rw [if_neg hx] at h; cases h; exact hx
  | a :: b :: rest, _, hnd, x, y, h => by
    simp only [slideSource, List.head_cons] at h ⊢
    have ha_not : a ∉ b :: rest := (List.nodup_cons.1 hnd).1
    by_cases hx : x = a
    · rw [if_pos hx] at h; cases h
      intro hba; exact ha_not (by simp [hba])
    · rw [if_neg hx] at h
      intro hya
      subst hya
      have hmem : y ∈ b :: rest → False := ha_not
      by_cases hxmem : x ∈ b :: rest
      · have ih := slideSource_ne_head (b :: rest) (List.cons_ne_nil b rest)
          (List.nodup_cons.1 hnd).2 h
        -- wait: if x ∈ b :: rest, slideSource (b :: rest) x ∈ b :: rest!
        -- Actually, let us prove slideSource_mem_of_mem!
        have hsrc_mem : ∀ (d : List (Fin n)) (u v : Fin n),
            u ∈ d → slideSource d u = some v → v ∈ d := by
          intro d
          induction d with
          | nil => intro u v hu; simp at hu
          | cons p ps ihd =>
            cases ps with
            | nil =>
              intro u v hu hs
              simp only [List.mem_singleton] at hu
              subst hu; simp [slideSource] at hs
            | cons q qs =>
              intro u v hu hs
              simp only [slideSource] at hs
              by_cases hup : u = p
              · rw [if_pos hup] at hs; cases hs; simp
              · rw [if_neg hup] at hs
                simp only [List.mem_cons] at hu
                exact List.mem_cons_of_mem p (ihd u v (List.mem_cons.2 (hu.resolve_left hup)) hs)
        exact hmem (hsrc_mem (b :: rest) x y hxmem h)
      · rw [slideSource_not_mem (b :: rest) x hxmem] at h
        cases h; exact hx rfl

private theorem slideSource_mem_of_mem {n : Nat} :
    ∀ (d : List (Fin n)) {u v : Fin n}, u ∈ d → slideSource d u = some v → v ∈ d
  | [], _, _, hu, _ => by simp at hu
  | [p], u, _, hu, hs => by
    simp only [List.mem_singleton] at hu
    subst hu; simp [slideSource] at hs
  | p :: q :: qs, u, v, hu, hs => by
    simp only [slideSource] at hs
    by_cases hup : u = p
    · rw [if_pos hup] at hs; cases hs; simp
    · rw [if_neg hup] at hs
      simp only [List.mem_cons] at hu
      exact List.mem_cons_of_mem p (slideSource_mem_of_mem (q :: qs) (List.mem_cons.2 (hu.resolve_left hup)) hs)

private theorem slideSource_inj {n : Nat} :
    ∀ (c : List (Fin n)) (_hnd : c.Nodup) {x1 x2 y : Fin n},
      slideSource c x1 = some y → slideSource c x2 = some y → x1 = x2
  | [], _, x1, x2, y, h1, h2 => by simp only [slideSource, Option.some.injEq] at h1 h2; rw [h1, h2]
  | [a], _, x1, x2, y, h1, h2 => by
    simp only [slideSource] at h1 h2
    by_cases hx1 : x1 = a
    · rw [if_pos hx1] at h1; cases h1
    · by_cases hx2 : x2 = a
      · rw [if_pos hx2] at h2; cases h2
      · rw [if_neg hx1] at h1; rw [if_neg hx2] at h2
        cases h1; cases h2; rfl
  | a :: b :: rest, hnd, x1, x2, y, h1, h2 => by
    simp only [slideSource] at h1 h2
    have hnd2 := (List.nodup_cons.1 hnd).2
    by_cases hx1 : x1 = a
    · rw [if_pos hx1] at h1; cases h1
      by_cases hx2 : x2 = a
      · rw [hx1, hx2]
      · rw [if_neg hx2] at h2
        exact absurd rfl (slideSource_ne_head (b :: rest) (List.cons_ne_nil b rest) hnd2 h2)
    · by_cases hx2 : x2 = a
      · rw [if_pos hx2] at h2; cases h2
        rw [if_neg hx1] at h1
        exact absurd rfl (slideSource_ne_head (b :: rest) (List.cons_ne_nil b rest) hnd2 h1)
      · rw [if_neg hx1] at h1; rw [if_neg hx2] at h2
        exact slideSource_inj (b :: rest) hnd2 h1 h2

private theorem slideSource_surj {n : Nat} :
    ∀ (c : List (Fin n)) (hc : c ≠ []) (_hnd : c.Nodup) (y : Fin n),
      y ≠ c.head hc → ∃ x : Fin n, slideSource c x = some y
  | [], hc, _, _, _ => absurd rfl hc
  | [a], _, _, y, hy => by
    simp only [List.head_cons] at hy
    exact ⟨y, by simp [slideSource, hy]⟩
  | a :: b :: rest, _, hnd, y, hy => by
    simp only [List.head_cons] at hy
    by_cases hyb : y = b
    · subst hyb; exact ⟨a, by simp [slideSource]⟩
    · have ⟨x, hx⟩ := slideSource_surj (b :: rest) (List.cons_ne_nil b rest)
        (List.nodup_cons.1 hnd).2 y hyb
      by_cases hxa : x = a
      · subst hxa
        have hnot : x ∉ b :: rest := (List.nodup_cons.1 hnd).1
        rw [slideSource_not_mem (b :: rest) x hnot] at hx
        cases hx; exact absurd rfl hy
      · exact ⟨x, by simp only [slideSource, hxa, ite_false]; exact hx⟩

private theorem applySlide_order_down {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno0 : ¬InO0 P L)
    {c : List (Fin n)} (hch : IsMaxBelowChain P L c) :
    ∀ u v : Fin n, P.le u v → applySlide L 0 c u ≤ applySlide L 0 c v := by
  intro u v huv
  by_cases heq : u = v
  · rw [heq]
  · have hnd : c.Nodup := nodup_of_isStrictDown P (isStrictDown_of_maxBelowChain P L hch)
    have hle_u : applySlide L 0 c u ≤ L u := applySlide_le_down P hO hno0 c hch u
    have hlu_lt : L u < L v := lt_of_le_of_ne (hO.1.2 u v huv) (hO.2 u v heq)
    by_cases hv : v ∈ c
    · -- Induct on c to locate v
      have hstep : ∀ (d : List (Fin n)), IsMaxBelowChain P L d → d.Nodup →
          v ∈ d → applySlide L 0 d u ≤ applySlide L 0 d v := by
        intro d
        induction d with
        | nil => intro hd; exact absurd hd id
        | cons a rest ih =>
          cases rest with
          | nil =>
            intro hd _ hvd
            simp only [List.mem_singleton] at hvd
            subst hvd
            exact absurd ((maxBelow_none_iff P L v).1 hd u huv heq) id
          | cons b bs =>
            intro ⟨hab, hrest⟩ hnd_d hvd
            simp only [applySlide]
            by_cases hva : v = a
            · subst hva
              rw [if_pos rfl]
              have hua : u ≠ v := heq
              rw [if_neg hua]
              have hs := maxBelow_some_spec P L hab
              have hlu_le : L u ≤ L b := hs.2.2 u huv hua
              exact le_trans (applySlide_le_down P hO hno0 (b :: bs) hrest u) hlu_le
            · rw [if_neg hva]
              by_cases hua : u = a
              · subst hua
                -- Impossible: u < v and v ∈ b :: bs implies v < u!
                have hgt := isStrictDown_head_gt P (isStrictDown_of_maxBelowChain P L (show IsMaxBelowChain P L (u :: b :: bs) from ⟨hab, hrest⟩))
                  v ((List.mem_cons.1 hvd).resolve_left hva)
                exact absurd (P.le_antisymm u v huv hgt.1) heq
              · rw [if_neg hua]
                exact ih hrest (List.nodup_cons.1 hnd_d).2 ((List.mem_cons.1 hvd).resolve_left hva)
      exact hstep c hch hnd hv
    · rw [applySlide_not_mem L 0 c v hv]
      exact le_trans hle_u (le_of_lt hlu_lt)

private theorem applySlide_ge_up {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L) :
    ∀ (c : List (Fin n)), IsMinAboveChain P L c → ∀ x, L x ≤ applySlide L 1 c x
  | [], h, _ => absurd h id
  | [a], _, x => by
    simp only [applySlide]
    by_cases hx : x = a
    · rw [if_pos hx]; exact (hO.1.1 x).2
    · rw [if_neg hx]
  | a :: b :: rest, ⟨hab, hrest⟩, x => by
    simp only [applySlide]
    by_cases hx : x = a
    · rw [if_pos hx, hx]; exact hO.1.2 a b (minAbove_some_spec P L hab).1
    · rw [if_neg hx]; exact applySlide_ge_up P hO (b :: rest) hrest x

private theorem applySlide_order_up {n : Nat} (P : FinPoset n) {L : Fin n → ℚ}
    (hO : InOStar P L)
    {c : List (Fin n)} (hch : IsMinAboveChain P L c) :
    ∀ u v : Fin n, P.le u v → applySlide L 1 c u ≤ applySlide L 1 c v := by
  intro u v huv
  by_cases heq : u = v
  · rw [heq]
  · have hnd : c.Nodup := nodup_of_isStrictUp P (isStrictUp_of_minAboveChain P L hch)
    have hge_v : L v ≤ applySlide L 1 c v := applySlide_ge_up P hO c hch v
    have hlu_lt : L u < L v := lt_of_le_of_ne (hO.1.2 u v huv) (hO.2 u v heq)
    by_cases hu : u ∈ c
    · have hstep : ∀ (d : List (Fin n)), IsMinAboveChain P L d → d.Nodup →
          u ∈ d → applySlide L 1 d u ≤ applySlide L 1 d v := by
        intro d
        induction d with
        | nil => intro hd; exact absurd hd id
        | cons a rest ih =>
          cases rest with
          | nil =>
            intro hd _ hud
            simp only [List.mem_singleton] at hud
            subst hud
            exact absurd ((minAbove_none_iff P L u).1 hd v huv heq) id
          | cons b bs =>
            intro ⟨hab, hrest⟩ hnd_d hud
            simp only [applySlide]
            by_cases hua : u = a
            · subst hua
              rw [if_pos rfl, if_neg (fun h => heq h.symm)]
              have hs := minAbove_some_spec P L hab
              have hlb_le : L b ≤ L v := hs.2.2 v huv heq
              exact le_trans hlb_le (applySlide_ge_up P hO (b :: bs) hrest v)
            · rw [if_neg hua]
              by_cases hva : v = a
              · subst hva
                have hlt := isStrictUp_head_lt P (isStrictUp_of_minAboveChain P L (show IsMinAboveChain P L (v :: b :: bs) from ⟨hab, hrest⟩))
                  u ((List.mem_cons.1 hud).resolve_left hua)
                exact absurd (P.le_antisymm u v huv hlt.1) heq
              · rw [if_neg hva]
                exact ih hrest (List.nodup_cons.1 hnd_d).2 ((List.mem_cons.1 hud).resolve_left hua)
      exact hstep c hch hnd hu
    · rw [applySlide_not_mem L 1 c u hu]
      exact le_trans (le_of_lt hlu_lt) hge_v

private theorem applySlide_inO0_down {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (h1 : InO1 P L) (hno0 : ¬InO0 P L) :
    InO0 P (schutzenbergerDown P hn L) ∧
    ¬InO1 P (schutzenbergerDown P hn L) ∧
    IsCoverChainDown P (slideDownChain P hn L) ∧
    (∀ v : ℚ, (∃ x, schutzenbergerDown P hn L x = v) ↔ (v = 0 ∨ (v ≠ 1 ∧ ∃ x, L x = v))) := by
  have hO := h1.1
  rcases h1.2 with ⟨x1, hx1⟩
  have hmax : argMax hn L = x1 :=
    argMax_eq_of_ge hn hO.2 (fun j => by rw [hx1]; exact (hO.1.1 j).2)
  have hspec := slideDownChainAux_spec P L n (argMax hn L) (countBelow_lt_n P _)
  set c := slideDownChain P hn L
  have hhead : c.head? = some x1 := by rw [← hmax]; exact hspec.1
  have hch : IsMaxBelowChain P L c := hspec.2
  have hc_ne : c ≠ [] := by intro h; rw [h] at hhead; cases hhead
  have hhead_eq : c.head hc_ne = x1 := by
    have h1' : some (c.head hc_ne) = some x1 := by rw [← List.head?_eq_some_head hc_ne]; exact hhead
    exact Option.some.inj h1'
  have hnd : c.Nodup := nodup_of_isStrictDown P (isStrictDown_of_maxBelowChain P L hch)
  have hcov : IsCoverChainDown P c := isCoverChainDown_of_maxBelowChain P hO hch
  have hbounds : ∀ x, 0 ≤ schutzenbergerDown P hn L x ∧ schutzenbergerDown P hn L x ≤ 1 := by
    intro x
    unfold schutzenbergerDown
    rw [applySlide_eq_slideSource]
    cases slideSource c x with
    | none => exact ⟨le_refl 0, zero_le_one⟩
    | some y => exact hO.1.1 y
  have hord : ∀ u v, P.le u v → schutzenbergerDown P hn L u ≤ schutzenbergerDown P hn L v :=
    applySlide_order_down P hO hno0 hch
  have hinj : ∀ u v, u ≠ v → schutzenbergerDown P hn L u ≠ schutzenbergerDown P hn L v := by
    intro u v huv heq
    unfold schutzenbergerDown at heq
    rw [applySlide_eq_slideSource, applySlide_eq_slideSource] at heq
    cases hu : slideSource c u with
    | none =>
      cases hv : slideSource c v with
      | none =>
        have h1' := (slideSource_none_iff c hc_ne hnd u).1 hu
        have h2' := (slideSource_none_iff c hc_ne hnd v).1 hv
        exact huv (h1'.trans h2'.symm)
      | some y =>
        rw [hu, hv] at heq
        exact hno0 ⟨hO, y, heq.symm⟩
    | some y =>
      cases hv : slideSource c v with
      | none =>
        rw [hu, hv] at heq
        exact hno0 ⟨hO, y, heq⟩
      | some z =>
        rw [hu, hv] at heq
        have hyz : y = z := by
          by_contra hne; exact hO.2 y z hne heq
        subst hyz
        exact huv (slideSource_inj c hnd hu hv)
  have hO' : InOStar P (schutzenbergerDown P hn L) := ⟨⟨hbounds, hord⟩, hinj⟩
  have hhas0 : ∃ x, schutzenbergerDown P hn L x = 0 :=
    ⟨c.getLast hc_ne, applySlide_last L 0 c hc_ne hnd⟩
  have hno1 : ¬InO1 P (schutzenbergerDown P hn L) := by
    intro ⟨_, x, hx⟩
    unfold schutzenbergerDown at hx
    rw [applySlide_eq_slideSource] at hx
    cases hs : slideSource c x with
    | none => rw [hs] at hx; exact absurd hx zero_ne_one
    | some y =>
      rw [hs] at hx
      have hne : y ≠ x1 := by rw [← hhead_eq]; exact slideSource_ne_head c hc_ne hnd hs
      exact hO.2 y x1 hne (hx.trans hx1.symm)
  have hrange : ∀ v : ℚ, (∃ x, schutzenbergerDown P hn L x = v) ↔ (v = 0 ∨ (v ≠ 1 ∧ ∃ x, L x = v)) := by
    intro v
    constructor
    · rintro ⟨x, rfl⟩
      unfold schutzenbergerDown
      rw [applySlide_eq_slideSource]
      cases hs : slideSource c x with
      | none => left; rfl
      | some y =>
        right
        have hne : y ≠ x1 := by rw [← hhead_eq]; exact slideSource_ne_head c hc_ne hnd hs
        exact ⟨fun h1v => hO.2 y x1 hne (h1v.trans hx1.symm), y, rfl⟩
    · intro hv
      rcases hv with rfl | ⟨hv1, y, hy⟩
      · exact hhas0
      · have hyne : y ≠ c.head hc_ne := by
          rw [hhead_eq]; intro heq; rw [heq, hx1] at hy; exact hv1 hy.symm
        rcases slideSource_surj c hc_ne hnd y hyne with ⟨x, hx⟩
        exact ⟨x, by unfold schutzenbergerDown; rw [applySlide_eq_slideSource, hx]; exact hy⟩
  exact ⟨⟨hO', hhas0⟩, hno1, hcov, hrange⟩

private theorem applySlide_inO1_up {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (h0 : InO0 P L) (hno1 : ¬InO1 P L) :
    InO1 P (schutzenbergerUp P hn L) ∧
    ¬InO0 P (schutzenbergerUp P hn L) ∧
    IsCoverChainUp P (slideUpChain P hn L) := by
  have hO := h0.1
  rcases h0.2 with ⟨x0, hx0⟩
  have hmin : argMin hn L = x0 :=
    argMin_eq_of_le hn hO.2 (fun j => by rw [hx0]; exact (hO.1.1 j).1)
  have hspec := slideUpChainAux_spec P L n (argMin hn L) (countAbove_lt_n P _)
  set c := slideUpChain P hn L
  have hhead : c.head? = some x0 := by rw [← hmin]; exact hspec.1
  have hch : IsMinAboveChain P L c := hspec.2
  have hc_ne : c ≠ [] := by intro h; rw [h] at hhead; cases hhead
  have hhead_eq : c.head hc_ne = x0 := by
    have h1' : some (c.head hc_ne) = some x0 := by rw [← List.head?_eq_some_head hc_ne]; exact hhead
    exact Option.some.inj h1'
  have hnd : c.Nodup := nodup_of_isStrictUp P (isStrictUp_of_minAboveChain P L hch)
  have hcov : IsCoverChainUp P c := isCoverChainUp_of_minAboveChain P hO hch
  have hbounds : ∀ x, 0 ≤ schutzenbergerUp P hn L x ∧ schutzenbergerUp P hn L x ≤ 1 := by
    intro x
    unfold schutzenbergerUp
    rw [applySlide_eq_slideSource]
    cases slideSource c x with
    | none => exact ⟨zero_le_one, le_refl 1⟩
    | some y => exact hO.1.1 y
  have hord : ∀ u v, P.le u v → schutzenbergerUp P hn L u ≤ schutzenbergerUp P hn L v :=
    applySlide_order_up P hO hch
  have hinj : ∀ u v, u ≠ v → schutzenbergerUp P hn L u ≠ schutzenbergerUp P hn L v := by
    intro u v huv heq
    unfold schutzenbergerUp at heq
    rw [applySlide_eq_slideSource, applySlide_eq_slideSource] at heq
    cases hu : slideSource c u with
    | none =>
      cases hv : slideSource c v with
      | none =>
        have h1' := (slideSource_none_iff c hc_ne hnd u).1 hu
        have h2' := (slideSource_none_iff c hc_ne hnd v).1 hv
        exact huv (h1'.trans h2'.symm)
      | some y =>
        rw [hu, hv] at heq
        exact hno1 ⟨hO, y, heq.symm⟩
    | some y =>
      cases hv : slideSource c v with
      | none =>
        rw [hu, hv] at heq
        exact hno1 ⟨hO, y, heq⟩
      | some z =>
        rw [hu, hv] at heq
        have hyz : y = z := by
          by_contra hne; exact hO.2 y z hne heq
        subst hyz
        exact huv (slideSource_inj c hnd hu hv)
  have hO' : InOStar P (schutzenbergerUp P hn L) := ⟨⟨hbounds, hord⟩, hinj⟩
  have hhas1 : ∃ x, schutzenbergerUp P hn L x = 1 :=
    ⟨c.getLast hc_ne, applySlide_last L 1 c hc_ne hnd⟩
  have hno0 : ¬InO0 P (schutzenbergerUp P hn L) := by
    intro ⟨_, x, hx⟩
    unfold schutzenbergerUp at hx
    rw [applySlide_eq_slideSource] at hx
    cases hs : slideSource c x with
    | none => rw [hs] at hx; exact absurd hx one_ne_zero
    | some y =>
      rw [hs] at hx
      have hne : y ≠ x0 := by rw [← hhead_eq]; exact slideSource_ne_head c hc_ne hnd hs
      exact hO.2 y x0 hne (hx.trans hx0.symm)
  exact ⟨⟨hO', hhas1⟩, hno0, hcov⟩

/-! ### Exact Inversion `τ ∘ σ = id` and `σ ∘ τ = id` -/

private theorem slideUpChainAux_eq_of_chain {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) :
    ∀ (c : List (Fin n)) (fuel : Nat) (x : Fin n),
      c.head? = some x → IsMinAboveChain P L c → c.length ≤ fuel + 1 →
      slideUpChainAux P L fuel x = c
  | [], _, _, h, _, _ => by cases h
  | [a], fuel, x, h, hch, _ => by
    have hax : a = x := Option.some.inj h
    subst hax
    cases fuel with
    | zero => rfl
    | succ f => dsimp only [slideUpChainAux]; rw [hch]
  | a :: b :: rest, fuel, x, h, ⟨hab, hrest⟩, hlen => by
    have hax : a = x := Option.some.inj h
    subst hax
    cases fuel with
    | zero => simp at hlen
    | succ f =>
      simp only [slideUpChainAux, hab]
      congr 1
      exact slideUpChainAux_eq_of_chain P L (b :: rest) f b rfl hrest (by simp at hlen ⊢; omega)

private theorem slideDownChainAux_eq_of_chain {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) :
    ∀ (c : List (Fin n)) (fuel : Nat) (x : Fin n),
      c.head? = some x → IsMaxBelowChain P L c → c.length ≤ fuel + 1 →
      slideDownChainAux P L fuel x = c
  | [], _, _, h, _, _ => by cases h
  | [a], fuel, x, h, hch, _ => by
    have hax : a = x := Option.some.inj h
    subst hax
    cases fuel with
    | zero => rfl
    | succ f => dsimp only [slideDownChainAux]; rw [hch]
  | a :: b :: rest, fuel, x, h, ⟨hab, hrest⟩, hlen => by
    have hax : a = x := Option.some.inj h
    subst hax
    cases fuel with
    | zero => simp at hlen
    | succ f =>
      simp only [slideDownChainAux, hab]
      congr 1
      exact slideDownChainAux_eq_of_chain P L (b :: rest) f b rfl hrest (by simp at hlen ⊢; omega)

private theorem isMinAboveChain_append_singleton {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) :
    ∀ (d : List (Fin n)) (x : Fin n),
      (∀ u v, List.IsInfix [u, v] (d ++ [x]) → minAbove P L u = some v) →
      minAbove P L x = none →
      IsMinAboveChain P L (d ++ [x])
  | [], x, _, hx => hx
  | [a], x, hall, hx =>
    ⟨hall a x ⟨[], [], by simp⟩, hx⟩
  | a :: b :: rest, x, hall, hx => by
    refine ⟨hall a b ⟨[], rest ++ [x], by simp⟩, ?_⟩
    exact isMinAboveChain_append_singleton P L (b :: rest) x
      (fun u v ⟨s, t, hst⟩ => hall u v ⟨a :: s, t, by simp [hst]⟩) hx

private theorem isMaxBelowChain_append_singleton {n : Nat} (P : FinPoset n) (L : Fin n → ℚ) :
    ∀ (d : List (Fin n)) (x : Fin n),
      (∀ u v, List.IsInfix [u, v] (d ++ [x]) → maxBelow P L u = some v) →
      maxBelow P L x = none →
      IsMaxBelowChain P L (d ++ [x])
  | [], x, _, hx => hx
  | [a], x, hall, hx =>
    ⟨hall a x ⟨[], [], by simp⟩, hx⟩
  | a :: b :: rest, x, hall, hx => by
    refine ⟨hall a b ⟨[], rest ++ [x], by simp⟩, ?_⟩
    exact isMaxBelowChain_append_singleton P L (b :: rest) x
      (fun u v ⟨s, t, hst⟩ => hall u v ⟨a :: s, t, by simp [hst]⟩) hx

private theorem applySlide_infix_eq {n : Nat} (L : Fin n → ℚ) (endVal : ℚ) :
    ∀ (c : List (Fin n)), c.Nodup →
      ∀ u v, List.IsInfix [u, v] c → applySlide L endVal c u = L v
  | [], _, _, _, ⟨s, t, hst⟩ => by simp at hst
  | [a], _, _, _, ⟨s, t, hst⟩ => by
    have hlen := congrArg List.length hst; simp at hlen; omega
  | a :: b :: rest, hnd, u, v, ⟨s, t, hst⟩ => by
    cases s with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
      rcases hst with ⟨rfl, rfl, _⟩
      simp [applySlide]
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at hst
      have htail : ps ++ [u, v] ++ t = b :: rest := hst.2
      have hu_ne : u ≠ a := by
        intro hua
        have hmem : a ∈ b :: rest := by rw [← htail, ← hua]; simp
        exact (List.nodup_cons.1 hnd).1 hmem
      simp only [applySlide, hu_ne, ite_false]
      exact applySlide_infix_eq L endVal (b :: rest) (List.nodup_cons.1 hnd).2 u v ⟨ps, t, htail⟩

private theorem nodup_reverse_of {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    simp only [List.reverse_cons]
    have hnd_as := nodup_reverse_of (List.nodup_cons.1 h).2
    have ha_not : a ∉ as.reverse := by simpa using (List.nodup_cons.1 h).1
    have haux : ∀ (r : List α), r.Nodup → a ∉ r → (r ++ [a]).Nodup := by
      intro r
      induction r with
      | nil => intro _ _; exact List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
      | cons x xs ih =>
        intro hr ha
        have hx_not : x ∉ xs ++ [a] := by
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨(List.nodup_cons.1 hr).1, fun hxa => ha (by simp [hxa])⟩
        exact List.nodup_cons.2 ⟨hx_not, ih (List.nodup_cons.1 hr).2 (fun h' => ha (List.mem_cons_of_mem x h'))⟩
    exact haux as.reverse hnd_as ha_not

private theorem nodup_filter_of {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    simp only [List.filter_cons]
    have ih := nodup_filter_of p (List.nodup_cons.1 h).2
    cases p a with
    | false => exact ih
    | true =>
      refine List.nodup_cons.2 ⟨?_, ih⟩
      intro hmem
      exact (List.nodup_cons.1 h).1 (List.mem_filter.1 hmem).1

private theorem applySlide_reverse_inv {n : Nat} (L : Fin n → ℚ) (e1 e2 : ℚ) :
    ∀ (c : List (Fin n)) (hc : c ≠ []) (_hnd : c.Nodup),
      L (c.head hc) = e2 →
      applySlide (applySlide L e1 c) e2 c.reverse = L := by
  intro c hc hnd hhead
  funext x
  by_cases hx : x ∈ c
  · -- x is either head of c, or appears as v in [u, v] infix of c
    have hsplit : ∀ (d : List (Fin n)) (hd : d ≠ []), d.Nodup →
        x ∈ d → x = d.head hd ∨ ∃ u, List.IsInfix [u, x] d := by
      intro d
      induction d with
      | nil => intro hd; exact absurd rfl hd
      | cons a rest ih =>
        intro _ hnd_d hxd
        by_cases hxa : x = a
        · left; exact hxa
        · right
          cases rest with
          | nil => simp [hxa] at hxd
          | cons b bs =>
            rcases ih (List.cons_ne_nil b bs) (List.nodup_cons.1 hnd_d).2
              ((List.mem_cons.1 hxd).resolve_left hxa) with rfl | ⟨u, s, t, hst⟩
            · exact ⟨a, [], bs, by simp⟩
            · exact ⟨u, a :: s, t, by simp [hst]⟩
    have hrev_ne : c.reverse ≠ [] := by simp [hc]
    have hrev_nd : c.reverse.Nodup := nodup_reverse_of hnd
    rcases hsplit c hc hnd hx with hxh | ⟨u, s, t, hst⟩
    · have hlast : c.reverse.getLast hrev_ne = c.head hc := by
        cases c with
        | nil => exact absurd rfl hc
        | cons a as => simp
      rw [hxh, ← hlast, applySlide_last _ e2 c.reverse hrev_ne hrev_nd, hlast, hhead]
    · have hrev_inf : List.IsInfix [x, u] c.reverse := by
        refine ⟨t.reverse, s.reverse, ?_⟩
        have := congrArg List.reverse hst
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.append_assoc] at this
        simpa [List.append_assoc] using this
      rw [applySlide_infix_eq (applySlide L e1 c) e2 c.reverse hrev_nd x u hrev_inf]
      exact applySlide_infix_eq L e1 c hnd u x ⟨s, t, hst⟩
  · have hx' : x ∉ c.reverse := by simpa using hx
    rw [applySlide_not_mem _ e2 c.reverse x hx', applySlide_not_mem L e1 c x hx]

private theorem list_nodup_length_le_fin {n : Nat} :
    ∀ (l : List (Fin n)), l.Nodup → l.length ≤ n := by
  intro l hnd
  have hle : ∀ (k : Nat) (hk : k ≤ n) (m : List (Fin n)),
      m.Nodup → (∀ x ∈ m, x.val < k) → m.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _ m _ hall
      cases m with
      | nil => exact Nat.le_refl 0
      | cons a _ => have := hall a (by simp); omega
    | succ k ih =>
      intro hk m hnd_m hall
      set top : Fin n := ⟨k, hk⟩
      set m' := m.filter (fun x => x != top)
      have hnd' : m'.Nodup := nodup_filter_of _ hnd_m
      have hall' : ∀ x ∈ m', x.val < k := by
        intro x hx
        have hmem := List.mem_filter.1 hx
        have hlt := hall x hmem.1
        have hne : x ≠ top := by simpa using hmem.2
        have hne_v : x.val ≠ k := fun h => hne (Fin.ext h)
        omega
      have hlen' : m'.length ≤ k := ih (Nat.le_of_succ_le hk) m' hnd' hall'
      have hstep : ∀ (d : List (Fin n)), d.Nodup →
          d.length ≤ (d.filter (fun x => x != top)).length + if top ∈ d then 1 else 0 := by
        intro d
        induction d with
        | nil => intro _; simp
        | cons a as ihd =>
          intro hnd_a
          have hnd_as := (List.nodup_cons.1 hnd_a).2
          have ha_not := (List.nodup_cons.1 hnd_a).1
          have ihs := ihd hnd_as
          by_cases hat : a = top
          · have h1 : (a != top) = false := by simp [hat]
            have hmem_t : top ∈ a :: as := by simp [hat]
            have hnot_t : top ∉ as := by rw [← hat]; exact ha_not
            simp only [List.filter_cons, h1, Bool.false_eq_true, ite_false, hmem_t, hnot_t,
              ite_true, List.length_cons] at ihs ⊢
            omega
          · have h1 : (a != top) = true := by simp [hat]
            have h2 : top ≠ a := fun h => hat h.symm
            simp only [List.filter_cons, h1, ite_true, List.mem_cons, h2, false_or,
              List.length_cons] at ihs ⊢
            omega
      have hs := hstep m hnd_m
      change m.length ≤ m'.length + (if top ∈ m then 1 else 0) at hs
      by_cases ht : top ∈ m
      · simp only [ht, ite_true] at hs; omega
      · simp only [ht, ite_false] at hs; omega
  exact hle n (Nat.le_refl n) l hnd (fun x _ => x.isLt)

private theorem schutzenbergerUp_down_inv {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (h1 : InO1 P L) (hno0 : ¬InO0 P L) :
    schutzenbergerUp P hn (schutzenbergerDown P hn L) = L := by
  have hO := h1.1
  rcases h1.2 with ⟨x1, hx1⟩
  have hmax : argMax hn L = x1 :=
    argMax_eq_of_ge hn hO.2 (fun j => by rw [hx1]; exact (hO.1.1 j).2)
  have hspec := slideDownChainAux_spec P L n (argMax hn L) (countBelow_lt_n P _)
  set c := slideDownChain P hn L
  have hhead : c.head? = some x1 := by rw [← hmax]; exact hspec.1
  have hch : IsMaxBelowChain P L c := hspec.2
  have hc_ne : c ≠ [] := by intro h; rw [h] at hhead; cases hhead
  have hhead_eq : c.head hc_ne = x1 := by
    have h1' : some (c.head hc_ne) = some x1 := by rw [← List.head?_eq_some_head hc_ne]; exact hhead
    exact Option.some.inj h1'
  have hsd : IsStrictDown P c := isStrictDown_of_maxBelowChain P L hch
  have hnd : c.Nodup := nodup_of_isStrictDown P hsd
  set L' := schutzenbergerDown P hn L
  have hres := applySlide_inO0_down P hn h1 hno0
  have hO' : InOStar P L' := hres.1.1
  have hmin' : argMin hn L' = c.getLast hc_ne := by
    refine argMin_eq_of_le hn hO'.2 ?_
    intro j
    rw [show L' (c.getLast hc_ne) = 0 from applySlide_last L 0 c hc_ne hnd]
    exact (hO'.1.1 j).1
  have hmax_none : minAbove P L' x1 = none := by
    rw [minAbove_none_iff]
    intro z hxz hne
    have hle : L x1 ≤ L z := hO.1.2 x1 z hxz
    have hlt : L x1 < L z := lt_of_le_of_ne hle (hO.2 x1 z hne)
    rw [hx1] at hlt
    exact absurd hlt (not_lt.mpr (hO.1.1 z).2)
  have hstep_up : ∀ u v, List.IsInfix [u, v] c.reverse → minAbove P L' u = some v := by
    intro u v ⟨s, t, hst⟩
    have hc_inf : List.IsInfix [v, u] c := by
      refine ⟨t.reverse, s.reverse, ?_⟩
      have := congrArg List.reverse hst
      simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.append_assoc] at this
      simpa [List.append_assoc] using this
    rcases hc_inf with ⟨p, q, hpq⟩
    have hmb_vu : maxBelow P L v = some u := by
      have hwalk : ∀ (d : List (Fin n)), IsMaxBelowChain P L d →
          ∀ p q, p ++ [v, u] ++ q = d → maxBelow P L v = some u := by
        intro d
        induction d with
        | nil => intro hd; exact absurd hd id
        | cons a rest ih =>
          cases rest with
          | nil =>
            intro _ p q hpq'
            have hl := congrArg List.length hpq'; simp at hl; omega
          | cons b bs =>
            intro ⟨hab, hrest⟩ p q hpq'
            cases p with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq'
              rcases hpq' with ⟨rfl, rfl, _⟩; exact hab
            | cons r rs =>
              simp only [List.cons_append, List.cons.injEq] at hpq'
              exact ih hrest rs q hpq'.2
      exact hwalk c hch p q hpq
    have hvu := maxBelow_some_spec P L hmb_vu
    refine minAbove_eq_some_of_spec P hO'.2 hvu.1 hvu.2.1 ?_
    intro z huz hne
    have hLv_eq : L' v = L u := applySlide_infix_eq L 0 c hnd v u ⟨p, q, hpq⟩
    rw [hLv_eq]
    by_cases hzv : z = v
    · rw [hzv, hLv_eq]
    · by_cases hzc : z ∈ c
      · -- z is strictly above u in P and z ∈ c, so z must appear strictly before v in c!
        have hz_in_p : z ∈ p := by
          have hmem : z ∈ p ++ [v, u] ++ q := by rw [hpq]; exact hzc
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (hzp | rfl | rfl) | hzq
          · exact hzp
          · exact absurd rfl hzv
          · exact absurd rfl hne
          · -- If z ∈ q, then z < u in P, contradicting u < z!
            have hsd_tail : IsStrictDown P (u :: q) := by
              have hdrop : ∀ (d : List (Fin n)), IsStrictDown P d →
                  ∀ r, r ++ (u :: q) = d → IsStrictDown P (u :: q) := by
                intro d
                induction d with
                | nil => intro _ r hr; simp at hr
                | cons a rest ih =>
                  intro hsd_d r hr
                  cases r with
                  | nil => simp only [List.nil_append] at hr; rw [hr]; exact hsd_d
                  | cons y ys =>
                    cases rest with
                    | nil => simp at hr
                    | cons b bs =>
                      simp only [List.cons_append, List.cons.injEq] at hr
                      exact ih hsd_d.2.2 ys hr.2
              exact hdrop c hsd (p ++ [v]) (by simpa [List.append_assoc] using hpq)
            have hzu := isStrictDown_head_gt P hsd_tail z hzq
            exact absurd (P.le_antisymm u z huz hzu.1) hne
        -- Since z ∈ p and c = p ++ [v, u] ++ q, z is followed by some w in p ++ [v], and w ≥ v > u!
        have hnext : ∃ w, List.IsInfix [z, w] c ∧ P.le v w := by
          have haux : ∀ (r : List (Fin n)), IsStrictDown P (r ++ [v, u] ++ q) →
              z ∈ r → ∃ w, List.IsInfix [z, w] (r ++ [v, u] ++ q) ∧ P.le v w := by
            intro r
            induction r with
            | nil => intro _ hz; simp at hz
            | cons a rs ih =>
              intro hsd_r hz
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hzr
              · cases rs with
                | nil => exact ⟨v, ⟨[], u :: q, by simp⟩, P.le_refl v⟩
                | cons b bs =>
                  have hvb : P.le v b := by
                    have hmem_v : v ∈ bs ++ [v, u] ++ q := by simp
                    exact (isStrictDown_head_gt P hsd_r.2.2 v hmem_v).1
                  exact ⟨b, ⟨[], bs ++ [v, u] ++ q, by simp⟩, hvb⟩
              · have hsd_rs : IsStrictDown P (rs ++ [v, u] ++ q) := by
                  cases rs with
                  | nil => simp at hzr
                  | cons b bs => exact hsd_r.2.2
                rcases ih hsd_rs hzr with ⟨w, ⟨s1, t1, hst1⟩, hvw⟩
                exact ⟨w, ⟨a :: s1, t1, by simp [hst1]⟩, hvw⟩
          rw [← hpq]; exact haux p (by rw [hpq]; exact hsd) hz_in_p
        rcases hnext with ⟨w, hzw, hvw⟩
        have hLz : L' z = L w := applySlide_infix_eq L 0 c hnd z w hzw
        rw [hLz]
        exact hO.1.2 u w (P.le_trans u v w hvu.1 hvw)
      · rw [show L' z = L z from applySlide_not_mem L 0 c z hzc]
        exact hO.1.2 u z huz
  have hrev_is_up : IsMinAboveChain P L' c.reverse := by
    have hcons : ∃ as, c = x1 :: as := by
      cases hce : c with
      | nil => exact absurd hce hc_ne
      | cons a as =>
        have ha : a = x1 := by rw [← Option.some_inj, ← hhead, hce]; rfl
        exact ⟨as, by rw [ha]⟩
    rcases hcons with ⟨as, hce⟩
    rw [hce, List.reverse_cons]
    exact isMinAboveChain_append_singleton P L' as.reverse x1
      (fun u v hinf => hstep_up u v (by rw [hce, List.reverse_cons]; exact hinf))
      hmax_none
  have hrev_head : c.reverse.head? = some (c.getLast hc_ne) := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hc_ne]
  have hrev_len : c.reverse.length ≤ n + 1 := by
    rw [List.length_reverse]
    exact Nat.le_succ_of_le (list_nodup_length_le_fin c hnd)
  have hchain_eq : slideUpChain P hn L' = c.reverse := by
    unfold slideUpChain
    rw [hmin']
    exact slideUpChainAux_eq_of_chain P L' c.reverse n (c.getLast hc_ne) hrev_head hrev_is_up hrev_len
  unfold schutzenbergerUp
  rw [hchain_eq]
  exact applySlide_reverse_inv L 0 1 c hc_ne hnd (by rw [hhead_eq]; exact hx1)

private theorem schutzenbergerDown_up_inv {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (h0 : InO0 P L) (hno1 : ¬InO1 P L) :
    schutzenbergerDown P hn (schutzenbergerUp P hn L) = L := by
  have hO := h0.1
  rcases h0.2 with ⟨x0, hx0⟩
  have hmin : argMin hn L = x0 :=
    argMin_eq_of_le hn hO.2 (fun j => by rw [hx0]; exact (hO.1.1 j).1)
  have hspec := slideUpChainAux_spec P L n (argMin hn L) (countAbove_lt_n P _)
  set c := slideUpChain P hn L
  have hhead : c.head? = some x0 := by rw [← hmin]; exact hspec.1
  have hch : IsMinAboveChain P L c := hspec.2
  have hc_ne : c ≠ [] := by intro h; rw [h] at hhead; cases hhead
  have hhead_eq : c.head hc_ne = x0 := by
    have h1' : some (c.head hc_ne) = some x0 := by rw [← List.head?_eq_some_head hc_ne]; exact hhead
    exact Option.some.inj h1'
  have hsu : IsStrictUp P c := isStrictUp_of_minAboveChain P L hch
  have hnd : c.Nodup := nodup_of_isStrictUp P hsu
  set L' := schutzenbergerUp P hn L
  have hres := applySlide_inO1_up P hn h0 hno1
  have hO' : InOStar P L' := hres.1.1
  have hmax' : argMax hn L' = c.getLast hc_ne := by
    refine argMax_eq_of_ge hn hO'.2 ?_
    intro j
    rw [show L' (c.getLast hc_ne) = 1 from applySlide_last L 1 c hc_ne hnd]
    exact (hO'.1.1 j).2
  have hmin_none : maxBelow P L' x0 = none := by
    rw [maxBelow_none_iff]
    intro z hzx hne
    have hle : L z ≤ L x0 := hO.1.2 z x0 hzx
    have hlt : L z < L x0 := lt_of_le_of_ne hle (hO.2 z x0 hne)
    rw [hx0] at hlt
    exact absurd hlt (not_lt.mpr (hO.1.1 z).1)
  have hstep_down : ∀ u v, List.IsInfix [u, v] c.reverse → maxBelow P L' u = some v := by
    intro u v ⟨s, t, hst⟩
    have hc_inf : List.IsInfix [v, u] c := by
      refine ⟨t.reverse, s.reverse, ?_⟩
      have := congrArg List.reverse hst
      simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.append_assoc] at this
      simpa [List.append_assoc] using this
    rcases hc_inf with ⟨p, q, hpq⟩
    have hma_vu : minAbove P L v = some u := by
      have hwalk : ∀ (d : List (Fin n)), IsMinAboveChain P L d →
          ∀ p q, p ++ [v, u] ++ q = d → minAbove P L v = some u := by
        intro d
        induction d with
        | nil => intro hd; exact absurd hd id
        | cons a rest ih =>
          cases rest with
          | nil =>
            intro _ p q hpq'
            have hl := congrArg List.length hpq'; simp at hl; omega
          | cons b bs =>
            intro ⟨hab, hrest⟩ p q hpq'
            cases p with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq'
              rcases hpq' with ⟨rfl, rfl, _⟩; exact hab
            | cons r rs =>
              simp only [List.cons_append, List.cons.injEq] at hpq'
              exact ih hrest rs q hpq'.2
      exact hwalk c hch p q hpq
    have hvu := minAbove_some_spec P L hma_vu
    refine maxBelow_eq_some_of_spec P hO'.2 hvu.1 hvu.2.1 ?_
    intro z hzu hne
    have hLv_eq : L' v = L u := applySlide_infix_eq L 1 c hnd v u ⟨p, q, hpq⟩
    rw [hLv_eq]
    by_cases hzv : z = v
    · rw [hzv, hLv_eq]
    · by_cases hzc : z ∈ c
      · have hz_in_p : z ∈ p := by
          have hmem : z ∈ p ++ [v, u] ++ q := by rw [hpq]; exact hzc
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (hzp | rfl | rfl) | hzq
          · exact hzp
          · exact absurd rfl hzv
          · exact absurd rfl hne
          · have hsu_tail : IsStrictUp P (u :: q) := by
              have hdrop : ∀ (d : List (Fin n)), IsStrictUp P d →
                  ∀ r, r ++ (u :: q) = d → IsStrictUp P (u :: q) := by
                intro d
                induction d with
                | nil => intro _ r hr; simp at hr
                | cons a rest ih =>
                  intro hsu_d r hr
                  cases r with
                  | nil => simp only [List.nil_append] at hr; rw [hr]; exact hsu_d
                  | cons y ys =>
                    cases rest with
                    | nil => simp at hr
                    | cons b bs =>
                      simp only [List.cons_append, List.cons.injEq] at hr
                      exact ih hsu_d.2.2 ys hr.2
              exact hdrop c hsu (p ++ [v]) (by simpa [List.append_assoc] using hpq)
            have huz := isStrictUp_head_lt P hsu_tail z hzq
            exact absurd (P.le_antisymm z u hzu huz.1) hne
        have hnext : ∃ w, List.IsInfix [z, w] c ∧ P.le w v := by
          have haux : ∀ (r : List (Fin n)), IsStrictUp P (r ++ [v, u] ++ q) →
              z ∈ r → ∃ w, List.IsInfix [z, w] (r ++ [v, u] ++ q) ∧ P.le w v := by
            intro r
            induction r with
            | nil => intro _ hz; simp at hz
            | cons a rs ih =>
              intro hsu_r hz
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hzr
              · cases rs with
                | nil => exact ⟨v, ⟨[], u :: q, by simp⟩, P.le_refl v⟩
                | cons b bs =>
                  have hbv : P.le b v := by
                    have hmem_v : v ∈ bs ++ [v, u] ++ q := by simp
                    exact (isStrictUp_head_lt P hsu_r.2.2 v hmem_v).1
                  exact ⟨b, ⟨[], bs ++ [v, u] ++ q, by simp⟩, hbv⟩
              · have hsu_rs : IsStrictUp P (rs ++ [v, u] ++ q) := by
                  cases rs with
                  | nil => simp at hzr
                  | cons b bs => exact hsu_r.2.2
                rcases ih hsu_rs hzr with ⟨w, ⟨s1, t1, hst1⟩, hwv⟩
                exact ⟨w, ⟨a :: s1, t1, by simp [hst1]⟩, hwv⟩
          rw [← hpq]; exact haux p (by rw [hpq]; exact hsu) hz_in_p
        rcases hnext with ⟨w, hzw, hwv⟩
        have hLz : L' z = L w := applySlide_infix_eq L 1 c hnd z w hzw
        rw [hLz]
        exact hO.1.2 w u (P.le_trans w v u hwv hvu.1)
      · rw [show L' z = L z from applySlide_not_mem L 1 c z hzc]
        exact hO.1.2 z u hzu
  have hrev_is_down : IsMaxBelowChain P L' c.reverse := by
    have hcons : ∃ as, c = x0 :: as := by
      cases hce : c with
      | nil => exact absurd hce hc_ne
      | cons a as =>
        have ha : a = x0 := by rw [← Option.some_inj, ← hhead, hce]; rfl
        exact ⟨as, by rw [ha]⟩
    rcases hcons with ⟨as, hce⟩
    rw [hce, List.reverse_cons]
    exact isMaxBelowChain_append_singleton P L' as.reverse x0
      (fun u v hinf => hstep_down u v (by rw [hce, List.reverse_cons]; exact hinf))
      hmin_none
  have hrev_head : c.reverse.head? = some (c.getLast hc_ne) := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hc_ne]
  have hrev_len : c.reverse.length ≤ n + 1 := by
    rw [List.length_reverse]
    exact Nat.le_succ_of_le (list_nodup_length_le_fin c hnd)
  have hchain_eq : slideDownChain P hn L' = c.reverse := by
    unfold slideDownChain
    rw [hmax']
    exact slideDownChainAux_eq_of_chain P L' c.reverse n (c.getLast hc_ne) hrev_head hrev_is_down hrev_len
  unfold schutzenbergerDown
  rw [hchain_eq]
  exact applySlide_reverse_inv L 1 0 c hc_ne hnd (by rw [hhead_eq]; exact hx0)

private theorem part1_bijection :
    ∀ (n : Nat) (hn : 0 < n) (P : FinPoset n),
      (∀ L, InO1 P L → ¬InO0 P L →
        InO0 P (schutzenbergerDown P hn L) ∧
        ¬InO1 P (schutzenbergerDown P hn L) ∧
        IsCoverChainDown P (slideDownChain P hn L) ∧
        schutzenbergerUp P hn (schutzenbergerDown P hn L) = L ∧
        (∀ v : ℚ, (∃ x, schutzenbergerDown P hn L x = v) ↔ (v = 0 ∨ (v ≠ 1 ∧ ∃ x, L x = v)))) ∧
      (∀ L', InO0 P L' → ¬InO1 P L' →
        InO1 P (schutzenbergerUp P hn L') ∧
        ¬InO0 P (schutzenbergerUp P hn L') ∧
        IsCoverChainUp P (slideUpChain P hn L') ∧
        schutzenbergerDown P hn (schutzenbergerUp P hn L') = L') := by
  intro n hn P
  refine ⟨?_, ?_⟩
  · intro L h1 hno0
    have h := applySlide_inO0_down P hn h1 hno0
    exact ⟨h.1, h.2.1, h.2.2.1, schutzenbergerUp_down_inv P hn h1 hno0, h.2.2.2⟩
  · intro L' h0 hno1
    have h := applySlide_inO1_up P hn h0 hno1
    exact ⟨h.1, h.2.1, h.2.2, schutzenbergerDown_up_inv P hn h0 hno1⟩


/-! ### Section 4: Order-Isomorphism Invariance & Discrete Promotion Equivariance -/

private theorem argMaxAux_congr_lt {n : Nat} {L1 L2 : Fin n → ℚ}
    (h : ∀ a b, L1 a < L1 b ↔ L2 a < L2 b) :
    ∀ (k : Nat) (hk : k < n), argMaxAux L1 k hk = argMaxAux L2 k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [argMaxAux]
    rw [argMaxAux_congr_lt h k (Nat.lt_of_succ_lt hk)]
    by_cases hc : L1 (argMaxAux L2 k (Nat.lt_of_succ_lt hk)) < L1 ⟨k + 1, hk⟩
    · rw [if_pos hc, if_pos ((h _ _).1 hc)]
    · rw [if_neg hc, if_neg (fun hc2 => hc ((h _ _).2 hc2))]

private theorem argMax_congr_lt {n : Nat} (hn : 0 < n) {L1 L2 : Fin n → ℚ}
    (h : ∀ a b, L1 a < L1 b ↔ L2 a < L2 b) : argMax hn L1 = argMax hn L2 :=
  argMaxAux_congr_lt h (n - 1) (Nat.sub_lt hn Nat.one_pos)

private theorem maxBelowAux_congr_lt {n : Nat} (P : FinPoset n) {L1 L2 : Fin n → ℚ}
    (h : ∀ a b, L1 a < L1 b ↔ L2 a < L2 b) (x : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n), maxBelowAux P L1 x k hk = maxBelowAux P L2 x k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [maxBelowAux]
    rw [maxBelowAux_congr_lt P h x k (Nat.le_of_succ_le hk)]
    let _ := P.decLe
    by_cases hcur : P.le ⟨k, hk⟩ x ∧ ⟨k, hk⟩ ≠ x
    · rw [if_pos hcur, if_pos hcur]
      cases maxBelowAux P L2 x k (Nat.le_of_succ_le hk) with
      | none => rfl
      | some p =>
        dsimp only
        by_cases hc : L1 p < L1 ⟨k, hk⟩
        · rw [if_pos hc, if_pos ((h _ _).1 hc)]
        · rw [if_neg hc, if_neg (fun hc2 => hc ((h _ _).2 hc2))]
    · rw [if_neg hcur, if_neg hcur]

private theorem maxBelow_congr_lt {n : Nat} (P : FinPoset n) {L1 L2 : Fin n → ℚ}
    (h : ∀ a b, L1 a < L1 b ↔ L2 a < L2 b) (x : Fin n) :
    maxBelow P L1 x = maxBelow P L2 x :=
  maxBelowAux_congr_lt P h x n (Nat.le_refl n)

private theorem slideDownChainAux_congr_lt {n : Nat} (P : FinPoset n) {L1 L2 : Fin n → ℚ}
    (h : ∀ a b, L1 a < L1 b ↔ L2 a < L2 b) :
    ∀ (fuel : Nat) (x : Fin n), slideDownChainAux P L1 fuel x = slideDownChainAux P L2 fuel x
  | 0, _ => rfl
  | fuel + 1, x => by
    simp only [slideDownChainAux, maxBelow_congr_lt P h x]
    cases maxBelow P L2 x with
    | none => rfl
    | some y => dsimp only; congr 1; exact slideDownChainAux_congr_lt P h fuel y

private theorem slideDownChain_congr_lt {n : Nat} (P : FinPoset n) (hn : 0 < n) {L1 L2 : Fin n → ℚ}
    (h : ∀ a b, L1 a < L1 b ↔ L2 a < L2 b) :
    slideDownChain P hn L1 = slideDownChain P hn L2 := by
  unfold slideDownChain
  rw [argMax_congr_lt hn h]
  exact slideDownChainAux_congr_lt P h n (argMax hn L2)

private theorem countLtAux_eq_countPredAux {n : Nat} (L : Fin n → ℚ) (x : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      countLtAux L x k hk = countPredAux (fun z : Fin n => L z < L x) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [countLtAux, countPredAux, countLtAux_eq_countPredAux L x k (Nat.le_of_succ_le hk)]

private theorem inducedLinExt_lt_iff {n : Nat} {L : Fin n → ℚ}
    (_hInj : ∀ a b, a ≠ b → L a ≠ L b) (a b : Fin n) :
    inducedLinExt L a < inducedLinExt L b ↔ L a < L b := by
  unfold inducedLinExt
  rw [countLtAux_eq_countPredAux, countLtAux_eq_countPredAux]
  constructor
  · intro hlt
    by_contra hge
    have hle : L b ≤ L a := not_lt.mp hge
    have hcnt : countPredAux (fun z : Fin n => L z < L b) n (Nat.le_refl n) ≤
        countPredAux (fun z : Fin n => L z < L a) n (Nat.le_refl n) :=
      countPredAux_le_of_imp (fun z hz => lt_of_lt_of_le hz hle) n (Nat.le_refl n)
    omega
  · intro hlt
    exact countPredAux_lt_of_imp_witness (fun z hz => lt_trans hz hlt) hlt (lt_irrefl _)
      n (Nat.le_refl n) a.isLt

private theorem countPredAux_congr {n : Nat} {p q : Fin n → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ z, p z ↔ q z) :
    ∀ (k : Nat) (hk : k ≤ n), countPredAux p k hk = countPredAux q k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [countPredAux, countPredAux_congr h k (Nat.le_of_succ_le hk)]
    by_cases hp : p ⟨k, hk⟩
    · rw [if_pos hp, if_pos ((h _).1 hp)]
    · rw [if_neg hp, if_neg (fun hq => hp ((h _).2 hq))]

private theorem countPredAux_bij {n : Nat} (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (p : Fin n → Prop) [DecidablePred p] :
    countPred (fun x => p (f x)) = countPred p := by
  -- Prove by relating countPred to length of filtered List.finRange n
  have haux : ∀ (q : Fin n → Prop) [DecidablePred q] (k : Nat) (hk : k ≤ n),
      countPredAux q k hk = ((List.finRange n).filter (fun x => x.val < k && decide (q x))).length := by
    intro q _ k
    induction k with
    | zero =>
      intro _
      have hnil : (List.finRange n).filter (fun x => x.val < 0 && decide (q x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _; simp
      rw [hnil]; rfl
    | succ k ih =>
      intro hk
      simp only [countPredAux, ih (Nat.le_of_succ_le hk)]
      have hsplit : ∀ (l : List (Fin n)), l.Nodup → (⟨k, hk⟩ : Fin n) ∈ l →
          (l.filter (fun x => x.val < k + 1 && decide (q x))).length =
          (l.filter (fun x => x.val < k && decide (q x))).length + if q ⟨k, hk⟩ then 1 else 0 := by
        intro l
        induction l with
        | nil => intro _ hmem; simp at hmem
        | cons a as ihl =>
          intro hnd hmem
          have hnd_as := (List.nodup_cons.1 hnd).2
          have ha_not := (List.nodup_cons.1 hnd).1
          by_cases hak : a = ⟨k, hk⟩
          · subst hak
            have hlt1 : (⟨k, hk⟩ : Fin n).val < k + 1 := Nat.lt_succ_self k
            have hlt0 : ¬((⟨k, hk⟩ : Fin n).val < k) := Nat.lt_irrefl k
            have hrest : as.filter (fun x => x.val < k + 1 && decide (q x)) =
                as.filter (fun x => x.val < k && decide (q x)) := by
              apply List.filter_congr
              intro x hx
              have hxne : x ≠ ⟨k, hk⟩ := fun h => ha_not (h ▸ hx)
              have hxnev : x.val ≠ k := fun h => hxne (Fin.ext h)
              have hiff : (x.val < k + 1) ↔ (x.val < k) := by omega
              by_cases hxk : x.val < k
              · simp [hxk, hiff.2 hxk]
              · simp [hxk, show ¬(x.val < k + 1) from fun h' => hxk (hiff.1 h')]
            by_cases hq : q ⟨k, hk⟩
            · simp [hlt1, hq, hrest]
            · simp [hlt1, hq, hrest]
          · have hmem' : (⟨k, hk⟩ : Fin n) ∈ as := (List.mem_cons.1 hmem).resolve_left (fun h => hak h.symm)
            have hih := ihl hnd_as hmem'
            have hane : a.val ≠ k := fun h => hak (Fin.ext h)
            have hiff : (a.val < k + 1) ↔ (a.val < k) := by omega
            by_cases h1 : a.val < k
            · have h2 : a.val < k + 1 := hiff.2 h1
              by_cases hqa : q a
              · simp only [List.filter_cons, h1, h2, hqa, decide_true, Bool.and_true,
                  ite_true, List.length_cons, hih]; omega
              · simp only [List.filter_cons, h1, h2, hqa, decide_false, Bool.and_false,
                  Bool.false_eq_true, ite_false, hih]
            · have h2 : ¬(a.val < k + 1) := fun h' => h1 (hiff.1 h')
              simp only [List.filter_cons, h1, h2, decide_false, Bool.false_and,
                Bool.false_eq_true, ite_false, hih]
      exact (hsplit (List.finRange n) (List.nodup_finRange n) (List.mem_finRange _)).symm
  unfold countPred
  rw [haux _ n (Nat.le_refl n), haux _ n (Nat.le_refl n)]
  have hf_eq : ∀ (q : Fin n → Prop) [DecidablePred q],
      (List.finRange n).filter (fun x => x.val < n && decide (q x)) =
      (List.finRange n).filter (fun x => decide (q x)) := by
    intro q _
    apply List.filter_congr
    intro x _; simp [x.isLt]
  rw [hf_eq, hf_eq]
  -- Now compare lengths of filtered finRange under bijection f, g
  have hmap : (((List.finRange n).filter (fun x => decide (p (f x)))).map f).length =
      ((List.finRange n).filter (fun x => decide (p (f x)))).length := List.length_map _
  rw [← hmap]
  have hle1 : ∀ (l1 l2 : List (Fin n)), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro l2 hnd hsub
      have ha_in : a ∈ l2 := hsub a (by simp)
      have hnd_as := (List.nodup_cons.1 hnd).2
      have ha_not := (List.nodup_cons.1 hnd).1
      set l2' := l2.filter (fun x => x != a)
      have hsub' : ∀ x ∈ as, x ∈ l2' := by
        intro x hx
        refine List.mem_filter.2 ⟨hsub x (List.mem_cons_of_mem a hx), ?_⟩
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        simp [hne]
      have hlen_lt : l2'.length < l2.length := by
        have hstep : ∀ (r : List (Fin n)), a ∈ r → (r.filter (fun x => x != a)).length < r.length := by
          intro r
          induction r with
          | nil => intro hm; simp at hm
          | cons b bs ihr =>
            intro hm
            by_cases hba : b = a
            · subst hba
              have h1 : (b != b) = false := by simp
              have hle_f : (bs.filter (fun x => x != b)).length ≤ bs.length := List.length_filter_le _ _
              simp only [List.filter_cons, h1, Bool.false_eq_true, ite_false, List.length_cons]
              omega
            · have h1 : (b != a) = true := by simp [hba]
              have hm' : a ∈ bs := (List.mem_cons.1 hm).resolve_left (fun h => hba h.symm)
              have hlt := ihr hm'
              simp only [List.filter_cons, h1, ite_true, List.length_cons]
              omega
        exact hstep l2 ha_in
      have ih_len := ih l2' hnd_as hsub'
      simp only [List.length_cons]; omega
  have hnodup_map : ∀ (l : List (Fin n)), l.Nodup → (l.map f).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as ih =>
      intro hnd
      refine List.nodup_cons.2 ⟨?_, ih (List.nodup_cons.1 hnd).2⟩
      intro hmem
      rcases List.mem_map.1 hmem with ⟨b, hb, hfb⟩
      have hab : b = a := by have := congrArg g hfb; rw [hgf, hgf] at this; exact this
      exact (List.nodup_cons.1 hnd).1 (hab ▸ hb)
  have hnd1 : (((List.finRange n).filter (fun x => decide (p (f x)))).map f).Nodup :=
    hnodup_map _ (nodup_filter_of _ (List.nodup_finRange n))
  have hnd2 : ((List.finRange n).filter (fun x => decide (p x))).Nodup :=
    nodup_filter_of _ (List.nodup_finRange n)
  have hsub12 : ∀ y ∈ ((List.finRange n).filter (fun x => decide (p (f x)))).map f,
      y ∈ (List.finRange n).filter (fun x => decide (p x)) := by
    intro y hy
    rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
    exact List.mem_filter.2 ⟨List.mem_finRange _, (List.mem_filter.1 hx).2⟩
  have hsub21 : ∀ y ∈ (List.finRange n).filter (fun x => decide (p x)),
      y ∈ ((List.finRange n).filter (fun x => decide (p (f x)))).map f := by
    intro y hy
    refine List.mem_map.2 ⟨g y, ?_, hfg y⟩
    refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
    rw [hfg y]; exact (List.mem_filter.1 hy).2
  exact Nat.le_antisymm (hle1 _ _ hnd1 hsub12) (hle1 _ _ hnd2 hsub21)

private theorem jumpMap_spec {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    let dt := 1 - maxVal hn L
    0 < dt ∧
    InO1 P (fun x => L x + dt) ∧
    ¬InO0 P (fun x => L x + dt) ∧
    InO0 P (jumpMap P hn L) ∧
    ¬InO1 P (jumpMap P hn L) ∧
    (∀ v : ℚ, (∃ x, jumpMap P hn L x = v) ↔ (v = 0 ∨ (v ≠ 1 ∧ ∃ x, L x + dt = v))) := by
  dsimp only
  set dt := 1 - maxVal hn L
  have hMlt : maxVal hn L < 1 := by
    have hle := (hO.1.1 (argMax hn L)).2
    exact lt_of_le_of_ne hle (fun heq => hno1 ⟨hO, argMax hn L, heq⟩)
  have hdt_pos : 0 < dt := sub_pos.2 hMlt
  have hshift_O : InOStar P (fun x => L x + dt) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x
      refine ⟨add_nonneg (hO.1.1 x).1 (le_of_lt hdt_pos), ?_⟩
      have hxle : L x ≤ maxVal hn L := argMax_ge hn L x
      have h1 : L x + (1 - maxVal hn L) ≤ maxVal hn L + (1 - maxVal hn L) :=
        add_le_add hxle (le_refl _)
      simpa [dt, add_sub_cancel] using h1
    · intro x y hxy
      exact add_le_add (hO.1.2 x y hxy) (le_refl dt)
    · intro x y hxy heq
      exact hO.2 x y hxy (add_right_cancel heq)
  have hshift_1 : InO1 P (fun x => L x + dt) :=
    ⟨hshift_O, argMax hn L, by simp [dt, maxVal]⟩
  have hshift_no0 : ¬InO0 P (fun x => L x + dt) := by
    intro ⟨_, x, hx⟩
    have hpos : 0 < L x + dt := add_pos_of_nonneg_of_pos (hO.1.1 x).1 hdt_pos
    exact ne_of_gt hpos hx
  have hdown := applySlide_inO0_down P hn hshift_1 hshift_no0
  exact ⟨hdt_pos, hshift_1, hshift_no0, hdown.1, hdown.2.1, hdown.2.2.2⟩

private def findPreimage {n : Nat} (f : Fin n → Fin n) (fallback y : Fin n) :
    (k : Nat) → k ≤ n → Fin n
  | 0, _ => fallback
  | j + 1, hj => if f ⟨j, hj⟩ = y then ⟨j, hj⟩ else findPreimage f fallback y j (Nat.le_of_succ_le hj)

private theorem slideBijection_of_nodup {n : Nat} (c : List (Fin n)) (hc : c ≠ []) (hnd : c.Nodup) :
    ∃ (f g : Fin n → Fin n),
      (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x) ∧
      f (c.getLast hc) = c.head hc ∧
      (∀ x, x ≠ c.getLast hc → slideSource c x = some (f x)) := by
  let f : Fin n → Fin n := fun x =>
    match slideSource c x with
    | none => c.head hc
    | some y => y
  have hf_last : f (c.getLast hc) = c.head hc := by
    dsimp only [f]
    rw [(slideSource_none_iff c hc hnd (c.getLast hc)).2 rfl]
  have hf_ne : ∀ x, x ≠ c.getLast hc → slideSource c x = some (f x) := by
    intro x hx
    dsimp only [f]
    cases hs : slideSource c x with
    | none => exact absurd ((slideSource_none_iff c hc hnd x).1 hs) hx
    | some y => rfl
  have hf_inj : ∀ x1 x2, f x1 = f x2 → x1 = x2 := by
    intro x1 x2 hfeq
    by_cases h1 : x1 = c.getLast hc
    · by_cases h2 : x2 = c.getLast hc
      · rw [h1, h2]
      · rw [h1, hf_last] at hfeq
        have hs2 := hf_ne x2 h2
        rw [← hfeq] at hs2
        exact absurd rfl (slideSource_ne_head c hc hnd hs2)
    · by_cases h2 : x2 = c.getLast hc
      · rw [h2, hf_last] at hfeq
        have hs1 := hf_ne x1 h1
        rw [hfeq] at hs1
        exact absurd rfl (slideSource_ne_head c hc hnd hs1)
      · have hs1 := hf_ne x1 h1
        have hs2 := hf_ne x2 h2
        rw [hfeq] at hs1
        exact slideSource_inj c hnd hs1 hs2
  have hf_surj : ∀ y, ∃ x, f x = y := by
    intro y
    by_cases hy : y = c.head hc
    · exact ⟨c.getLast hc, by rw [hf_last, hy]⟩
    · rcases slideSource_surj c hc hnd y hy with ⟨x, hx⟩
      exact ⟨x, by dsimp only [f]; rw [hx]⟩
  let g : Fin n → Fin n := fun y => findPreimage f (c.getLast hc) y n (Nat.le_refl n)
  have hfg : ∀ y, f (g y) = y := by
    intro y
    rcases hf_surj y with ⟨x, hx⟩
    have hgo : ∀ (k : Nat) (hk : k ≤ n), x.val < k → f (findPreimage f (c.getLast hc) y k hk) = y := by
      intro k
      induction k with
      | zero => intro _ hlt; omega
      | succ k ih =>
        intro hk hlt
        simp only [findPreimage]
        by_cases hfk : f ⟨k, hk⟩ = y
        · rw [if_pos hfk]; exact hfk
        · rw [if_neg hfk]
          have hxk : x.val < k := by
            by_contra hge
            have hxeq : x = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            rw [hxeq] at hx; exact hfk hx
          exact ih (Nat.le_of_succ_le hk) hxk
    exact hgo n (Nat.le_refl n) x.isLt
  have hgf : ∀ x, g (f x) = x := fun x => hf_inj _ _ (hfg (f x))
  exact ⟨f, g, hfg, hgf, hf_last, hf_ne⟩

private theorem inducedLinExt_jumpMap {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    inducedLinExt (jumpMap P hn L) = discretePromotion P hn (inducedLinExt L) := by
  have hjs := jumpMap_spec P hn hO hno1
  set dt := 1 - maxVal hn L
  set Lshift : Fin n → ℚ := fun x => L x + dt
  set e := inducedLinExt L
  set Le : Fin n → ℚ := fun x => (e x : ℚ)
  have hlt_shift : ∀ a b, Lshift a < Lshift b ↔ L a < L b := by
    intro a b; exact add_lt_add_iff_right dt
  have hlt_e : ∀ a b, Le a < Le b ↔ L a < L b := by
    intro a b
    dsimp only [Le, e]
    rw [Nat.cast_lt]
    exact inducedLinExt_lt_iff hO.2 a b
  have hchain_eq : slideDownChain P hn Lshift = slideDownChain P hn Le :=
    slideDownChain_congr_lt P hn (fun a b => (hlt_shift a b).trans (hlt_e a b).symm)
  set c := slideDownChain P hn Lshift
  have hspec := slideDownChainAux_spec P Lshift n (argMax hn Lshift) (countBelow_lt_n P _)
  have hc_ne : c ≠ [] := by intro h; have := hspec.1; rw [show slideDownChainAux P Lshift n (argMax hn Lshift) = c from rfl, h] at this; cases this
  have hnd : c.Nodup := nodup_of_isStrictDown P (isStrictDown_of_maxBelowChain P Lshift hspec.2)
  have hhead_eq : c.head hc_ne = argMax hn L := by
    have h1' : some (c.head hc_ne) = some (argMax hn Lshift) := by
      rw [← List.head?_eq_some_head hc_ne]; exact hspec.1
    rw [Option.some.inj h1']
    exact argMax_congr_lt hn hlt_shift
  rcases slideBijection_of_nodup c hc_ne hnd with ⟨f, g, hfg, hgf, hf_last, hf_ne⟩
  funext x
  have hdisc_eq : ∀ (d : List (Fin n)) (u : Fin n),
      discretePromotion.applyDisc e d u =
        match slideSource d u with
        | none => 0
        | some y => e y + 1 := by
    intro d
    induction d with
    | nil => intro u; rfl
    | cons a rest ih =>
      cases rest with
      | nil =>
        intro u
        simp only [discretePromotion.applyDisc, slideSource]
        by_cases hu : u = a <;> simp [hu]
      | cons b bs =>
        intro u
        simp only [discretePromotion.applyDisc, slideSource]
        by_cases hu : u = a
        · simp [hu]
        · simp only [hu, ite_false]; exact ih u
  unfold discretePromotion
  rw [← hchain_eq, hdisc_eq c x]
  unfold inducedLinExt
  rw [countLtAux_eq_countPredAux]
  change countPred (fun z => jumpMap P hn L z < jumpMap P hn L x) = _
  have hJ_eq : ∀ z, jumpMap P hn L z = match slideSource c z with | none => 0 | some y => Lshift y := by
    intro z
    unfold jumpMap schutzenbergerDown
    exact applySlide_eq_slideSource Lshift 0 c z
  by_cases hx_last : x = c.getLast hc_ne
  · rw [(slideSource_none_iff c hc_ne hnd x).2 hx_last]
    have hJx : jumpMap P hn L x = 0 := by rw [hJ_eq x, (slideSource_none_iff c hc_ne hnd x).2 hx_last]
    have hnone : ∀ z, ¬(jumpMap P hn L z < jumpMap P hn L x) := by
      intro z
      rw [hJx]
      exact not_lt.mpr (hjs.2.2.2.1.1.1.1 z).1
    have hzero : ∀ (k : Nat) (hk : k ≤ n),
        countPredAux (fun z => jumpMap P hn L z < jumpMap P hn L x) k hk = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [countPredAux, ih (Nat.le_of_succ_le hk), if_neg (hnone ⟨k, hk⟩)]
    exact hzero n (Nat.le_refl n)
  · have hsx := hf_ne x hx_last
    rw [hsx]
    have hJx : jumpMap P hn L x = Lshift (f x) := by rw [hJ_eq x, hsx]
    have hfx_ne_head : f x ≠ argMax hn L := by
      rw [← hhead_eq]; exact slideSource_ne_head c hc_ne hnd hsx
    have hpred_eq : ∀ z, (jumpMap P hn L z < jumpMap P hn L x) ↔
        (L (f z) < L (f x) ∨ f z = argMax hn L) := by
      intro z
      rw [hJx, hJ_eq z]
      by_cases hz : z = c.getLast hc_ne
      · rw [(slideSource_none_iff c hc_ne hnd z).2 hz, hz, hf_last, hhead_eq]
        have hpos : 0 < Lshift (f x) := add_pos_of_nonneg_of_pos (hO.1.1 (f x)).1 hjs.1
        simp [hpos]
      · rw [hf_ne z hz]
        have hfz_ne : f z ≠ argMax hn L := by
          rw [← hhead_eq]; exact slideSource_ne_head c hc_ne hnd (hf_ne z hz)
        simp only [hfz_ne, or_false]
        exact hlt_shift (f z) (f x)
    rw [show countPred (fun z => jumpMap P hn L z < jumpMap P hn L x) =
        countPred (fun z => L (f z) < L (f x) ∨ f z = argMax hn L) from
        countPredAux_congr hpred_eq n (Nat.le_refl n)]
    rw [countPredAux_bij f g hfg hgf (fun w => L w < L (f x) ∨ w = argMax hn L)]
    -- Split countPred (L w < L (f x) ∨ w = argMax hn L) = countPred (L w < L (f x)) + 1
    have hmax_not_lt : ¬(L (argMax hn L) < L (f x)) := not_lt.mpr (argMax_ge hn L (f x))
    have hsplit_max : ∀ (k : Nat) (hk : k ≤ n),
        countPredAux (fun w => L w < L (f x) ∨ w = argMax hn L) k hk =
        countPredAux (fun w => L w < L (f x)) k hk + if (argMax hn L).val < k then 1 else 0 := by
      intro k
      induction k with
      | zero => intro _; simp [countPredAux]
      | succ k ih =>
        intro hk
        simp only [countPredAux, ih (Nat.le_of_succ_le hk)]
        by_cases hmk : (argMax hn L).val < k
        · have hne : (⟨k, hk⟩ : Fin n) ≠ argMax hn L := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hmk1 : (argMax hn L).val < k + 1 := by omega
          simp only [hne, or_false, hmk, hmk1, ite_true]; omega
        · by_cases hmeq : (argMax hn L).val = k
          · have heq : (⟨k, hk⟩ : Fin n) = argMax hn L := Fin.ext (by dsimp only; omega)
            have hmk1 : (argMax hn L).val < k + 1 := by omega
            rw [heq, if_pos (Or.inr rfl), if_neg hmax_not_lt, if_neg hmk, if_pos hmk1]
          · have hne : (⟨k, hk⟩ : Fin n) ≠ argMax hn L := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have hmk1 : ¬((argMax hn L).val < k + 1) := by omega
            simp only [hne, or_false, hmk, hmk1, ite_false]; omega
    rw [show countPred (fun w => L w < L (f x) ∨ w = argMax hn L) =
        countPredAux (fun w => L w < L (f x) ∨ w = argMax hn L) n (Nat.le_refl n) from rfl]
    rw [hsplit_max n (Nat.le_refl n), if_pos (argMax hn L).isLt]
    dsimp only [e, inducedLinExt]
    rw [countLtAux_eq_countPredAux]

/-! ### Section 5: Value-Set Rotation `rotVal`, Fuel Sufficiency, and Part 2 -/

private def rotVal (t v : ℚ) : ℚ :=
  if v + t < 1 then v + t else v + t - 1

private theorem rotVal_add {t1 t2 v : ℚ} (hv1 : v < 1) (ht2 : 0 ≤ t2) (ht12 : t1 + t2 ≤ 1) :
    rotVal t2 (rotVal t1 v) = rotVal (t1 + t2) v := by
  unfold rotVal
  by_cases h1 : v + t1 < 1
  · rw [if_pos h1, add_assoc]
  · rw [if_neg h1]
    have hge : 1 ≤ v + t1 := not_lt.mp h1
    have hlt2 : v + t1 - 1 + t2 < 1 := by
      have : v + (t1 + t2) < 1 + 1 := add_lt_add_of_lt_of_le hv1 ht12
      have heq : v + t1 - 1 + t2 = v + (t1 + t2) - 1 := by rw [sub_add_eq_add_sub, add_assoc]
      rw [heq]; exact sub_lt_iff_lt_add.2 this
    have hge2 : ¬(v + (t1 + t2) < 1) := by
      rw [← add_assoc]
      exact not_lt.mpr (le_trans hge (le_add_of_nonneg_right ht2))
    rw [if_pos hlt2, if_neg hge2, sub_add_eq_add_sub, add_assoc]

private theorem rotVal_one {v : ℚ} (hv0 : 0 ≤ v) : rotVal 1 v = v := by
  unfold rotVal
  have hge : ¬(v + 1 < 1) := not_lt.mpr (le_add_of_nonneg_left hv0)
  rw [if_neg hge, add_sub_cancel_right]

private theorem jumpMap_rotVal_range {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    let dt := 1 - maxVal hn L
    ∀ v : ℚ, (∃ x, jumpMap P hn L x = v) ↔ (∃ x, rotVal dt (L x) = v) := by
  dsimp only
  set dt := 1 - maxVal hn L
  have hjs := jumpMap_spec P hn hO hno1
  intro v
  rw [hjs.2.2.2.2.2 v]
  constructor
  · intro hv
    rcases hv with rfl | ⟨hv1, x, hx⟩
    · refine ⟨argMax hn L, ?_⟩
      unfold rotVal
      have h1 : L (argMax hn L) + dt = 1 := by simp [dt, maxVal]
      rw [h1, if_neg (lt_irrefl 1), sub_self]
    · refine ⟨x, ?_⟩
      unfold rotVal
      have hle : L x + dt ≤ 1 := by
        have h1 : L x + (1 - maxVal hn L) ≤ maxVal hn L + (1 - maxVal hn L) :=
          add_le_add (argMax_ge hn L x) (le_refl _)
        simpa [dt, add_sub_cancel] using h1
      have hlt : L x + dt < 1 := lt_of_le_of_ne hle (by rw [hx]; exact hv1)
      rw [if_pos hlt, hx]
  · rintro ⟨x, hx⟩
    unfold rotVal at hx
    by_cases hlt : L x + dt < 1
    · rw [if_pos hlt] at hx
      right; exact ⟨by rw [← hx]; exact ne_of_lt hlt, x, hx⟩
    · rw [if_neg hlt] at hx
      have hle : L x + dt ≤ 1 := by
        have h1 : L x + (1 - maxVal hn L) ≤ maxVal hn L + (1 - maxVal hn L) :=
          add_le_add (argMax_ge hn L x) (le_refl _)
        simpa [dt, add_sub_cancel] using h1
      have heq1 : L x + dt = 1 := le_antisymm hle (not_lt.mp hlt)
      rw [heq1, sub_self] at hx
      left; exact hx.symm

private def jumpTime {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    Nat → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | k + 1, L => (1 - maxVal hn L) + jumpTime P hn k (jumpMap P hn L)

private theorem jumpIter_valid {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k : Nat) (L : Fin n → ℚ), InOStar P L → ¬InO1 P L →
      InOStar P ((jumpMap P hn)^[k] L) ∧ ¬InO1 P ((jumpMap P hn)^[k] L)
  | 0, _, hO, hno1 => ⟨hO, hno1⟩
  | k + 1, L, hO, hno1 => by
    rw [Function.iterate_succ_apply]
    have hjs := jumpMap_spec P hn hO hno1
    exact jumpIter_valid P hn k (jumpMap P hn L) hjs.2.2.2.1.1 hjs.2.2.2.2.1

private theorem jumpIter_inO0 {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k : Nat) (L : Fin n → ℚ), 0 < k → InOStar P L → ¬InO1 P L →
      InO0 P ((jumpMap P hn)^[k] L)
  | 0, _, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, L, _, hO, hno1 => by
    rw [Function.iterate_one]
    exact (jumpMap_spec P hn hO hno1).2.2.2.1
  | k + 2, L, _, hO, hno1 => by
    rw [Function.iterate_succ_apply]
    have hjs := jumpMap_spec P hn hO hno1
    exact jumpIter_inO0 P hn (k + 1) (jumpMap P hn L) (Nat.succ_pos k) hjs.2.2.2.1.1 hjs.2.2.2.2.1

private theorem jumpTime_add {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k1 k2 : Nat) (L : Fin n → ℚ),
      jumpTime P hn (k1 + k2) L = jumpTime P hn k1 L + jumpTime P hn k2 ((jumpMap P hn)^[k1] L)
  | 0, k2, L => by simp [jumpTime]
  | k1 + 1, k2, L => by
    have hadd : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hadd, jumpTime, jumpTime_add P hn k1 k2 (jumpMap P hn L), jumpTime, Function.iterate_succ_apply, add_assoc]

private theorem jumpTime_succ_right {n : Nat} (P : FinPoset n) (hn : 0 < n) (k : Nat) (L : Fin n → ℚ) :
    jumpTime P hn (k + 1) L = jumpTime P hn k L + (1 - maxVal hn ((jumpMap P hn)^[k] L)) := by
  have h := jumpTime_add P hn k 1 L
  simp only [jumpTime, add_zero] at h
  exact h

private theorem jumpTime_unit_spec {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    ∀ k : Nat, k ≤ n →
      0 ≤ jumpTime P hn k L ∧
      jumpTime P hn k L ≤ 1 ∧
      (∀ v : ℚ, (∃ x, (jumpMap P hn)^[k] L x = v) ↔ (∃ x, rotVal (jumpTime P hn k L) (L x) = v)) ∧
      countPred (fun x : Fin n => 1 ≤ L x + jumpTime P hn k L) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨le_refl 0, zero_le_one, ?_, ?_⟩
    · intro v
      simp only [Function.iterate_zero_apply, jumpTime]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        unfold rotVal
        have hlt : L x + 0 < 1 := by
          rw [add_zero]
          exact lt_of_le_of_ne (hO.1.1 x).2 (fun h1 => hno1 ⟨hO, x, h1⟩)
        rw [if_pos hlt, add_zero, hx]
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        unfold rotVal at hx
        have hlt : L x + 0 < 1 := by
          rw [add_zero]
          exact lt_of_le_of_ne (hO.1.1 x).2 (fun h1 => hno1 ⟨hO, x, h1⟩)
        rw [if_pos hlt, add_zero] at hx
        exact hx
    · have hzero : ∀ (j : Nat) (hj : j ≤ n),
          countPredAux (fun x : Fin n => 1 ≤ L x + 0) j hj = 0 := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          have hlt : L ⟨j, hj⟩ + 0 < 1 := by
            rw [add_zero]
            exact lt_of_le_of_ne (hO.1.1 ⟨j, hj⟩).2 (fun h1 => hno1 ⟨hO, ⟨j, hj⟩, h1⟩)
          simp only [countPredAux, ih (Nat.le_of_succ_le hj), if_neg (not_le.mpr hlt)]
      exact hzero n (Nat.le_refl n)
  | succ k ih =>
    intro hkn
    have ⟨hT0, hT1, hrange, hcnt⟩ := ih (Nat.le_of_succ_le hkn)
    set Lk := (jumpMap P hn)^[k] L
    set Tk := jumpTime P hn k L
    have ⟨hOk, hno1k⟩ := jumpIter_valid P hn k L hO hno1
    have hjsk := jumpMap_spec P hn hOk hno1k
    set dtk := 1 - maxVal hn Lk
    have hdtk_pos : 0 < dtk := hjsk.1
    have hex_unwrapped : ∃ x : Fin n, L x + Tk < 1 := by
      by_contra hall
      have hall' : ∀ x : Fin n, 1 ≤ L x + Tk := fun x => not_lt.mp (fun h => hall ⟨x, h⟩)
      have hfull : ∀ (j : Nat) (hj : j ≤ n),
          countPredAux (fun x : Fin n => 1 ≤ L x + Tk) j hj = j := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hj
          simp only [countPredAux, ihj (Nat.le_of_succ_le hj), if_pos (hall' ⟨j, hj⟩)]
      have hEq := hfull n (Nat.le_refl n)
      change countPred (fun x : Fin n => 1 ≤ L x + Tk) = n at hEq
      omega
    have hmax_ex : ∃ x : Fin n, rotVal Tk (L x) = maxVal hn Lk :=
      (hrange (maxVal hn Lk)).1 ⟨argMax hn Lk, rfl⟩
    rcases hmax_ex with ⟨xm, hxm⟩
    have hxm_unwrapped : L xm + Tk < 1 := by
      rcases hex_unwrapped with ⟨xu, hxu⟩
      have hxu_val : rotVal Tk (L xu) = L xu + Tk := by unfold rotVal; rw [if_pos hxu]
      have hxu_in : ∃ y, Lk y = L xu + Tk := (hrange _).2 ⟨xu, hxu_val⟩
      rcases hxu_in with ⟨yu, hyu⟩
      have hge_u : L xu + Tk ≤ maxVal hn Lk := by rw [← hyu]; exact argMax_ge hn Lk yu
      by_contra hwrap
      have hxm_val : rotVal Tk (L xm) = L xm + Tk - 1 := by unfold rotVal; rw [if_neg hwrap]
      rw [hxm_val] at hxm
      have hxm_lt1 : L xm < 1 := lt_of_le_of_ne (hO.1.1 xm).2 (fun h1 => hno1 ⟨hO, xm, h1⟩)
      have hlt_Tk : L xm + Tk - 1 < Tk := by
        have h1 : L xm + Tk < 1 + Tk := add_lt_add_of_lt_of_le hxm_lt1 (le_refl Tk)
        have h2 : L xm + Tk < Tk + 1 := by rw [add_comm Tk 1]; exact h1
        exact sub_lt_iff_lt_add.2 h2
      have hTk_le : Tk ≤ L xu + Tk := le_add_of_nonneg_left (hO.1.1 xu).1
      rw [hxm] at hlt_Tk
      exact absurd (lt_of_lt_of_le hlt_Tk (le_trans hTk_le hge_u)) (lt_irrefl _)
    have hxm_eq : L xm + Tk = maxVal hn Lk := by
      unfold rotVal at hxm; rw [if_pos hxm_unwrapped] at hxm; exact hxm
    have hTk1_eq : jumpTime P hn (k + 1) L = Tk + dtk := jumpTime_succ_right P hn k L
    have hTk1_alt : Tk + dtk = 1 - L xm := by
      have : dtk = 1 - (L xm + Tk) := by simp [dtk, hxm_eq]
      rw [this, sub_add_eq_sub_sub, add_comm, sub_add_cancel]
    have hTk1_0 : 0 ≤ Tk + dtk := add_nonneg hT0 (le_of_lt hdtk_pos)
    have hTk1_1 : Tk + dtk ≤ 1 := by
      rw [hTk1_alt]; exact sub_le_self 1 (hO.1.1 xm).1
    have hrange1 : ∀ v : ℚ, (∃ x, (jumpMap P hn)^[k + 1] L x = v) ↔
        (∃ x, rotVal (Tk + dtk) (L x) = v) := by
      intro v
      rw [Function.iterate_succ_apply']
      rw [jumpMap_rotVal_range P hn hOk hno1k v]
      constructor
      · rintro ⟨x, hx⟩
        rcases (hrange (Lk x)).1 ⟨x, rfl⟩ with ⟨y, hy⟩
        refine ⟨y, ?_⟩
        dsimp only [Lk] at hy
        rw [← hx, ← hy]
        have hy1 : L y < 1 := lt_of_le_of_ne (hO.1.1 y).2 (fun h1 => hno1 ⟨hO, y, h1⟩)
        exact (rotVal_add hy1 (le_of_lt hdtk_pos) hTk1_1).symm
      · rintro ⟨y, hy⟩
        rcases (hrange (rotVal Tk (L y))).2 ⟨y, rfl⟩ with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        dsimp only [Lk] at hx
        rw [hx, ← hy]
        have hy1 : L y < 1 := lt_of_le_of_ne (hO.1.1 y).2 (fun h1 => hno1 ⟨hO, y, h1⟩)
        exact rotVal_add hy1 (le_of_lt hdtk_pos) hTk1_1
    have hwrap_iff : ∀ z : Fin n, (1 ≤ L z + (Tk + dtk)) ↔ (1 ≤ L z + Tk ∨ z = xm) := by
      intro z
      constructor
      · intro hge
        by_cases hzw : 1 ≤ L z + Tk
        · exact Or.inl hzw
        · right
          by_contra hzne
          have hz_unw : L z + Tk < 1 := not_le.mp hzw
          have hz_val : rotVal Tk (L z) = L z + Tk := by unfold rotVal; rw [if_pos hz_unw]
          rcases (hrange _).2 ⟨z, hz_val⟩ with ⟨yz, hyz⟩
          have hz_le : L z + Tk ≤ L xm + Tk := by rw [← hyz, hxm_eq]; exact argMax_ge hn Lk yz
          have hz_lt : L z + Tk < L xm + Tk :=
            lt_of_le_of_ne hz_le (fun heq => hO.2 z xm hzne (add_right_cancel heq))
          have hlt1 : L z + (Tk + dtk) < 1 := by
            have : L z + Tk + dtk < L xm + Tk + dtk := add_lt_add_of_lt_of_le hz_lt (le_refl dtk)
            have h1 : L xm + Tk + dtk = 1 := by rw [add_assoc, hTk1_alt, add_sub_cancel]
            rw [← add_assoc]; exact lt_of_lt_of_eq this h1
          exact absurd hlt1 (not_lt.mpr hge)
      · intro hor
        rcases hor with hzw | rfl
        · rw [← add_assoc]; exact le_trans hzw (le_add_of_nonneg_right (le_of_lt hdtk_pos))
        · rw [hTk1_alt, add_sub_cancel]
    have hcnt1 : countPred (fun x : Fin n => 1 ≤ L x + (Tk + dtk)) = k + 1 := by
      rw [show countPred (fun x : Fin n => 1 ≤ L x + (Tk + dtk)) =
          countPred (fun x : Fin n => 1 ≤ L x + Tk ∨ x = xm) from
          countPredAux_congr hwrap_iff n (Nat.le_refl n)]
      have hxm_not : ¬(1 ≤ L xm + Tk) := not_le.mpr hxm_unwrapped
      have hsplit : ∀ (j : Nat) (hj : j ≤ n),
          countPredAux (fun x : Fin n => 1 ≤ L x + Tk ∨ x = xm) j hj =
          countPredAux (fun x : Fin n => 1 ≤ L x + Tk) j hj + if xm.val < j then 1 else 0 := by
        intro j
        induction j with
        | zero => intro _; simp [countPredAux]
        | succ j ihj =>
          intro hj
          simp only [countPredAux, ihj (Nat.le_of_succ_le hj)]
          by_cases hmj : xm.val < j
          · have hne : (⟨j, hj⟩ : Fin n) ≠ xm := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have hmj1 : xm.val < j + 1 := by omega
            simp only [hne, or_false, hmj, hmj1, ite_true]; omega
          · by_cases hmeq : xm.val = j
            · have heq : (⟨j, hj⟩ : Fin n) = xm := Fin.ext (by dsimp only; omega)
              have hmj1 : xm.val < j + 1 := by omega
              rw [heq, if_pos (Or.inr rfl), if_neg hxm_not, if_neg hmj, if_pos hmj1]
            · have hne : (⟨j, hj⟩ : Fin n) ≠ xm := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
              have hmj1 : ¬(xm.val < j + 1) := by omega
              simp only [hne, or_false, hmj, hmj1, ite_false]; omega
      change countPredAux (fun x : Fin n => 1 ≤ L x + Tk ∨ x = xm) n (Nat.le_refl n) = k + 1
      rw [hsplit n (Nat.le_refl n), if_pos xm.isLt]
      change countPred (fun x : Fin n => 1 ≤ L x + Tk) + 1 = k + 1
      rw [hcnt]
    rw [hTk1_eq]
    exact ⟨hTk1_0, hTk1_1, hrange1, hcnt1⟩

private theorem jumpTime_n_after {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    let Tn := jumpTime P hn n L
    let Ln := (jumpMap P hn)^[n] L
    Tn ≤ 1 ∧
    1 - Tn < 1 - maxVal hn Ln ∧
    (∀ v : ℚ, (∃ x, Ln x + (1 - Tn) = v) ↔ (∃ x, L x = v)) := by
  dsimp only
  have ⟨_, hTn1, hrange, hcnt⟩ := jumpTime_unit_spec P hn hO hno1 n (Nat.le_refl n)
  set Tn := jumpTime P hn n L
  set Ln := (jumpMap P hn)^[n] L
  have hall_wrap : ∀ x : Fin n, 1 ≤ L x + Tn := by
    intro x
    by_contra hlt
    have hlt_n := countPredAux_lt_of_not_all (fun z : Fin n => 1 ≤ L z + Tn) hlt n (Nat.le_refl n) x.isLt
    change countPred (fun z : Fin n => 1 ≤ L z + Tn) < n at hlt_n
    omega
  have hrot_eq : ∀ x : Fin n, rotVal Tn (L x) = L x + Tn - 1 := by
    intro x; unfold rotVal; rw [if_neg (not_lt.mpr (hall_wrap x))]
  have hmax_lt : maxVal hn Ln < Tn := by
    rcases (hrange (maxVal hn Ln)).1 ⟨argMax hn Ln, rfl⟩ with ⟨xm, hxm⟩
    rw [hrot_eq xm] at hxm
    have hxm_lt1 : L xm < 1 := lt_of_le_of_ne (hO.1.1 xm).2 (fun h1 => hno1 ⟨hO, xm, h1⟩)
    rw [← hxm]
    have h1 : L xm + Tn < 1 + Tn := add_lt_add_of_lt_of_le hxm_lt1 (le_refl Tn)
    have h2 : L xm + Tn < Tn + 1 := by rw [add_comm Tn 1]; exact h1
    exact sub_lt_iff_lt_add.2 h2
  have hdt_gt : 1 - Tn < 1 - maxVal hn Ln := sub_lt_sub_left hmax_lt 1
  have hrange_final : ∀ v : ℚ, (∃ x, Ln x + (1 - Tn) = v) ↔ (∃ x, L x = v) := by
    intro v
    constructor
    · rintro ⟨x, hx⟩
      rcases (hrange (Ln x)).1 ⟨x, rfl⟩ with ⟨y, hy⟩
      rw [hrot_eq y] at hy
      refine ⟨y, ?_⟩
      have heq : L y + Tn - 1 + (1 - Tn) = L y := by
        rw [sub_add_sub_cancel, add_sub_cancel_right]
      rw [← hx, ← hy, heq]
    · rintro ⟨y, hy⟩
      rcases (hrange (L y + Tn - 1)).2 ⟨y, hrot_eq y⟩ with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [hx, ← hy, sub_add_sub_cancel, add_sub_cancel_right]
  exact ⟨hTn1, hdt_gt, hrange_final⟩

private theorem jumpTime_n_of_inO0 {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO0 : InO0 P L) (hno1 : ¬InO1 P L) :
    jumpTime P hn n L = 1 ∧ maxVal hn ((jumpMap P hn)^[n] L) = maxVal hn L := by
  have ⟨_, hTn1, hrange, hcnt⟩ := jumpTime_unit_spec P hn hO0.1 hno1 n (Nat.le_refl n)
  have hall_wrap : ∀ x : Fin n, 1 ≤ L x + jumpTime P hn n L := by
    intro x
    by_contra hlt
    have hlt_n := countPredAux_lt_of_not_all (fun z : Fin n => 1 ≤ L z + jumpTime P hn n L) hlt n (Nat.le_refl n) x.isLt
    change countPred (fun z : Fin n => 1 ≤ L z + jumpTime P hn n L) < n at hlt_n
    omega
  rcases hO0.2 with ⟨x0, hx0⟩
  have h1le : 1 ≤ jumpTime P hn n L := by
    have h := hall_wrap x0
    rw [hx0, zero_add] at h
    exact h
  have hTn_eq : jumpTime P hn n L = 1 := le_antisymm hTn1 h1le
  have hrange_eq : ∀ v : ℚ, (∃ x, (jumpMap P hn)^[n] L x = v) ↔ (∃ x, L x = v) := by
    intro v
    rw [hrange v, hTn_eq]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, by rw [rotVal_one (hO0.1.1.1 x).1] at hx; exact hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x, by rw [rotVal_one (hO0.1.1.1 x).1, hx]⟩
  have hmax_eq : maxVal hn ((jumpMap P hn)^[n] L) = maxVal hn L := by
    rcases (hrange_eq (maxVal hn ((jumpMap P hn)^[n] L))).1 ⟨argMax hn _, rfl⟩ with ⟨y1, hy1⟩
    rcases (hrange_eq (maxVal hn L)).2 ⟨argMax hn L, rfl⟩ with ⟨y2, hy2⟩
    have hle1 : maxVal hn ((jumpMap P hn)^[n] L) ≤ maxVal hn L := by
      rw [← hy1]; exact argMax_ge hn L y1
    have hle2 : maxVal hn L ≤ maxVal hn ((jumpMap P hn)^[n] L) := by
      rw [← hy2]; exact argMax_ge hn _ y2
    exact le_antisymm hle1 hle2
  exact ⟨hTn_eq, hmax_eq⟩

private theorem jumpTime_mul_n_gt {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    ∀ m : Nat,
      (m : ℚ) + 1 < jumpTime P hn ((m + 1) * n) L + (1 - maxVal hn ((jumpMap P hn)^[(m + 1) * n] L))
  | 0 => by
    simp only [Nat.one_mul, Nat.cast_zero, zero_add]
    have ⟨_, hdt_gt, _⟩ := jumpTime_n_after P hn hO hno1
    exact lt_add_of_sub_left_lt hdt_gt
  | m + 1 => by
    have ih := jumpTime_mul_n_gt P hn hO hno1 m
    have hmul : (m + 1 + 1) * n = (m + 1) * n + n := Nat.succ_mul (m + 1) n
    have hpos : 0 < (m + 1) * n := Nat.mul_pos (Nat.succ_pos m) hn
    have hO0m : InO0 P ((jumpMap P hn)^[(m + 1) * n] L) := jumpIter_inO0 P hn _ L hpos hO hno1
    have hno1m : ¬InO1 P ((jumpMap P hn)^[(m + 1) * n] L) := (jumpIter_valid P hn _ L hO hno1).2
    have ⟨hT1, hmax_eq⟩ := jumpTime_n_of_inO0 P hn hO0m hno1m
    rw [hmul, jumpTime_add, hT1]
    rw [Function.iterate_add_apply]
    have hcomm : (jumpMap P hn)^[(m + 1) * n] ((jumpMap P hn)^[n] L) =
        (jumpMap P hn)^[n] ((jumpMap P hn)^[(m + 1) * n] L) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
    rw [hcomm, hmax_eq]
    have hcast : ((m + 1 : Nat) : ℚ) + 1 = ((m : ℚ) + 1) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have hrearr : jumpTime P hn ((m + 1) * n) L + 1 + (1 - maxVal hn ((jumpMap P hn)^[(m + 1) * n] L)) =
        (jumpTime P hn ((m + 1) * n) L + (1 - maxVal hn ((jumpMap P hn)^[(m + 1) * n] L))) + 1 := by
      rw [add_assoc, add_comm 1 (1 - _), ← add_assoc]
    rw [hrearr]
    exact add_lt_add_of_lt_of_le ih (le_refl 1)

private theorem contFlow_fuel_bound {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) {t : ℚ} (ht0 : 0 ≤ t) :
    t < jumpTime P hn ((t.floor.toNat + 1) * n) L +
      (1 - maxVal hn ((jumpMap P hn)^[(t.floor.toNat + 1) * n] L)) := by
  have hfl0 : (0 : ℤ) ≤ t.floor := Int.floor_nonneg.2 ht0
  have hcast : ((t.floor.toNat : Nat) : ℚ) = (t.floor : ℚ) := by
    have h1 : ((t.floor.toNat : Nat) : ℤ) = t.floor := Int.toNat_of_nonneg hfl0
    rw [← Int.cast_natCast, h1]
  have hlt1 : t < ((t.floor.toNat : Nat) : ℚ) + 1 := by
    rw [hcast]; exact Int.lt_floor_add_one t
  exact lt_trans hlt1 (jumpTime_mul_n_gt P hn hO hno1 t.floor.toNat)

private theorem contFlowSteps_ge_jumpTime' {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k extra : Nat) (L : Fin n → ℚ) (t : ℚ),
      InOStar P L → ¬InO1 P L → jumpTime P hn k L ≤ t →
      contFlowSteps P hn (k + extra) L t =
        contFlowSteps P hn extra ((jumpMap P hn)^[k] L) (t - jumpTime P hn k L)
  | 0, extra, L, t, _, _, _ => by simp [jumpTime]
  | k + 1, extra, L, t, hO, hno1, ht => by
    have hjs := jumpMap_spec P hn hO hno1
    have hT_nonneg : ∀ (m : Nat) (M : Fin n → ℚ), InOStar P M → ¬InO1 P M → 0 ≤ jumpTime P hn m M := by
      intro m
      induction m with
      | zero => intro _ _ _; exact le_refl 0
      | succ m ihm =>
        intro M hOM hno1M
        have hjsM := jumpMap_spec P hn hOM hno1M
        exact add_nonneg (le_of_lt hjsM.1) (ihm _ hjsM.2.2.2.1.1 hjsM.2.2.2.2.1)
    have hTk_nonneg := hT_nonneg k (jumpMap P hn L) hjs.2.2.2.1.1 hjs.2.2.2.2.1
    simp only [jumpTime] at ht
    have hdt_le : 1 - maxVal hn L ≤ t := le_trans (le_add_of_nonneg_right hTk_nonneg) ht
    have hadd_eq : k + 1 + extra = (k + extra) + 1 := by omega
    rw [hadd_eq]
    simp only [contFlowSteps, if_neg (not_lt.mpr hdt_le)]
    have hrem : jumpTime P hn k (jumpMap P hn L) ≤ t - (1 - maxVal hn L) :=
      le_sub_iff_add_le'.2 ht
    rw [contFlowSteps_ge_jumpTime' P hn k extra (jumpMap P hn L) (t - (1 - maxVal hn L))
      hjs.2.2.2.1.1 hjs.2.2.2.2.1 hrem]
    simp only [Function.iterate_succ_apply, jumpTime, sub_sub]

private theorem contFlowSteps_unit_eq {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) (extra : Nat) :
    contFlowSteps P hn (n + extra) L 1 =
      fun x => (jumpMap P hn)^[n] L x + (1 - jumpTime P hn n L) := by
  have ⟨hTn1, hdt_gt, _⟩ := jumpTime_n_after P hn hO hno1
  rw [contFlowSteps_ge_jumpTime' P hn n extra L 1 hO hno1 hTn1]
  cases extra with
  | zero => rfl
  | succ e => simp only [contFlowSteps, if_pos hdt_gt]

private theorem contFlowSteps_indep_of_lt {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k extra : Nat) (M : Fin n → ℚ) (s : ℚ),
      InOStar P M → ¬InO1 P M → 0 ≤ s →
      s < jumpTime P hn k M + (1 - maxVal hn ((jumpMap P hn)^[k] M)) →
      contFlowSteps P hn (k + extra) M s = contFlowSteps P hn k M s
  | 0, extra, M, s, _, _, _, hs => by
    simp only [jumpTime, zero_add, Function.iterate_zero_apply] at hs
    cases extra with
    | zero => rfl
    | succ e => simp only [contFlowSteps, if_pos hs]
  | k + 1, extra, M, s, hOM, hno1M, hs0, hs => by
    have hjsM := jumpMap_spec P hn hOM hno1M
    have hadd_eq : k + 1 + extra = (k + extra) + 1 := by omega
    rw [hadd_eq]
    simp only [contFlowSteps]
    by_cases hlt : s < 1 - maxVal hn M
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt]
      have hs' : 0 ≤ s - (1 - maxVal hn M) := sub_nonneg.2 (not_lt.mp hlt)
      have hs_lt' : s - (1 - maxVal hn M) <
          jumpTime P hn k (jumpMap P hn M) +
            (1 - maxVal hn ((jumpMap P hn)^[k] (jumpMap P hn M))) := by
        simp only [jumpTime, Function.iterate_succ_apply, add_assoc] at hs
        exact sub_lt_iff_lt_add'.2 hs
      exact contFlowSteps_indep_of_lt P hn k extra (jumpMap P hn M) (s - (1 - maxVal hn M))
        hjsM.2.2.2.1.1 hjsM.2.2.2.2.1 hs' hs_lt'

private theorem contFlowSteps_valid_of_lt {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k : Nat) (L : Fin n → ℚ) (t : ℚ),
      InOStar P L → ¬InO1 P L → 0 ≤ t →
      t < jumpTime P hn k L + (1 - maxVal hn ((jumpMap P hn)^[k] L)) →
      InOStar P (contFlowSteps P hn k L t) ∧ ¬InO1 P (contFlowSteps P hn k L t)
  | 0, L, t, hO, hno1, ht0, ht => by
    simp only [jumpTime, zero_add, Function.iterate_zero_apply] at ht
    simp only [contFlowSteps]
    have hO' : InOStar P (fun x => L x + t) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x
        refine ⟨add_nonneg (hO.1.1 x).1 ht0, ?_⟩
        have hxle : L x ≤ maxVal hn L := argMax_ge hn L x
        have hlt1 : L x + t < 1 := by
          have : L x + t < maxVal hn L + (1 - maxVal hn L) := add_lt_add_of_le_of_lt hxle ht
          simpa [add_sub_cancel] using this
        exact le_of_lt hlt1
      · intro x y hxy; exact add_le_add (hO.1.2 x y hxy) (le_refl t)
      · intro x y hxy heq; exact hO.2 x y hxy (add_right_cancel heq)
    refine ⟨hO', ?_⟩
    intro ⟨_, x, hx⟩
    have hxle : L x ≤ maxVal hn L := argMax_ge hn L x
    have hlt1 : L x + t < 1 := by
      have : L x + t < maxVal hn L + (1 - maxVal hn L) := add_lt_add_of_le_of_lt hxle ht
      simpa [add_sub_cancel] using this
    exact ne_of_lt hlt1 hx
  | k + 1, L, t, hO, hno1, ht0, ht => by
    simp only [contFlowSteps]
    by_cases hlt : t < 1 - maxVal hn L
    · rw [if_pos hlt]
      exact contFlowSteps_valid_of_lt P hn 0 L t hO hno1 ht0 (by simpa [jumpTime] using hlt)
    · rw [if_neg hlt]
      have hjs := jumpMap_spec P hn hO hno1
      have hs0 : 0 ≤ t - (1 - maxVal hn L) := sub_nonneg.2 (not_lt.mp hlt)
      have hs_lt : t - (1 - maxVal hn L) <
          jumpTime P hn k (jumpMap P hn L) +
            (1 - maxVal hn ((jumpMap P hn)^[k] (jumpMap P hn L))) := by
        simp only [jumpTime, Function.iterate_succ_apply, add_assoc] at ht
        exact sub_lt_iff_lt_add'.2 ht
      exact contFlowSteps_valid_of_lt P hn k (jumpMap P hn L) (t - (1 - maxVal hn L))
        hjs.2.2.2.1.1 hjs.2.2.2.2.1 hs0 hs_lt

private theorem jumpMap_shift_eq {n : Nat} (P : FinPoset n) (hn : 0 < n) (L : Fin n → ℚ) (s : ℚ) :
    maxVal hn (fun x => L x + s) = maxVal hn L + s ∧
    1 - maxVal hn (fun x => L x + s) = (1 - maxVal hn L) - s ∧
    jumpMap P hn (fun x => L x + s) = jumpMap P hn L := by
  have hmax_shift : maxVal hn (fun x => L x + s) = maxVal hn L + s := by
    unfold maxVal
    rw [argMax_congr_lt hn (fun a b => add_lt_add_iff_right s)]
  have hdt_shift : 1 - maxVal hn (fun x => L x + s) = (1 - maxVal hn L) - s := by
    rw [hmax_shift, sub_add_eq_sub_sub]
  have hJ_shift : jumpMap P hn (fun x => L x + s) = jumpMap P hn L := by
    unfold jumpMap
    dsimp only
    rw [hdt_shift]
    have hfun : (fun x => (L x + s) + ((1 - maxVal hn L) - s)) = (fun x => L x + (1 - maxVal hn L)) := by
      funext x; rw [add_assoc, add_sub_cancel]
    rw [hfun]
  exact ⟨hmax_shift, hdt_shift, hJ_shift⟩

private theorem contFlowSteps_shift_zero {n : Nat} (P : FinPoset n) (hn : 0 < n)
    (k2 : Nat) (L : Fin n → ℚ) (s t : ℚ) :
    contFlowSteps P hn k2 L (s + t) = contFlowSteps P hn k2 (fun x => L x + s) t := by
  have ⟨_, hdt_shift, hJ_shift⟩ := jumpMap_shift_eq P hn L s
  cases k2 with
  | zero => funext x; simp only [contFlowSteps, add_assoc]
  | succ k2' =>
    simp only [contFlowSteps, hdt_shift]
    by_cases hlt : s + t < 1 - maxVal hn L
    · have hlt' : t < 1 - maxVal hn L - s := lt_sub_iff_add_lt'.2 hlt
      rw [if_pos hlt, if_pos hlt']; funext x; rw [add_assoc]
    · have hlt' : ¬(t < 1 - maxVal hn L - s) := fun h => hlt (lt_sub_iff_add_lt'.1 h)
      rw [if_neg hlt, if_neg hlt', hJ_shift]
      have hrem : t - (1 - maxVal hn L - s) = s + t - (1 - maxVal hn L) := by
        rw [sub_sub_eq_add_sub, add_comm t s]
      rw [hrem]

private theorem jumpTime_shift_bound {n : Nat} (P : FinPoset n) (hn : 0 < n)
    (k2 : Nat) (L : Fin n → ℚ) (s : ℚ) :
    jumpTime P hn k2 (fun x => L x + s) +
      (1 - maxVal hn ((jumpMap P hn)^[k2] (fun x => L x + s))) =
    jumpTime P hn k2 L + (1 - maxVal hn ((jumpMap P hn)^[k2] L)) - s := by
  have ⟨_, hdt_shift, hJ_shift⟩ := jumpMap_shift_eq P hn L s
  cases k2 with
  | zero =>
    simp only [jumpTime, zero_add, Function.iterate_zero_apply, hdt_shift]
  | succ k2' =>
    simp only [jumpTime, Function.iterate_succ_apply, hdt_shift, hJ_shift]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub]

private theorem contFlowSteps_semigroup_gen {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k1 k2 : Nat) (L : Fin n → ℚ) (s t : ℚ),
      InOStar P L → ¬InO1 P L → 0 ≤ s → 0 ≤ t →
      s < jumpTime P hn k1 L + (1 - maxVal hn ((jumpMap P hn)^[k1] L)) →
      t < jumpTime P hn k2 (contFlowSteps P hn k1 L s) +
        (1 - maxVal hn ((jumpMap P hn)^[k2] (contFlowSteps P hn k1 L s))) →
      contFlowSteps P hn (k1 + k2) L (s + t) =
        contFlowSteps P hn k2 (contFlowSteps P hn k1 L s) t
  | 0, k2, L, s, t, _, _, _, _, _, _ => by
    simp only [Nat.zero_add, contFlowSteps]
    exact contFlowSteps_shift_zero P hn k2 L s t
  | k1 + 1, k2, L, s, t, hO, hno1, hs0, ht0, hs, ht => by
    by_cases hlt : s < 1 - maxVal hn L
    · have hlhs : contFlowSteps P hn (k1 + 1) L s = fun x => L x + s := by
        simp only [contFlowSteps, if_pos hlt]
      rw [hlhs] at ht ⊢
      rw [jumpTime_shift_bound P hn k2 L s] at ht
      have hst_lt : s + t < jumpTime P hn k2 L + (1 - maxVal hn ((jumpMap P hn)^[k2] L)) :=
        lt_sub_iff_add_lt'.1 ht
      rw [Nat.add_comm (k1 + 1) k2]
      rw [contFlowSteps_indep_of_lt P hn k2 (k1 + 1) L (s + t) hO hno1 (add_nonneg hs0 ht0) hst_lt]
      exact contFlowSteps_shift_zero P hn k2 L s t
    · have hadd_eq : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
      rw [hadd_eq]
      simp only [contFlowSteps, if_neg hlt] at ht ⊢
      have hlt_st : ¬(s + t < 1 - maxVal hn L) := by
        intro h; exact hlt (lt_of_le_of_lt (le_add_of_nonneg_right ht0) h)
      rw [if_neg hlt_st]
      have hjs := jumpMap_spec P hn hO hno1
      have hs0' : 0 ≤ s - (1 - maxVal hn L) := sub_nonneg.2 (not_lt.mp hlt)
      have hs' : s - (1 - maxVal hn L) <
          jumpTime P hn k1 (jumpMap P hn L) +
            (1 - maxVal hn ((jumpMap P hn)^[k1] (jumpMap P hn L))) := by
        simp only [jumpTime, Function.iterate_succ_apply, add_assoc] at hs
        exact sub_lt_iff_lt_add'.2 hs
      have hsub : s + t - (1 - maxVal hn L) = (s - (1 - maxVal hn L)) + t := by
        rw [sub_add_eq_add_sub, add_comm s t, add_sub_assoc, add_comm t]
      rw [hsub]
      exact contFlowSteps_semigroup_gen P hn k1 k2 (jumpMap P hn L) (s - (1 - maxVal hn L)) t
        hjs.2.2.2.1.1 hjs.2.2.2.2.1 hs0' ht0 hs' ht

private theorem contFlow_eq_of_lt {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) {t : ℚ} (ht0 : 0 ≤ t) {k : Nat}
    (hk : t < jumpTime P hn k L + (1 - maxVal hn ((jumpMap P hn)^[k] L))) :
    contFlow P hn L t = contFlowSteps P hn k L t := by
  unfold contFlow
  set k0 := (t.floor.toNat + 1) * n
  have hk0 : t < jumpTime P hn k0 L + (1 - maxVal hn ((jumpMap P hn)^[k0] L)) :=
    contFlow_fuel_bound P hn hO hno1 ht0
  by_cases hle : k ≤ k0
  · have hsum : k0 = k + (k0 - k) := (Nat.add_sub_of_le hle).symm
    rw [hsum]
    exact contFlowSteps_indep_of_lt P hn k (k0 - k) L t hO hno1 ht0 hk
  · have hle' : k0 ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hle)
    have hsum : k = k0 + (k - k0) := (Nat.add_sub_of_le hle').symm
    rw [hsum]
    exact (contFlowSteps_indep_of_lt P hn k0 (k - k0) L t hO hno1 ht0 hk0).symm

private theorem contFlow_one_eq {n : Nat} (P : FinPoset n) (hn : 0 < n) {L : Fin n → ℚ}
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    contFlow P hn L 1 = fun x => (jumpMap P hn)^[n] L x + (1 - jumpTime P hn n L) := by
  have ⟨_, hdt_gt, _⟩ := jumpTime_n_after P hn hO hno1
  have hk : (1 : ℚ) < jumpTime P hn n L + (1 - maxVal hn ((jumpMap P hn)^[n] L)) :=
    lt_add_of_sub_left_lt hdt_gt
  rw [contFlow_eq_of_lt P hn hO hno1 zero_le_one hk]
  simpa using contFlowSteps_unit_eq P hn hO hno1 0

private theorem inducedLinExt_shift {n : Nat} (L : Fin n → ℚ) (c : ℚ) :
    inducedLinExt (fun x => L x + c) = inducedLinExt L := by
  funext x
  unfold inducedLinExt
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      countLtAux (fun z => L z + c) x k hk = countLtAux L x k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [countLtAux, ih (Nat.le_of_succ_le hk), add_lt_add_iff_right]
  exact haux n (Nat.le_refl n)

private theorem inducedLinExt_jumpIter {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k : Nat) (L : Fin n → ℚ), InOStar P L → ¬InO1 P L →
      inducedLinExt ((jumpMap P hn)^[k] L) = (discretePromotion P hn)^[k] (inducedLinExt L)
  | 0, _, _, _ => rfl
  | k + 1, L, hO, hno1 => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hjs := jumpMap_spec P hn hO hno1
    rw [inducedLinExt_jumpIter P hn k (jumpMap P hn L) hjs.2.2.2.1.1 hjs.2.2.2.2.1]
    rw [inducedLinExt_jumpMap P hn hO hno1]

private theorem part2_flow (n : Nat) (hn : 0 < n) (P : FinPoset n) (L : Fin n → ℚ)
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    (∀ t : ℚ, 0 ≤ t → InOStar P (contFlow P hn L t) ∧ ¬InO1 P (contFlow P hn L t)) ∧
    contFlow P hn L 0 = L ∧
    (∀ s t : ℚ, 0 ≤ s → 0 ≤ t →
      contFlow P hn L (s + t) = contFlow P hn (contFlow P hn L s) t) ∧
    (∀ v : ℚ, (∃ x, contFlow P hn L 1 x = v) ↔ (∃ x, L x = v)) ∧
    inducedLinExt (jumpMap P hn L) = discretePromotion P hn (inducedLinExt L) ∧
    inducedLinExt (contFlow P hn L 1) = (discretePromotion P hn)^[n] (inducedLinExt L) := by
  have hvalid : ∀ t : ℚ, 0 ≤ t → InOStar P (contFlow P hn L t) ∧ ¬InO1 P (contFlow P hn L t) := by
    intro t ht0
    unfold contFlow
    exact contFlowSteps_valid_of_lt P hn _ L t hO hno1 ht0 (contFlow_fuel_bound P hn hO hno1 ht0)
  have hzero : contFlow P hn L 0 = L := by
    have hdt_pos : (0 : ℚ) < 1 - maxVal hn L := (jumpMap_spec P hn hO hno1).1
    have h0 : (0 : ℚ) < jumpTime P hn 0 L + (1 - maxVal hn ((jumpMap P hn)^[0] L)) := by
      simpa [jumpTime] using hdt_pos
    rw [contFlow_eq_of_lt P hn hO hno1 (le_refl 0) h0]
    funext x; simp [contFlowSteps]
  have hsemi : ∀ s t : ℚ, 0 ≤ s → 0 ≤ t →
      contFlow P hn L (s + t) = contFlow P hn (contFlow P hn L s) t := by
    intro s t hs0 ht0
    set k1 := (s.floor.toNat + 1) * n
    set k2 := (t.floor.toNat + 1) * n
    have hk1 := contFlow_fuel_bound P hn hO hno1 hs0
    have ⟨hOs, hno1s⟩ := hvalid s hs0
    have hk2 := contFlow_fuel_bound P hn hOs hno1s ht0
    have hkst : ((s + t).floor.toNat + 1) * n ≤ k1 + k2 := by
      have hfl_le : (s + t).floor ≤ s.floor + t.floor + 1 := by
        have hlt : s + t < (s.floor : ℚ) + (t.floor : ℚ) + 2 := by
          have h1 := Int.lt_floor_add_one s
          have h2 := Int.lt_floor_add_one t
          have h3 := add_lt_add h1 h2
          have heq : (s.floor : ℚ) + 1 + ((t.floor : ℚ) + 1) = (s.floor : ℚ) + (t.floor : ℚ) + 2 := by
            rw [add_assoc, ← add_assoc (1 : ℚ), add_comm (1 : ℚ) (t.floor : ℚ), add_assoc, add_assoc]
            norm_num
          rw [← heq]; exact h3
        have hlt' : s + t < ((s.floor + t.floor + 1 + 1 : ℤ) : ℚ) := by
          push_cast; rw [add_assoc]; norm_num; exact hlt
        have hlt_int : (s + t).floor < s.floor + t.floor + 1 + 1 := Int.floor_lt.2 hlt'
        omega
      have hsfl : (0 : ℤ) ≤ s.floor := Int.floor_nonneg.2 hs0
      have htfl : (0 : ℤ) ≤ t.floor := Int.floor_nonneg.2 ht0
      have hnat : (s + t).floor.toNat + 1 ≤ (s.floor.toNat + 1) + (t.floor.toNat + 1) := by omega
      calc ((s + t).floor.toNat + 1) * n
          ≤ ((s.floor.toNat + 1) + (t.floor.toNat + 1)) * n := Nat.mul_le_mul_right n hnat
        _ = k1 + k2 := Nat.add_mul _ _ n
    have hlhs : contFlow P hn L (s + t) = contFlowSteps P hn (k1 + k2) L (s + t) := by
      unfold contFlow
      have hsum : k1 + k2 = ((s + t).floor.toNat + 1) * n + (k1 + k2 - ((s + t).floor.toNat + 1) * n) :=
        (Nat.add_sub_of_le hkst).symm
      rw [hsum]
      exact (contFlowSteps_indep_of_lt P hn _ _ L (s + t) hO hno1 (add_nonneg hs0 ht0)
        (contFlow_fuel_bound P hn hO hno1 (add_nonneg hs0 ht0))).symm
    rw [hlhs]
    exact contFlowSteps_semigroup_gen P hn k1 k2 L s t hO hno1 hs0 ht0 hk1 hk2
  have hrange1 : ∀ v : ℚ, (∃ x, contFlow P hn L 1 x = v) ↔ (∃ x, L x = v) := by
    rw [contFlow_one_eq P hn hO hno1]
    exact (jumpTime_n_after P hn hO hno1).2.2
  have hdisc1 := inducedLinExt_jumpMap P hn hO hno1
  have hdisc_n : inducedLinExt (contFlow P hn L 1) = (discretePromotion P hn)^[n] (inducedLinExt L) := by
    rw [contFlow_one_eq P hn hO hno1, inducedLinExt_shift]
    exact inducedLinExt_jumpIter P hn n L hO hno1
  exact ⟨hvalid, hzero, hsemi, hrange1, hdisc1, hdisc_n⟩


/-! ### Section 6: Universal Continuous-Time Homomesy (Part 3) -/

private theorem finSumRat_congr {n : Nat} {f g : Fin n → ℚ} (h : ∀ x, f x = g x) :
    finSumRat f = finSumRat g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumRat]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSumRat_add {n : Nat} (f g : Fin n → ℚ) :
    finSumRat (fun x => f x + g x) = finSumRat f + finSumRat g := by
  induction n with
  | zero => simp [finSumRat]
  | succ k ih =>
    simp only [finSumRat, ih]
    rw [add_assoc, ← add_assoc (finSumRat (fun i : Fin k => g i.castSucc)),
      add_comm (finSumRat (fun i : Fin k => g i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩),
      add_assoc, add_assoc]

private theorem finSumRat_const {n : Nat} (c : ℚ) :
    finSumRat (fun _ : Fin n => c) = (n : ℚ) * c := by
  induction n with
  | zero => simp [finSumRat]
  | succ k ih =>
    simp only [finSumRat, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem finSumRat_update {n : Nat} (f : Fin n → ℚ) (a : Fin n) (v : ℚ) :
    finSumRat (fun x => if x = a then v else f x) + f a = finSumRat f + v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [finSumRat]
    by_cases ha : a = ⟨k, Nat.lt_succ_self k⟩
    · subst ha
      have hne : ∀ i : Fin k, i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := by
        intro i h; have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; have := i.isLt; omega
      have hleft : finSumRat (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then v else f i.castSucc) =
          finSumRat (fun i : Fin k => f i.castSucc) :=
        finSumRat_congr (fun i => if_neg (hne i))
      rw [hleft, if_pos rfl, add_assoc, add_comm v (f ⟨k, Nat.lt_succ_self k⟩), ← add_assoc]
    · have hlt : a.val < k := by have := a.isLt; have : a.val ≠ k := fun h => ha (Fin.ext h); omega
      let a' : Fin k := ⟨a.val, hlt⟩
      have ha_eq : a = a'.castSucc := Fin.ext rfl
      have hiff : ∀ i : Fin k, (i.castSucc = a) ↔ (i = a') := by
        intro i; constructor
        · intro h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
        · intro h; subst h; exact ha_eq.symm
      have hleft : finSumRat (fun i : Fin k => if i.castSucc = a then v else f i.castSucc) =
          finSumRat (fun i : Fin k => if i = a' then v else f i.castSucc) :=
        finSumRat_congr (fun i => by simp only [hiff i])
      rw [hleft, if_neg (Ne.symm ha)]
      have hih := ih (fun i : Fin k => f i.castSucc) a'
      rw [ha_eq]
      have hlhs : finSumRat (fun i : Fin k => if i = a' then v else f i.castSucc) +
            f ⟨k, Nat.lt_succ_self k⟩ + f a'.castSucc =
          (finSumRat (fun i : Fin k => if i = a' then v else f i.castSucc) + f a'.castSucc) +
            f ⟨k, Nat.lt_succ_self k⟩ := by
        rw [add_assoc, add_comm (f ⟨k, Nat.lt_succ_self k⟩) (f a'.castSucc), ← add_assoc]
      rw [hlhs, hih, add_assoc, add_comm v (f ⟨k, Nat.lt_succ_self k⟩), ← add_assoc]

private theorem applySlide_map {n : Nat} (h : ℚ → ℚ) (L : Fin n → ℚ) (endVal : ℚ) :
    ∀ (c : List (Fin n)) (x : Fin n),
      applySlide (fun z => h (L z)) (h endVal) c x = h (applySlide L endVal c x)
  | [], _ => rfl
  | [a], x => by
    simp only [applySlide]
    split <;> rfl
  | a :: b :: rest, x => by
    simp only [applySlide]
    split
    · rfl
    · exact applySlide_map h L endVal (b :: rest) x

private theorem finSumRat_applySlide {n : Nat} (L : Fin n → ℚ) (endVal : ℚ) :
    ∀ (c : List (Fin n)) (hc : c ≠ []), c.Nodup →
      finSumRat (applySlide L endVal c) + L (c.head hc) = finSumRat L + endVal
  | [], hc, _ => absurd rfl hc
  | [a], _, _ => by
    simp only [List.head_cons, applySlide]
    exact finSumRat_update L a endVal
  | a :: b :: rest, _, hnd => by
    have ha_nmem : a ∉ b :: rest := (List.nodup_cons.1 hnd).1
    have hnd' : (b :: rest).Nodup := (List.nodup_cons.1 hnd).2
    have hstep : applySlide L endVal (a :: b :: rest) =
        fun x => if x = a then L b else applySlide L endVal (b :: rest) x := by
      funext x; rfl
    rw [hstep, List.head_cons]
    have ha_val : applySlide L endVal (b :: rest) a = L a :=
      applySlide_not_mem L endVal (b :: rest) a ha_nmem
    rw [← ha_val, finSumRat_update (applySlide L endVal (b :: rest)) a (L b)]
    exact finSumRat_applySlide L endVal (b :: rest) (List.cons_ne_nil b rest) hnd'

private def pieceInt (v t : ℚ) : ℚ :=
  if v + t < 1 then t * (v + t / 2)
  else (1 - v) * (v + (1 - v) / 2) + (t - (1 - v)) * ((t - (1 - v)) / 2)

private theorem pieceInt_one {v : ℚ} (hv0 : 0 ≤ v) : pieceInt v 1 = 1 / 2 := by
  unfold pieceInt
  have hge : ¬(v + 1 < 1) := not_lt.mpr (le_add_of_nonneg_left hv0)
  rw [if_neg hge]
  have h1 : (1 : ℚ) - (1 - v) = v := sub_sub_cancel 1 v
  rw [h1]
  have h2 : v + (1 - v) / 2 = (1 + v) / 2 := by
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    apply mul_right_cancel₀ h2ne
    rw [add_mul, div_mul_cancel₀ _ h2ne, div_mul_cancel₀ _ h2ne]
    have hv2 : v * 2 = v + v := by rw [show (2 : ℚ) = 1 + 1 from by norm_num, mul_add, mul_one]
    rw [hv2, add_sub_assoc', add_comm (v + v) 1, add_sub_assoc, add_sub_cancel_right]
  rw [h2]
  have h3 : (1 - v) * ((1 + v) / 2) + v * (v / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    have hnum : (1 - v) * (1 + v) + v * v = 1 := by
      rw [sub_mul, one_mul, mul_add, mul_one, sub_add_eq_sub_sub, add_sub_cancel_right, sub_add_cancel]
    rw [hnum]
  exact h3

private theorem quad_split_id (v dt u : ℚ) :
    dt * (v + dt / 2) + (u - dt) * (v + dt + (u - dt) / 2) = u * (v + u / 2) := by
  have h1 : v + dt + (u - dt) / 2 = v + (u + dt) / 2 := by
    rw [add_assoc]
    congr 1
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    apply mul_right_cancel₀ h2ne
    rw [add_mul, div_mul_cancel₀ _ h2ne, div_mul_cancel₀ _ h2ne]
    have hd2 : dt * 2 = dt + dt := by rw [show (2 : ℚ) = 1 + 1 from by norm_num, mul_add, mul_one]
    rw [hd2, add_sub_assoc', add_comm (dt + dt) u, add_sub_assoc, add_sub_cancel_right]
  rw [h1, mul_add, mul_add, mul_add]
  have hlin : dt * v + dt * (dt / 2) + ((u - dt) * v + (u - dt) * ((u + dt) / 2)) =
      (dt * v + (u - dt) * v) + (dt * (dt / 2) + (u - dt) * ((u + dt) / 2)) := by
    rw [add_assoc, ← add_assoc (dt * (dt / 2)), add_comm (dt * (dt / 2)) ((u - dt) * v),
      add_assoc, ← add_assoc (dt * v)]
  rw [hlin]
  have hpart1 : dt * v + (u - dt) * v = u * v := by
    rw [← add_mul, add_sub_cancel]
  have hpart2 : dt * (dt / 2) + (u - dt) * ((u + dt) / 2) = u * (u / 2) := by
    rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div]
    congr 1
    rw [sub_mul, mul_add, mul_add]
    have hcomm : dt * u = u * dt := mul_comm dt u
    rw [hcomm, sub_add_eq_sub_sub, add_sub_cancel_right, add_comm (dt * dt), sub_add_cancel]
  rw [hpart1, hpart2]

private theorem pieceInt_step_lt (v dt t : ℚ) :
    pieceInt v t = dt * (v + dt / 2) + pieceInt (v + dt) (t - dt) := by
  unfold pieceInt
  have hsum : v + dt + (t - dt) = v + t := by rw [add_assoc, add_sub_cancel]
  rw [hsum]
  by_cases hlt : v + t < 1
  · rw [if_pos hlt, if_pos hlt]
    exact (quad_split_id v dt t).symm
  · rw [if_neg hlt, if_neg hlt]
    have hsub1 : 1 - (v + dt) = (1 - v) - dt := sub_add_eq_sub_sub 1 v dt
    have hsub2 : t - dt - (1 - (v + dt)) = t - (1 - v) := by
      rw [hsub1, sub_sub_sub_cancel_right]
    rw [hsub2, hsub1, ← add_assoc]
    congr 1
    exact (quad_split_id v dt (1 - v)).symm

private theorem pieceInt_step_eq {v dt t : ℚ} (hdt : v + dt = 1) (hdt_pos : 0 < dt)
    (ht : dt ≤ t) (ht1 : t ≤ 1) :
    pieceInt v t = dt * (v + dt / 2) + pieceInt 0 (t - dt) := by
  unfold pieceInt
  have hdt_eq : dt = 1 - v := eq_sub_of_add_eq' hdt
  have hge : ¬(v + t < 1) := by
    rw [not_lt, ← hdt]
    exact add_le_add (le_refl v) ht
  have hlt0 : 0 + (t - dt) < 1 := by
    rw [zero_add]
    exact lt_of_lt_of_le (sub_lt_self t hdt_pos) ht1
  rw [if_neg hge, if_pos hlt0, hdt_eq, zero_add]

private theorem finSumRat_contFlowIntegralSteps {n : Nat} (P : FinPoset n) (hn : 0 < n) :
    ∀ (k : Nat) (L : Fin n → ℚ) (t : ℚ),
      InOStar P L → ¬InO1 P L → 0 ≤ t → t ≤ 1 →
      t < jumpTime P hn k L + (1 - maxVal hn ((jumpMap P hn)^[k] L)) →
      finSumRat (contFlowIntegralSteps P hn k L t) = finSumRat (fun x => pieceInt (L x) t)
  | 0, L, t, hO, _, _, _, ht => by
    simp only [jumpTime, zero_add, Function.iterate_zero_apply] at ht
    simp only [contFlowIntegralSteps]
    refine finSumRat_congr (fun x => ?_)
    unfold pieceInt
    have hlt1 : L x + t < 1 := by
      have : L x + t < maxVal hn L + (1 - maxVal hn L) := add_lt_add_of_le_of_lt (argMax_ge hn L x) ht
      simpa [add_sub_cancel] using this
    rw [if_pos hlt1]
  | k + 1, L, t, hO, hno1, ht0, ht1, ht => by
    simp only [contFlowIntegralSteps]
    by_cases hlt : t < 1 - maxVal hn L
    · rw [if_pos hlt]
      refine finSumRat_congr (fun x => ?_)
      unfold pieceInt
      have hlt1 : L x + t < 1 := by
        have : L x + t < maxVal hn L + (1 - maxVal hn L) := add_lt_add_of_le_of_lt (argMax_ge hn L x) hlt
        simpa [add_sub_cancel] using this
      rw [if_pos hlt1]
    · rw [if_neg hlt]
      set dt := 1 - maxVal hn L
      have hjs := jumpMap_spec P hn hO hno1
      have hdt_pos : 0 < dt := hjs.1
      have hdt_le : dt ≤ t := not_lt.mp hlt
      have ht'_0 : 0 ≤ t - dt := sub_nonneg.2 hdt_le
      have ht'_1 : t - dt ≤ 1 := le_trans (sub_le_self t (le_of_lt hdt_pos)) ht1
      have ht'_lt : t - dt < jumpTime P hn k (jumpMap P hn L) +
          (1 - maxVal hn ((jumpMap P hn)^[k] (jumpMap P hn L))) := by
        simp only [jumpTime, Function.iterate_succ_apply, add_assoc] at ht
        exact sub_lt_iff_lt_add'.2 ht
      have hih := finSumRat_contFlowIntegralSteps P hn k (jumpMap P hn L) (t - dt)
        hjs.2.2.2.1.1 hjs.2.2.2.2.1 ht'_0 ht'_1 ht'_lt
      rw [finSumRat_add, hih]
      set Lshift : Fin n → ℚ := fun x => L x + dt
      set c := slideDownChain P hn Lshift
      have hspec := slideDownChainAux_spec P Lshift n (argMax hn Lshift) (countBelow_lt_n P _)
      have hc_ne : c ≠ [] := by
        intro h
        have := hspec.1
        rw [show slideDownChainAux P Lshift n (argMax hn Lshift) = c from rfl, h] at this
        cases this
      have hnd : c.Nodup := nodup_of_isStrictDown P (isStrictDown_of_maxBelowChain P Lshift hspec.2)
      have hhead : c.head hc_ne = argMax hn Lshift := by
        have h1' : some (c.head hc_ne) = some (argMax hn Lshift) := by
          rw [← List.head?_eq_some_head hc_ne]; exact hspec.1
        exact Option.some.inj h1'
      have hhead_L : argMax hn Lshift = argMax hn L :=
        argMax_congr_lt hn (fun a b => add_lt_add_iff_right dt)
      have hhead_val : Lshift (c.head hc_ne) = 1 := by
        rw [hhead, hhead_L]; simp [Lshift, dt, maxVal]
      have hmap : (fun x => pieceInt (jumpMap P hn L x) (t - dt)) =
          applySlide (fun x => pieceInt (Lshift x) (t - dt)) (pieceInt 0 (t - dt)) c := by
        funext x
        exact (applySlide_map (fun v => pieceInt v (t - dt)) Lshift 0 c x).symm
      have hsum_slide :
          finSumRat (fun x => pieceInt (jumpMap P hn L x) (t - dt)) =
          finSumRat (fun x => if x = c.head hc_ne then pieceInt 0 (t - dt) else pieceInt (Lshift x) (t - dt)) := by
        have h1 := finSumRat_applySlide (fun x => pieceInt (Lshift x) (t - dt)) (pieceInt 0 (t - dt)) c hc_ne hnd
        have h2 := finSumRat_update (fun x => pieceInt (Lshift x) (t - dt)) (c.head hc_ne) (pieceInt 0 (t - dt))
        rw [← hmap] at h1
        exact add_right_cancel (h1.trans h2.symm)
      rw [hsum_slide, ← finSumRat_add]
      refine finSumRat_congr (fun x => ?_)
      by_cases hx : x = c.head hc_ne
      · rw [if_pos hx]
        have hxeq : L x + dt = 1 := by rw [hx]; exact hhead_val
        exact (pieceInt_step_eq hxeq hdt_pos hdt_le ht1).symm
      · rw [if_neg hx]
        exact (pieceInt_step_lt (L x) dt t).symm

private theorem part3_homomesy (n : Nat) (hn : 0 < n) (P : FinPoset n) (L : Fin n → ℚ)
    (hO : InOStar P L) (hno1 : ¬InO1 P L) :
    finSumRat (unitTimeAvg P hn L) = (n : ℚ) / 2 := by
  unfold unitTimeAvg
  have ⟨_, hdt_gt, _⟩ := jumpTime_n_after P hn hO hno1
  have hk : (1 : ℚ) < jumpTime P hn n L + (1 - maxVal hn ((jumpMap P hn)^[n] L)) :=
    lt_add_of_sub_left_lt hdt_gt
  rw [finSumRat_contFlowIntegralSteps P hn n L 1 hO hno1 zero_le_one (le_refl 1) hk]
  have hconst : finSumRat (fun x => pieceInt (L x) 1) = finSumRat (fun _ : Fin n => (1 / 2 : ℚ)) :=
    finSumRat_congr (fun x => pieceInt_one (hO.1.1 x).1)
  rw [hconst, finSumRat_const, mul_one_div]

/-! ### Section 7: Propp's `[2] × [2]` Example, Period-1 Return, Pairwise Homomesy, and Separation (Part 4) -/

private abbrev h4Pos : 0 < 4 := by decide

private theorem fin4_ext {f g : Fin 4 → ℚ}
    (h0 : f ⟨0, by decide⟩ = g ⟨0, by decide⟩)
    (h1 : f ⟨1, by decide⟩ = g ⟨1, by decide⟩)
    (h2 : f ⟨2, by decide⟩ = g ⟨2, by decide⟩)
    (h3 : f ⟨3, by decide⟩ = g ⟨3, by decide⟩) : f = g := by
  funext x
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private def mk4 (a b c d : ℚ) : Fin 4 → ℚ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private theorem argMax_mk4_3 {a b c d : ℚ} (ha : a < d) (hb : b < d) (hc : c < d) :
    argMax h4Pos (mk4 a b c d) = ⟨3, by decide⟩ := by
  have hge := argMax_ge h4Pos (mk4 a b c d) ⟨3, by decide⟩
  cases hm : argMax h4Pos (mk4 a b c d) with
  | mk v hv =>
    match v, hv with
    | 0, _ => rw [hm] at hge; exact absurd ha (not_lt.mpr hge)
    | 1, _ => rw [hm] at hge; exact absurd hb (not_lt.mpr hge)
    | 2, _ => rw [hm] at hge; exact absurd hc (not_lt.mpr hge)
    | 3, _ => rfl

private theorem mk4_inj {a b c d : ℚ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∀ x y : Fin 4, x ≠ y → mk4 a b c d x ≠ mk4 a b c d y := by
  intro x y hxy
  match x, y with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact absurd rfl hxy
  | ⟨0, _⟩, ⟨1, _⟩ => exact hab
  | ⟨0, _⟩, ⟨2, _⟩ => exact hac
  | ⟨0, _⟩, ⟨3, _⟩ => exact had
  | ⟨1, _⟩, ⟨0, _⟩ => exact hab.symm
  | ⟨1, _⟩, ⟨2, _⟩ => exact hbc
  | ⟨1, _⟩, ⟨3, _⟩ => exact hbd
  | ⟨2, _⟩, ⟨0, _⟩ => exact hac.symm
  | ⟨2, _⟩, ⟨1, _⟩ => exact hbc.symm
  | ⟨2, _⟩, ⟨3, _⟩ => exact hcd
  | ⟨3, _⟩, ⟨0, _⟩ => exact had.symm
  | ⟨3, _⟩, ⟨1, _⟩ => exact hbd.symm
  | ⟨3, _⟩, ⟨2, _⟩ => exact hcd.symm

private theorem maxBelow_poset2x2_0 (L : Fin 4 → ℚ) :
    maxBelow poset2x2 L ⟨0, by decide⟩ = none := by
  rw [maxBelow_none_iff]
  intro z hle hne
  rcases hle with rfl | h0 | h3
  · exact hne rfl
  · exact hne (Fin.ext h0)
  · exact absurd h3 (by decide)

private theorem maxBelow_poset2x2_1 {L : Fin 4 → ℚ} (hInj : ∀ a b, a ≠ b → L a ≠ L b) :
    maxBelow poset2x2 L ⟨1, by decide⟩ = some ⟨0, by decide⟩ := by
  apply maxBelow_eq_some_of_spec poset2x2 hInj (Or.inr (Or.inl rfl)) (by decide)
  intro z hle hne
  rcases hle with rfl | h0 | h3
  · exact absurd rfl hne
  · have : z = ⟨0, by decide⟩ := Fin.ext h0
    rw [this]
  · exact absurd h3 (by decide)

private theorem maxBelow_poset2x2_2 {L : Fin 4 → ℚ} (hInj : ∀ a b, a ≠ b → L a ≠ L b) :
    maxBelow poset2x2 L ⟨2, by decide⟩ = some ⟨0, by decide⟩ := by
  apply maxBelow_eq_some_of_spec poset2x2 hInj (Or.inr (Or.inl rfl)) (by decide)
  intro z hle hne
  rcases hle with rfl | h0 | h3
  · exact absurd rfl hne
  · have : z = ⟨0, by decide⟩ := Fin.ext h0
    rw [this]
  · exact absurd h3 (by decide)

private theorem jumpMap_poset2x2_bc {a b c d : ℚ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    jumpMap poset2x2 h4Pos (mk4 a b c d) = mk4 0 (b + (1 - d)) (a + (1 - d)) (c + (1 - d)) := by
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  have hmax : maxVal h4Pos (mk4 a b c d) = d := by
    unfold maxVal; rw [argMax_mk4_3 had hbd hcd]; rfl
  unfold jumpMap schutzenbergerDown slideDownChain
  dsimp only
  rw [hmax]
  set dt := 1 - d
  have hshift_eq : (fun x => mk4 a b c d x + dt) = mk4 (a + dt) (b + dt) (c + dt) 1 := by
    apply fin4_ext <;> simp [mk4, dt]
  rw [hshift_eq]
  have ha1 : a + dt < 1 := by
    have : a + dt < d + dt := add_lt_add_of_lt_of_le had (le_refl dt)
    simpa [dt, add_sub_cancel] using this
  have hb1 : b + dt < 1 := by
    have : b + dt < d + dt := add_lt_add_of_lt_of_le hbd (le_refl dt)
    simpa [dt, add_sub_cancel] using this
  have hc1 : c + dt < 1 := by
    have : c + dt < d + dt := add_lt_add_of_lt_of_le hcd (le_refl dt)
    simpa [dt, add_sub_cancel] using this
  have hab' : a + dt < b + dt := add_lt_add_of_lt_of_le hab (le_refl dt)
  have hbc' : b + dt < c + dt := add_lt_add_of_lt_of_le hbc (le_refl dt)
  have hac' : a + dt < c + dt := add_lt_add_of_lt_of_le hac (le_refl dt)
  have hInj : ∀ x y, x ≠ y → mk4 (a + dt) (b + dt) (c + dt) 1 x ≠ mk4 (a + dt) (b + dt) (c + dt) 1 y :=
    mk4_inj (ne_of_lt hab') (ne_of_lt hac') (ne_of_lt ha1) (ne_of_lt hbc') (ne_of_lt hb1) (ne_of_lt hc1)
  rw [argMax_mk4_3 ha1 hb1 hc1]
  have hmb3 : maxBelow poset2x2 (mk4 (a + dt) (b + dt) (c + dt) 1) ⟨3, by decide⟩ = some ⟨2, by decide⟩ := by
    apply maxBelow_eq_some_of_spec poset2x2 hInj (Or.inr (Or.inr rfl)) (by decide)
    intro z _ hne
    match z with
    | ⟨0, _⟩ => exact le_of_lt hac'
    | ⟨1, _⟩ => exact le_of_lt hbc'
    | ⟨2, _⟩ => exact le_refl _
    | ⟨3, _⟩ => exact absurd rfl hne
  have hmb2 := maxBelow_poset2x2_2 hInj
  have hmb0 := maxBelow_poset2x2_0 (mk4 (a + dt) (b + dt) (c + dt) 1)
  simp only [slideDownChainAux, hmb3, hmb2, hmb0]
  apply fin4_ext <;> simp [applySlide, mk4]

private theorem jumpMap_poset2x2_cb {a b c d : ℚ} (hac : a < c) (hcb : c < b) (hbd : b < d) :
    jumpMap poset2x2 h4Pos (mk4 a b c d) = mk4 0 (a + (1 - d)) (c + (1 - d)) (b + (1 - d)) := by
  have hab : a < b := lt_trans hac hcb
  have had : a < d := lt_trans hab hbd
  have hcd : c < d := lt_trans hcb hbd
  have hmax : maxVal h4Pos (mk4 a b c d) = d := by
    unfold maxVal; rw [argMax_mk4_3 had hbd hcd]; rfl
  unfold jumpMap schutzenbergerDown slideDownChain
  dsimp only
  rw [hmax]
  set dt := 1 - d
  have hshift_eq : (fun x => mk4 a b c d x + dt) = mk4 (a + dt) (b + dt) (c + dt) 1 := by
    apply fin4_ext <;> simp [mk4, dt]
  rw [hshift_eq]
  have ha1 : a + dt < 1 := by
    have : a + dt < d + dt := add_lt_add_of_lt_of_le had (le_refl dt)
    simpa [dt, add_sub_cancel] using this
  have hb1 : b + dt < 1 := by
    have : b + dt < d + dt := add_lt_add_of_lt_of_le hbd (le_refl dt)
    simpa [dt, add_sub_cancel] using this
  have hc1 : c + dt < 1 := by
    have : c + dt < d + dt := add_lt_add_of_lt_of_le hcd (le_refl dt)
    simpa [dt, add_sub_cancel] using this
  have hab' : a + dt < b + dt := add_lt_add_of_lt_of_le hab (le_refl dt)
  have hcb' : c + dt < b + dt := add_lt_add_of_lt_of_le hcb (le_refl dt)
  have hac' : a + dt < c + dt := add_lt_add_of_lt_of_le hac (le_refl dt)
  have hInj : ∀ x y, x ≠ y → mk4 (a + dt) (b + dt) (c + dt) 1 x ≠ mk4 (a + dt) (b + dt) (c + dt) 1 y :=
    mk4_inj (ne_of_lt hab') (ne_of_lt hac') (ne_of_lt ha1) (ne_of_gt hcb') (ne_of_lt hb1) (ne_of_lt hc1)
  rw [argMax_mk4_3 ha1 hb1 hc1]
  have hmb3 : maxBelow poset2x2 (mk4 (a + dt) (b + dt) (c + dt) 1) ⟨3, by decide⟩ = some ⟨1, by decide⟩ := by
    apply maxBelow_eq_some_of_spec poset2x2 hInj (Or.inr (Or.inr rfl)) (by decide)
    intro z _ hne
    match z with
    | ⟨0, _⟩ => exact le_of_lt hab'
    | ⟨1, _⟩ => exact le_refl _
    | ⟨2, _⟩ => exact le_of_lt hcb'
    | ⟨3, _⟩ => exact absurd rfl hne
  have hmb1 := maxBelow_poset2x2_1 hInj
  have hmb0 := maxBelow_poset2x2_0 (mk4 (a + dt) (b + dt) (c + dt) 1)
  simp only [slideDownChainAux, hmb3, hmb1, hmb0]
  apply fin4_ext <;> simp [applySlide, mk4]

private theorem sub_add_one_sub (x y : ℚ) : 1 - (x + (1 - y)) = y - x := by
  rw [sub_add_eq_sub_sub, sub_sub_eq_add_sub, add_comm (1 - x) y, add_sub_assoc,
    sub_sub_cancel_left, ← sub_eq_add_neg]

private theorem pair03_alg (a b c d : ℚ) :
    (1 - d) * (a + (1 - d) / 2) +
    ((d - c) * (0 + (d - c) / 2) +
    ((c - b) * (0 + (c - b) / 2) +
    ((b - a) * (0 + (b - a) / 2) + a * (0 + a / 2)))) +
    ((1 - d) * (d + (1 - d) / 2) +
    ((d - c) * (c + (1 - d) + (d - c) / 2) +
    ((c - b) * (b + (1 - c) + (c - b) / 2) +
    ((b - a) * (a + (1 - b) + (b - a) / 2) + a * (d - a + a / 2))))) = 1 := by
  have hhalf : ∀ u : ℚ, u / 2 + u / 2 = u := by
    intro u
    rw [div_eq_mul_inv, ← mul_add]
    have h2 : (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ = 1 := by norm_num
    rw [h2, mul_one]
  have hpair : ∀ x y z : ℚ, x * (y + x / 2) + x * (z + x / 2) = x * (y + z + x) := by
    intro x y z
    rw [← mul_add]
    congr 1
    rw [add_assoc, ← add_assoc (x / 2), add_comm (x / 2) z, add_assoc, hhalf, ← add_assoc]
  have t0 : (1 - d) * (a + (1 - d) / 2) + (1 - d) * (d + (1 - d) / 2) = (1 - d) * (a + 1) := by
    rw [hpair (1 - d) a d]
    congr 1
    rw [add_assoc, add_sub_cancel]
  have t1 : (d - c) * (0 + (d - c) / 2) + (d - c) * (c + (1 - d) + (d - c) / 2) = d - c := by
    rw [hpair (d - c) 0 (c + (1 - d)), zero_add]
    have h1 : c + (1 - d) + (d - c) = 1 := by
      rw [add_assoc, sub_add_sub_cancel, add_sub_cancel]
    rw [h1, mul_one]
  have t2 : (c - b) * (0 + (c - b) / 2) + (c - b) * (b + (1 - c) + (c - b) / 2) = c - b := by
    rw [hpair (c - b) 0 (b + (1 - c)), zero_add]
    have h1 : b + (1 - c) + (c - b) = 1 := by
      rw [add_assoc, sub_add_sub_cancel, add_sub_cancel]
    rw [h1, mul_one]
  have t3 : (b - a) * (0 + (b - a) / 2) + (b - a) * (a + (1 - b) + (b - a) / 2) = b - a := by
    rw [hpair (b - a) 0 (a + (1 - b)), zero_add]
    have h1 : a + (1 - b) + (b - a) = 1 := by
      rw [add_assoc, sub_add_sub_cancel, add_sub_cancel]
    rw [h1, mul_one]
  have t4 : a * (0 + a / 2) + a * (d - a + a / 2) = a * d := by
    rw [hpair a 0 (d - a), zero_add, sub_add_cancel]
  have hrearr : ∀ p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : ℚ,
      (p0 + (p1 + (p2 + (p3 + p4)))) + (q0 + (q1 + (q2 + (q3 + q4)))) =
      (p0 + q0) + (p1 + q1) + (p2 + q2) + (p3 + q3) + (p4 + q4) := by
    intro p0 p1 p2 p3 p4 q0 q1 q2 q3 q4
    simp only [add_assoc, add_left_comm]
  rw [hrearr, t0, t1, t2, t3, t4]
  have htele : (1 - d) * (a + 1) + (d - c) + (c - b) + (b - a) + a * d = 1 := by
    rw [add_assoc ((1 - d) * (a + 1)), sub_add_sub_cancel, add_assoc ((1 - d) * (a + 1)),
      sub_add_sub_cancel]
    rw [sub_mul, one_mul, mul_add, mul_one]
    have hda : d * a = a * d := mul_comm d a
    rw [hda, sub_add_eq_sub_sub, add_assoc, add_comm (d - a) (a * d), ← add_assoc]
    rw [sub_right_comm (a + 1) (a * d) d, sub_add_cancel]
    rw [sub_add_sub_cancel, add_comm a 1, add_sub_cancel_right]
  exact htele

private theorem unitTimeAvg_poset2x2_bc {a b c d : ℚ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d < 1) :
    jumpTime poset2x2 h4Pos 4 (mk4 a b c d) = 1 - a ∧
    (jumpMap poset2x2 h4Pos)^[4] (mk4 a b c d) = mk4 0 (b - a) (c - a) (d - a) ∧
    unitTimeAvg poset2x2 h4Pos (mk4 a b c d) =
      fun x => (1 - d) * (mk4 a b c d x + (1 - d) / 2) +
        ((d - c) * (mk4 0 (b + (1 - d)) (a + (1 - d)) (c + (1 - d)) x + (d - c) / 2) +
        ((c - b) * (mk4 0 (d - c) (a + (1 - c)) (b + (1 - c)) x + (c - b) / 2) +
        ((b - a) * (mk4 0 (d - b) (c - b) (a + (1 - b)) x + (b - a) / 2) +
        a * (mk4 0 (b - a) (c - a) (d - a) x + a / 2)))) := by
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  have hmax0 : maxVal h4Pos (mk4 a b c d) = d := by
    unfold maxVal; rw [argMax_mk4_3 had hbd hcd]; rfl
  have hJ1 : jumpMap poset2x2 h4Pos (mk4 a b c d) = mk4 0 (b + (1 - d)) (a + (1 - d)) (c + (1 - d)) :=
    jumpMap_poset2x2_bc hab hbc hcd
  have h1_02 : (0 : ℚ) < a + (1 - d) := add_pos_of_nonneg_of_pos ha0 (sub_pos.2 hd1)
  have h1_21 : a + (1 - d) < b + (1 - d) := add_lt_add_of_lt_of_le hab (le_refl _)
  have h1_13 : b + (1 - d) < c + (1 - d) := add_lt_add_of_lt_of_le hbc (le_refl _)
  have hmax1 : maxVal h4Pos (mk4 0 (b + (1 - d)) (a + (1 - d)) (c + (1 - d))) = c + (1 - d) := by
    unfold maxVal
    rw [argMax_mk4_3 (lt_trans (lt_trans h1_02 h1_21) h1_13) h1_13 (lt_trans h1_21 h1_13)]; rfl
  have hdt1 : 1 - (c + (1 - d)) = d - c := sub_add_one_sub c d
  have hJ2 : jumpMap poset2x2 h4Pos (mk4 0 (b + (1 - d)) (a + (1 - d)) (c + (1 - d))) =
      mk4 0 (d - c) (a + (1 - c)) (b + (1 - c)) := by
    rw [jumpMap_poset2x2_cb h1_02 h1_21 h1_13, hdt1]
    apply fin4_ext <;> dsimp only [mk4]
    · rw [zero_add]
    · rw [add_assoc, sub_add_sub_cancel]
    · rw [add_assoc, sub_add_sub_cancel]
  have h2_01 : (0 : ℚ) < d - c := sub_pos.2 hcd
  have h2_12 : d - c < a + (1 - c) := by
    have h1 : d < a + 1 := lt_of_lt_of_le hd1 (le_add_of_nonneg_left ha0)
    have h2 : d - c < a + 1 - c := sub_lt_sub_right h1 c
    simpa [add_sub_assoc] using h2
  have h2_23 : a + (1 - c) < b + (1 - c) := add_lt_add_of_lt_of_le hab (le_refl _)
  have hmax2 : maxVal h4Pos (mk4 0 (d - c) (a + (1 - c)) (b + (1 - c))) = b + (1 - c) := by
    unfold maxVal
    rw [argMax_mk4_3 (lt_trans (lt_trans h2_01 h2_12) h2_23) (lt_trans h2_12 h2_23) h2_23]; rfl
  have hdt2 : 1 - (b + (1 - c)) = c - b := sub_add_one_sub b c
  have hJ3 : jumpMap poset2x2 h4Pos (mk4 0 (d - c) (a + (1 - c)) (b + (1 - c))) =
      mk4 0 (d - b) (c - b) (a + (1 - b)) := by
    rw [jumpMap_poset2x2_bc h2_01 h2_12 h2_23, hdt2]
    apply fin4_ext <;> dsimp only [mk4]
    · rw [sub_add_sub_cancel]
    · rw [zero_add]
    · rw [add_assoc, sub_add_sub_cancel]
  have h3_02 : (0 : ℚ) < c - b := sub_pos.2 hbc
  have h3_21 : c - b < d - b := sub_lt_sub_right hcd b
  have h3_13 : d - b < a + (1 - b) := by
    have h1 : d < a + 1 := lt_of_lt_of_le hd1 (le_add_of_nonneg_left ha0)
    have h2 : d - b < a + 1 - b := sub_lt_sub_right h1 b
    simpa [add_sub_assoc] using h2
  have hmax3 : maxVal h4Pos (mk4 0 (d - b) (c - b) (a + (1 - b))) = a + (1 - b) := by
    unfold maxVal
    rw [argMax_mk4_3 (lt_trans (lt_trans h3_02 h3_21) h3_13) h3_13 (lt_trans h3_21 h3_13)]; rfl
  have hdt3 : 1 - (a + (1 - b)) = b - a := sub_add_one_sub a b
  have hJ4 : jumpMap poset2x2 h4Pos (mk4 0 (d - b) (c - b) (a + (1 - b))) =
      mk4 0 (b - a) (c - a) (d - a) := by
    rw [jumpMap_poset2x2_cb h3_02 h3_21 h3_13, hdt3]
    apply fin4_ext <;> dsimp only [mk4]
    · rw [zero_add]
    · rw [sub_add_sub_cancel]
    · rw [sub_add_sub_cancel]
  have hT4 : jumpTime poset2x2 h4Pos 4 (mk4 a b c d) = 1 - a := by
    simp only [jumpTime, hmax0, hJ1, hmax1, hdt1, hJ2, hmax2, hdt2, hJ3, hmax3, hdt3, add_zero]
    rw [← add_assoc, sub_add_sub_cancel, ← add_assoc, sub_add_sub_cancel, sub_add_sub_cancel]
  have hIter4 : (jumpMap poset2x2 h4Pos)^[4] (mk4 a b c d) = mk4 0 (b - a) (c - a) (d - a) := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hJ1, hJ2, hJ3, hJ4]
  have havg_eq : unitTimeAvg poset2x2 h4Pos (mk4 a b c d) =
      fun x => (1 - d) * (mk4 a b c d x + (1 - d) / 2) +
        ((d - c) * (mk4 0 (b + (1 - d)) (a + (1 - d)) (c + (1 - d)) x + (d - c) / 2) +
        ((c - b) * (mk4 0 (d - c) (a + (1 - c)) (b + (1 - c)) x + (c - b) / 2) +
        ((b - a) * (mk4 0 (d - b) (c - b) (a + (1 - b)) x + (b - a) / 2) +
        a * (mk4 0 (b - a) (c - a) (d - a) x + a / 2)))) := by
    have hnot0 : ¬((1 : ℚ) < 1 - d) := not_lt.mpr (sub_le_self 1 (le_trans ha0 (le_of_lt had)))
    have hrem1 : (1 : ℚ) - (1 - d) = d := sub_sub_cancel 1 d
    have hnot1 : ¬(d < d - c) := not_lt.mpr (sub_le_self d (le_trans ha0 (le_of_lt hac)))
    have hrem2 : d - (d - c) = c := sub_sub_cancel d c
    have hnot2 : ¬(c < c - b) := not_lt.mpr (sub_le_self c (le_trans ha0 (le_of_lt hab)))
    have hrem3 : c - (c - b) = b := sub_sub_cancel c b
    have hnot3 : ¬(b < b - a) := not_lt.mpr (sub_le_self b ha0)
    have hrem4 : b - (b - a) = a := sub_sub_cancel b a
    unfold unitTimeAvg
    simp only [contFlowIntegralSteps, hmax0, hnot0, if_false, hJ1, hrem1, hmax1, hdt1, hnot1,
      hJ2, hrem2, hmax2, hdt2, hnot2, hJ3, hrem3, hmax3, hdt3, hnot3, hJ4, hrem4]
  exact ⟨hT4, hIter4, havg_eq⟩

private theorem finSumRat_fin4 (u : Fin 4 → ℚ) :
    finSumRat u = (u ⟨0, by decide⟩ + u ⟨3, by decide⟩) +
      (u ⟨1, by decide⟩ + u ⟨2, by decide⟩) := by
  change ((0 + u ⟨0, by decide⟩) + u ⟨1, by decide⟩) + u ⟨2, by decide⟩ + u ⟨3, by decide⟩ = _
  rw [zero_add]
  simp only [add_assoc, add_left_comm]
  rw [add_comm (u ⟨2, by decide⟩) (u ⟨3, by decide⟩)]

private theorem poset2x2_bc_props {a b c d : ℚ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d < 1)
    (hO : InOStar poset2x2 (mk4 a b c d)) (hno1 : ¬InO1 poset2x2 (mk4 a b c d)) :
    contFlow poset2x2 h4Pos (mk4 a b c d) 1 = mk4 a b c d ∧
    unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨0, by decide⟩ +
      unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨3, by decide⟩ = 1 ∧
    unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨1, by decide⟩ +
      unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨2, by decide⟩ = 1 := by
  have ⟨hT4, hIter4, havg_eq⟩ := unitTimeAvg_poset2x2_bc ha0 hab hbc hcd hd1
  have hflow1 : contFlow poset2x2 h4Pos (mk4 a b c d) 1 = mk4 a b c d := by
    rw [contFlow_one_eq poset2x2 h4Pos hO hno1, hIter4, hT4, sub_sub_cancel]
    apply fin4_ext <;> simp [mk4]
  have h03 : unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨0, by decide⟩ +
      unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨3, by decide⟩ = 1 := by
    rw [havg_eq]
    dsimp only [mk4]
    exact pair03_alg a b c d
  have hsum2 : finSumRat (unitTimeAvg poset2x2 h4Pos (mk4 a b c d)) = 2 := by
    have h := part3_homomesy 4 h4Pos poset2x2 (mk4 a b c d) hO hno1
    have h42 : ((4 : Nat) : ℚ) / 2 = 2 := by norm_num
    rw [h, h42]
  have h12 : unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨1, by decide⟩ +
      unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨2, by decide⟩ = 1 := by
    rw [finSumRat_fin4, h03] at hsum2
    have h21 : (2 : ℚ) = 1 + 1 := by norm_num
    rw [h21] at hsum2
    exact add_left_cancel hsum2
  exact ⟨hflow1, h03, h12⟩

private theorem poset2x2_cb_props {a b c d : ℚ}
    (ha0 : 0 ≤ a) (hac : a < c) (hcb : c < b) (hbd : b < d) (hd1 : d < 1)
    (hO : InOStar poset2x2 (mk4 a b c d)) (hno1 : ¬InO1 poset2x2 (mk4 a b c d)) :
    contFlow poset2x2 h4Pos (mk4 a b c d) 1 = mk4 a b c d ∧
    unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨0, by decide⟩ +
      unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨3, by decide⟩ = 1 ∧
    unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨1, by decide⟩ +
      unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨2, by decide⟩ = 1 := by
  have hab : a < b := lt_trans hac hcb
  have had : a < d := lt_trans hab hbd
  have hcd : c < d := lt_trans hcb hbd
  have hmax0 : maxVal h4Pos (mk4 a b c d) = d := by
    unfold maxVal; rw [argMax_mk4_3 had hbd hcd]; rfl
  have hJ1 : jumpMap poset2x2 h4Pos (mk4 a b c d) = mk4 0 (a + (1 - d)) (c + (1 - d)) (b + (1 - d)) :=
    jumpMap_poset2x2_cb hac hcb hbd
  have h1_01 : (0 : ℚ) < a + (1 - d) := add_pos_of_nonneg_of_pos ha0 (sub_pos.2 hd1)
  have h1_12 : a + (1 - d) < c + (1 - d) := add_lt_add_of_lt_of_le hac (le_refl _)
  have h1_23 : c + (1 - d) < b + (1 - d) := add_lt_add_of_lt_of_le hcb (le_refl _)
  have hmax1 : maxVal h4Pos (mk4 0 (a + (1 - d)) (c + (1 - d)) (b + (1 - d))) = b + (1 - d) := by
    unfold maxVal
    rw [argMax_mk4_3 (lt_trans (lt_trans h1_01 h1_12) h1_23) (lt_trans h1_12 h1_23) h1_23]; rfl
  have hdt1 : 1 - (b + (1 - d)) = d - b := sub_add_one_sub b d
  have hJ2 : jumpMap poset2x2 h4Pos (mk4 0 (a + (1 - d)) (c + (1 - d)) (b + (1 - d))) =
      mk4 0 (a + (1 - b)) (d - b) (c + (1 - b)) := by
    rw [jumpMap_poset2x2_bc h1_01 h1_12 h1_23, hdt1]
    apply fin4_ext <;> dsimp only [mk4]
    · rw [add_assoc, sub_add_sub_cancel]
    · rw [zero_add]
    · rw [add_assoc, sub_add_sub_cancel]
  have h2_02 : (0 : ℚ) < d - b := sub_pos.2 hbd
  have h2_21 : d - b < a + (1 - b) := by
    have h1 : d < a + 1 := lt_of_lt_of_le hd1 (le_add_of_nonneg_left ha0)
    have h2 : d - b < a + 1 - b := sub_lt_sub_right h1 b
    simpa [add_sub_assoc] using h2
  have h2_13 : a + (1 - b) < c + (1 - b) := add_lt_add_of_lt_of_le hac (le_refl _)
  have hmax2 : maxVal h4Pos (mk4 0 (a + (1 - b)) (d - b) (c + (1 - b))) = c + (1 - b) := by
    unfold maxVal
    rw [argMax_mk4_3 (lt_trans (lt_trans h2_02 h2_21) h2_13) h2_13 (lt_trans h2_21 h2_13)]; rfl
  have hdt2 : 1 - (c + (1 - b)) = b - c := sub_add_one_sub c b
  have hJ3 : jumpMap poset2x2 h4Pos (mk4 0 (a + (1 - b)) (d - b) (c + (1 - b))) =
      mk4 0 (b - c) (d - c) (a + (1 - c)) := by
    rw [jumpMap_poset2x2_cb h2_02 h2_21 h2_13, hdt2]
    apply fin4_ext <;> dsimp only [mk4]
    · rw [zero_add]
    · rw [sub_add_sub_cancel]
    · rw [add_assoc, sub_add_sub_cancel]
  have h3_01 : (0 : ℚ) < b - c := sub_pos.2 hcb
  have h3_12 : b - c < d - c := sub_lt_sub_right hbd c
  have h3_23 : d - c < a + (1 - c) := by
    have h1 : d < a + 1 := lt_of_lt_of_le hd1 (le_add_of_nonneg_left ha0)
    have h2 : d - c < a + 1 - c := sub_lt_sub_right h1 c
    simpa [add_sub_assoc] using h2
  have hmax3 : maxVal h4Pos (mk4 0 (b - c) (d - c) (a + (1 - c))) = a + (1 - c) := by
    unfold maxVal
    rw [argMax_mk4_3 (lt_trans (lt_trans h3_01 h3_12) h3_23) (lt_trans h3_12 h3_23) h3_23]; rfl
  have hdt3 : 1 - (a + (1 - c)) = c - a := sub_add_one_sub a c
  have hJ4 : jumpMap poset2x2 h4Pos (mk4 0 (b - c) (d - c) (a + (1 - c))) =
      mk4 0 (b - a) (c - a) (d - a) := by
    rw [jumpMap_poset2x2_bc h3_01 h3_12 h3_23, hdt3]
    apply fin4_ext <;> dsimp only [mk4]
    · rw [sub_add_sub_cancel]
    · rw [zero_add]
    · rw [sub_add_sub_cancel]
  have hT4 : jumpTime poset2x2 h4Pos 4 (mk4 a b c d) = 1 - a := by
    simp only [jumpTime, hmax0, hJ1, hmax1, hdt1, hJ2, hmax2, hdt2, hJ3, hmax3, hdt3, add_zero]
    rw [← add_assoc, sub_add_sub_cancel, ← add_assoc, sub_add_sub_cancel, sub_add_sub_cancel]
  have hIter4 : (jumpMap poset2x2 h4Pos)^[4] (mk4 a b c d) = mk4 0 (b - a) (c - a) (d - a) := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hJ1, hJ2, hJ3, hJ4]
  have hflow1 : contFlow poset2x2 h4Pos (mk4 a b c d) 1 = mk4 a b c d := by
    rw [contFlow_one_eq poset2x2 h4Pos hO hno1, hIter4, hT4, sub_sub_cancel]
    apply fin4_ext <;> simp [mk4]
  have havg_eq : unitTimeAvg poset2x2 h4Pos (mk4 a b c d) =
      fun x => (1 - d) * (mk4 a b c d x + (1 - d) / 2) +
        ((d - b) * (mk4 0 (a + (1 - d)) (c + (1 - d)) (b + (1 - d)) x + (d - b) / 2) +
        ((b - c) * (mk4 0 (a + (1 - b)) (d - b) (c + (1 - b)) x + (b - c) / 2) +
        ((c - a) * (mk4 0 (b - c) (d - c) (a + (1 - c)) x + (c - a) / 2) +
        a * (mk4 0 (b - a) (c - a) (d - a) x + a / 2)))) := by
    have hnot0 : ¬((1 : ℚ) < 1 - d) := not_lt.mpr (sub_le_self 1 (le_trans ha0 (le_of_lt had)))
    have hrem1 : (1 : ℚ) - (1 - d) = d := sub_sub_cancel 1 d
    have hnot1 : ¬(d < d - b) := not_lt.mpr (sub_le_self d (le_trans ha0 (le_of_lt hab)))
    have hrem2 : d - (d - b) = b := sub_sub_cancel d b
    have hnot2 : ¬(b < b - c) := not_lt.mpr (sub_le_self b (le_trans ha0 (le_of_lt hac)))
    have hrem3 : b - (b - c) = c := sub_sub_cancel b c
    have hnot3 : ¬(c < c - a) := not_lt.mpr (sub_le_self c ha0)
    have hrem4 : c - (c - a) = a := sub_sub_cancel c a
    unfold unitTimeAvg
    simp only [contFlowIntegralSteps, hmax0, hnot0, if_false, hJ1, hrem1, hmax1, hdt1, hnot1,
      hJ2, hrem2, hmax2, hdt2, hnot2, hJ3, hrem3, hmax3, hdt3, hnot3, hJ4, hrem4]
  have h03 : unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨0, by decide⟩ +
      unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨3, by decide⟩ = 1 := by
    rw [havg_eq]
    dsimp only [mk4]
    exact pair03_alg a c b d
  have hsum2 : finSumRat (unitTimeAvg poset2x2 h4Pos (mk4 a b c d)) = 2 := by
    have h := part3_homomesy 4 h4Pos poset2x2 (mk4 a b c d) hO hno1
    have h42 : ((4 : Nat) : ℚ) / 2 = 2 := by norm_num
    rw [h, h42]
  have h12 : unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨1, by decide⟩ +
      unitTimeAvg poset2x2 h4Pos (mk4 a b c d) ⟨2, by decide⟩ = 1 := by
    rw [finSumRat_fin4, h03] at hsum2
    have h21 : (2 : ℚ) = 1 + 1 := by norm_num
    rw [h21] at hsum2
    exact add_left_cancel hsum2
  exact ⟨hflow1, h03, h12⟩

private def linExt0123 : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

private def linExt0213 : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3

private theorem inducedLinExt_mk4_bc {a b c d : ℚ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    inducedLinExt (mk4 a b c d) = linExt0123 := by
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  funext x
  match x with
  | ⟨0, _⟩ =>
    change ((((0 + if a < a then 1 else 0) + if b < a then 1 else 0) + if c < a then 1 else 0) + if d < a then 1 else 0) = 0
    rw [if_neg (lt_irrefl a), if_neg (lt_asymm hab), if_neg (lt_asymm hac), if_neg (lt_asymm had)]
  | ⟨1, _⟩ =>
    change ((((0 + if a < b then 1 else 0) + if b < b then 1 else 0) + if c < b then 1 else 0) + if d < b then 1 else 0) = 1
    rw [if_pos hab, if_neg (lt_irrefl b), if_neg (lt_asymm hbc), if_neg (lt_asymm hbd)]
  | ⟨2, _⟩ =>
    change ((((0 + if a < c then 1 else 0) + if b < c then 1 else 0) + if c < c then 1 else 0) + if d < c then 1 else 0) = 2
    rw [if_pos hac, if_pos hbc, if_neg (lt_irrefl c), if_neg (lt_asymm hcd)]
  | ⟨3, _⟩ =>
    change ((((0 + if a < d then 1 else 0) + if b < d then 1 else 0) + if c < d then 1 else 0) + if d < d then 1 else 0) = 3
    rw [if_pos had, if_pos hbd, if_pos hcd, if_neg (lt_irrefl d)]

private theorem inducedLinExt_mk4_cb {a b c d : ℚ} (hac : a < c) (hcb : c < b) (hbd : b < d) :
    inducedLinExt (mk4 a b c d) = linExt0213 := by
  have hab : a < b := lt_trans hac hcb
  have had : a < d := lt_trans hab hbd
  have hcd : c < d := lt_trans hcb hbd
  funext x
  match x with
  | ⟨0, _⟩ =>
    change ((((0 + if a < a then 1 else 0) + if b < a then 1 else 0) + if c < a then 1 else 0) + if d < a then 1 else 0) = 0
    rw [if_neg (lt_irrefl a), if_neg (lt_asymm hab), if_neg (lt_asymm hac), if_neg (lt_asymm had)]
  | ⟨1, _⟩ =>
    change ((((0 + if a < b then 1 else 0) + if b < b then 1 else 0) + if c < b then 1 else 0) + if d < b then 1 else 0) = 2
    rw [if_pos hab, if_neg (lt_irrefl b), if_pos hcb, if_neg (lt_asymm hbd)]
  | ⟨2, _⟩ =>
    change ((((0 + if a < c then 1 else 0) + if b < c then 1 else 0) + if c < c then 1 else 0) + if d < c then 1 else 0) = 1
    rw [if_pos hac, if_neg (lt_asymm hcb), if_neg (lt_irrefl c), if_neg (lt_asymm hcd)]
  | ⟨3, _⟩ =>
    change ((((0 + if a < d then 1 else 0) + if b < d then 1 else 0) + if c < d then 1 else 0) + if d < d then 1 else 0) = 3
    rw [if_pos had, if_pos hbd, if_pos hcd, if_neg (lt_irrefl d)]

private def witness2 : Fin 4 → ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 5
  | ⟨2, _⟩ => 2 / 5
  | ⟨3, _⟩ => 4 / 5

private theorem inOStar_poset2x2_of_chain {L : Fin 4 → ℚ}
    (h0 : 0 ≤ L ⟨0, by decide⟩)
    (h01 : L ⟨0, by decide⟩ < L ⟨1, by decide⟩)
    (h12 : L ⟨1, by decide⟩ < L ⟨2, by decide⟩)
    (h23 : L ⟨2, by decide⟩ < L ⟨3, by decide⟩)
    (h3 : L ⟨3, by decide⟩ < 1) :
    InOStar poset2x2 L ∧ ¬InO1 poset2x2 L := by
  have h02 : L ⟨0, by decide⟩ < L ⟨2, by decide⟩ := lt_trans h01 h12
  have h03 : L ⟨0, by decide⟩ < L ⟨3, by decide⟩ := lt_trans h02 h23
  have h13 : L ⟨1, by decide⟩ < L ⟨3, by decide⟩ := lt_trans h12 h23
  have hO : InOStar poset2x2 L := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x
      match x with
      | ⟨0, _⟩ => exact ⟨h0, le_of_lt (lt_trans h03 h3)⟩
      | ⟨1, _⟩ => exact ⟨le_trans h0 (le_of_lt h01), le_of_lt (lt_trans h13 h3)⟩
      | ⟨2, _⟩ => exact ⟨le_trans h0 (le_of_lt h02), le_of_lt (lt_trans h23 h3)⟩
      | ⟨3, _⟩ => exact ⟨le_trans h0 (le_of_lt h03), le_of_lt h3⟩
    · intro x y hxy
      rcases hxy with rfl | hx0 | hy3
      · exact le_refl _
      · have hx : x = ⟨0, by decide⟩ := Fin.ext hx0
        rw [hx]
        match y with
        | ⟨0, _⟩ => exact le_refl _
        | ⟨1, _⟩ => exact le_of_lt h01
        | ⟨2, _⟩ => exact le_of_lt h02
        | ⟨3, _⟩ => exact le_of_lt h03
      · have hy : y = ⟨3, by decide⟩ := Fin.ext hy3
        rw [hy]
        match x with
        | ⟨0, _⟩ => exact le_of_lt h03
        | ⟨1, _⟩ => exact le_of_lt h13
        | ⟨2, _⟩ => exact le_of_lt h23
        | ⟨3, _⟩ => exact le_refl _
    · intro x y hxy
      match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact absurd rfl hxy
      | ⟨0, _⟩, ⟨1, _⟩ => exact ne_of_lt h01
      | ⟨0, _⟩, ⟨2, _⟩ => exact ne_of_lt h02
      | ⟨0, _⟩, ⟨3, _⟩ => exact ne_of_lt h03
      | ⟨1, _⟩, ⟨0, _⟩ => exact ne_of_gt h01
      | ⟨1, _⟩, ⟨2, _⟩ => exact ne_of_lt h12
      | ⟨1, _⟩, ⟨3, _⟩ => exact ne_of_lt h13
      | ⟨2, _⟩, ⟨0, _⟩ => exact ne_of_gt h02
      | ⟨2, _⟩, ⟨1, _⟩ => exact ne_of_gt h12
      | ⟨2, _⟩, ⟨3, _⟩ => exact ne_of_lt h23
      | ⟨3, _⟩, ⟨0, _⟩ => exact ne_of_gt h03
      | ⟨3, _⟩, ⟨1, _⟩ => exact ne_of_gt h13
      | ⟨3, _⟩, ⟨2, _⟩ => exact ne_of_gt h23
  refine ⟨hO, ?_⟩
  rintro ⟨_, x, hx⟩
  match x with
  | ⟨0, _⟩ => exact ne_of_lt (lt_trans h03 h3) hx
  | ⟨1, _⟩ => exact ne_of_lt (lt_trans h13 h3) hx
  | ⟨2, _⟩ => exact ne_of_lt (lt_trans h23 h3) hx
  | ⟨3, _⟩ => exact ne_of_lt h3 hx

private theorem part4_poset2x2 :
    let h4 : 0 < 4 := by decide
    (InOStar poset2x2 proppEx2x2 ∧ ¬InO1 poset2x2 proppEx2x2 ∧
     contFlow poset2x2 h4 proppEx2x2 (3 / 7) ⟨0, by decide⟩ = 0 ∧
     contFlow poset2x2 h4 proppEx2x2 (3 / 7) ⟨1, by decide⟩ = 5 / 7 ∧
     contFlow poset2x2 h4 proppEx2x2 (3 / 7) ⟨2, by decide⟩ = 4 / 7 ∧
     contFlow poset2x2 h4 proppEx2x2 (3 / 7) ⟨3, by decide⟩ = 6 / 7) ∧
    (∀ L, InOStar poset2x2 L → ¬InO1 poset2x2 L →
      contFlow poset2x2 h4 L 1 = L ∧
      unitTimeAvg poset2x2 h4 L ⟨0, by decide⟩ + unitTimeAvg poset2x2 h4 L ⟨3, by decide⟩ = 1 ∧
      unitTimeAvg poset2x2 h4 L ⟨1, by decide⟩ + unitTimeAvg poset2x2 h4 L ⟨2, by decide⟩ = 1 ∧
      ((inducedLinExt L ⟨0, by decide⟩ + discretePromotion poset2x2 h4 (inducedLinExt L) ⟨0, by decide⟩ : Nat) = 0 ∧
       (inducedLinExt L ⟨1, by decide⟩ + discretePromotion poset2x2 h4 (inducedLinExt L) ⟨1, by decide⟩ : Nat) = 3 ∧
       (inducedLinExt L ⟨2, by decide⟩ + discretePromotion poset2x2 h4 (inducedLinExt L) ⟨2, by decide⟩ : Nat) = 3 ∧
       (inducedLinExt L ⟨3, by decide⟩ + discretePromotion poset2x2 h4 (inducedLinExt L) ⟨3, by decide⟩ : Nat) = 6)) ∧
    (∃ L1 L2 : Fin 4 → ℚ,
      InOStar poset2x2 L1 ∧ ¬InO1 poset2x2 L1 ∧
      InOStar poset2x2 L2 ∧ ¬InO1 poset2x2 L2 ∧
      ∀ x : Fin 4, unitTimeAvg poset2x2 h4 L1 x ≠ unitTimeAvg poset2x2 h4 L2 x) := by
  dsimp only
  have hpropp_mk : proppEx2x2 = mk4 (1 / 7) (2 / 7) (3 / 7) (4 / 7) := fin4_ext rfl rfl rfl rfl
  have hwit_mk : witness2 = mk4 0 (1 / 5) (2 / 5) (4 / 5) := fin4_ext rfl rfl rfl rfl
  have ⟨hOp, hno1p⟩ := inOStar_poset2x2_of_chain (L := proppEx2x2)
    (by dsimp [proppEx2x2]; norm_num) (by dsimp [proppEx2x2]; norm_num)
    (by dsimp [proppEx2x2]; norm_num) (by dsimp [proppEx2x2]; norm_num)
    (by dsimp [proppEx2x2]; norm_num)
  have ⟨hOw, hno1w⟩ := inOStar_poset2x2_of_chain (L := witness2)
    (by dsimp [witness2]; norm_num) (by dsimp [witness2]; norm_num)
    (by dsimp [witness2]; norm_num) (by dsimp [witness2]; norm_num)
    (by dsimp [witness2]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hmax_p : maxVal h4Pos proppEx2x2 = 4 / 7 := by
      rw [hpropp_mk]; unfold maxVal
      rw [argMax_mk4_3 (by norm_num) (by norm_num) (by norm_num)]; rfl
    have hJ_p : jumpMap poset2x2 h4Pos proppEx2x2 = mk4 0 (5 / 7) (4 / 7) (6 / 7) := by
      rw [hpropp_mk, jumpMap_poset2x2_bc (by norm_num) (by norm_num) (by norm_num)]
      apply fin4_ext <;> dsimp only [mk4] <;> norm_num
    have hmax_Jp : maxVal h4Pos (jumpMap poset2x2 h4Pos proppEx2x2) = 6 / 7 := by
      rw [hJ_p]; unfold maxVal
      rw [argMax_mk4_3 (by norm_num) (by norm_num) (by norm_num)]; rfl
    have hbound_p : (3 / 7 : ℚ) < jumpTime poset2x2 h4Pos 1 proppEx2x2 +
        (1 - maxVal h4Pos ((jumpMap poset2x2 h4Pos)^[1] proppEx2x2)) := by
      simp only [jumpTime, Function.iterate_one, add_zero, hmax_p, hmax_Jp]
      norm_num
    have hflow_p : contFlow poset2x2 h4Pos proppEx2x2 (3 / 7) = mk4 0 (5 / 7) (4 / 7) (6 / 7) := by
      rw [contFlow_eq_of_lt poset2x2 h4Pos hOp hno1p (by norm_num) hbound_p]
      simp only [contFlowSteps, hmax_p]
      have hnotlt : ¬((3 / 7 : ℚ) < 1 - 4 / 7) := by norm_num
      rw [if_neg hnotlt, hJ_p]
      apply fin4_ext <;> dsimp only [mk4] <;> norm_num
    refine ⟨hOp, hno1p, ?_, ?_, ?_, ?_⟩ <;> rw [hflow_p] <;> rfl
  · intro L hO hno1
    set a := L ⟨0, by decide⟩
    set b := L ⟨1, by decide⟩
    set c := L ⟨2, by decide⟩
    set d := L ⟨3, by decide⟩
    have hL_eq : L = mk4 a b c d := fin4_ext rfl rfl rfl rfl
    rw [hL_eq] at hO hno1 ⊢
    have ha0 : 0 ≤ a := (hO.1.1 ⟨0, by decide⟩).1
    have hd1 : d < 1 := lt_of_le_of_ne (hO.1.1 ⟨3, by decide⟩).2 (fun h => hno1 ⟨hO, ⟨3, by decide⟩, h⟩)
    have hab : a < b := lt_of_le_of_ne
      (hO.1.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (Or.inr (Or.inl rfl)))
      (hO.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
    have hac : a < c := lt_of_le_of_ne
      (hO.1.2 ⟨0, by decide⟩ ⟨2, by decide⟩ (Or.inr (Or.inl rfl)))
      (hO.2 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
    have hbd : b < d := lt_of_le_of_ne
      (hO.1.2 ⟨1, by decide⟩ ⟨3, by decide⟩ (Or.inr (Or.inr rfl)))
      (hO.2 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide))
    have hcd : c < d := lt_of_le_of_ne
      (hO.1.2 ⟨2, by decide⟩ ⟨3, by decide⟩ (Or.inr (Or.inr rfl)))
      (hO.2 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
    have hbc_ne : b ≠ c := hO.2 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
    · have ⟨h1, h2, h3⟩ := poset2x2_bc_props ha0 hab hbc hcd hd1 hO hno1
      refine ⟨h1, h2, h3, ?_⟩
      rw [inducedLinExt_mk4_bc hab hbc hcd]
      decide
    · have ⟨h1, h2, h3⟩ := poset2x2_cb_props ha0 hac hcb hbd hd1 hO hno1
      refine ⟨h1, h2, h3, ?_⟩
      rw [inducedLinExt_mk4_cb hac hcb hbd]
      decide
  · refine ⟨proppEx2x2, witness2, hOp, hno1p, hOw, hno1w, ?_⟩
    have havg_p := (unitTimeAvg_poset2x2_bc (a := 1 / 7) (b := 2 / 7) (c := 3 / 7) (d := 4 / 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    have havg_w := (unitTimeAvg_poset2x2_bc (a := 0) (b := 1 / 5) (c := 2 / 5) (d := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    rw [hpropp_mk, hwit_mk, havg_p, havg_w]
    intro x
    match x with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => dsimp only [mk4]; norm_num

private theorem main_proved : type_of% @OMA.S_mo_327227.main :=
  ⟨part1_bijection, part2_flow, part3_homomesy, part4_poset2x2⟩

end OMA.P_mo_327227

theorem OMA.solution : type_of% @OMA.S_mo_327227.main := OMA.P_mo_327227.main_proved
