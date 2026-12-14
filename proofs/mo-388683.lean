import OMAStatements.S_mo_388683

namespace OMA.P_mo_388683

open OMA.S_mo_388683

/-! ### Part 0: Constructive helpers (zero `Classical.choice`) -/

private lemma dec_em (P : Prop) [Decidable P] : P ∨ ¬ P :=
  match inferInstanceAs (Decidable P) with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

private lemma antitone_tail {a : Nat} {xs : List Nat} (h : IsAntitone (a :: xs)) :
    IsAntitone xs := by
  cases xs with
  | nil => trivial
  | cons b rest => exact h.2

private lemma valid_tail {a : Nat} {xs : List Nat} (h : IsValidPart (a :: xs)) :
    IsValidPart xs :=
  ⟨fun p hp => h.1 p (List.mem_cons_of_mem a hp), antitone_tail h.2⟩

private lemma antitone_head_ge {a : Nat} {xs : List Nat} (h : IsAntitone (a :: xs)) :
    ∀ x ∈ xs, x ≤ a := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem =>
      have hle := ih h.2 x hmem
      have hba : b ≤ a := h.1
      omega

private lemma firstPart_le_of_cons {a : Nat} {xs : List Nat} (h : IsAntitone (a :: xs)) :
    firstPart xs ≤ a := by
  cases xs with
  | nil => exact Nat.zero_le a
  | cons b rest => exact h.1

private lemma getD_eq_getElem' (l : List Nat) (i : Nat) (h : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private lemma getD_eq_default' (l : List Nat) (i : Nat) (h : l.length ≤ i) :
    l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

private lemma getD_le_head {a : Nat} {xs : List Nat} (h : IsAntitone (a :: xs)) (i : Nat) :
    xs.getD i 0 ≤ a := by
  rcases dec_em (i < xs.length) with hlt | hge
  · have hmem : xs[i] ∈ xs := List.getElem_mem hlt
    have heq : xs.getD i 0 = xs[i] := getD_eq_getElem' _ _ hlt
    rw [heq]
    exact antitone_head_ge h _ hmem
  · have heq : xs.getD i 0 = 0 := getD_eq_default' _ _ (by omega)
    rw [heq]
    exact Nat.zero_le a

private lemma getD_eq_zero_of_ge {ps : List Nat} {i : Nat} (h : ps.length ≤ i) :
    ps.getD i 0 = 0 :=
  getD_eq_default' ps i h

private lemma colLen_cons (a : Nat) (xs : List Nat) (j : Nat) :
    colLen (a :: xs) j = (if j ≤ a then 1 else 0) + colLen xs j := by
  unfold colLen
  simp only [List.filter]
  rcases dec_em (j ≤ a) with hle | hgt
  · simp [hle]; omega
  · simp [hgt]

private lemma colLen_zero_of_gt {ps : List Nat} (h : IsAntitone ps) {j : Nat}
    (hgt : firstPart ps < j) :
    colLen ps j = 0 := by
  cases ps with
  | nil => rfl
  | cons a xs =>
    have ha : a < j := hgt
    have hall : ∀ x ∈ a :: xs, decide (j ≤ x) = false := by
      intro x hx
      have hxa : x ≤ a := by
        cases hx with
        | head => exact Nat.le_refl a
        | tail _ hm => exact antitone_head_ge h x hm
      simp [show ¬ (j ≤ x) by omega]
    unfold colLen
    have hfilt : ((a :: xs).filter (fun p => decide (j ≤ p))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [hall x hx]
      decide
    rw [hfilt]
    rfl

private lemma colLen_anti (ps : List Nat) {j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    colLen ps j₂ ≤ colLen ps j₁ := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    rw [colLen_cons, colLen_cons]
    rcases dec_em (j₂ ≤ a) with h2 | h2
    · have h1 : j₁ ≤ a := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · rcases dec_em (j₁ ≤ a) with h1 | h1 <;> simp only [h1, h2, ↓reduceIte] <;> omega

private lemma colLen_one_eq_length {ps : List Nat} (hpos : ∀ p ∈ ps, 0 < p) :
    colLen ps 1 = ps.length := by
  induction ps with
  | nil => rfl
  | cons a xs ih =>
    rw [colLen_cons]
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    simp only [ha, ↓reduceIte, List.length_cons]
    have hxs := ih (fun p hp => hpos p (List.mem_cons_of_mem a hp))
    omega

private lemma lt_colLen_iff {ps : List Nat} (h : IsValidPart ps) :
    ∀ i j : Nat, i < colLen ps (j + 1) ↔ j < ps.getD i 0 := by
  induction ps with
  | nil =>
    intro i j
    simp [colLen]
  | cons a xs ih =>
    intro i j
    have hxs := valid_tail h
    rw [colLen_cons]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      rcases dec_em (j + 1 ≤ a) with hle | hgt
      · simp only [hle, ↓reduceIte]
        constructor <;> intro _ <;> omega
      · simp only [hgt, ↓reduceIte]
        have hz : colLen xs (j + 1) = 0 := by
          apply colLen_zero_of_gt hxs.2
          have := firstPart_le_of_cons h.2
          omega
        rw [hz]
        constructor <;> intro _ <;> omega
    | succ i' =>
      simp only [List.getD_cons_succ]
      rcases dec_em (j + 1 ≤ a) with hle | hgt
      · simp only [hle, ↓reduceIte]
        have hih := ih hxs i' j
        omega
      · simp only [hgt, ↓reduceIte]
        have hz : colLen xs (j + 1) = 0 := by
          apply colLen_zero_of_gt hxs.2
          have := firstPart_le_of_cons h.2
          omega
        have hle' : xs.getD i' 0 ≤ a := getD_le_head h.2 i'
        rw [hz]
        constructor <;> intro _ <;> omega

private lemma conjParts_getD {ps : List Nat} (h : IsValidPart ps) (j : Nat) :
    (conjParts ps).getD j 0 = colLen ps (j + 1) := by
  unfold conjParts
  rcases dec_em (j < firstPart ps) with hlt | hge
  · have hlen : j < ((List.range (firstPart ps)).map (fun k => colLen ps (k + 1))).length := by
      simp [hlt]
    rw [getD_eq_getElem' _ _ hlen, List.getElem_map, List.getElem_range]
  · have hlen : ((List.range (firstPart ps)).map (fun k => colLen ps (k + 1))).length ≤ j := by
      simp; omega
    rw [getD_eq_default' _ _ hlen]
    exact (colLen_zero_of_gt h.2 (by omega)).symm

private lemma isAntitone_of_getD {l : List Nat}
    (h : ∀ i, i + 1 < l.length → l.getD (i + 1) 0 ≤ l.getD i 0) :
    IsAntitone l := by
  induction l with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · have h0 := h 0 (by simp)
        simpa using h0
      · apply ih
        intro i hi
        have h1 := h (i + 1) (by simp at hi ⊢; omega)
        simpa using h1

private lemma conjParts_valid {ps : List Nat} (h : IsValidPart ps) :
    IsValidPart (conjParts ps) := by
  constructor
  · intro p hp
    unfold conjParts at hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    have hlt : k < firstPart ps := List.mem_range.mp hk
    cases ps with
    | nil => simp [firstPart] at hlt
    | cons a xs =>
      rw [colLen_cons]
      have hle : k + 1 ≤ a := hlt
      simp only [hle, ↓reduceIte]
      omega
  · apply isAntitone_of_getD
    intro i _
    rw [conjParts_getD h (i + 1), conjParts_getD h i]
    exact colLen_anti ps (by omega)

private lemma nat_eq_of_lt_iff {x y : Nat} (h : ∀ j, j < x ↔ j < y) : x = y := by
  rcases dec_em (x < y) with hlt | hge
  · exfalso
    have := (h x).mpr hlt
    omega
  · rcases dec_em (y < x) with hlt2 | hge2
    · exfalso
      have := (h y).mp hlt2
      omega
    · omega

private lemma colLen_conjParts {ps : List Nat} (h : IsValidPart ps) (i : Nat) :
    colLen (conjParts ps) (i + 1) = ps.getD i 0 := by
  apply nat_eq_of_lt_iff
  intro j
  rw [lt_colLen_iff (conjParts_valid h) j i, conjParts_getD h j, lt_colLen_iff h i j]

private lemma list_eq_of_getD {l₁ l₂ : List Nat}
    (hlen : l₁.length = l₂.length) (hget : ∀ i, i < l₁.length → l₁.getD i 0 = l₂.getD i 0) :
    l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hg := hget i h1
  rw [getD_eq_getElem' l₁ i h1, getD_eq_getElem' l₂ i h2] at hg
  exact hg

private lemma conjParts_invol {ps : List Nat} (h : IsValidPart ps) :
    conjParts (conjParts ps) = ps := by
  have hvalid := conjParts_valid h
  have hlen : (conjParts (conjParts ps)).length = ps.length := by
    unfold conjParts
    rw [List.length_map, List.length_range]
    have hfp : firstPart ((List.range (firstPart ps)).map (fun k => colLen ps (k + 1))) =
        colLen ps 1 := by
      cases hps : ps with
      | nil => rfl
      | cons a xs =>
        have ha : 0 < a := h.1 a (by rw [hps]; exact List.mem_cons_self)
        have hfp_eq : firstPart (a :: xs) = a := rfl
        rw [hfp_eq]
        cases a with
        | zero => omega
        | succ a' =>
          simp [firstPart, List.range_succ_eq_map]
    rw [hfp]
    exact colLen_one_eq_length h.1
  apply list_eq_of_getD hlen
  intro i _
  rw [conjParts_getD hvalid i, colLen_conjParts h i]

private lemma sum_map_range_pad (f : Nat → Nat) :
    ∀ m n : Nat, m ≤ n → (∀ k, m ≤ k → f k = 0) →
      ((List.range n).map f).sum = ((List.range m).map f).sum := by
  intro m n hle hzero
  induction hle with
  | refl => rfl
  | @step n' hmn ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      hzero n' hmn, Nat.add_zero]
    exact ih

private lemma sum_map_range_succ_add (f : Nat → Nat) :
    ∀ a : Nat, ((List.range a).map (fun k => 1 + f k)).sum = a + ((List.range a).map f).sum := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    omega

private lemma size_conjParts {ps : List Nat} (h : IsValidPart ps) :
    size (conjParts ps) = size ps := by
  induction ps with
  | nil => rfl
  | cons a xs ih =>
    have hxs := valid_tail h
    unfold size conjParts
    have hfp : firstPart (a :: xs) = a := rfl
    rw [hfp]
    have hcongr : (List.range a).map (fun k => colLen (a :: xs) (k + 1)) =
        (List.range a).map (fun k => 1 + colLen xs (k + 1)) := by
      apply List.map_congr_left
      intro k hk
      have hka : k + 1 ≤ a := List.mem_range.mp hk
      rw [colLen_cons]
      simp [hka]
    rw [hcongr, sum_map_range_succ_add]
    have hpad : ((List.range a).map (fun k => colLen xs (k + 1))).sum =
        ((List.range (firstPart xs)).map (fun k => colLen xs (k + 1))).sum := by
      apply sum_map_range_pad _ (firstPart xs) a (firstPart_le_of_cons h.2)
      intro k hk
      exact colLen_zero_of_gt hxs.2 (by omega)
    rw [hpad]
    have hih : ((List.range (firstPart xs)).map (fun k => colLen xs (k + 1))).sum = xs.sum := ih hxs
    rw [hih, List.sum_cons]

private lemma nuT_conjParts {ps : List Nat} (h : IsValidPart ps) :
    nuT (conjParts ps) = -nuT ps := by
  unfold nuT
  rw [conjParts_invol h]
  omega

private lemma isTCore_conjParts_iff {ps : List Nat} (h : IsValidPart ps) (t : Nat) :
    IsTCore t (conjParts ps) ↔ IsTCore t ps := by
  have hsub : ∀ {qs : List Nat}, IsValidPart qs → IsTCore t qs → IsTCore t (conjParts qs) := by
    intro qs hqs hcore j i hj hi
    rw [conjParts_getD hqs j] at hi
    have hlt_j : j < qs.getD i 0 := (lt_colLen_iff hqs i j).mp hi
    have hlt_i : i < qs.length := by
      rcases dec_em (i < qs.length) with hlt | hge
      · exact hlt
      · rw [getD_eq_zero_of_ge (by omega)] at hlt_j
        omega
    have hhook : hookLen (conjParts qs) j i = hookLen qs i j := by
      unfold hookLen
      rw [conjParts_getD hqs j, colLen_conjParts hqs i]
      omega
    rw [hhook]
    exact hcore i j hlt_i hlt_j
  constructor
  · intro hc
    have := hsub (conjParts_valid h) hc
    rwa [conjParts_invol h] at this
  · exact hsub h

private lemma part1 (ps : List Nat) (h : IsValidPart ps) :
    IsValidPart (conjParts ps) ∧
    size (conjParts ps) = size ps ∧
    conjParts (conjParts ps) = ps ∧
    nuT (conjParts ps) = -nuT ps ∧
    (conjParts ps = ps → nuT ps = 0) ∧
    (∀ t : Nat, IsTCore t (conjParts ps) ↔ IsTCore t ps) := by
  refine ⟨conjParts_valid h, size_conjParts h, conjParts_invol h, nuT_conjParts h, ?_, ?_⟩
  · intro hself
    have hneg := nuT_conjParts h
    rw [hself] at hneg
    omega
  · exact isTCore_conjParts_iff h

/-! ### Part 2: The `ρ` operator, `3`-core invariance, and `k`-fold iteration formulas -/

private lemma rho_valid {ps : List Nat} (h : IsValidPart ps) :
    IsValidPart (rho ps) := by
  unfold rho
  constructor
  · intro p hp
    cases hp with
    | head => omega
    | tail _ hm => exact h.1 p hm
  · cases ps with
    | nil => trivial
    | cons a xs =>
      exact ⟨by simp [firstPart], h.2⟩

private lemma rho_firstPart (ps : List Nat) :
    firstPart (rho ps) = firstPart ps + 2 := rfl

private lemma rhoIter_valid {ps : List Nat} (h : IsValidPart ps) (k : Nat) :
    IsValidPart (rhoIter k ps) := by
  induction k with
  | zero => exact h
  | succ k ih => exact rho_valid ih

private lemma rhoIter_firstPart (ps : List Nat) (k : Nat) :
    firstPart (rhoIter k ps) = firstPart ps + 2 * k := by
  induction k with
  | zero => simp [rhoIter]
  | succ k ih =>
    simp only [rhoIter, rho_firstPart, ih]
    omega

private lemma rho_isTCore3_iff {ps : List Nat} (h : IsValidPart ps) :
    IsTCore 3 (rho ps) ↔ IsTCore 3 ps := by
  constructor
  · intro hcore i j hi hj
    have hlen : i + 1 < (rho ps).length := by simp [rho]; omega
    have hget : j < (rho ps).getD (i + 1) 0 := by simpa [rho] using hj
    have hhook : hookLen (rho ps) (i + 1) j = hookLen ps i j := by
      unfold hookLen
      have hg : (rho ps).getD (i + 1) 0 = ps.getD i 0 := rfl
      have hle : j + 1 ≤ firstPart ps + 2 := by
        have hjp : ps.getD i 0 ≤ firstPart ps := by
          cases ps with
          | nil => simp at hi
          | cons a xs =>
            cases i with
            | zero => simp [firstPart]
            | succ i' => exact getD_le_head h.2 i'
        omega
      have hc : colLen (rho ps) (j + 1) = 1 + colLen ps (j + 1) := by
        unfold rho; rw [colLen_cons]; simp [hle]
      rw [hg, hc]
      omega
    have hnd := hcore (i + 1) j hlen hget
    rwa [hhook] at hnd
  · intro hcore i j hi hj
    cases i with
    | zero =>
      have hj' : j < firstPart ps + 2 := by simpa [rho] using hj
      rcases dec_em (j < firstPart ps) with hlt | hge
      · cases hps : ps with
        | nil => simp [firstPart, hps] at hlt
        | cons a xs =>
          have ha_lt : j < a := by simpa [firstPart, hps] using hlt
          have hhook : hookLen (rho (a :: xs)) 0 j = hookLen (a :: xs) 0 j + 3 := by
            unfold hookLen rho
            have hg1 : ((firstPart (a :: xs) + 2) :: a :: xs).getD 0 0 = a + 2 := rfl
            have hg2 : (a :: xs).getD 0 0 = a := rfl
            have hc1 : colLen ((firstPart (a :: xs) + 2) :: a :: xs) (j + 1) =
                1 + colLen (a :: xs) (j + 1) := by
              rw [colLen_cons]; simp [firstPart]; omega
            have hc2 : 1 ≤ colLen (a :: xs) (j + 1) := by
              rw [colLen_cons]; simp [show j + 1 ≤ a by omega]
            rw [hg1, hg2, hc1]
            omega
          rw [hhook]
          intro hdiv
          have hdiv' : 3 ∣ hookLen (a :: xs) 0 j := by
            rcases hdiv with ⟨q, hq⟩
            exact ⟨q - 1, by omega⟩
          rw [hps] at hcore
          exact hcore 0 j (by simp) (by simpa using ha_lt) hdiv'
      · have hj_cases : j = firstPart ps ∨ j = firstPart ps + 1 := by omega
        rcases hj_cases with rfl | rfl
        · have hhook : hookLen (rho ps) 0 (firstPart ps) = 2 := by
            unfold hookLen rho
            have hg : ((firstPart ps + 2) :: ps).getD 0 0 = firstPart ps + 2 := rfl
            have hc : colLen ((firstPart ps + 2) :: ps) (firstPart ps + 1) = 1 := by
              rw [colLen_cons, colLen_zero_of_gt h.2 (by omega)]
              simp
            rw [hg, hc]
            omega
          rw [hhook]; decide
        · have hhook : hookLen (rho ps) 0 (firstPart ps + 1) = 1 := by
            unfold hookLen rho
            have hg : ((firstPart ps + 2) :: ps).getD 0 0 = firstPart ps + 2 := rfl
            have hc : colLen ((firstPart ps + 2) :: ps) (firstPart ps + 2) = 1 := by
              rw [colLen_cons, colLen_zero_of_gt h.2 (by omega)]
              simp
            rw [hg, hc]
            omega
          rw [hhook]; decide
    | succ i' =>
      have hi' : i' < ps.length := by simp [rho] at hi; omega
      have hj' : j < ps.getD i' 0 := by simpa [rho] using hj
      have hhook : hookLen (rho ps) (i' + 1) j = hookLen ps i' j := by
        unfold hookLen
        have hg : (rho ps).getD (i' + 1) 0 = ps.getD i' 0 := rfl
        have hle : j + 1 ≤ firstPart ps + 2 := by
          have hjp : ps.getD i' 0 ≤ firstPart ps := by
            cases ps with
            | nil => simp at hi'
            | cons a xs =>
              cases i' with
              | zero => simp [firstPart]
              | succ i'' => exact getD_le_head h.2 i''
          omega
        have hc : colLen (rho ps) (j + 1) = 1 + colLen ps (j + 1) := by
          unfold rho; rw [colLen_cons]; simp [hle]
        rw [hg, hc]
        omega
      rw [hhook]
      exact hcore i' j hi' hj'

private lemma rhoIter_isTCore3_iff {ps : List Nat} (h : IsValidPart ps) (k : Nat) :
    IsTCore 3 (rhoIter k ps) ↔ IsTCore 3 ps := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    simp only [rhoIter]
    rw [rho_isTCore3_iff (rhoIter_valid h k)]
    exact ih

private lemma conjParts_rho {ps : List Nat} (h : IsValidPart ps) :
    conjParts (rho ps) = (conjParts ps).map (· + 1) ++ [1, 1] := by
  unfold conjParts
  rw [rho_firstPart]
  have hrange : List.range (firstPart ps + 2) =
      List.range (firstPart ps) ++ [firstPart ps, firstPart ps + 1] := by
    rw [List.range_succ, List.range_succ, List.append_assoc]
    rfl
  rw [hrange, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have hlt : k < firstPart ps := List.mem_range.mp hk
    unfold rho
    rw [colLen_cons]
    simp only [Function.comp_apply, show k + 1 ≤ firstPart ps + 2 by omega, ↓reduceIte]
    omega
  · simp only [List.map_cons, List.map_nil]
    have h1 : colLen (rho ps) (firstPart ps + 1) = 1 := by
      unfold rho
      rw [colLen_cons, colLen_zero_of_gt h.2 (by omega)]
      simp
    have h2 : colLen (rho ps) (firstPart ps + 2) = 1 := by
      unfold rho
      rw [colLen_cons, colLen_zero_of_gt h.2 (by omega)]
      simp
    rw [h1, h2]

private lemma choose2_succ (p : Nat) :
    (p + 1) * p / 2 = p * (p - 1) / 2 + p := by
  cases p with
  | zero => rfl
  | succ m =>
    have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      rw [Nat.add_mul m 2 (m + 1), Nat.mul_add m m 1, Nat.add_mul m 1 m, Nat.one_mul, Nat.mul_one]
    have h2 : ((m + 1) * m + 2 * (m + 1)) / 2 = (m + 1) * m / 2 + (m + 1) := by
      rw [Nat.add_mul_div_left _ _ (by decide)]
    simpa [h1] using h2

private lemma eta_map_succ (l : List Nat) :
    eta (l.map (· + 1)) = eta l + l.sum := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    unfold eta at ih ⊢
    simp only [List.map_cons, List.sum_cons, Nat.add_sub_cancel]
    rw [choose2_succ p, ih]
    omega

private lemma eta_append (l₁ l₂ : List Nat) :
    eta (l₁ ++ l₂) = eta l₁ + eta l₂ := by
  unfold eta
  rw [List.map_append, List.sum_append]

private lemma two_mul_choose2 (m : Nat) :
    2 * (m * (m - 1) / 2) = m * (m - 1) := by
  have heven : 2 ∣ m * (m - 1) := by
    cases m with
    | zero => exact ⟨0, rfl⟩
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hdm : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      rcases dec_em (k % 2 = 0) with hev | hodd
      · refine ⟨(k + 1) * (k / 2), ?_⟩
        have hk : k = 2 * (k / 2) := by omega
        calc (k + 1) * k = (k + 1) * (2 * (k / 2)) := by rw [← hk]
          _ = 2 * ((k + 1) * (k / 2)) := by ac_rfl
      · refine ⟨(k / 2 + 1) * k, ?_⟩
        have hk1 : k + 1 = 2 * (k / 2 + 1) := by omega
        calc (k + 1) * k = 2 * (k / 2 + 1) * k := by rw [hk1]
          _ = 2 * ((k / 2 + 1) * k) := by ac_rfl
  exact Nat.mul_div_cancel' heven

private lemma two_mul_nuT_rho {ps : List Nat} (h : IsValidPart ps) :
    2 * nuT (rho ps) =
      2 * nuT ps - 2 * (size ps : Int) +
      ((firstPart ps : Int) + 2) * ((firstPart ps : Int) + 1) := by
  have heta1 : eta (rho ps) = (firstPart ps + 2) * (firstPart ps + 1) / 2 + eta ps := by
    unfold eta rho
    simp only [List.map_cons, List.sum_cons]
    rfl
  have heta2 : eta (conjParts (rho ps)) = eta (conjParts ps) + size ps := by
    rw [conjParts_rho h, eta_append, eta_map_succ]
    have h11 : eta [1, 1] = 0 := rfl
    have hsz : (conjParts ps).sum = size ps := size_conjParts h
    rw [h11, hsz, Nat.add_zero]
  have h2c : 2 * (((firstPart ps + 2) * (firstPart ps + 1) / 2 : Nat) : Int) =
      ((firstPart ps : Int) + 2) * ((firstPart ps : Int) + 1) := by
    have hnat := two_mul_choose2 (firstPart ps + 2)
    have hnat' : 2 * ((firstPart ps + 2) * (firstPart ps + 1) / 2) =
        (firstPart ps + 2) * (firstPart ps + 1) := by
      simpa using hnat
    have hint : ((2 * ((firstPart ps + 2) * (firstPart ps + 1) / 2) : Nat) : Int) =
        (((firstPart ps + 2) * (firstPart ps + 1) : Nat) : Int) := congrArg Nat.cast hnat'
    simpa [Int.natCast_mul, Int.natCast_add] using hint
  unfold nuT
  rw [heta1, heta2]
  simp only [Int.natCast_add]
  omega

private lemma size_rhoIter (ps : List Nat) (k : Nat) :
    size (rhoIter k ps) = size ps + k * firstPart ps + k * (k + 1) := by
  induction k with
  | zero => simp [rhoIter]
  | succ k ih =>
    have hstep : size (rhoIter (k + 1) ps) =
        size (rhoIter k ps) + firstPart (rhoIter k ps) + 2 := by
      simp only [rhoIter, rho, size, List.sum_cons]
      omega
    rw [hstep, ih, rhoIter_firstPart]
    rw [Nat.add_mul k 1 (firstPart ps), Nat.add_mul k 1 (k + 1 + 1), Nat.mul_add k (k + 1) 1, Nat.one_mul, Nat.mul_one]
    omega

private lemma six_mul_nuT_rhoIter {ps : List Nat} (h : IsValidPart ps) (k : Nat) :
    6 * nuT (rhoIter k ps) =
      6 * nuT ps - 6 * (k : Int) * (size ps : Int) +
      3 * (k : Int) * (firstPart ps : Int) * (firstPart ps : Int) +
      3 * (k : Int) * ((k : Int) + 2) * (firstPart ps : Int) +
      (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1) := by
  induction k with
  | zero => simp [rhoIter]
  | succ k ih =>
    have hstep2 := two_mul_nuT_rho (rhoIter_valid h k)
    have hstep6 : 6 * nuT (rhoIter (k + 1) ps) =
        6 * nuT (rhoIter k ps) - 6 * (size (rhoIter k ps) : Int) +
        3 * (((firstPart (rhoIter k ps) : Int) + 2) * ((firstPart (rhoIter k ps) : Int) + 1)) := by
      simp only [rhoIter]
      omega
    rw [hstep6, ih, size_rhoIter, rhoIter_firstPart]
    let s : Int := (size ps : Int)
    let f : Int := (firstPart ps : Int)
    let ki : Int := (k : Int)
    have hcast_sz : ((size ps + k * firstPart ps + k * (k + 1) : Nat) : Int) =
        s + ki * f + ki * (ki + 1) := by
      simp [s, f, ki, Int.natCast_add, Int.natCast_mul]
    have hcast_fp : ((firstPart ps + 2 * k : Nat) : Int) = f + 2 * ki := by
      simp [f, ki, Int.natCast_add, Int.natCast_mul]
    have hcast_k1 : ((k + 1 : Nat) : Int) = ki + 1 := by
      simp [ki, Int.natCast_add]
    rw [hcast_sz, hcast_fp, hcast_k1]

    have hquad :
        3 * ((f + 2 * ki + 2) * (f + 2 * ki + 1)) =
        3 * (f * f) + 12 * (ki * f) + 9 * f + 12 * (ki * ki) + 18 * ki + 6 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one]
      have h1 : f * (2 * ki) = 2 * (ki * f) := by ac_rfl
      have h2 : 2 * ki * f = 2 * (ki * f) := by ac_rfl
      have h3 : 2 * ki * (2 * ki) = 4 * (ki * ki) := by
        have : (2 : Int) * 2 = 4 := rfl
        rw [← this]; ac_rfl
      omega
    have hcub :
        (ki + 1) * (ki + 1 + 1) * (2 * (ki + 1) + 1) - ki * (ki + 1) * (2 * ki + 1) =
        6 * (ki * ki) + 12 * ki + 6 := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      have h1 : ki * ki * (2 * ki) = 2 * (ki * ki * ki) := by ac_rfl
      have h2 : ki * (2 * ki) = 2 * (ki * ki) := by ac_rfl
      omega
    have hlin :
        3 * (ki + 1) * (ki + 1 + 2) * f - 3 * ki * (ki + 2) * f =
        6 * (ki * f) + 9 * f := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one]
      have h1 : 3 * ki * ki * f = 3 * (ki * ki * f) := by ac_rfl
      have h2 : 3 * ki * 2 * f = 6 * (ki * f) := by
        have : (3 : Int) * 2 = 6 := rfl
        rw [← this]; ac_rfl
      have h3 : 3 * ki * f = 3 * (ki * f) := by ac_rfl
      omega
    have hsqf :
        3 * (ki + 1) * f * f - 3 * ki * f * f = 3 * (f * f) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
      omega
    have hsz :
        6 * (ki + 1) * s - 6 * ki * s = 6 * s := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
      omega
    have hstep_sz :
        6 * (s + ki * f + ki * (ki + 1)) = 6 * s + 6 * (ki * f) + 6 * (ki * ki) + 6 * ki := by
      simp only [Int.mul_add]
      omega
    -- Rewrite LHS and RHS cleanly via the exact difference identities
    change 6 * nuT ps - 6 * ki * s + 3 * ki * f * f + 3 * ki * (ki + 2) * f +
        ki * (ki + 1) * (2 * ki + 1) - 6 * (s + ki * f + ki * (ki + 1)) +
        3 * ((f + 2 * ki + 2) * (f + 2 * ki + 1)) =
      6 * nuT ps - 6 * (ki + 1) * s + 3 * (ki + 1) * f * f + 3 * (ki + 1) * (ki + 1 + 2) * f +
        (ki + 1) * (ki + 1 + 1) * (2 * (ki + 1) + 1)
    omega

private lemma part2 (ps : List Nat) (k : Nat) (h : IsValidPart ps) :
    IsValidPart (rhoIter k ps) ∧
    (IsTCore 3 (rhoIter k ps) ↔ IsTCore 3 ps) ∧
    size (rhoIter k ps) = size ps + k * firstPart ps + k * (k + 1) ∧
    6 * nuT (rhoIter k ps) =
      6 * nuT ps - 6 * (k : Int) * (size ps : Int) +
      3 * (k : Int) * (firstPart ps : Int) * (firstPart ps : Int) +
      3 * (k : Int) * ((k : Int) + 2) * (firstPart ps : Int) +
      (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1) ∧
    (∀ a : Nat, 1 ≤ a → conjParts ps = ps →
      size ps = a * (3 * a - 2) → firstPart ps = 3 * a - 2 →
      size (rhoIter k ps) = a * (3 * a - 2) + (3 * a - 1) * k + k * k ∧
      6 * nuT (rhoIter k ps) =
        3 * ((a : Int) - 2) * (3 * (a : Int) - 2) * (k : Int) +
        3 * (3 * (a : Int) - 2) * (k : Int) * ((k : Int) + 2) +
        (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1)) ∧
    (∀ a : Nat, conjParts ps = ps →
      size ps = a * (3 * a + 2) → firstPart ps = 3 * a →
      size (rhoIter k ps) = a * (3 * a + 2) + (3 * a + 1) * k + k * k ∧
      6 * nuT (rhoIter k ps) =
        3 * (a : Int) * (3 * (a : Int) - 4) * (k : Int) +
        9 * (a : Int) * (k : Int) * ((k : Int) + 2) +
        (k : Int) * ((k : Int) + 1) * (2 * (k : Int) + 1)) := by
  refine ⟨rhoIter_valid h k, rhoIter_isTCore3_iff h k, size_rhoIter ps k,
    six_mul_nuT_rhoIter h k, ?_, ?_⟩
  · intro a ha hself hsz hfp
    have hnu0 : nuT ps = 0 := (part1 ps h).2.2.2.2.1 hself
    constructor
    · rw [size_rhoIter, hsz, hfp]
      have h1 : k * (3 * a - 2) + k * (k + 1) = (3 * a - 1) * k + k * k := by
        rw [Nat.mul_comm k (3 * a - 2), Nat.mul_add, Nat.mul_one]
        have h3a : (3 * a - 2) * k + k = (3 * a - 1) * k := by
          have : 3 * a - 1 = (3 * a - 2) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega
      omega
    · rw [six_mul_nuT_rhoIter h k, hnu0, hsz, hfp]
      have hfp_int : ((3 * a - 2 : Nat) : Int) = 3 * (a : Int) - 2 := by omega
      have hsz_int : ((a * (3 * a - 2) : Nat) : Int) = (a : Int) * (3 * (a : Int) - 2) := by
        rw [Int.natCast_mul, hfp_int]
      rw [hsz_int, hfp_int]
      let ai : Int := (a : Int)
      let ki : Int := (k : Int)
      let f : Int := 3 * ai - 2
      have h1 : -(6 * ki * (ai * f)) + 3 * ki * f * f = 3 * (ai - 2) * f * ki := by
        have hdiff : f - 2 * ai = ai - 2 := by dsimp [f]; omega
        have hmul6 : 3 * ki * f * (2 * ai) = 6 * ki * (ai * f) := by
          have : (3 : Int) * 2 = 6 := rfl
          rw [← this]; ac_rfl
        have hsub : 3 * ki * f * (f - 2 * ai) = 3 * ki * f * f - 6 * ki * (ai * f) := by
          rw [Int.mul_sub, hmul6]
        have hcomm : 3 * ki * f * (ai - 2) = 3 * (ai - 2) * f * ki := by ac_rfl
        rw [← hcomm, ← hdiff, hsub]
        omega
      have h2 : 3 * ki * (ki + 2) * f = 3 * f * ki * (ki + 2) := by ac_rfl
      change 6 * 0 - 6 * ki * (ai * f) + 3 * ki * f * f + 3 * ki * (ki + 2) * f +
          ki * (ki + 1) * (2 * ki + 1) =
        3 * (ai - 2) * f * ki + 3 * f * ki * (ki + 2) + ki * (ki + 1) * (2 * ki + 1)
      omega
  · intro a hself hsz hfp
    have hnu0 : nuT ps = 0 := (part1 ps h).2.2.2.2.1 hself
    constructor
    · rw [size_rhoIter, hsz, hfp]
      rw [Nat.mul_comm k (3 * a), Nat.mul_add k k 1, Nat.mul_one, Nat.add_mul (3 * a) 1 k, Nat.one_mul]
      omega
    · rw [six_mul_nuT_rhoIter h k, hnu0, hsz, hfp]
      have hfp_int : ((3 * a : Nat) : Int) = 3 * (a : Int) := by simp [Int.natCast_mul]
      have hsz_int : ((a * (3 * a + 2) : Nat) : Int) = (a : Int) * (3 * (a : Int) + 2) := by
        simp [Int.natCast_mul, Int.natCast_add]
      rw [hsz_int, hfp_int]
      let ai : Int := (a : Int)
      let ki : Int := (k : Int)
      have h1 : -(6 * ki * (ai * (3 * ai + 2))) + 3 * ki * (3 * ai) * (3 * ai) =
          3 * ai * (3 * ai - 4) * ki := by
        have hA : ki * (ai * (3 * ai)) = 3 * (ai * ai * ki) := by ac_rfl
        have hB : ki * (ai * 2) = 2 * (ai * ki) := by ac_rfl
        have hL1 : 6 * ki * (ai * (3 * ai + 2)) = 18 * (ai * ai * ki) + 12 * (ai * ki) := by
          rw [Int.mul_add ai, Int.mul_assoc 6, Int.mul_add ki, hA, hB, Int.mul_add]
          omega
        have hL2 : 3 * ki * (3 * ai) * (3 * ai) = 27 * (ai * ai * ki) := by
          have : (3 : Int) * 3 * 3 = 27 := rfl
          rw [← this]; ac_rfl
        have hR : 3 * ai * (3 * ai - 4) * ki = 9 * (ai * ai * ki) - 12 * (ai * ki) := by
          rw [Int.mul_sub, Int.sub_mul]
          have hC : 3 * ai * (3 * ai) * ki = 9 * (ai * ai * ki) := by
            have : (3 : Int) * 3 = 9 := rfl
            rw [← this]; ac_rfl
          have hD : 3 * ai * 4 * ki = 12 * (ai * ki) := by
            have : (3 : Int) * 4 = 12 := rfl
            rw [← this]; ac_rfl
          rw [hC, hD]
        rw [hL1, hL2, hR]
        omega
      have h2 : 3 * ki * (ki + 2) * (3 * ai) = 9 * ai * ki * (ki + 2) := by
        have : (3 : Int) * 3 = 9 := rfl
        rw [← this]; ac_rfl
      change 6 * 0 - 6 * ki * (ai * (3 * ai + 2)) + 3 * ki * (3 * ai) * (3 * ai) +
          3 * ki * (ki + 2) * (3 * ai) + ki * (ki + 1) * (2 * ki + 1) =
        3 * ai * (3 * ai - 4) * ki + 9 * ai * ki * (ki + 2) + ki * (ki + 1) * (2 * ki + 1)
      omega

/-! ### Part 3: Staircase `2`-cores (`δ_m`) -/

private lemma staircase_length (m : Nat) : (staircase m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [staircase, ih]

private lemma staircase_getD (m i : Nat) :
    (staircase m).getD i 0 = m - i := by
  induction m generalizing i with
  | zero => simp [staircase]
  | succ m ih =>
    cases i with
    | zero => simp [staircase]
    | succ i' =>
      simp only [staircase, List.getD_cons_succ, ih]
      omega

private lemma staircase_valid (m : Nat) : IsValidPart (staircase m) := by
  induction m with
  | zero => exact ⟨(fun _ h => by cases h), trivial⟩
  | succ m ih =>
    constructor
    · intro p hp
      cases hp with
      | head => omega
      | tail _ hm => exact ih.1 p hm
    · cases m with
      | zero => trivial
      | succ m' => exact ⟨by omega, ih.2⟩

private lemma staircase_colLen (m j : Nat) (hj : 1 ≤ j) :
    colLen (staircase m) j = m + 1 - j := by
  induction m with
  | zero => simp [staircase, colLen]; omega
  | succ m ih =>
    simp only [staircase]
    rw [colLen_cons, ih]
    rcases dec_em (j ≤ m + 1) with hle | hgt
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hgt, ↓reduceIte]; omega

private lemma staircase_self_conj (m : Nat) :
    conjParts (staircase m) = staircase m := by
  have hfp : firstPart (staircase m) = m := by
    cases m <;> rfl
  have hlen : (conjParts (staircase m)).length = (staircase m).length := by
    unfold conjParts
    rw [List.length_map, List.length_range, hfp, staircase_length]
  apply list_eq_of_getD hlen
  intro i hi
  rw [conjParts_getD (staircase_valid m) i, staircase_colLen m (i + 1) (by omega), staircase_getD]
  omega

private lemma staircase_isTCore2 (m : Nat) :
    IsTCore 2 (staircase m) := by
  intro i j hi hj
  rw [staircase_length] at hi
  rw [staircase_getD] at hj
  have hhook : hookLen (staircase m) i j = 2 * (m - i - j - 1) + 1 := by
    unfold hookLen
    rw [staircase_getD, staircase_colLen m (j + 1) (by omega)]
    omega
  rw [hhook]
  rintro ⟨q, hq⟩
  omega

private lemma staircase_size (m : Nat) :
    2 * size (staircase m) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : size (staircase (m + 1)) = (m + 1) + size (staircase m) := rfl
    rw [hstep, Nat.mul_add, ih, Nat.add_mul m 1 (m + 1 + 1), Nat.mul_add m (m + 1) 1, Nat.one_mul, Nat.mul_one]
    omega

private lemma part3 (m : Nat) :
    IsValidPart (staircase m) ∧
    conjParts (staircase m) = staircase m ∧
    IsTCore 2 (staircase m) ∧
    2 * size (staircase m) = m * (m + 1) ∧
    nuT (staircase m) = 0 := by
  have hv := staircase_valid m
  have hsc := staircase_self_conj m
  exact ⟨hv, hsc, staircase_isTCore2 m, staircase_size m, (part1 _ hv).2.2.2.2.1 hsc⟩

/-! ### Part 4: Non-degenerate separating witness `ρ([1]) = [3, 1]` -/

private lemma part4 :
    IsValidPart (rho [1]) ∧
    IsTCore 3 (rho [1]) ∧
    nuT (rho [1]) = 2 ∧
    ¬ IsTCore 2 (rho [1]) := by
  have hv1 : IsValidPart [1] := ⟨(fun p hp => by cases hp with | head => decide | tail _ h => cases h), trivial⟩
  have hc1 : IsTCore 3 [1] := by
    intro i j hi hj
    cases i with
    | zero =>
      cases j with
      | zero => decide
      | succ j' => simp at hj
    | succ i' => simp at hi
  refine ⟨rho_valid hv1, (rho_isTCore3_iff hv1).mpr hc1, rfl, ?_⟩
  intro h2
  have h := h2 0 1 (by decide) (by decide)
  exact h ⟨1, rfl⟩

end OMA.P_mo_388683

theorem OMA.solution : type_of% @OMA.S_mo_388683.main :=
  ⟨OMA.P_mo_388683.part1,
   OMA.P_mo_388683.part2,
   OMA.P_mo_388683.part3,
   OMA.P_mo_388683.part4⟩
