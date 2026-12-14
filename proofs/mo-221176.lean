import OMAStatements.S_mo_221176

namespace OMA.P_mo_221176

open OMA.S_mo_221176

/-! ### Part 1: Kashiwara crystal operator specifications and inverse laws -/

private theorem sig_cons_eq (i : Nat) (x : Nat) (xs : List Nat) :
    sig i (x :: xs) =
      if x == i then ((sig i xs).1 + 1, (sig i xs).2)
      else if x == i + 1 then ((sig i xs).1 - 1, if (sig i xs).1 == 0 then (sig i xs).2 + 1 else (sig i xs).2)
      else sig i xs := rfl

private theorem crystalE_spec (i : Nat) (w : List Nat) :
    ((sig i w).2 = 0 → crystalE i w = none) ∧
    (0 < (sig i w).2 → ∃ w', crystalE i w = some w' ∧
      (sig i w').1 = (sig i w).1 + 1 ∧ (sig i w').2 + 1 = (sig i w).2) := by
  induction w with
  | nil =>
    exact ⟨fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | cons x xs ih =>
    by_cases hxi : x = i
    · have hne : (x == i + 1) = false := beq_false_of_ne (by omega)
      have heq : (x == i) = true := beq_iff_eq.mpr hxi
      simp only [sig, heq, crystalE, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff]
      constructor
      · intro h0
        exact ih.1 h0
      · intro hpos
        obtain ⟨ys, hys, ha, hb⟩ := ih.2 hpos
        refine ⟨x :: ys, by rw [hys]; rfl, ?_, ?_⟩
        · simp only [sig, heq, ↓reduceIte, ha]
        · simp only [sig, heq, ↓reduceIte, hb]
    · by_cases hxip1 : x = i + 1
      · subst hxip1
        have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
        have heq : (i + 1 == i + 1) = true := beq_self_eq_true (i + 1)
        by_cases ha0 : (sig i xs).1 = 0
        · have ha_beq : ((sig i xs).1 == 0) = true := beq_iff_eq.mpr ha0
          simp only [sig, hne, heq, crystalE, Bool.true_and, ha_beq, ↓reduceIte]
          constructor
          · intro h0; simp at h0
          · intro _
            refine ⟨i :: xs, rfl, ?_, ?_⟩
            · simp only [sig, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, ha0]
            · simp only [sig, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        · have ha_beq : ((sig i xs).1 == 0) = false := beq_false_of_ne ha0
          simp only [sig, hne, heq, crystalE, Bool.true_and, ha_beq, ↓reduceIte,
                     Bool.false_eq_true, Option.map_eq_none_iff]
          constructor
          · intro h0; exact ih.1 h0
          · intro hpos
            obtain ⟨ys, hys, ha, hb⟩ := ih.2 hpos
            refine ⟨(i + 1) :: ys, by rw [hys]; rfl, ?_, ?_⟩
            · simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte, ha]
              omega
            · have hne0 : ((sig i xs).1 + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte, ha, hne0, hb]
      · have hne1 : (x == i) = false := beq_false_of_ne hxi
        have hne2 : (x == i + 1) = false := beq_false_of_ne hxip1
        simp only [sig, hne1, hne2, crystalE, Bool.false_and, ↓reduceIte,
                   Bool.false_eq_true, Option.map_eq_none_iff]
        constructor
        · intro h0; exact ih.1 h0
        · intro hpos
          obtain ⟨ys, hys, ha, hb⟩ := ih.2 hpos
          refine ⟨x :: ys, by rw [hys]; rfl, ?_, ?_⟩
          · simp only [sig, hne1, hne2, Bool.false_eq_true, ↓reduceIte, ha]
          · simp only [sig, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hb]

private theorem crystalFAux_spec (i opens : Nat) (w : List Nat) :
    ((sig i w).1 ≤ opens → crystalFAux i opens w = none) ∧
    (opens < (sig i w).1 → ∃ w', crystalFAux i opens w = some w' ∧
      (sig i w').1 + 1 = (sig i w).1 ∧ (sig i w').2 = (sig i w).2 + 1) := by
  induction w generalizing opens with
  | nil =>
    exact ⟨fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | cons x xs ih =>
    by_cases hxi : x = i
    · have heq : (x == i) = true := beq_iff_eq.mpr hxi
      have hne : (x == i + 1) = false := beq_false_of_ne (by omega)

      have heq_ip1 : (i + 1 == i + 1) = true := beq_self_eq_true (i + 1)
      have hne_ip1 : (i + 1 == i) = false := beq_false_of_ne (by omega)
      by_cases hop : opens = 0
      · subst hop
        have hgt : decide (0 > 0) = false := by decide
        have hop0 : (0 == 0) = true := rfl
        have ih0 := ih 0
        constructor
        · intro hle
          simp only [sig, heq, ↓reduceIte] at hle
          omega
        · intro _
          by_cases hxs : (sig i xs).1 = 0
          · have hnone : crystalFAux i 0 xs = none := ih0.1 (by omega)
            simp only [crystalFAux, hne, heq, hgt, Bool.true_and, hop0, Bool.false_eq_true,
                       ↓reduceIte, hnone]
            refine ⟨(i + 1) :: xs, rfl, ?_, ?_⟩
            · simp only [sig, hne_ip1, heq_ip1, heq, Bool.false_eq_true, ↓reduceIte, hxs]
            · simp only [sig, hne_ip1, heq_ip1, heq, Bool.false_eq_true, ↓reduceIte, hxs, beq_self_eq_true]
          · have hlt : 0 < (sig i xs).1 := Nat.pos_of_ne_zero hxs
            obtain ⟨ys, hys, ha, hb⟩ := ih0.2 hlt
            simp only [crystalFAux, hne, heq, hgt, Bool.true_and, Bool.false_eq_true,
                       ↓reduceIte, hys]
            refine ⟨x :: ys, rfl, ?_, ?_⟩
            · simp only [sig, heq, ↓reduceIte, ha]
            · simp only [sig, heq, ↓reduceIte, hb]
      · have hgt : decide (opens > 0) = true := decide_eq_true (Nat.pos_of_ne_zero hop)
        have hop0 : (opens == 0) = false := beq_false_of_ne hop
        have ih1 := ih (opens - 1)
        constructor
        · intro hle
          simp only [sig, heq, ↓reduceIte] at hle
          have hnone : crystalFAux i (opens - 1) xs = none := ih1.1 (by omega)
          simp only [crystalFAux, hne, heq, hgt, Bool.true_and, hop0, Bool.false_eq_true,
                     ↓reduceIte, hnone, Bool.and_false]
        · intro hlt
          simp only [sig, heq, ↓reduceIte] at hlt
          obtain ⟨ys, hys, ha, hb⟩ := ih1.2 (by omega)
          simp only [crystalFAux, hne, heq, hgt, Bool.true_and, Bool.false_eq_true,
                     ↓reduceIte, hys]
          refine ⟨x :: ys, rfl, ?_, ?_⟩
          · simp only [sig, heq, ↓reduceIte, ha]
          · simp only [sig, heq, ↓reduceIte, hb]
    · by_cases hxip1 : x = i + 1
      · subst hxip1
        have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
        have heq : (i + 1 == i + 1) = true := beq_self_eq_true (i + 1)
        have ih1 := ih (opens + 1)
        constructor
        · intro hle
          simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte] at hle
          have hnone : crystalFAux i (opens + 1) xs = none := ih1.1 (by omega)
          simp only [crystalFAux, heq, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnone]
        · intro hlt
          simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte] at hlt
          obtain ⟨ys, hys, ha, hb⟩ := ih1.2 (by omega)
          simp only [crystalFAux, heq, ↓reduceIte, hys]
          refine ⟨(i + 1) :: ys, rfl, ?_, ?_⟩
          · simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte]; omega
          · have hne0 : ((sig i ys).1 == 0) = false := beq_false_of_ne (by omega)
            have hne_xs0 : ((sig i xs).1 == 0) = false := beq_false_of_ne (by omega)
            simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte, hne0, hne_xs0, hb]
      · have hne1 : (x == i) = false := beq_false_of_ne hxi
        have hne2 : (x == i + 1) = false := beq_false_of_ne hxip1
        have ih0 := ih opens
        constructor
        · intro hle
          simp only [sig, hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hle
          have hnone : crystalFAux i opens xs = none := ih0.1 hle
          simp only [crystalFAux, hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnone]
        · intro hlt
          simp only [sig, hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hlt
          obtain ⟨ys, hys, ha, hb⟩ := ih0.2 hlt
          simp only [crystalFAux, hne2, hne1, Bool.false_eq_true, ↓reduceIte, Bool.false_and, hys]
          refine ⟨x :: ys, rfl, ?_, ?_⟩
          · simp only [sig, hne1, hne2, Bool.false_eq_true, ↓reduceIte, ha]
          · simp only [sig, hne1, hne2, Bool.false_eq_true, ↓reduceIte, hb]

private theorem crystalFAux_crystalE (i opens : Nat) (w w' : List Nat)
    (hle : opens ≤ (sig i w).1) (he : crystalE i w = some w') :
    crystalFAux i opens w' = some w := by
  induction w generalizing opens w' with
  | nil => simp [crystalE] at he
  | cons x xs ih =>
    by_cases hcond : x = i + 1 ∧ (sig i xs).1 = 0
    · rcases hcond with ⟨rfl, ha0⟩
      have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
      have heq : (i + 1 == i + 1) = true := beq_self_eq_true (i + 1)
      have ha_beq : ((sig i xs).1 == 0) = true := beq_iff_eq.mpr ha0
      simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte, ha0] at hle
      have hop : opens = 0 := by omega
      subst hop
      simp only [crystalE, heq, ha_beq, Bool.and_self, ↓reduceIte, Option.some.injEq] at he
      subst he
      have hnone : crystalFAux i 0 xs = none := (crystalFAux_spec i 0 xs).1 (by omega)
      simp [crystalFAux, hnone]
    · have hcond_b : (x == i + 1 && (sig i xs).1 == 0) = false := by
        by_cases hx : x = i + 1
        · subst hx
          have hne0 : (sig i xs).1 ≠ 0 := fun h => hcond ⟨rfl, h⟩
          simp [beq_false_of_ne hne0]
        · simp [beq_false_of_ne hx]
      simp only [crystalE, hcond_b, Bool.false_eq_true, ↓reduceIte] at he
      cases hsub : crystalE i xs with
      | none => rw [hsub] at he; simp at he
      | some ys =>
        rw [hsub] at he
        simp only [Option.map_some, Option.some.injEq] at he
        subst he
        by_cases hxi : x = i
        · have heq : (x == i) = true := beq_iff_eq.mpr hxi
          have hne : (x == i + 1) = false := beq_false_of_ne (by omega)
          have ih_ys := ih (opens - 1) ys (by simp [sig, heq] at hle; omega) hsub
          by_cases hop : opens = 0
          · subst hop
            simp [crystalFAux, hne, heq, ih_ys]
          · have hgt : decide (opens > 0) = true := decide_eq_true (Nat.pos_of_ne_zero hop)
            simp [crystalFAux, hne, heq, hgt, ih_ys]
        · by_cases hxip1 : x = i + 1
          · subst hxip1
            have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
            have heq : (i + 1 == i + 1) = true := beq_self_eq_true (i + 1)
            have hne0 : (sig i xs).1 ≠ 0 := fun h => hcond ⟨rfl, h⟩
            simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte] at hle
            have ih_ys := ih (opens + 1) ys (by omega) hsub
            simp [crystalFAux, ih_ys]
          · have hne1 : (x == i) = false := beq_false_of_ne hxi
            have hne2 : (x == i + 1) = false := beq_false_of_ne hxip1
            simp only [sig, hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hle
            have ih_ys := ih opens ys hle hsub
            simp [crystalFAux, hne1, hne2, ih_ys]

private theorem crystalE_crystalFAux (i opens : Nat) (w w' : List Nat)
    (hf : crystalFAux i opens w = some w') :
    crystalE i w' = some w := by
  induction w generalizing opens w' with
  | nil => simp [crystalFAux] at hf
  | cons x xs ih =>
    have hlt : opens < (sig i (x :: xs)).1 := by
      by_cases hlt' : opens < (sig i (x :: xs)).1
      · exact hlt'
      · have hnone := (crystalFAux_spec i opens (x :: xs)).1 (Nat.le_of_not_lt hlt')
        rw [hnone] at hf
        simp at hf
    by_cases hxi : x = i
    · have heq : (x == i) = true := beq_iff_eq.mpr hxi
      have hne : (x == i + 1) = false := beq_false_of_ne (by omega)
      by_cases hop : opens = 0
      · subst hop
        by_cases hxs : (sig i xs).1 = 0
        · have hnone : crystalFAux i 0 xs = none := (crystalFAux_spec i 0 xs).1 (by omega)
          simp [crystalFAux, heq, hne, hnone] at hf
          subst hf
          have hxs_beq : ((sig i xs).1 == 0) = true := beq_iff_eq.mpr hxs
          simp [crystalE, hxs_beq, hxi]
        · have hlt_xs : 0 < (sig i xs).1 := Nat.pos_of_ne_zero hxs
          obtain ⟨ys, hys, _, _⟩ := (crystalFAux_spec i 0 xs).2 hlt_xs
          simp [crystalFAux, heq, hne, hys] at hf
          subst hf
          have ih_ys := ih 0 ys hys
          simp [crystalE, hne, ih_ys]
      · have hgt : decide (opens > 0) = true := decide_eq_true (Nat.pos_of_ne_zero hop)
        simp only [sig, heq, ↓reduceIte] at hlt
        obtain ⟨ys, hys, _, _⟩ := (crystalFAux_spec i (opens - 1) xs).2 (by omega)
        simp [crystalFAux, hne, heq, hgt, hys] at hf
        subst hf
        have ih_ys := ih (opens - 1) ys hys
        simp [crystalE, hne, ih_ys]
    · by_cases hxip1 : x = i + 1
      · subst hxip1
        have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
        have heq : (i + 1 == i + 1) = true := beq_self_eq_true (i + 1)
        simp only [sig, hne, heq, Bool.false_eq_true, ↓reduceIte] at hlt
        obtain ⟨ys, hys, ha, _⟩ := (crystalFAux_spec i (opens + 1) xs).2 (by omega)
        simp [crystalFAux, hys] at hf
        subst hf
        have ih_ys := ih (opens + 1) ys hys
        have hne0 : ((sig i ys).1 == 0) = false := beq_false_of_ne (by omega)
        simp [crystalE, hne0, ih_ys]
      · have hne1 : (x == i) = false := beq_false_of_ne hxi
        have hne2 : (x == i + 1) = false := beq_false_of_ne hxip1
        simp only [sig, hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hlt
        obtain ⟨ys, hys, _, _⟩ := (crystalFAux_spec i opens xs).2 hlt
        simp [crystalFAux, hne1, hne2, hys] at hf
        subst hf
        have ih_ys := ih opens ys hys
        simp [crystalE, hne2, ih_ys]

private theorem part1_crystalE (i : Nat) (w w' : List Nat) (h : crystalE i w = some w') :
    (sig i w').1 = (sig i w).1 + 1 ∧ (sig i w').2 + 1 = (sig i w).2 ∧
    crystalF i w' = some w := by
  have hpos : 0 < (sig i w).2 := by
    by_cases h0 : (sig i w).2 = 0
    · have hnone := (crystalE_spec i w).1 h0
      rw [hnone] at h; simp at h
    · exact Nat.pos_of_ne_zero h0
  obtain ⟨u, hu, ha, hb⟩ := (crystalE_spec i w).2 hpos
  rw [hu] at h
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨ha, hb, crystalFAux_crystalE i 0 w u (Nat.zero_le _) hu⟩

private theorem part1_crystalF (i : Nat) (w w' : List Nat) (h : crystalF i w = some w') :
    (sig i w').1 + 1 = (sig i w).1 ∧ (sig i w').2 = (sig i w).2 + 1 ∧
    crystalE i w' = some w := by
  have hpos : 0 < (sig i w).1 := by
    by_cases h0 : (sig i w).1 = 0
    · have hnone := (crystalFAux_spec i 0 w).1 (Nat.le_of_eq h0)
      change crystalFAux i 0 w = some w' at h
      rw [hnone] at h; simp at h
    · exact Nat.pos_of_ne_zero h0
  obtain ⟨u, hu, ha, hb⟩ := (crystalFAux_spec i 0 w).2 hpos
  change crystalFAux i 0 w = some w' at h
  rw [hu] at h
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨ha, hb, crystalE_crystalFAux i 0 w u hu⟩

/-! ### Part 2: Universal Coxeter involution, far-commutativity, and weight-swap -/

private theorem iterOpt_E_spec (i n : Nat) (w : List Nat) (hn : n ≤ (sig i w).2) :
    (sig i (iterOpt (crystalE i) n w)).1 = (sig i w).1 + n ∧
    (sig i (iterOpt (crystalE i) n w)).2 + n = (sig i w).2 ∧
    iterOpt (crystalF i) n (iterOpt (crystalE i) n w) = w := by
  induction n generalizing w with
  | zero => simp [iterOpt]
  | succ m ih =>
    have hpos : 0 < (sig i w).2 := by omega
    obtain ⟨w1, hw1, ha1, hb1⟩ := (crystalE_spec i w).2 hpos
    have hf1 : crystalF i w1 = some w := crystalFAux_crystalE i 0 w w1 (Nat.zero_le _) hw1
    obtain ⟨ha_m, hb_m, hinv_m⟩ := ih w1 (by omega)
    have hiter_eq : iterOpt (crystalE i) (m + 1) w = iterOpt (crystalE i) m w1 := by
      simp [iterOpt, hw1]
    rw [hiter_eq]
    refine ⟨by omega, by omega, ?_⟩
    have hsnoc : ∀ (op : List Nat → Option (List Nat)) k z,
        iterOpt op (k + 1) z = match op (iterOpt op k z) with | some z' => z' | none => iterOpt op k z := by
      intro op k
      induction k with
      | zero => intro z; simp only [iterOpt]; cases op z <;> rfl
      | succ r ihr =>
        intro z
        cases hopz : op z with
        | none => simp [iterOpt, hopz]
        | some z1 =>
          simp only [iterOpt, hopz]
          exact ihr z1
    rw [hsnoc, hinv_m, hf1]

private theorem iterOpt_F_spec (i n : Nat) (w : List Nat) (hn : n ≤ (sig i w).1) :
    (sig i (iterOpt (crystalF i) n w)).1 + n = (sig i w).1 ∧
    (sig i (iterOpt (crystalF i) n w)).2 = (sig i w).2 + n ∧
    iterOpt (crystalE i) n (iterOpt (crystalF i) n w) = w := by
  induction n generalizing w with
  | zero => simp [iterOpt]
  | succ m ih =>
    have hpos : 0 < (sig i w).1 := by omega
    obtain ⟨w1, hw1, ha1, hb1⟩ := (crystalFAux_spec i 0 w).2 hpos
    have hfw1 : crystalF i w = some w1 := hw1
    have he1 : crystalE i w1 = some w := crystalE_crystalFAux i 0 w w1 hw1
    obtain ⟨ha_m, hb_m, hinv_m⟩ := ih w1 (by omega)
    have hiter_eq : iterOpt (crystalF i) (m + 1) w = iterOpt (crystalF i) m w1 := by
      simp [iterOpt, hfw1]
    rw [hiter_eq]
    refine ⟨by omega, by omega, ?_⟩
    have hsnoc : ∀ (op : List Nat → Option (List Nat)) k z,
        iterOpt op (k + 1) z = match op (iterOpt op k z) with | some z' => z' | none => iterOpt op k z := by
      intro op k
      induction k with
      | zero => intro z; simp only [iterOpt]; cases op z <;> rfl
      | succ r ihr =>
        intro z
        cases hopz : op z with
        | none => simp [iterOpt, hopz]
        | some z1 =>
          simp only [iterOpt, hopz]
          exact ihr z1
    rw [hsnoc, hinv_m, he1]

private theorem reflectWord_invol (i : Nat) (w : List Nat) :
    reflectWord i (reflectWord i w) = w := by
  simp only [reflectWord]
  by_cases hle : (sig i w).1 ≤ (sig i w).2
  · simp only [hle, ↓reduceIte]
    obtain ⟨ha, hb, hinv⟩ := iterOpt_E_spec i ((sig i w).2 - (sig i w).1) w (Nat.sub_le _ _)
    have hle2 : ¬ ((sig i (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w)).1 ≤
                   (sig i (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w)).2) ∨
                (sig i w).1 = (sig i w).2 := by omega
    rcases hle2 with hgt | heq
    · have hgt' : ¬ ((sig i (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w)).1 ≤
                     (sig i (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w)).2) := hgt
      simp only [hgt', ↓reduceIte]
      have hdiff : (sig i (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w)).1 -
                   (sig i (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w)).2 =
                   (sig i w).2 - (sig i w).1 := by omega
      rw [hdiff, hinv]
    · have hdiff : (sig i w).2 - (sig i w).1 = 0 := by omega
      simp [hdiff, iterOpt]; intro hlt; omega
  · simp only [hle, ↓reduceIte]
    obtain ⟨ha, hb, hinv⟩ := iterOpt_F_spec i ((sig i w).1 - (sig i w).2) w (Nat.sub_le _ _)
    have hle2 : (sig i (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w)).1 ≤
                (sig i (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w)).2 := by omega
    simp only [hle2, ↓reduceIte]
    have hdiff : (sig i (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w)).2 -
                 (sig i (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w)).1 =
                 (sig i w).1 - (sig i w).2 := by omega
    rw [hdiff, hinv]

private theorem countLetter_pos_of_crystalE (i : Nat) (w w' : List Nat) (h : crystalE i w = some w') :
    0 < countLetter (i + 1) w := by
  induction w generalizing w' with
  | nil => simp [crystalE] at h
  | cons x xs ih =>
    by_cases hc : x = i + 1 ∧ (sig i xs).1 = 0
    · rcases hc with ⟨rfl, _⟩; simp [countLetter]; omega
    · have hcb : (x == i + 1 && (sig i xs).1 == 0) = false := by
        by_cases hx : x = i + 1
        · subst hx; simp [beq_false_of_ne (fun h0 => hc ⟨rfl, h0⟩)]
        · simp [beq_false_of_ne hx]
      simp only [crystalE, hcb, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : crystalE i xs with
      | none => rw [hsub] at h; simp at h
      | some ys =>
        rw [hsub] at h; simp at h; subst h
        have := ih ys hsub
        simp only [countLetter]; omega

private theorem countLetter_crystalE_clean (i k : Nat) (w w' : List Nat) (h : crystalE i w = some w') :
    countLetter k w' =
      if k == i then countLetter i w + 1
      else if k == i + 1 then countLetter (i + 1) w - 1
      else countLetter k w := by
  induction w generalizing w' with
  | nil => simp [crystalE] at h
  | cons x xs ih =>
    by_cases hcond : x = i + 1 ∧ (sig i xs).1 = 0
    · rcases hcond with ⟨rfl, ha0⟩
      have ha_beq : ((sig i xs).1 == 0) = true := beq_iff_eq.mpr ha0
      simp only [crystalE, beq_self_eq_true, ha_beq, Bool.and_self, ↓reduceIte,
                 Option.some.injEq] at h
      subst h
      by_cases hki : k = i
      · subst hki
        simp [countLetter]; omega
      · by_cases hkip1 : k = i + 1
        · subst hkip1
          have hne : (i == i + 1) = false := beq_false_of_ne (by omega)
          have hne2 : (i + 1 == i) = false := beq_false_of_ne (by omega)
          simp [countLetter, hne, hne2]
        · have hne1 : (k == i) = false := beq_false_of_ne hki
          have hne2 : (k == i + 1) = false := beq_false_of_ne hkip1
          have hne3 : (i == k) = false := beq_false_of_ne (fun e => hki e.symm)
          have hne4 : (i + 1 == k) = false := beq_false_of_ne (fun e => hkip1 e.symm)
          simp [countLetter, hne1, hne2, hne3, hne4]
    · have hcond_b : (x == i + 1 && (sig i xs).1 == 0) = false := by
        by_cases hx : x = i + 1
        · subst hx; simp [beq_false_of_ne (fun ha0 => hcond ⟨rfl, ha0⟩)]
        · simp [beq_false_of_ne hx]
      simp only [crystalE, hcond_b, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : crystalE i xs with
      | none => rw [hsub] at h; simp at h
      | some ys =>
        rw [hsub] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have ih_ys := ih ys hsub
        have hpos : 0 < countLetter (i + 1) xs := countLetter_pos_of_crystalE i xs ys hsub
        by_cases hki : k = i
        · subst hki
          simp only [beq_self_eq_true, ↓reduceIte] at ih_ys ⊢
          simp only [countLetter, ih_ys]; omega
        · by_cases hkip1 : k = i + 1
          · subst hkip1
            have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
            simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ih_ys ⊢
            simp only [countLetter, ih_ys]; omega
          · have hne1 : (k == i) = false := beq_false_of_ne hki
            have hne2 : (k == i + 1) = false := beq_false_of_ne hkip1
            simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at ih_ys ⊢
            simp only [countLetter, ih_ys]

private theorem countLetter_crystalF (i k : Nat) (w w' : List Nat) (h : crystalF i w = some w') :
    countLetter k w' =
      if k == i then countLetter i w - 1
      else if k == i + 1 then countLetter (i + 1) w + 1
      else countLetter k w := by
  have he := (part1_crystalF i w w' h).2.2
  have hc := countLetter_crystalE_clean i k w' w he
  have hpos : 0 < countLetter (i + 1) w' := countLetter_pos_of_crystalE i w' w he
  by_cases hki : k = i
  · subst hki
    simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
    omega
  · by_cases hkip1 : k = i + 1
    · subst hkip1
      have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
      simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      omega
    · have hne1 : (k == i) = false := beq_false_of_ne hki
      have hne2 : (k == i + 1) = false := beq_false_of_ne hkip1
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact hc.symm

private theorem countLetter_ge_sig1 (i : Nat) (w : List Nat) :
    (sig i w).1 ≤ countLetter i w ∧ (sig i w).2 ≤ countLetter (i + 1) w := by
  induction w with
  | nil => simp [sig, countLetter]
  | cons x xs ih =>
    by_cases hxi : x = i
    · have heq : (x == i) = true := beq_iff_eq.mpr hxi
      have hne : (x == i + 1) = false := beq_false_of_ne (by omega)
      simp only [sig, countLetter, heq, hne, Bool.false_eq_true, ↓reduceIte]
      omega
    · by_cases hxip1 : x = i + 1
      · have heq : (x == i + 1) = true := beq_iff_eq.mpr hxip1
        have hne1 : (x == i) = false := beq_false_of_ne hxi
        simp only [sig, countLetter, hne1, heq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases ha0 : (sig i xs).1 = 0
        · simp [ha0]; omega
        · simp [beq_false_of_ne ha0]; omega
      · have hne1 : (x == i) = false := beq_false_of_ne hxi
        have hne2 : (x == i + 1) = false := beq_false_of_ne hxip1
        simp only [sig, countLetter, hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih

private theorem sig_diff_eq_count_diff (i : Nat) (w : List Nat) :
    (sig i w).1 + countLetter (i + 1) w = (sig i w).2 + countLetter i w := by
  induction w with
  | nil => simp [sig, countLetter]
  | cons x xs ih =>
    by_cases hxi : x = i
    · have heq : (x == i) = true := beq_iff_eq.mpr hxi
      have hne : (x == i + 1) = false := beq_false_of_ne (by omega)
      simp only [sig, countLetter, heq, hne, Bool.false_eq_true, ↓reduceIte]
      omega
    · by_cases hxip1 : x = i + 1
      · have heq : (x == i + 1) = true := beq_iff_eq.mpr hxip1
        have hne1 : (x == i) = false := beq_false_of_ne hxi
        simp only [sig, countLetter, hne1, heq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases ha0 : (sig i xs).1 = 0
        · simp [ha0]; omega
        · simp [beq_false_of_ne ha0]; omega
      · have hne1 : (x == i) = false := beq_false_of_ne hxi
        have hne2 : (x == i + 1) = false := beq_false_of_ne hxip1
        simp only [sig, countLetter, hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih

private theorem countLetter_reflectWord (i k : Nat) (w : List Nat) :
    countLetter k (reflectWord i w) = countLetter (swapAdj i k) w := by
  have hiterE : ∀ n u, n ≤ (sig i u).2 →
      countLetter k (iterOpt (crystalE i) n u) =
        if k == i then countLetter i u + n
        else if k == i + 1 then countLetter (i + 1) u - n
        else countLetter k u := by
    intro n
    induction n with
    | zero =>
      intro u _
      by_cases hki : k = i
      · subst hki; simp [iterOpt]
      · by_cases hkip1 : k = i + 1
        · subst hkip1; simp [iterOpt, beq_false_of_ne (by omega)]
        · simp [iterOpt, beq_false_of_ne hki, beq_false_of_ne hkip1]
    | succ m ih =>
      intro u hu
      obtain ⟨u1, hu1, _, _⟩ := (crystalE_spec i u).2 (by omega)
      have hcu := countLetter_crystalE_clean i k u u1 hu1
      have ih1 := ih u1 (by
        have := (part1_crystalE i u u1 hu1).2.1; omega)
      simp only [iterOpt, hu1]
      rw [ih1]
      have hc_i := countLetter_crystalE_clean i i u u1 hu1
      have hge_u := countLetter_ge_sig1 i u
      have hc_ip1 := countLetter_crystalE_clean i (i + 1) u u1 hu1
      simp only [beq_self_eq_true, ↓reduceIte] at hc_i
      simp only [beq_false_of_ne (by omega : i + 1 ≠ i), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hc_ip1
      by_cases hki : k = i
      · subst hki; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · by_cases hkip1 : k = i + 1
        · subst hkip1
          have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
          simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hne1 : (k == i) = false := beq_false_of_ne hki
          have hne2 : (k == i + 1) = false := beq_false_of_ne hkip1
          simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hcu ⊢
          exact hcu
  have hiterF : ∀ n u, n ≤ (sig i u).1 →
      countLetter k (iterOpt (crystalF i) n u) =
        if k == i then countLetter i u - n
        else if k == i + 1 then countLetter (i + 1) u + n
        else countLetter k u := by
    intro n
    induction n with
    | zero =>
      intro u _
      by_cases hki : k = i
      · subst hki; simp [iterOpt]
      · by_cases hkip1 : k = i + 1
        · subst hkip1; simp [iterOpt, beq_false_of_ne (by omega)]
        · simp [iterOpt, beq_false_of_ne hki, beq_false_of_ne hkip1]
    | succ m ih =>
      intro u hu
      obtain ⟨u1, hu1, _, _⟩ := (crystalFAux_spec i 0 u).2 (by omega)
      have hfu1 : crystalF i u = some u1 := hu1
      have hcu := countLetter_crystalF i k u u1 hfu1
      have ih1 := ih u1 (by
        have := (part1_crystalF i u u1 hfu1).1; omega)
      simp only [iterOpt, hfu1]
      rw [ih1]
      have hc_i := countLetter_crystalF i i u u1 hfu1
      have hge_u := countLetter_ge_sig1 i u
      have hc_ip1 := countLetter_crystalF i (i + 1) u u1 hfu1
      simp only [beq_self_eq_true, ↓reduceIte] at hc_i
      simp only [beq_false_of_ne (by omega : i + 1 ≠ i), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hc_ip1
      by_cases hki : k = i
      · subst hki; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · by_cases hkip1 : k = i + 1
        · subst hkip1
          have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
          simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hne1 : (k == i) = false := beq_false_of_ne hki
          have hne2 : (k == i + 1) = false := beq_false_of_ne hkip1
          simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hcu ⊢
          exact hcu
  have hdiff := sig_diff_eq_count_diff i w
  have hge := countLetter_ge_sig1 i w
  simp only [reflectWord, swapAdj]
  by_cases hle : (sig i w).1 ≤ (sig i w).2
  · simp only [hle, ↓reduceIte]
    rw [hiterE _ w (Nat.sub_le _ _)]
    by_cases hki : k = i
    · subst hki; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · by_cases hkip1 : k = i + 1
      · subst hkip1
        have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
        simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hne1 : (k == i) = false := beq_false_of_ne hki
        have hne2 : (k == i + 1) = false := beq_false_of_ne hkip1
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
  · simp only [hle, ↓reduceIte]
    rw [hiterF _ w (Nat.sub_le _ _)]
    by_cases hki : k = i
    · subst hki; simp only [beq_self_eq_true, ↓reduceIte]; omega
    · by_cases hkip1 : k = i + 1
      · subst hkip1
        have hne : (i + 1 == i) = false := beq_false_of_ne (by omega)
        simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hne1 : (k == i) = false := beq_false_of_ne hki
        have hne2 : (k == i + 1) = false := beq_false_of_ne hkip1
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]

private theorem sig_pres_of_disjoint (i j : Nat) (hij : i + 1 < j) (w w' : List Nat)
    (h : crystalE j w = some w' ∨ crystalF j w = some w') :
    sig i w' = sig i w := by
  have he : ∀ u v, crystalE j u = some v → sig i v = sig i u := by
    intro u
    induction u with
    | nil => intro v hv; simp [crystalE] at hv
    | cons x xs ih =>
      intro v hv
      by_cases hc : x = j + 1 ∧ (sig j xs).1 = 0
      · rcases hc with ⟨rfl, ha0⟩
        simp only [crystalE, beq_self_eq_true, beq_iff_eq.mpr ha0, Bool.and_self, ↓reduceIte,
                   Option.some.injEq] at hv
        subst hv
        have h1 : (j == i) = false := beq_false_of_ne (by omega)
        have h2 : (j == i + 1) = false := beq_false_of_ne (by omega)
        have h3 : (j + 1 == i) = false := beq_false_of_ne (by omega)
        have h4 : (j + 1 == i + 1) = false := beq_false_of_ne (by omega)
        simp [sig, h1, h2, h3, h4]
      · have hcb : (x == j + 1 && (sig j xs).1 == 0) = false := by
          by_cases hx : x = j + 1
          · subst hx; simp [beq_false_of_ne (fun h0 => hc ⟨rfl, h0⟩)]
          · simp [beq_false_of_ne hx]
        simp only [crystalE, hcb, Bool.false_eq_true, ↓reduceIte] at hv
        cases hsub : crystalE j xs with
        | none => rw [hsub] at hv; simp at hv
        | some ys =>
          rw [hsub] at hv; simp at hv; subst hv
          simp only [sig, ih ys hsub]
  rcases h with h1 | h1
  · exact he w w' h1
  · exact (he w' w (part1_crystalF j w w' h1).2.2).symm

private theorem sig_pres_E_left (i j : Nat) (hij : i + 1 < j) (u v : List Nat)
    (h : crystalE i u = some v) : sig j v = sig j u := by
  induction u generalizing v with
  | nil => simp [crystalE] at h
  | cons z zs ihz =>
    by_cases hc : z = i + 1 ∧ (sig i zs).1 = 0
    · rcases hc with ⟨rfl, ha0⟩
      simp only [crystalE, beq_self_eq_true, beq_iff_eq.mpr ha0, Bool.and_self, ↓reduceIte,
                 Option.some.injEq] at h
      subst h
      simp [sig, beq_false_of_ne (by omega : i ≠ j), beq_false_of_ne (by omega : i ≠ j + 1),
            beq_false_of_ne (by omega : i + 1 ≠ j), beq_false_of_ne (by omega : i + 1 ≠ j + 1)]
    · have hcb : (z == i + 1 && (sig i zs).1 == 0) = false := by
        by_cases hz : z = i + 1
        · subst hz; simp [beq_false_of_ne (fun h0 => hc ⟨rfl, h0⟩)]
        · simp [beq_false_of_ne hz]
      simp only [crystalE, hcb, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : crystalE i zs with
      | none => rw [hsub] at h; simp at h
      | some ys => rw [hsub] at h; simp at h; subst h; simp [sig, ihz ys hsub]

private theorem crystalE_comm_crystalE (i j : Nat) (hij : i + 1 < j) (w w1 w2 : List Nat)
    (h1 : crystalE i w = some w1) (h2 : crystalE j w = some w2) :
    ∃ w12, crystalE j w1 = some w12 ∧ crystalE i w2 = some w12 := by
  induction w generalizing w1 w2 with
  | nil => simp [crystalE] at h1
  | cons x xs ih =>
    have hsi_ne : ∀ u v, crystalE j u = some v → sig i v = sig i u :=
      fun u v huv => sig_pres_of_disjoint i j hij u v (Or.inl huv)
    have hsj_ne : ∀ u v, crystalE i u = some v → sig j v = sig j u := by
      intro u
      induction u with
      | nil => intro v hv; simp [crystalE] at hv
      | cons z zs ihz =>
        intro v hv
        by_cases hc : z = i + 1 ∧ (sig i zs).1 = 0
        · rcases hc with ⟨rfl, ha0⟩
          simp only [crystalE, beq_self_eq_true, beq_iff_eq.mpr ha0, Bool.and_self, ↓reduceIte,
                     Option.some.injEq] at hv
          subst hv
          have q1 : (i == j) = false := beq_false_of_ne (by omega)
          have q2 : (i == j + 1) = false := beq_false_of_ne (by omega)
          have q3 : (i + 1 == j) = false := beq_false_of_ne (by omega)
          have q4 : (i + 1 == j + 1) = false := beq_false_of_ne (by omega)
          simp [sig, q1, q2, q3, q4]
        · have hcb : (z == i + 1 && (sig i zs).1 == 0) = false := by
            by_cases hz : z = i + 1
            · subst hz; simp [beq_false_of_ne (fun h0 => hc ⟨rfl, h0⟩)]
            · simp [beq_false_of_ne hz]
          simp only [crystalE, hcb, Bool.false_eq_true, ↓reduceIte] at hv
          cases hsub : crystalE i zs with
          | none => rw [hsub] at hv; simp at hv
          | some ys =>
            rw [hsub] at hv; simp at hv; subst hv
            simp only [sig, ihz ys hsub]
    by_cases hci : x = i + 1 ∧ (sig i xs).1 = 0
    · rcases hci with ⟨rfl, ha0⟩
      simp only [crystalE, beq_self_eq_true, beq_iff_eq.mpr ha0, Bool.and_self, ↓reduceIte,
                 Option.some.injEq] at h1
      subst h1
      have hne : (i + 1 == j + 1) = false := beq_false_of_ne (by omega)
      simp only [crystalE, hne, Bool.false_and] at h2
      cases hsub2 : crystalE j xs with
      | none => rw [hsub2] at h2; simp at h2
      | some ys2 =>
        rw [hsub2] at h2; simp at h2; subst h2
        have hnei : (i == j + 1) = false := beq_false_of_ne (by omega)
        have hsi2 : (sig i ys2).1 = 0 := by rw [hsi_ne xs ys2 hsub2]; exact ha0
        refine ⟨i :: ys2, ?_, ?_⟩
        · simp [crystalE, hnei, hsub2]
        · simp [crystalE, beq_iff_eq.mpr hsi2]
    · have hci_b : (x == i + 1 && (sig i xs).1 == 0) = false := by
        by_cases hx : x = i + 1
        · subst hx; simp [beq_false_of_ne (fun h0 => hci ⟨rfl, h0⟩)]
        · simp [beq_false_of_ne hx]
      simp only [crystalE, hci_b, Bool.false_eq_true, ↓reduceIte] at h1
      cases hsub1 : crystalE i xs with
      | none => rw [hsub1] at h1; simp at h1
      | some ys1 =>
        rw [hsub1] at h1; simp at h1; subst h1
        by_cases hcj : x = j + 1 ∧ (sig j xs).1 = 0
        · rcases hcj with ⟨rfl, hb0⟩
          simp only [crystalE, beq_self_eq_true, beq_iff_eq.mpr hb0, Bool.and_self, ↓reduceIte,
                     Option.some.injEq] at h2
          subst h2
          have hnej : (j == i + 1) = false := beq_false_of_ne (by omega)
          have hsj1 : (sig j ys1).1 = 0 := by rw [hsj_ne xs ys1 hsub1]; exact hb0
          refine ⟨j :: ys1, ?_, ?_⟩
          · simp [crystalE, beq_iff_eq.mpr hsj1]
          · simp [crystalE, hnej, hsub1]
        · have hcj_b : (x == j + 1 && (sig j xs).1 == 0) = false := by
            by_cases hx : x = j + 1
            · subst hx; simp [beq_false_of_ne (fun h0 => hcj ⟨rfl, h0⟩)]
            · simp [beq_false_of_ne hx]
          simp only [crystalE, hcj_b, Bool.false_eq_true, ↓reduceIte] at h2
          cases hsub2 : crystalE j xs with
          | none => rw [hsub2] at h2; simp at h2
          | some ys2 =>
            rw [hsub2] at h2; simp at h2; subst h2
            obtain ⟨z, hz1, hz2⟩ := ih ys1 ys2 hsub1 hsub2
            have hci_ys2 : (x == i + 1 && (sig i ys2).1 == 0) = false := by
              rw [hsi_ne xs ys2 hsub2]; exact hci_b
            have hcj_ys1 : (x == j + 1 && (sig j ys1).1 == 0) = false := by
              rw [hsj_ne xs ys1 hsub1]; exact hcj_b
            refine ⟨x :: z, ?_, ?_⟩
            · simp [crystalE, hcj_ys1, hz1]
            · simp [crystalE, hci_ys2, hz2]

private theorem crystalE_comm_crystalF (i j : Nat) (hij : i + 1 < j) (w w1 w2 : List Nat)
    (h1 : crystalE i w = some w1) (h2 : crystalF j w = some w2) :
    ∃ w12, crystalF j w1 = some w12 ∧ crystalE i w2 = some w12 := by
  have he2 := (part1_crystalF j w w2 h2).2.2
  -- `crystalE j w2 = some w` and `crystalE i w = some w1`: wait, we have `w` as input to `E_i` and `F_j`!
  -- Actually `sig j w1 = sig j w` (so `(sig j w1).1 = (sig j w).1 > 0`), so `crystalF j w1 = some w12`!
  have hsj1 : sig j w1 = sig j w := sig_pres_E_left i j hij w w1 h1
  have hpos : 0 < (sig j w1).1 := by
    rw [hsj1]
    have := (part1_crystalF j w w2 h2).1
    omega
  obtain ⟨w12, hw12, _⟩ := (crystalFAux_spec j 0 w1).2 hpos
  have hfw12 : crystalF j w1 = some w12 := hw12
  have hew12 : crystalE j w12 = some w1 := (part1_crystalF j w1 w12 hfw12).2.2
  -- Now we have `crystalF i w1 = some w` and `crystalE j w12 = some w1`? No, wait:
  -- We want `crystalE i w2 = some w12`. Notice `sig i w2 = sig i w` (from `sig_pres_of_disjoint`),
  -- so `(sig i w2).2 = (sig i w).2 > 0`, giving `crystalE i w2 = some z`!
  have hsi2 : sig i w2 = sig i w := sig_pres_of_disjoint i j hij w w2 (Or.inr h2)
  have hposi2 : 0 < (sig i w2).2 := by
    rw [hsi2]
    have := (part1_crystalE i w w1 h1).2.1
    omega
  obtain ⟨z, hz, _⟩ := (crystalE_spec i w2).2 hposi2
  -- Apply `crystalE_comm_crystalE` to `(w2, z, w)` since `crystalE i w2 = some z` and `crystalE j w2 = some w`!
  obtain ⟨u, hu1, hu2⟩ := crystalE_comm_crystalE i j hij w2 z w hz he2
  rw [h1] at hu2
  simp only [Option.some.injEq] at hu2
  subst hu2
  have hfz : crystalF j w1 = some z := (part1_crystalE j z w1 hu1).2.2
  rw [hfz] at hfw12
  simp only [Option.some.injEq] at hfw12
  subst hfw12
  exact ⟨z, hfz, hz⟩

private theorem crystalF_comm_crystalF (i j : Nat) (hij : i + 1 < j) (w w1 w2 : List Nat)
    (h1 : crystalF i w = some w1) (h2 : crystalF j w = some w2) :
    ∃ w12, crystalF j w1 = some w12 ∧ crystalF i w2 = some w12 := by
  have he1 := (part1_crystalF i w w1 h1).2.2
  have he2 := (part1_crystalF j w w2 h2).2.2
  -- `sig j w1 = sig j w`, `sig i w2 = sig i w`.
  have hposj1 : 0 < (sig j w1).1 := by
    have : sig j w = sig j w1 := by
      clear h2 he2 w2
      -- from `crystalE i w1 = some w`
      have : ∀ u v, crystalE i u = some v → sig j v = sig j u := by
        intro u
        induction u with
        | nil => intro v hv; simp [crystalE] at hv
        | cons z zs ihz =>
          intro v hv
          by_cases hc : z = i + 1 ∧ (sig i zs).1 = 0
          · rcases hc with ⟨rfl, ha0⟩
            simp only [crystalE, beq_self_eq_true, beq_iff_eq.mpr ha0, Bool.and_self, ↓reduceIte,
                       Option.some.injEq] at hv
            subst hv
            have q1 : (i == j) = false := beq_false_of_ne (by omega)
            have q2 : (i == j + 1) = false := beq_false_of_ne (by omega)
            have q3 : (i + 1 == j) = false := beq_false_of_ne (by omega)
            have q4 : (i + 1 == j + 1) = false := beq_false_of_ne (by omega)
            simp [sig, q1, q2, q3, q4]
          · have hcb : (z == i + 1 && (sig i zs).1 == 0) = false := by
              by_cases hz : z = i + 1
              · subst hz; simp [beq_false_of_ne (fun h0 => hc ⟨rfl, h0⟩)]
              · simp [beq_false_of_ne hz]
            simp only [crystalE, hcb, Bool.false_eq_true, ↓reduceIte] at hv
            cases hsub : crystalE i zs with
            | none => rw [hsub] at hv; simp at hv
            | some ys => rw [hsub] at hv; simp at hv; subst hv; simp [sig, ihz ys hsub]
      exact this w1 w he1
    rw [← this]
    have := (part1_crystalF j w w2 h2).1
    omega
  obtain ⟨z, hz, _⟩ := (crystalFAux_spec j 0 w1).2 hposj1
  have hfz : crystalF j w1 = some z := hz
  have hez := (part1_crystalF j w1 z hfz).2.2
  -- Now `crystalE i w1 = some w` and `crystalE j z = some w1`...
  -- Wait: apply `crystalE_comm_crystalF` to `w1`? Let's use `hposi2` directly:
  have hposi2 : 0 < (sig i w2).1 := by
    rw [sig_pres_of_disjoint i j hij w w2 (Or.inr h2)]
    have := (part1_crystalF i w w1 h1).1
    omega
  obtain ⟨z2, hz2, _⟩ := (crystalFAux_spec i 0 w2).2 hposi2
  have hfz2 : crystalF i w2 = some z2 := hz2
  have hez2 := (part1_crystalF i w2 z2 hfz2).2.2
  -- We have `crystalE i z2 = some w2` and `crystalE j w2 = some w`!
  -- Wait: use `crystalE_comm_crystalF` on `z` with `crystalE j z = some w1` and `crystalE i w1 = some w`?
  -- No, `z` has `crystalE j z = some w1`. By `sig_pres_of_disjoint`, `(sig i z).1 = (sig i w1).1`? No, we need `crystalE i z = some z'`?
  -- Actually: `crystalE i z2 = some w2` and `crystalF j w2`? No, `crystalE j w2 = some w`.
  -- Wait: `crystalE i w1 = some w` and `crystalF j w1 = some z`, so by `crystalE_comm_crystalF`:
  -- `∃ u, crystalF j w = some u ∧ crystalE i z = some u`!
  obtain ⟨u, hu1, hu2⟩ := crystalE_comm_crystalF i j hij w1 w z he1 hfz
  rw [h2] at hu1
  simp only [Option.some.injEq] at hu1
  subst hu1
  have hfz_i : crystalF i w2 = some z := (part1_crystalE i z w2 hu2).2.2
  exact ⟨z, hfz, hfz_i⟩

-- Cleaner: induct on `n + m` for all 4 `iterOpt` commutativity lemmas!
private theorem iterE_comm_iterE_clean (i j : Nat) (hij : i + 1 < j) :
    ∀ k n m (w : List Nat), n + m ≤ k → n ≤ (sig i w).2 → m ≤ (sig j w).2 →
      iterOpt (crystalE i) n (iterOpt (crystalE j) m w) =
        iterOpt (crystalE j) m (iterOpt (crystalE i) n w) := by
  intro k
  induction k with
  | zero =>
    intro n m w hk _ _
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn; subst hm; rfl
  | succ k ih =>
    intro n m w hk hn hm
    cases n with
    | zero => simp [iterOpt]
    | succ r =>
      cases m with
      | zero => simp [iterOpt]
      | succ s =>
        obtain ⟨w1, hw1, _, _⟩ := (crystalE_spec i w).2 (by omega)
        obtain ⟨w2, hw2, _, _⟩ := (crystalE_spec j w).2 (by omega)
        obtain ⟨w12, h12a, h12b⟩ := crystalE_comm_crystalE i j hij w w1 w2 hw1 hw2
        have hs1 : sig j w1 = sig j w := by
          have : ∀ u v, crystalE i u = some v → sig j v = sig j u := by
            intro u
            induction u with
            | nil => intro v hv; simp [crystalE] at hv
            | cons z zs ihz =>
              intro v hv
              by_cases hc : z = i + 1 ∧ (sig i zs).1 = 0
              · rcases hc with ⟨rfl, ha0⟩
                simp only [crystalE, beq_self_eq_true, beq_iff_eq.mpr ha0, Bool.and_self, ↓reduceIte,
                           Option.some.injEq] at hv
                subst hv
                simp [sig, beq_false_of_ne (by omega : i ≠ j), beq_false_of_ne (by omega : i ≠ j + 1),
                      beq_false_of_ne (by omega : i + 1 ≠ j), beq_false_of_ne (by omega : i + 1 ≠ j + 1)]
              · have hcb : (z == i + 1 && (sig i zs).1 == 0) = false := by
                  by_cases hz : z = i + 1
                  · subst hz; simp [beq_false_of_ne (fun h0 => hc ⟨rfl, h0⟩)]
                  · simp [beq_false_of_ne hz]
                simp only [crystalE, hcb, Bool.false_eq_true, ↓reduceIte] at hv
                cases hsub : crystalE i zs with
                | none => rw [hsub] at hv; simp at hv
                | some ys => rw [hsub] at hv; simp at hv; subst hv; simp [sig, ihz ys hsub]
          exact this w w1 hw1
        have hs2 : sig i w2 = sig i w := sig_pres_of_disjoint i j hij w w2 (Or.inl hw2)
        have h12_si : sig i w12 = sig i w1 := sig_pres_of_disjoint i j hij w1 w12 (Or.inl h12a)

        have h_s2 : s ≤ (sig j w2).2 := by have := (part1_crystalE j w w2 hw2).2.1; omega
        have h_r1 : r ≤ (sig i w1).2 := by have := (part1_crystalE i w w1 hw1).2.1; omega
        have h_r12 : r ≤ (sig i w12).2 := by rw [h12_si]; exact h_r1
        have h_s12 : s ≤ (sig j w12).2 := by
          have := (part1_crystalE j w1 w12 h12a).2.1
          rw [hs1] at this; omega
        -- LHS: `iterE i (r+1) (iterE j (s+1) w) = iterE i (r+1) (iterE j s w2)`
        -- `= iterE i r (iterE i 1 (iterE j s w2))`? Better:
        -- `= iterE i (r+1) (iterE j s w2) = iterE j s (iterE i (r+1) w2)` (by IH since `r+1+s <= k`!)
        -- `= iterE j s (iterE i r w12) = iterE i r (iterE j s w12)` (by IH since `r+s <= k`!)
        -- `= iterE i r (iterE j (s+1) w1) = iterE j (s+1) (iterE i r w1) = iterE j (s+1) (iterE i (r+1) w)`!
        have lhs1 : iterOpt (crystalE j) (s + 1) w = iterOpt (crystalE j) s w2 := by
          simp [iterOpt, hw2]
        have lhs2 : iterOpt (crystalE i) (r + 1) (iterOpt (crystalE j) s w2) =
            iterOpt (crystalE j) s (iterOpt (crystalE i) (r + 1) w2) :=
          ih (r + 1) s w2 (by omega) (by rw [hs2]; exact hn) h_s2
        have lhs3 : iterOpt (crystalE i) (r + 1) w2 = iterOpt (crystalE i) r w12 := by
          simp [iterOpt, h12b]
        have lhs4 : iterOpt (crystalE j) s (iterOpt (crystalE i) r w12) =
            iterOpt (crystalE i) r (iterOpt (crystalE j) s w12) :=
          (ih r s w12 (by omega) h_r12 h_s12).symm
        have lhs5 : iterOpt (crystalE j) s w12 = iterOpt (crystalE j) (s + 1) w1 := by
          simp [iterOpt, h12a]
        have lhs6 : iterOpt (crystalE i) r (iterOpt (crystalE j) (s + 1) w1) =
            iterOpt (crystalE j) (s + 1) (iterOpt (crystalE i) r w1) :=
          ih r (s + 1) w1 (by omega) h_r1 (by rw [hs1]; exact hm)
        have lhs7 : iterOpt (crystalE i) r w1 = iterOpt (crystalE i) (r + 1) w := by
          simp [iterOpt, hw1]
        rw [lhs1, lhs2, lhs3, lhs4, lhs5, lhs6, lhs7]

private theorem sig_pres_F_left (i j : Nat) (hij : i + 1 < j) (u v : List Nat)
    (h : crystalF i u = some v) : sig j v = sig j u :=
  (sig_pres_E_left i j hij v u (part1_crystalF i u v h).2.2).symm

private theorem iterE_comm_iterF (i j : Nat) (hij : i + 1 < j) :
    ∀ k n m (w : List Nat), n + m ≤ k → n ≤ (sig i w).2 → m ≤ (sig j w).1 →
      iterOpt (crystalE i) n (iterOpt (crystalF j) m w) =
        iterOpt (crystalF j) m (iterOpt (crystalE i) n w) := by
  intro k
  induction k with
  | zero =>
    intro n m w hk _ _
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn; subst hm; rfl
  | succ k ih =>
    intro n m w hk hn hm
    cases n with
    | zero => simp [iterOpt]
    | succ r =>
      cases m with
      | zero => simp [iterOpt]
      | succ s =>
        obtain ⟨w1, hw1, _, _⟩ := (crystalE_spec i w).2 (by omega)
        obtain ⟨w2, hw2, _, _⟩ := (crystalFAux_spec j 0 w).2 (by omega)
        have hfw2 : crystalF j w = some w2 := hw2
        obtain ⟨w12, h12a, h12b⟩ := crystalE_comm_crystalF i j hij w w1 w2 hw1 hfw2
        have hs1 : sig j w1 = sig j w := sig_pres_E_left i j hij w w1 hw1
        have hs2 : sig i w2 = sig i w := sig_pres_of_disjoint i j hij w w2 (Or.inr hfw2)
        have h12_si : sig i w12 = sig i w1 := sig_pres_of_disjoint i j hij w1 w12 (Or.inr h12a)
        have h_s2 : s ≤ (sig j w2).1 := by have := (part1_crystalF j w w2 hfw2).1; omega
        have h_r1 : r ≤ (sig i w1).2 := by have := (part1_crystalE i w w1 hw1).2.1; omega
        have h_r12 : r ≤ (sig i w12).2 := by rw [h12_si]; exact h_r1
        have h_s12 : s ≤ (sig j w12).1 := by
          have := (part1_crystalF j w1 w12 h12a).1; rw [hs1] at this; omega
        have lhs1 : iterOpt (crystalF j) (s + 1) w = iterOpt (crystalF j) s w2 := by
          simp [iterOpt, hfw2]
        have lhs2 : iterOpt (crystalE i) (r + 1) (iterOpt (crystalF j) s w2) =
            iterOpt (crystalF j) s (iterOpt (crystalE i) (r + 1) w2) :=
          ih (r + 1) s w2 (by omega) (by rw [hs2]; exact hn) h_s2
        have lhs3 : iterOpt (crystalE i) (r + 1) w2 = iterOpt (crystalE i) r w12 := by
          simp [iterOpt, h12b]
        have lhs4 : iterOpt (crystalF j) s (iterOpt (crystalE i) r w12) =
            iterOpt (crystalE i) r (iterOpt (crystalF j) s w12) :=
          (ih r s w12 (by omega) h_r12 h_s12).symm
        have lhs5 : iterOpt (crystalF j) s w12 = iterOpt (crystalF j) (s + 1) w1 := by
          simp [iterOpt, h12a]
        have lhs6 : iterOpt (crystalE i) r (iterOpt (crystalF j) (s + 1) w1) =
            iterOpt (crystalF j) (s + 1) (iterOpt (crystalE i) r w1) :=
          ih r (s + 1) w1 (by omega) h_r1 (by rw [hs1]; exact hm)
        have lhs7 : iterOpt (crystalE i) r w1 = iterOpt (crystalE i) (r + 1) w := by
          simp [iterOpt, hw1]
        rw [lhs1, lhs2, lhs3, lhs4, lhs5, lhs6, lhs7]

-- Let's write a single clean `iterF_comm_iterE` without sorry:
private theorem crystalF_comm_crystalE_left (i j : Nat) (hij : i + 1 < j) (w w1 w2 : List Nat)
    (h1 : crystalF i w = some w1) (h2 : crystalE j w = some w2) :
    ∃ w12, crystalE j w1 = some w12 ∧ crystalF i w2 = some w12 := by
  have he1 := (part1_crystalF i w w1 h1).2.2
  have hs1 : sig j w1 = sig j w := sig_pres_F_left i j hij w w1 h1
  have hposj1 : 0 < (sig j w1).2 := by
    rw [hs1]
    have := (part1_crystalE j w w2 h2).2.1
    omega
  obtain ⟨z, hz, _⟩ := (crystalE_spec j w1).2 hposj1
  obtain ⟨u, hu1, hu2⟩ := crystalE_comm_crystalE i j hij w1 w z he1 hz
  rw [h2] at hu1
  simp only [Option.some.injEq] at hu1
  subst hu1
  exact ⟨z, hz, (part1_crystalE i z w2 hu2).2.2⟩

private theorem iterF_comm_iterE_clean (i j : Nat) (hij : i + 1 < j) :
    ∀ k n m (w : List Nat), n + m ≤ k → n ≤ (sig i w).1 → m ≤ (sig j w).2 →
      iterOpt (crystalF i) n (iterOpt (crystalE j) m w) =
        iterOpt (crystalE j) m (iterOpt (crystalF i) n w) := by
  intro k
  induction k with
  | zero =>
    intro n m w hk _ _
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn; subst hm; rfl
  | succ k ih =>
    intro n m w hk hn hm
    cases n with
    | zero => simp [iterOpt]
    | succ r =>
      cases m with
      | zero => simp [iterOpt]
      | succ s =>
        obtain ⟨w1, hw1, _, _⟩ := (crystalFAux_spec i 0 w).2 (by omega)
        have hfw1 : crystalF i w = some w1 := hw1
        obtain ⟨w2, hw2, _, _⟩ := (crystalE_spec j w).2 (by omega)
        obtain ⟨w12, h12a, h12b⟩ := crystalF_comm_crystalE_left i j hij w w1 w2 hfw1 hw2
        have hs1 : sig j w1 = sig j w := sig_pres_F_left i j hij w w1 hfw1
        have hs2 : sig i w2 = sig i w := sig_pres_of_disjoint i j hij w w2 (Or.inl hw2)
        have h12_si : sig i w12 = sig i w1 := sig_pres_of_disjoint i j hij w1 w12 (Or.inl h12a)
        have h_s2 : s ≤ (sig j w2).2 := by have := (part1_crystalE j w w2 hw2).2.1; omega
        have h_r1 : r ≤ (sig i w1).1 := by have := (part1_crystalF i w w1 hfw1).1; omega
        have h_r12 : r ≤ (sig i w12).1 := by rw [h12_si]; exact h_r1
        have h_s12 : s ≤ (sig j w12).2 := by
          have := (part1_crystalE j w1 w12 h12a).2.1; rw [hs1] at this; omega
        have lhs1 : iterOpt (crystalE j) (s + 1) w = iterOpt (crystalE j) s w2 := by
          simp [iterOpt, hw2]
        have lhs2 : iterOpt (crystalF i) (r + 1) (iterOpt (crystalE j) s w2) =
            iterOpt (crystalE j) s (iterOpt (crystalF i) (r + 1) w2) :=
          ih (r + 1) s w2 (by omega) (by rw [hs2]; exact hn) h_s2
        have lhs3 : iterOpt (crystalF i) (r + 1) w2 = iterOpt (crystalF i) r w12 := by
          simp [iterOpt, h12b]
        have lhs4 : iterOpt (crystalE j) s (iterOpt (crystalF i) r w12) =
            iterOpt (crystalF i) r (iterOpt (crystalE j) s w12) :=
          (ih r s w12 (by omega) h_r12 h_s12).symm
        have lhs5 : iterOpt (crystalE j) s w12 = iterOpt (crystalE j) (s + 1) w1 := by
          simp [iterOpt, h12a]
        have lhs6 : iterOpt (crystalF i) r (iterOpt (crystalE j) (s + 1) w1) =
            iterOpt (crystalE j) (s + 1) (iterOpt (crystalF i) r w1) :=
          ih r (s + 1) w1 (by omega) h_r1 (by rw [hs1]; exact hm)
        have lhs7 : iterOpt (crystalF i) r w1 = iterOpt (crystalF i) (r + 1) w := by
          simp [iterOpt, hfw1]
        rw [lhs1, lhs2, lhs3, lhs4, lhs5, lhs6, lhs7]

private theorem iterF_comm_iterF_clean (i j : Nat) (hij : i + 1 < j) :
    ∀ k n m (w : List Nat), n + m ≤ k → n ≤ (sig i w).1 → m ≤ (sig j w).1 →
      iterOpt (crystalF i) n (iterOpt (crystalF j) m w) =
        iterOpt (crystalF j) m (iterOpt (crystalF i) n w) := by
  intro k
  induction k with
  | zero =>
    intro n m w hk _ _
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn; subst hm; rfl
  | succ k ih =>
    intro n m w hk hn hm
    cases n with
    | zero => simp [iterOpt]
    | succ r =>
      cases m with
      | zero => simp [iterOpt]
      | succ s =>
        obtain ⟨w1, hw1, _, _⟩ := (crystalFAux_spec i 0 w).2 (by omega)
        have hfw1 : crystalF i w = some w1 := hw1
        obtain ⟨w2, hw2, _, _⟩ := (crystalFAux_spec j 0 w).2 (by omega)
        have hfw2 : crystalF j w = some w2 := hw2
        obtain ⟨w12, h12a, h12b⟩ := crystalF_comm_crystalF i j hij w w1 w2 hfw1 hfw2
        have hs1 : sig j w1 = sig j w := sig_pres_F_left i j hij w w1 hfw1
        have hs2 : sig i w2 = sig i w := sig_pres_of_disjoint i j hij w w2 (Or.inr hfw2)
        have h12_si : sig i w12 = sig i w1 := sig_pres_of_disjoint i j hij w1 w12 (Or.inr h12a)
        have h_s2 : s ≤ (sig j w2).1 := by have := (part1_crystalF j w w2 hfw2).1; omega
        have h_r1 : r ≤ (sig i w1).1 := by have := (part1_crystalF i w w1 hfw1).1; omega
        have h_r12 : r ≤ (sig i w12).1 := by rw [h12_si]; exact h_r1
        have h_s12 : s ≤ (sig j w12).1 := by
          have := (part1_crystalF j w1 w12 h12a).1; rw [hs1] at this; omega
        have lhs1 : iterOpt (crystalF j) (s + 1) w = iterOpt (crystalF j) s w2 := by
          simp [iterOpt, hfw2]
        have lhs2 : iterOpt (crystalF i) (r + 1) (iterOpt (crystalF j) s w2) =
            iterOpt (crystalF j) s (iterOpt (crystalF i) (r + 1) w2) :=
          ih (r + 1) s w2 (by omega) (by rw [hs2]; exact hn) h_s2
        have lhs3 : iterOpt (crystalF i) (r + 1) w2 = iterOpt (crystalF i) r w12 := by
          simp [iterOpt, h12b]
        have lhs4 : iterOpt (crystalF j) s (iterOpt (crystalF i) r w12) =
            iterOpt (crystalF i) r (iterOpt (crystalF j) s w12) :=
          (ih r s w12 (by omega) h_r12 h_s12).symm
        have lhs5 : iterOpt (crystalF j) s w12 = iterOpt (crystalF j) (s + 1) w1 := by
          simp [iterOpt, h12a]
        have lhs6 : iterOpt (crystalF i) r (iterOpt (crystalF j) (s + 1) w1) =
            iterOpt (crystalF j) (s + 1) (iterOpt (crystalF i) r w1) :=
          ih r (s + 1) w1 (by omega) h_r1 (by rw [hs1]; exact hm)
        have lhs7 : iterOpt (crystalF i) r w1 = iterOpt (crystalF i) (r + 1) w := by
          simp [iterOpt, hfw1]
        rw [lhs1, lhs2, lhs3, lhs4, lhs5, lhs6, lhs7]

private theorem sig_iterOpt_E_other (i j n : Nat) (hij : i + 1 < j) (w : List Nat)
    (hn : n ≤ (sig i w).2) : sig j (iterOpt (crystalE i) n w) = sig j w := by
  induction n generalizing w with
  | zero => rfl
  | succ m ih =>
    obtain ⟨w1, hw1, _, hb1⟩ := (crystalE_spec i w).2 (by omega)
    simp only [iterOpt, hw1]
    rw [ih w1 (by omega), sig_pres_E_left i j hij w w1 hw1]

private theorem sig_iterOpt_F_other (i j n : Nat) (hij : i + 1 < j) (w : List Nat)
    (hn : n ≤ (sig i w).1) : sig j (iterOpt (crystalF i) n w) = sig j w := by
  induction n generalizing w with
  | zero => rfl
  | succ m ih =>
    obtain ⟨w1, hw1, ha1, _⟩ := (crystalFAux_spec i 0 w).2 (by omega)
    have hfw1 : crystalF i w = some w1 := hw1
    simp only [iterOpt, hfw1]
    rw [ih w1 (by omega), sig_pres_F_left i j hij w w1 hfw1]

private theorem sig_iterOpt_E_other2 (i j n : Nat) (hij : i + 1 < j) (w : List Nat)
    (hn : n ≤ (sig j w).2) : sig i (iterOpt (crystalE j) n w) = sig i w := by
  induction n generalizing w with
  | zero => rfl
  | succ m ih =>
    obtain ⟨w1, hw1, _, hb1⟩ := (crystalE_spec j w).2 (by omega)
    simp only [iterOpt, hw1]
    rw [ih w1 (by omega), sig_pres_of_disjoint i j hij w w1 (Or.inl hw1)]

private theorem sig_iterOpt_F_other2 (i j n : Nat) (hij : i + 1 < j) (w : List Nat)
    (hn : n ≤ (sig j w).1) : sig i (iterOpt (crystalF j) n w) = sig i w := by
  induction n generalizing w with
  | zero => rfl
  | succ m ih =>
    obtain ⟨w1, hw1, ha1, _⟩ := (crystalFAux_spec j 0 w).2 (by omega)
    have hfw1 : crystalF j w = some w1 := hw1
    simp only [iterOpt, hfw1]
    rw [ih w1 (by omega), sig_pres_of_disjoint i j hij w w1 (Or.inr hfw1)]

private theorem reflectWord_far_comm (i j : Nat) (w : List Nat) (hij : i + 1 < j) :
    reflectWord i (reflectWord j w) = reflectWord j (reflectWord i w) := by
  simp only [reflectWord]
  by_cases h1 : (sig i w).1 ≤ (sig i w).2 <;> by_cases h2 : (sig j w).1 ≤ (sig j w).2
  · have hsig_i : sig i (iterOpt (crystalE j) ((sig j w).2 - (sig j w).1) w) = sig i w :=
      sig_iterOpt_E_other2 i j _ hij w (Nat.sub_le _ _)
    have hsig_j : sig j (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w) = sig j w :=
      sig_iterOpt_E_other i j _ hij w (Nat.sub_le _ _)
    simp only [h1, h2, hsig_i, hsig_j, ↓reduceIte]
    exact iterE_comm_iterE_clean i j hij _ _ _ w (Nat.le_refl _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  · have hsig_i : sig i (iterOpt (crystalF j) ((sig j w).1 - (sig j w).2) w) = sig i w :=
      sig_iterOpt_F_other2 i j _ hij w (Nat.sub_le _ _)
    have hsig_j : sig j (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w) = sig j w :=
      sig_iterOpt_E_other i j _ hij w (Nat.sub_le _ _)
    simp only [h1, h2, hsig_i, hsig_j, ↓reduceIte]
    exact iterE_comm_iterF i j hij _ _ _ w (Nat.le_refl _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  · have hsig_i : sig i (iterOpt (crystalE j) ((sig j w).2 - (sig j w).1) w) = sig i w :=
      sig_iterOpt_E_other2 i j _ hij w (Nat.sub_le _ _)
    have hsig_j : sig j (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w) = sig j w :=
      sig_iterOpt_F_other i j _ hij w (Nat.sub_le _ _)
    simp only [h1, h2, hsig_i, hsig_j, ↓reduceIte]
    exact iterF_comm_iterE_clean i j hij _ _ _ w (Nat.le_refl _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  · have hsig_i : sig i (iterOpt (crystalF j) ((sig j w).1 - (sig j w).2) w) = sig i w :=
      sig_iterOpt_F_other2 i j _ hij w (Nat.sub_le _ _)
    have hsig_j : sig j (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w) = sig j w :=
      sig_iterOpt_F_other i j _ hij w (Nat.sub_le _ _)
    simp only [h1, h2, hsig_i, hsig_j, ↓reduceIte]
    exact iterF_comm_iterF_clean i j hij _ _ _ w (Nat.le_refl _) (Nat.sub_le _ _) (Nat.sub_le _ _)

/-! ### Part 3 & 4 & 5: Braid relation, SSYT shape-preservation, RSK double crystals, Bender-Knuth contrast -/

private theorem length_crystalE (i : Nat) (w w' : List Nat) (h : crystalE i w = some w') :
    w'.length = w.length := by
  induction w generalizing w' with
  | nil => simp [crystalE] at h
  | cons x xs ih =>
    by_cases hc : x = i + 1 ∧ (sig i xs).1 = 0
    · rcases hc with ⟨rfl, ha0⟩
      simp only [crystalE, beq_self_eq_true, beq_iff_eq.mpr ha0, Bool.and_self, ↓reduceIte,
                 Option.some.injEq] at h
      subst h; rfl
    · have hcb : (x == i + 1 && (sig i xs).1 == 0) = false := by
        by_cases hx : x = i + 1
        · subst hx; simp [beq_false_of_ne (fun h0 => hc ⟨rfl, h0⟩)]
        · simp [beq_false_of_ne hx]
      simp only [crystalE, hcb, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : crystalE i xs with
      | none => rw [hsub] at h; simp at h
      | some ys => rw [hsub] at h; simp at h; subst h; simp [ih ys hsub]

private theorem length_reflectWord (i : Nat) (w : List Nat) :
    (reflectWord i w).length = w.length := by
  have hE : ∀ n u, (iterOpt (crystalE i) n u).length = u.length := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ m ih =>
      intro u; cases hc : crystalE i u with
      | none => simp [iterOpt, hc]
      | some u1 => simp [iterOpt, hc, ih u1, length_crystalE i u u1 hc]
  have hF : ∀ n u, (iterOpt (crystalF i) n u).length = u.length := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ m ih =>
      intro u; cases hc : crystalF i u with
      | none => simp [iterOpt, hc]
      | some u1 =>
        simp [iterOpt, hc, ih u1, (length_crystalE i u1 u (part1_crystalF i u u1 hc).2.2).symm]
  simp only [reflectWord]
  split
  · exact hE _ w
  · exact hF _ w

private theorem splitByShape_flatten (rows : List (List Nat)) :
    splitByShape (rows.map List.length) rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, splitByShape]
    have htake : (r ++ rs.flatten).take r.length = r := by
      simp [List.take_append_of_le_length (Nat.le_refl _)]
    have hdrop : (r ++ rs.flatten).drop r.length = rs.flatten := by
      simp [List.drop_append_of_le_length (Nat.le_refl _)]
    rw [htake, hdrop, ih]

private theorem shape_splitByShape (sh : List Nat) (w : List Nat) (hlen : sh.sum = w.length) :
    shapeT (splitByShape sh w) = sh := by
  induction sh generalizing w with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.sum_cons] at hlen
    simp only [splitByShape, shapeT, List.map_cons, List.length_take]
    congr 1
    · omega
    · exact ih (w.drop l) (by simp [List.length_drop]; omega)

private theorem readingWord_splitByShape (sh : List Nat) (w : List Nat) (hlen : sh.sum = w.length) :
    readingWord (splitByShape sh.reverse w).reverse = w := by
  have aux : ∀ ls u, ls.sum = u.length → (splitByShape ls u).flatten = u := by
    intro ls
    induction ls with
    | nil =>
      intro u hu
      cases u with
      | nil => rfl
      | cons _ _ => simp at hu
    | cons a as iha =>
      intro u hu
      simp only [List.sum_cons] at hu
      simp only [splitByShape, List.flatten_cons]
      rw [iha (u.drop a) (by simp [List.length_drop]; omega), List.take_append_drop]
  simp only [readingWord, List.reverse_reverse]
  exact aux sh.reverse w (by simp [List.sum_reverse, hlen])

private theorem sum_shapeT (T : List (List Nat)) :
    (shapeT T).sum = (readingWord T).length := by
  simp only [shapeT, readingWord, List.length_flatten, List.map_reverse, List.sum_reverse]

private theorem shapeT_reflectSSYT (i : Nat) (T : List (List Nat)) :
    shapeT (reflectSSYT i T) = shapeT T := by
  have hsum : (shapeT T).sum = (readingWord T).length := sum_shapeT T
  have hlen_rw : (reflectWord i (readingWord T)).length = (shapeT T).sum := by
    rw [length_reflectWord, hsum]
  have h1 : shapeT (splitByShape (shapeT T).reverse (reflectWord i (readingWord T))) = (shapeT T).reverse :=
    shape_splitByShape (shapeT T).reverse (reflectWord i (readingWord T)) (by simp [List.sum_reverse, hlen_rw])
  simp only [reflectSSYT, shapeT, List.map_reverse] at h1 ⊢
  rw [h1, List.reverse_reverse]

private theorem readingWord_reflectSSYT (i : Nat) (T : List (List Nat)) :
    readingWord (reflectSSYT i T) = reflectWord i (readingWord T) := by
  have hsum : (shapeT T).sum = (readingWord T).length := sum_shapeT T
  have hlen_rw : (reflectWord i (readingWord T)).length = (shapeT T).sum := by
    rw [length_reflectWord, hsum]
  exact readingWord_splitByShape (shapeT T) (reflectWord i (readingWord T)) hlen_rw.symm

private theorem reflectSSYT_invol (i : Nat) (T : List (List Nat)) :
    reflectSSYT i (reflectSSYT i T) = T := by
  have h1 := shapeT_reflectSSYT i T
  have h2 := readingWord_reflectSSYT i T
  have h_outer : reflectSSYT i (reflectSSYT i T) =
      (splitByShape (shapeT (reflectSSYT i T)).reverse (reflectWord i (readingWord (reflectSSYT i T)))).reverse := rfl
  rw [h_outer, h1, h2, reflectWord_invol]
  simp only [readingWord, shapeT]
  rw [← @List.map_reverse _ _ List.length T, splitByShape_flatten T.reverse, List.reverse_reverse]

private theorem reflectSSYT_far_comm (i j : Nat) (T : List (List Nat)) (hij : i + 1 < j) :
    reflectSSYT i (reflectSSYT j T) = reflectSSYT j (reflectSSYT i T) := by
  have h1j := shapeT_reflectSSYT j T
  have h2j := readingWord_reflectSSYT j T
  have h1i := shapeT_reflectSSYT i T
  have h2i := readingWord_reflectSSYT i T
  have hL : reflectSSYT i (reflectSSYT j T) =
      (splitByShape (shapeT (reflectSSYT j T)).reverse (reflectWord i (readingWord (reflectSSYT j T)))).reverse := rfl
  have hR : reflectSSYT j (reflectSSYT i T) =
      (splitByShape (shapeT (reflectSSYT i T)).reverse (reflectWord j (readingWord (reflectSSYT i T)))).reverse := rfl
  rw [hL, hR, h1j, h2j, h1i, h2i, reflectWord_far_comm i j (readingWord T) hij]

private theorem part3_words123_braid :
    ∀ n, n ≤ 5 → ∀ w ∈ words123 n,
      reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
        reflectWord 2 (reflectWord 1 (reflectWord 2 w)) := by
  have h0 : ∀ w ∈ words123 0, reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
      reflectWord 2 (reflectWord 1 (reflectWord 2 w)) := by decide
  have h1 : ∀ w ∈ words123 1, reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
      reflectWord 2 (reflectWord 1 (reflectWord 2 w)) := by decide
  have h2 : ∀ w ∈ words123 2, reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
      reflectWord 2 (reflectWord 1 (reflectWord 2 w)) := by decide
  have h3 : ∀ w ∈ words123 3, reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
      reflectWord 2 (reflectWord 1 (reflectWord 2 w)) := by decide
  have h4 : ∀ w ∈ words123 4, reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
      reflectWord 2 (reflectWord 1 (reflectWord 2 w)) := by decide
  have h5 : ∀ w ∈ words123 5, reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
      reflectWord 2 (reflectWord 1 (reflectWord 2 w)) := by decide +kernel
  intro n hn
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5

private theorem part3_small_ssyts :
    ∀ T ∈ allSmallSSYTs123,
      isSSYT (reflectSSYT 1 T) = true ∧
      isSSYT (reflectSSYT 2 T) = true ∧
      shapeT (reflectSSYT 1 T) = shapeT T ∧
      shapeT (reflectSSYT 2 T) = shapeT T ∧
      reflectSSYT 1 (reflectSSYT 2 (reflectSSYT 1 T)) =
        reflectSSYT 2 (reflectSSYT 1 (reflectSSYT 2 T)) := by
  decide +kernel

private theorem part4_rsk_witness :
    let bw : List (Nat × Nat) := [(1, 2), (1, 3), (2, 1), (3, 2), (3, 3)]
    let pq := rskPair bw
    isSSYT pq.1 = true ∧ isSSYT pq.2 = true ∧ shapeT pq.1 = shapeT pq.2 ∧
    sRight 1 (sRight 2 (sRight 1 pq)) = sRight 2 (sRight 1 (sRight 2 pq)) ∧
    (sRight 1 (sRight 2 pq)).1 = pq.1 := by
  decide

private theorem part5_bk_contrast :
    let T0 : List (List Nat) := [[1, 2], [3]]
    isSSYT T0 = true ∧
    isSSYT (bkSSYT 1 T0) = true ∧ isSSYT (bkSSYT 2 T0) = true ∧
    bkSSYT 1 (bkSSYT 1 T0) = T0 ∧ bkSSYT 2 (bkSSYT 2 T0) = T0 ∧
    bkSSYT 1 (bkSSYT 2 (bkSSYT 1 T0)) ≠ bkSSYT 2 (bkSSYT 1 (bkSSYT 2 T0)) := by
  decide

end OMA.P_mo_221176

theorem OMA.solution : type_of% @OMA.S_mo_221176.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_221176.part1_crystalE
  · exact OMA.P_mo_221176.part1_crystalF
  · exact OMA.P_mo_221176.reflectWord_invol
  · intro i j w hij
    exact OMA.P_mo_221176.reflectWord_far_comm i j w hij
  · exact OMA.P_mo_221176.countLetter_reflectWord
  · exact OMA.P_mo_221176.part3_words123_braid
  · exact OMA.P_mo_221176.part3_small_ssyts
  · intro j pq
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · intro i j pq
    rfl
  · intro j pq
    simp only [OMA.S_mo_221176.sRight, OMA.P_mo_221176.reflectSSYT_invol]
  · intro j k pq hjk
    simp only [OMA.S_mo_221176.sRight, OMA.P_mo_221176.reflectSSYT_far_comm j k pq.2 hjk]
  · exact OMA.P_mo_221176.part4_rsk_witness
  · exact OMA.P_mo_221176.part5_bk_contrast
