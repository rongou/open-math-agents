import OMAStatements.S_mo_230328

namespace OMA.S_mo_230328.Proof

/-! ### Basic `sumFin`, `countFin`, and `List.foldl` Lemmas -/

private theorem sumFin_congr : ∀ (k : Nat) (f g : Fin k → Int),
    (∀ i, f i = g i) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [sumFin]
    rw [sumFin_congr k _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFin_zero : ∀ (k : Nat), sumFin k (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by simp only [sumFin, sumFin_zero k]; omega

private theorem sumFin_const : ∀ (k : Nat) (c : Int), sumFin k (fun _ => c) = (k : Int) * c
  | 0, _ => by simp only [sumFin]; omega
  | k + 1, c => by
    simp only [sumFin, sumFin_const k c]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk]
    have hmul : ((k : Int) + 1) * c = (k : Int) * c + c := by
      rw [Int.add_mul, Int.one_mul]
    exact hmul.symm

private theorem sumFin_add : ∀ (k : Nat) (f g : Fin k → Int),
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sumFin, sumFin_add k]
    omega

private theorem sumFin_mul_left : ∀ (k : Nat) (c : Int) (f : Fin k → Int),
    sumFin k (fun i => c * f i) = c * sumFin k f
  | 0, _, _ => by simp only [sumFin, Int.mul_zero]
  | k + 1, c, f => by
    simp only [sumFin, sumFin_mul_left k c]
    rw [Int.mul_add]

private theorem sumFin_single : ∀ (k : Nat) (j : Fin k) (a : Int),
    sumFin k (fun i => if i = j then a else 0) = a
  | 0, j, _ => Fin.elim0 j
  | k + 1, j, a => by
    simp only [sumFin]
    if hj : j.val = k then
      have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
      subst hj_eq
      have hprev : sumFin k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩
          then a else 0) = 0 := by
        rw [sumFin_congr k _ (fun _ => 0) (fun i => by
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro h
            exact Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp only [if_neg hne]), sumFin_zero]
      rw [hprev]
      simp only [↓reduceIte]
      omega
    else
      have hj_lt : j.val < k := by omega
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro h
        exact hj (congrArg Fin.val h).symm
      simp only [if_neg hne]
      have hprev : sumFin k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j then a else 0) =
          sumFin k (fun i : Fin k => if i = ⟨j.val, hj_lt⟩ then a else 0) := by
        apply sumFin_congr
        intro i
        if hi : i = ⟨j.val, hj_lt⟩ then
          have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j :=
            Fin.ext (show i.val = j.val from congrArg Fin.val hi)
          simp only [if_pos hi, if_pos hi']
        else
          have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ j := by
            intro h
            exact hi (Fin.ext (show i.val = j.val from congrArg Fin.val h))
          simp only [if_neg hi, if_neg hi']
      rw [hprev, sumFin_single k ⟨j.val, hj_lt⟩ a]
      omega

private theorem sumFin_bool_eq_countFin : ∀ (k : Nat) (f : Fin k → Bool),
    sumFin k (fun i => if f i then 1 else 0) = (countFin k f : Int)
  | 0, _ => rfl
  | k + 1, f => by
    simp only [sumFin, countFin, sumFin_bool_eq_countFin k]
    cases f ⟨k, Nat.lt_succ_self k⟩ <;> simp

private theorem countFin_congr : ∀ (k : Nat) (f g : Fin k → Bool),
    (∀ i, f i = g i) → countFin k f = countFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [countFin]
    rw [countFin_congr k _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨k, Nat.lt_succ_self k⟩]

private theorem countFin_le_countFin : ∀ (k : Nat) (f g : Fin k → Bool),
    (∀ i, f i = true → g i = true) → countFin k f ≤ countFin k g
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, f, g, h => by
    simp only [countFin]
    have hrec := countFin_le_countFin k
      (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    have hlast := h ⟨k, Nat.lt_succ_self k⟩
    cases hf : f ⟨k, Nat.lt_succ_self k⟩ <;> cases hg : g ⟨k, Nat.lt_succ_self k⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hf, hg] at hlast; exact absurd (hlast rfl) (by decide)
    · simp only [↓reduceIte]; omega

private theorem countFin_lt_of_le_and_strict : ∀ (k : Nat) (f g : Fin k → Bool),
    (∀ i, f i = true → g i = true) →
    (∃ i : Fin k, g i = true ∧ f i = false) →
    countFin k f < countFin k g
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | k + 1, f, g, hle, ⟨i, hgi, hfi⟩ => by
    simp only [countFin]
    if hik : i.val = k then
      have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      subst hi_eq
      have hrec := countFin_le_countFin k
        (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j hj => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj)
      rw [hfi, hgi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    else
      have hilt : i.val < k := by omega
      have hrec := countFin_lt_of_le_and_strict k
        (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j hj => hle ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj)
        ⟨⟨i.val, hilt⟩, hgi, hfi⟩
      have hlast := hle ⟨k, Nat.lt_succ_self k⟩
      cases hf : f ⟨k, Nat.lt_succ_self k⟩ <;> cases hg : g ⟨k, Nat.lt_succ_self k⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hf, hg] at hlast; exact absurd (hlast rfl) (by decide)
      · simp only [↓reduceIte]; omega

private theorem countFin_true : ∀ (k : Nat), countFin k (fun _ => true) = k
  | 0 => rfl
  | k + 1 => by simp only [countFin, countFin_true k, ↓reduceIte]

private theorem countFin_false : ∀ (k : Nat), countFin k (fun _ => false) = 0
  | 0 => rfl
  | k + 1 => by simp only [countFin, countFin_false k, Bool.false_eq_true, ↓reduceIte]

private theorem countFin_compl : ∀ (k : Nat) (f : Fin k → Bool),
    countFin k f + countFin k (fun i => !f i) = k
  | 0, _ => rfl
  | k + 1, f => by
    simp only [countFin]
    have ih := countFin_compl k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    if hfk : f ⟨k, Nat.lt_succ_self k⟩ = true then
      simp only [hfk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
    else
      have hfk' : f ⟨k, Nat.lt_succ_self k⟩ = false := Bool.eq_false_iff.mpr hfk
      simp only [hfk', Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem countFin_update_false : ∀ (k : Nat) (f : Fin k → Bool) (j : Fin k),
    f j = true →
    countFin k (fun i => if i = j then false else f i) + 1 = countFin k f
  | 0, _, j, _ => Fin.elim0 j
  | k + 1, f, j, hj => by
    simp only [countFin]
    if hjk : j.val = k then
      have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      subst hj_eq
      simp only [↓reduceIte, hj]
      have hprev : countFin k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩
          then false else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          countFin k (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply countFin_congr
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; exact Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        rw [if_neg hne]
      rw [hprev]
      simp only [Bool.false_eq_true, ↓reduceIte]
    else
      have hjlt : j.val < k := by omega
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro h; exact hjk (congrArg Fin.val h).symm
      simp only [if_neg hne]
      have hprev : countFin k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j
          then false else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          countFin k (fun i : Fin k =>
            if i = ⟨j.val, hjlt⟩ then false else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply countFin_congr
        intro i
        if hi : i = ⟨j.val, hjlt⟩ then
          have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j :=
            Fin.ext (show i.val = j.val from congrArg Fin.val hi)
          simp only [if_pos hi, if_pos hi']
        else
          have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ j := by
            intro h; exact hi (Fin.ext (show i.val = j.val from congrArg Fin.val h))
          simp only [if_neg hi, if_neg hi']
      rw [hprev]
      have ih := countFin_update_false k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨j.val, hjlt⟩ hj
      omega

private theorem countFin_single : ∀ (k : Nat) (j : Fin k),
    countFin k (fun i => decide (i = j)) = 1 := by
  intro k j
  have h := countFin_update_false k (fun i => decide (i = j)) j (by simp)
  have h0 : countFin k (fun i => if i = j then false else decide (i = j)) = 0 := by
    rw [countFin_congr k _ (fun _ => false) (fun i => by
      if hi : i = j then simp only [if_pos hi] else simp only [if_neg hi, decide_eq_false hi]),
      countFin_false]
  omega

private theorem countFin_pair : ∀ (k : Nat) (a b : Fin k), a ≠ b →
    countFin k (fun i => decide (i = a ∨ i = b)) = 2 := by
  intro k a b hab
  have h := countFin_update_false k (fun i => decide (i = a ∨ i = b)) a (by simp)
  have h1 : countFin k (fun i => if i = a then false else decide (i = a ∨ i = b)) =
      countFin k (fun i => decide (i = b)) := by
    apply countFin_congr
    intro i
    if hia : i = a then
      subst hia
      simp only [↓reduceIte, decide_eq_false hab]
    else
      simp only [if_neg hia]
      if hib : i = b then
        simp only [hib, or_true, decide_true]
      else
        simp only [decide_eq_false (show ¬(i = a ∨ i = b) by intro h; cases h <;> contradiction),
          decide_eq_false hib]
  rw [h1, countFin_single] at h
  omega

private theorem exists_true_of_countFin_pos : ∀ (k : Nat) (f : Fin k → Bool),
    0 < countFin k f → ∃ i : Fin k, f i = true
  | 0, _, h => by simp only [countFin] at h; omega
  | k + 1, f, h => by
    simp only [countFin] at h
    cases hlast : f ⟨k, Nat.lt_succ_self k⟩
    · rw [hlast] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      rcases exists_true_of_countFin_pos k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) h
        with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩

private theorem foldl_add_shift {α : Type} (g : α → Int) :
    ∀ (l : List α) (init : Int),
      l.foldl (fun acc t => acc + g t) init = init + l.foldl (fun acc t => acc + g t) 0
  | [], init => by simp only [List.foldl]; omega
  | x :: xs, init => by
    simp only [List.foldl]
    rw [foldl_add_shift g xs (init + g x), foldl_add_shift g xs (0 + g x)]
    omega

/-! ### Part 1: Exact H-Representation of `P(G)` -/

private theorem foldl_range_const : ∀ (k : Nat),
    (List.range k).foldl (fun acc (_ : Nat) => acc + (1 : Int)) 0 = (k : Int)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    rw [foldl_range_const k]
    omega

private theorem foldl_range_thresh (a : Int) : ∀ (k : Nat), 0 ≤ a → a ≤ (k : Int) →
    (List.range k).foldl
      (fun acc (t : Nat) => acc + (1 : Int) * if decide ((t + 1 : Int) ≤ a) then 1 else 0) 0 = a
  | 0, ha0, hak => by simp only [List.range_zero, List.foldl]; omega
  | k + 1, ha0, hak => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    if hle : ((k : Int) + 1) ≤ a then
      have heq : a = (k : Int) + 1 := by omega
      subst heq
      have hcongr : (List.range k).foldl
          (fun acc (t : Nat) =>
            acc + (1 : Int) * if decide (((t : Int) + 1) ≤ (k : Int) + 1) then 1 else 0) 0 =
          (List.range k).foldl (fun acc (_ : Nat) => acc + (1 : Int)) 0 := by
        have hstep : ∀ (l : List Nat) (init : Int), (∀ t ∈ l, t < k) →
            l.foldl (fun acc (t : Nat) =>
              acc + (1 : Int) * if decide (((t : Int) + 1) ≤ (k : Int) + 1) then 1 else 0) init =
            l.foldl (fun acc (_ : Nat) => acc + (1 : Int)) init := by
          intro l
          induction l with
          | nil => intro init _; rfl
          | cons x xs ih =>
            intro init hall
            simp only [List.foldl]
            have hx : x < k := hall x (List.mem_cons_self ..)
            have hcond : decide (((x : Int) + 1) ≤ (k : Int) + 1) = true := by
              rw [decide_eq_true_iff]; omega
            simp only [hcond, ↓reduceIte, Int.mul_one]
            exact ih (init + 1) (fun t ht => hall t (List.mem_cons_of_mem x ht))
        exact hstep (List.range k) 0 (fun t ht => List.mem_range.mp ht)
      rw [hcongr, foldl_range_const k]
      have hcond : decide (((k : Int) + 1) ≤ (k : Int) + 1) = true := by
        rw [decide_eq_true_iff]; omega
      simp only [hcond, ↓reduceIte, Int.mul_one]
    else
      have hrec := foldl_range_thresh a k ha0 (by omega)
      rw [hrec]
      have hcond : decide (((k : Int) + 1) ≤ a) = false := by
        rw [decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero]

private theorem foldl_map {α β γ : Type} (f : γ → β → γ) (g : α → β) :
    ∀ (l : List α) (init : γ), (l.map g).foldl f init = l.foldl (fun acc x => f acc (g x)) init
  | [], _ => rfl
  | x :: xs, init => by simp only [List.map, List.foldl, foldl_map f g xs]

private theorem part1_h_rep (n m : Nat) (edges : Fin m → Fin n × Fin n) (D : Int) (hD : 0 < D)
    (z : Fin n → Int) (y : Fin m → Int) :
    InSubgraphPolytope edges D z y ↔ IsConvexCombSubgraphs edges D z y false := by
  constructor
  · rintro ⟨hz, hy⟩
    let Dn : Nat := D.toNat
    have hDn : (Dn : Int) = D := Int.toNat_of_nonneg (by omega)
    let mkTerm : Nat → Nat × (Fin n → Bool) × (Fin m → Bool) := fun t =>
      (1, fun v => decide ((t + 1 : Int) ≤ z v), fun e => decide ((t + 1 : Int) ≤ y e))
    refine ⟨(List.range Dn).map mkTerm, ?_, ?_, ?_, ?_⟩
    · intro term hmem
      rcases List.mem_map.mp hmem with ⟨t, _, rfl⟩
      refine ⟨?_, fun h => absurd h (by decide)⟩
      intro e he
      have hye : (t + 1 : Int) ≤ y e := of_decide_eq_true he
      rcases hy e with ⟨_, h1, h2⟩
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    · rw [foldl_map]
      simp only [mkTerm, Int.ofNat_one]
      rw [foldl_range_const Dn, hDn]
    · intro v
      rw [foldl_map]
      simp only [mkTerm]
      exact foldl_range_thresh (z v) Dn (hz v).1 (by rw [hDn]; exact (hz v).2)
    · intro e
      rw [foldl_map]
      simp only [mkTerm]
      have hye_le : y e ≤ (Dn : Int) := by
        rw [hDn]
        have h1 := (hy e).2.1
        have h2 := (hz (edges e).1).2
        omega
      exact foldl_range_thresh (y e) Dn (hy e).1 hye_le
  · rintro ⟨terms, hsub, hsumD, hsumZ, hsumY⟩
    have hbounds : ∀ (l : List (Nat × (Fin n → Bool) × (Fin m → Bool))),
        (∀ t ∈ l, IsSubgraph edges t.2.1 t.2.2) →
        (∀ v : Fin n,
          0 ≤ l.foldl (fun acc t => acc + (t.1 : Int) * if t.2.1 v then 1 else 0) 0 ∧
          l.foldl (fun acc t => acc + (t.1 : Int) * if t.2.1 v then 1 else 0) 0 ≤
            l.foldl (fun acc t => acc + (t.1 : Int)) 0) ∧
        (∀ e : Fin m,
          0 ≤ l.foldl (fun acc t => acc + (t.1 : Int) * if t.2.2 e then 1 else 0) 0 ∧
          l.foldl (fun acc t => acc + (t.1 : Int) * if t.2.2 e then 1 else 0) 0 ≤
            l.foldl (fun acc t => acc + (t.1 : Int) * if t.2.1 (edges e).1 then 1 else 0) 0 ∧
          l.foldl (fun acc t => acc + (t.1 : Int) * if t.2.2 e then 1 else 0) 0 ≤
            l.foldl (fun acc t => acc + (t.1 : Int) * if t.2.1 (edges e).2 then 1 else 0) 0) := by
      intro l
      induction l with
      | nil =>
        intro _
        simp only [List.foldl]
        exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩
      | cons t ts ih =>
        intro hall
        have ht : IsSubgraph edges t.2.1 t.2.2 := hall t (List.mem_cons_self ..)
        rcases ih (fun x hx => hall x (List.mem_cons_of_mem t hx)) with ⟨ihv, ihe⟩
        refine ⟨fun v => ?_, fun e => ?_⟩
        · simp only [List.foldl]
          rw [foldl_add_shift (fun x : Nat × (Fin n → Bool) × (Fin m → Bool) =>
            (x.1 : Int) * if x.2.1 v then 1 else 0) ts,
            foldl_add_shift (fun x : Nat × (Fin n → Bool) × (Fin m → Bool) => (x.1 : Int)) ts]
          have htv := ihv v
          cases t.2.1 v
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]; omega
          · simp only [↓reduceIte, Int.mul_one]; omega
        · simp only [List.foldl]
          rw [foldl_add_shift (fun x : Nat × (Fin n → Bool) × (Fin m → Bool) =>
            (x.1 : Int) * if x.2.2 e then 1 else 0) ts,
            foldl_add_shift (fun x : Nat × (Fin n → Bool) × (Fin m → Bool) =>
              (x.1 : Int) * if x.2.1 (edges e).1 then 1 else 0) ts,
            foldl_add_shift (fun x : Nat × (Fin n → Bool) × (Fin m → Bool) =>
              (x.1 : Int) * if x.2.1 (edges e).2 then 1 else 0) ts]
          have hte := ihe e
          cases hte_b : t.2.2 e
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            cases t.2.1 (edges e).1 <;> cases t.2.1 (edges e).2 <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_one] <;> omega
          · rcases ht e hte_b with ⟨h1, h2⟩
            rw [h1, h2]
            simp only [↓reduceIte, Int.mul_one]
            omega
    rcases hbounds terms (fun t ht => (hsub t ht).1) with ⟨hv, he⟩
    refine ⟨fun v => ?_, fun e => ?_⟩
    · rw [← hsumZ v, ← hsumD]; exact hv v
    · rw [← hsumY e, ← hsumZ (edges e).1, ← hsumZ (edges e).2]; exact he e

/-! ### Part 2: Connectivity, Component Leaders, Forest Euler Formula, and `P*(G)` Validity -/

private theorem anyEdgeBool_eq_true_iff : ∀ (m : Nat) (p : Fin m → Bool),
    anyEdgeBool m p = true ↔ ∃ e : Fin m, p e = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨e, _⟩ => Fin.elim0 e⟩
  | m + 1, p => by
    simp only [anyEdgeBool, Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · rcases (anyEdgeBool_eq_true_iff m _).mp h with ⟨e, he⟩
        exact ⟨⟨e.val, Nat.lt_succ_of_lt e.isLt⟩, he⟩
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, h⟩
    · rintro ⟨e, he⟩
      if hem : e.val = m then
        have hEq : e = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hem
        subst hEq
        exact Or.inr he
      else
        exact Or.inl ((anyEdgeBool_eq_true_iff m _).mpr ⟨⟨e.val, by omega⟩, he⟩)

private theorem reachBool_refl {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool) :
    ∀ (k : Nat) (u : Fin n), reachBool edges F k u u = true
  | 0, u => by simp [reachBool]
  | k + 1, u => by simp [reachBool, reachBool_refl edges F k u]

private theorem reachBool_mono_k {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool)
    (u v : Fin n) : ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ →
      reachBool edges F k₁ u v = true → reachBool edges F k₂ u v = true := by
  intro k₁ k₂ hle h
  induction hle with
  | refl => exact h
  | step _ ih => simp [reachBool, ih]

private theorem reachBool_step_add {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool)
    (k : Nat) {u v w : Fin n} (e : Fin m) (hFe : F e = true)
    (hadj : ((edges e).1 = u ∧ (edges e).2 = v) ∨ ((edges e).1 = v ∧ (edges e).2 = u))
    (hreach : reachBool edges F k v w = true) :
    reachBool edges F (k + 1) u w = true := by
  simp only [reachBool, Bool.or_eq_true]
  right
  rw [anyEdgeBool_eq_true_iff]
  refine ⟨e, ?_⟩
  rw [hFe, Bool.true_and, Bool.or_eq_true]
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2, decide_eq_true rfl, Bool.true_and]; exact hreach
  · right; rw [h1, h2, decide_eq_true rfl, Bool.true_and]; exact hreach

private inductive Walk {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool) :
    Fin n → Fin n → Prop where
  | refl (u : Fin n) : Walk edges F u u
  | step {u v w : Fin n} (e : Fin m) :
      F e = true →
      (((edges e).1 = u ∧ (edges e).2 = v) ∨ ((edges e).1 = v ∧ (edges e).2 = u)) →
      Walk edges F v w → Walk edges F u w

private theorem walk_trans {n m : Nat} {edges : Fin m → Fin n × Fin n} {F : Fin m → Bool}
    {u v w : Fin n} (h1 : Walk edges F u v) (h2 : Walk edges F v w) : Walk edges F u w := by
  induction h1 with
  | refl _ => exact h2
  | step e hFe hadj _ ih => exact Walk.step e hFe hadj (ih h2)

private theorem walk_symm {n m : Nat} {edges : Fin m → Fin n × Fin n} {F : Fin m → Bool}
    {u v : Fin n} (h : Walk edges F u v) : Walk edges F v u := by
  induction h with
  | refl u => exact Walk.refl u
  | step e hFe hadj _ ih =>
    have hadj' : ((edges e).1 = _ ∧ (edges e).2 = _) ∨ ((edges e).1 = _ ∧ (edges e).2 = _) :=
      hadj.symm
    exact walk_trans ih (Walk.step e hFe hadj' (Walk.refl _))

private theorem walk_mono_F {n m : Nat} {edges : Fin m → Fin n × Fin n} {F₁ F₂ : Fin m → Bool}
    (hle : ∀ e, F₁ e = true → F₂ e = true) {u v : Fin n} (h : Walk edges F₁ u v) :
    Walk edges F₂ u v := by
  induction h with
  | refl u => exact Walk.refl u
  | step e hFe hadj _ ih => exact Walk.step e (hle e hFe) hadj ih

private theorem reachBool_to_walk {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool) :
    ∀ (k : Nat) (u v : Fin n), reachBool edges F k u v = true → Walk edges F u v
  | 0, u, v, h => by
    have heq : u = v := of_decide_eq_true h
    subst heq
    exact Walk.refl u
  | k + 1, u, v, h => by
    simp only [reachBool, Bool.or_eq_true] at h
    rcases h with h | h
    · exact reachBool_to_walk edges F k u v h
    · rw [anyEdgeBool_eq_true_iff] at h
      rcases h with ⟨e, he⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
      rcases he with ⟨hFe, ⟨h1, hr⟩ | ⟨h2, hr⟩⟩
      · exact Walk.step e hFe (Or.inl ⟨h1, rfl⟩) (reachBool_to_walk edges F k _ v hr)
      · exact Walk.step e hFe (Or.inr ⟨rfl, h2⟩) (reachBool_to_walk edges F k _ v hr)

private theorem reachBool_stabilize {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool)
    (v : Fin n) :
    ∀ (k : Nat),
      (∀ u : Fin n, reachBool edges F (k + 1) u v = reachBool edges F k u v) →
      ∀ (j : Nat) (u : Fin n), reachBool edges F (k + j) u v = reachBool edges F k u v := by
  intro k hstab j
  induction j with
  | zero => intro u; rfl
  | succ j ih =>
    intro u
    have hstep : reachBool edges F (k + j + 1) u v = reachBool edges F (k + 1) u v := by
      simp only [reachBool]
      rw [ih u]
      have hcongr : anyEdgeBool m (fun e =>
          F e && ((decide ((edges e).1 = u) && reachBool edges F (k + j) (edges e).2 v) ||
                  (decide ((edges e).2 = u) && reachBool edges F (k + j) (edges e).1 v))) =
          anyEdgeBool m (fun e =>
          F e && ((decide ((edges e).1 = u) && reachBool edges F k (edges e).2 v) ||
                  (decide ((edges e).2 = u) && reachBool edges F k (edges e).1 v))) := by
        have hfn : ∀ (r : Nat) (p q : Fin r → Bool), (∀ i, p i = q i) →
            anyEdgeBool r p = anyEdgeBool r q := by
          intro r
          induction r with
          | zero => intro _ _ _; rfl
          | succ r ihr =>
            intro p q hpq
            simp only [anyEdgeBool]
            rw [ihr _ _ (fun i => hpq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
              hpq ⟨r, Nat.lt_succ_self r⟩]
        apply hfn
        intro e
        rw [ih (edges e).2, ih (edges e).1]
      rw [hcongr]
    exact hstep.trans (hstab u)

private theorem reachBool_stable_at_n {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (F : Fin m → Bool) (v : Fin n) :
    ∀ (j : Nat) (u : Fin n), reachBool edges F (n + j) u v = reachBool edges F n u v := by
  have hcount_le : ∀ k : Nat, countFin n (fun u => reachBool edges F k u v) ≤ n := by
    intro k
    calc countFin n (fun u => reachBool edges F k u v)
        ≤ countFin n (fun _ => true) := countFin_le_countFin n _ _ (fun _ _ => rfl)
      _ = n := countFin_true n
  have hstrict_or_eq : ∀ k : Nat,
      (∀ u : Fin n, reachBool edges F (k + 1) u v = reachBool edges F k u v) ∨
      countFin n (fun u => reachBool edges F k u v) <
        countFin n (fun u => reachBool edges F (k + 1) u v) := by
    intro k
    have hle : ∀ u : Fin n,
        reachBool edges F k u v = true → reachBool edges F (k + 1) u v = true :=
      fun u hu => reachBool_mono_k edges F u v (Nat.le_succ k) hu
    if hex : anyEdgeBool n (fun u => reachBool edges F (k + 1) u v && !reachBool edges F k u v) = true then
      right
      rcases (anyEdgeBool_eq_true_iff n _).mp hex with ⟨u, hu⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
      exact countFin_lt_of_le_and_strict n _ _ hle ⟨u, hu.1, hu.2⟩
    else
      left
      intro u
      have hnot : ¬ (reachBool edges F (k + 1) u v = true ∧ reachBool edges F k u v = false) := by
        intro ⟨h1, h2⟩
        apply hex
        rw [anyEdgeBool_eq_true_iff]
        exact ⟨u, by rw [h1, h2]; rfl⟩
      cases hk : reachBool edges F k u v
      · cases hk1 : reachBool edges F (k + 1) u v
        · rfl
        · exact absurd ⟨hk1, hk⟩ hnot
      · exact hle u hk
  have hexists_stab : ∀ (r : Nat),
      (∃ k : Nat, k ≤ r ∧ ∀ u : Fin n, reachBool edges F (k + 1) u v = reachBool edges F k u v) ∨
      r + 1 ≤ countFin n (fun u => reachBool edges F r u v) := by
    intro r
    induction r with
    | zero =>
      right
      have hv0 : reachBool edges F 0 v v = true := reachBool_refl edges F 0 v
      have h1 : 1 ≤ countFin n (fun u => reachBool edges F 0 u v) := by
        have := countFin_update_false n (fun u => reachBool edges F 0 u v) v hv0
        omega
      exact h1
    | succ r ih =>
      rcases ih with ⟨k, hkr, hstab⟩ | hcnt
      · exact Or.inl ⟨k, Nat.le_succ_of_le hkr, hstab⟩
      · rcases hstrict_or_eq r with hstab | hlt
        · exact Or.inl ⟨r, Nat.le_succ r, hstab⟩
        · exact Or.inr (by omega)
  have hstab_le_n : ∃ k : Nat, k ≤ n ∧
      ∀ u : Fin n, reachBool edges F (k + 1) u v = reachBool edges F k u v := by
    rcases hexists_stab n with h | hcnt
    · exact h
    · have := hcount_le n; omega
  rcases hstab_le_n with ⟨k, hkn, hstab⟩
  intro j u
  have h1 : n + j = k + (n - k + j) := by omega
  have h2 : n = k + (n - k) := by omega
  have hl : reachBool edges F (n + j) u v = reachBool edges F k u v := by
    rw [h1]
    exact reachBool_stabilize edges F v k hstab (n - k + j) u
  have hr : reachBool edges F n u v = reachBool edges F k u v := by
    have hstep := reachBool_stabilize edges F v k hstab (n - k) u
    rw [← h2] at hstep
    exact hstep
  exact hl.trans hr.symm

private theorem walk_to_reachBool_n {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (F : Fin m → Bool) {u v : Fin n} (h : Walk edges F u v) :
    reachBool edges F n u v = true := by
  have hex : ∃ k : Nat, reachBool edges F k u v = true := by
    induction h with
    | refl u => exact ⟨0, reachBool_refl edges F 0 u⟩
    | step e hFe hadj _ ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, reachBool_step_add edges F k e hFe hadj hk⟩
  rcases hex with ⟨k, hk⟩
  have hge : reachBool edges F (n + k) u v = true :=
    reachBool_mono_k edges F u v (Nat.le_add_left k n) hk
  rw [reachBool_stable_at_n edges F v k u] at hge
  exact hge

private theorem walk_iff_reachBool_n {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (F : Fin m → Bool) (u v : Fin n) :
    Walk edges F u v ↔ reachBool edges F n u v = true :=
  ⟨walk_to_reachBool_n edges F, reachBool_to_walk edges F n u v⟩

private theorem walk_insert_edge {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (F' : Fin m → Bool) (e₀ : Fin m) :
    let F : Fin m → Bool := fun e => if e = e₀ then true else F' e
    ∀ {u v : Fin n}, Walk edges F u v →
      Walk edges F' u v ∨
      (Walk edges F' u (edges e₀).1 ∧ Walk edges F' (edges e₀).2 v) ∨
      (Walk edges F' u (edges e₀).2 ∧ Walk edges F' (edges e₀).1 v) := by
  intro F u v h
  induction h with
  | refl u => exact Or.inl (Walk.refl u)
  | step e hFe hadj _ ih =>
    if hee : e = e₀ then
      subst hee
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ih with hvw | ⟨hva, hbv⟩ | ⟨hvb, hav⟩
        · exact Or.inr (Or.inl ⟨h1 ▸ Walk.refl _, h2 ▸ hvw⟩)
        · exact Or.inr (Or.inl ⟨h1 ▸ Walk.refl _, hbv⟩)
        · exact Or.inl (h1 ▸ hav)
      · rcases ih with hvw | ⟨hva, hbv⟩ | ⟨hvb, hav⟩
        · exact Or.inr (Or.inr ⟨h2 ▸ Walk.refl _, h1 ▸ hvw⟩)
        · exact Or.inl (h2 ▸ hbv)
        · exact Or.inr (Or.inr ⟨h2 ▸ Walk.refl _, hav⟩)
    else
      have hF'e : F' e = true := by simp only [F, if_neg hee] at hFe; exact hFe
      rcases ih with hvw | ⟨hva, hbv⟩ | ⟨hvb, hav⟩
      · exact Or.inl (Walk.step e hF'e hadj hvw)
      · exact Or.inr (Or.inl ⟨Walk.step e hF'e hadj hva, hbv⟩)
      · exact Or.inr (Or.inr ⟨Walk.step e hF'e hadj hvb, hav⟩)

/-- Component leader predicate: `v` has no strictly smaller vertex reachable from it in `F`. -/
private def isLeader {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool)
    (v : Fin n) : Bool :=
  !anyEdgeBool n (fun w => decide (w.val < v.val) && reachBool edges F n w v)

private theorem isLeader_true_iff {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool)
    (v : Fin n) :
    isLeader edges F v = true ↔ ∀ w : Fin n, w.val < v.val → ¬ Walk edges F w v := by
  simp only [isLeader, Bool.not_eq_true']
  constructor
  · intro h w hw hwalk
    have htrue : anyEdgeBool n (fun w => decide (w.val < v.val) && reachBool edges F n w v) = true := by
      rw [anyEdgeBool_eq_true_iff]
      exact ⟨w, by rw [decide_eq_true hw, walk_to_reachBool_n edges F hwalk]; rfl⟩
    rw [h] at htrue
    exact absurd htrue (by decide)
  · intro h
    cases hval : anyEdgeBool n (fun w => decide (w.val < v.val) && reachBool edges F n w v)
    · rfl
    · rcases (anyEdgeBool_eq_true_iff n _).mp hval with ⟨w, hw⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      exact absurd (reachBool_to_walk edges F n w v hw.2) (h w hw.1)

private theorem exists_leader_of_vertex {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (F : Fin m → Bool) (v : Fin n) :
    ∃ r : Fin n, isLeader edges F r = true ∧ Walk edges F r v := by
  have hstrong : ∀ (bound : Nat) (x : Fin n), x.val < bound → Walk edges F x v →
      ∃ r : Fin n, isLeader edges F r = true ∧ Walk edges F r v := by
    intro bound
    induction bound with
    | zero => intro x hx _; omega
    | succ b ih =>
      intro x hx hxv
      cases hl : isLeader edges F x
      · simp only [isLeader, Bool.not_eq_false'] at hl
        rcases (anyEdgeBool_eq_true_iff n _).mp hl with ⟨w, hw⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ih w (by omega) (walk_trans (reachBool_to_walk edges F n w x hw.2) hxv)
      · exact ⟨x, hl, hxv⟩
  exact hstrong n v v.isLt (Walk.refl v)

private theorem leader_unique {n m : Nat} (edges : Fin m → Fin n × Fin n) (F : Fin m → Bool)
    {r₁ r₂ : Fin n} (h1 : isLeader edges F r₁ = true) (h2 : isLeader edges F r₂ = true)
    (hw : Walk edges F r₁ r₂) : r₁ = r₂ := by
  have h1' := (isLeader_true_iff edges F r₁).mp h1
  have h2' := (isLeader_true_iff edges F r₂).mp h2
  if hlt : r₁.val < r₂.val then
    exact absurd hw (h2' r₁ hlt)
  else if hgt : r₂.val < r₁.val then
    exact absurd (walk_symm hw) (h1' r₂ hgt)
  else
    exact Fin.ext (by omega)

private theorem countFin_leader_insert_bridge {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (F' : Fin m → Bool) (e₀ : Fin m)
    (hbridge : ¬ Walk edges F' (edges e₀).1 (edges e₀).2) :
    let F : Fin m → Bool := fun e => if e = e₀ then true else F' e
    countFin n (isLeader edges F) + 1 = countFin n (isLeader edges F') := by
  intro F
  have hleF : ∀ e, F' e = true → F e = true := by
    intro e he
    if hee : e = e₀ then simp only [F, if_pos hee] else simp only [F, if_neg hee]; exact he
  rcases exists_leader_of_vertex edges F' (edges e₀).1 with ⟨ra, hra_l, hra_w⟩
  rcases exists_leader_of_vertex edges F' (edges e₀).2 with ⟨rb, hrb_l, hrb_w⟩
  have hrab_ne : ra ≠ rb := by
    intro heq
    subst heq
    exact hbridge (walk_trans (walk_symm hra_w) hrb_w)
  let big : Fin n := if ra.val < rb.val then rb else ra
  let small : Fin n := if ra.val < rb.val then ra else rb
  have hsb_lt : small.val < big.val := by
    if hlt : ra.val < rb.val then
      simp only [small, big, if_pos hlt]; exact hlt
    else
      simp only [small, big, if_neg hlt]
      have hne : ra.val ≠ rb.val := fun h => hrab_ne (Fin.ext h)
      omega
  have hbig_l' : isLeader edges F' big = true := by
    if hlt : ra.val < rb.val then simp only [big, if_pos hlt]; exact hrb_l
    else simp only [big, if_neg hlt]; exact hra_l
  have hwalk_ab_F : Walk edges F (edges e₀).1 (edges e₀).2 :=
    Walk.step e₀ (by simp [F]) (Or.inl ⟨rfl, rfl⟩) (Walk.refl _)
  have hwalk_sb_F : Walk edges F small big := by
    if hlt : ra.val < rb.val then
      simp only [small, big, if_pos hlt]
      exact walk_trans (walk_mono_F hleF hra_w)
        (walk_trans hwalk_ab_F (walk_mono_F hleF (walk_symm hrb_w)))
    else
      simp only [small, big, if_neg hlt]
      exact walk_trans (walk_mono_F hleF hrb_w)
        (walk_trans (walk_symm hwalk_ab_F) (walk_mono_F hleF (walk_symm hra_w)))
  have hbig_not_l : isLeader edges F big = false := by
    cases hb : isLeader edges F big
    · rfl
    · exact absurd hwalk_sb_F ((isLeader_true_iff edges F big).mp hb small hsb_lt)
  have hcongr : countFin n (isLeader edges F) =
      countFin n (fun v => if v = big then false else isLeader edges F' v) := by
    apply countFin_congr
    intro v
    if hvb : v = big then
      subst hvb
      rw [if_pos rfl, hbig_not_l]
    else
      rw [if_neg hvb]
      cases hv' : isLeader edges F' v
      · cases hv : isLeader edges F v
        · rfl
        · have hv_all := (isLeader_true_iff edges F v).mp hv
          have hv'_all : ∀ w : Fin n, w.val < v.val → ¬ Walk edges F' w v :=
            fun w hw hwalk => hv_all w hw (walk_mono_F hleF hwalk)
          have := (isLeader_true_iff edges F' v).mpr hv'_all
          rw [hv'] at this
          exact absurd this (by decide)
      · cases hv : isLeader edges F v
        · simp only [isLeader, Bool.not_eq_false'] at hv
          rcases (anyEdgeBool_eq_true_iff n _).mp hv with ⟨w, hw⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          have hwalkF : Walk edges F w v := reachBool_to_walk edges F n w v hw.2
          rcases walk_insert_edge edges F' e₀ hwalkF with hwv' | ⟨hwa, hbv⟩ | ⟨hwb, hav⟩
          · exact absurd hwv' ((isLeader_true_iff edges F' v).mp hv' w hw.1)
          · have hv_eq_rb : v = rb := leader_unique edges F' hv' hrb_l
              (walk_trans (walk_symm hbv) (walk_symm hrb_w))
            have hlt_ab : rb.val < ra.val := by
              if hlt : ra.val < rb.val then
                have : big = rb := by simp only [big, if_pos hlt]
                exact absurd (hv_eq_rb.trans this.symm) hvb
              else
                have hne : ra.val ≠ rb.val := fun h => hrab_ne (Fin.ext h)
                omega
            have hwa_ra : Walk edges F' w ra := walk_trans hwa (walk_symm hra_w)
            have hw_ge_ra : ra.val ≤ w.val := by
              if hlt : w.val < ra.val then
                exact absurd hwa_ra ((isLeader_true_iff edges F' ra).mp hra_l w hlt)
              else omega
            omega
          · have hv_eq_ra : v = ra := leader_unique edges F' hv' hra_l
              (walk_trans (walk_symm hav) (walk_symm hra_w))
            have hlt_ba : ra.val < rb.val := by
              if hlt : ra.val < rb.val then exact hlt
              else
                have : big = ra := by simp only [big, if_neg hlt]
                exact absurd (hv_eq_ra.trans this.symm) hvb
            have hwb_rb : Walk edges F' w rb := walk_trans hwb (walk_symm hrb_w)
            have hw_ge_rb : rb.val ≤ w.val := by
              if hlt : w.val < rb.val then
                exact absurd hwb_rb ((isLeader_true_iff edges F' rb).mp hrb_l w hlt)
              else omega
            omega
        · rfl
  rw [hcongr]
  exact countFin_update_false n (isLeader edges F') big hbig_l'

private theorem forest_euler_formula {n m : Nat} (edges : Fin m → Fin n × Fin n) :
    ∀ (k : Nat) (F : Fin m → Bool),
      countFin m F = k → IsForest edges F →
      countFin n (isLeader edges F) + k = n := by
  intro k
  induction k with
  | zero =>
    intro F hF0 _
    have hF_false : ∀ e : Fin m, F e = false := by
      intro e
      cases hFe : F e
      · rfl
      · have hpos := countFin_update_false m F e hFe
        omega
    have hlead_true : ∀ v : Fin n, isLeader edges F v = true := by
      intro v
      rw [isLeader_true_iff]
      intro w hlt hwalk
      cases hwalk with
      | refl => omega
      | step e hFe _ _ => rw [hF_false e] at hFe; exact absurd hFe (by decide)
    rw [countFin_congr n (isLeader edges F) (fun _ => true) hlead_true, countFin_true]
    omega
  | succ k ih =>
    intro F hFk hfor
    rcases exists_true_of_countFin_pos m F (by omega) with ⟨e₀, he₀⟩
    let F' : Fin m → Bool := fun e => if e = e₀ then false else F e
    have hF'_cnt : countFin m F' = k := by
      change countFin m (fun e => if e = e₀ then false else F e) = k
      have h := countFin_update_false m F e₀ he₀
      omega
    have hF'_for : IsForest edges F' := by
      intro e he
      have hne : e ≠ e₀ := by
        intro hEq; subst hEq; simp only [F', ↓reduceIte] at he; exact absurd he (by decide)
      have hFe : F e = true := by simp only [F', if_neg hne] at he; exact he
      have hno := hfor e hFe
      cases hr : reachBool edges (fun e' => if e' = e then false else F' e') n
          (edges e).1 (edges e).2
      · rfl
      · have hw1 := reachBool_to_walk edges _ n _ _ hr
        have hle : ∀ e', (if e' = e then false else F' e') = true →
            (if e' = e then false else F e') = true := by
          intro e' h'
          if h1 : e' = e then simp only [if_pos h1] at h'; exact absurd h' (by decide)
          else
            simp only [if_neg h1] at h' ⊢
            if h2 : e' = e₀ then simp only [F', if_pos h2] at h'; exact absurd h' (by decide)
            else simp only [F', if_neg h2] at h'; exact h'
        have hr2 := walk_to_reachBool_n edges _ (walk_mono_F hle hw1)
        rw [hno] at hr2
        exact absurd hr2 (by decide)
    have hbridge : ¬ Walk edges F' (edges e₀).1 (edges e₀).2 := by
      intro hw
      have hr := walk_to_reachBool_n edges F' hw
      rw [hfor e₀ he₀] at hr
      exact absurd hr (by decide)
    have hF_eq : ∀ e : Fin m, (if e = e₀ then true else F' e) = F e := by
      intro e
      if hee : e = e₀ then subst hee; simp only [↓reduceIte, he₀]
      else simp only [F', if_neg hee]
    have hstep := countFin_leader_insert_bridge edges F' e₀ hbridge
    have hlead_eq : countFin n (isLeader edges (fun e => if e = e₀ then true else F' e)) =
        countFin n (isLeader edges F) := by
      apply countFin_congr
      intro v
      have hreach_eq : ∀ w : Fin n,
          reachBool edges (fun e => if e = e₀ then true else F' e) n w v =
          reachBool edges F n w v := by
        intro w
        have hiff : Walk edges (fun e => if e = e₀ then true else F' e) w v ↔ Walk edges F w v :=
          ⟨walk_mono_F (fun e h => by rw [← hF_eq e]; exact h),
           walk_mono_F (fun e h => by rw [hF_eq e]; exact h)⟩
        cases h1 : reachBool edges (fun e => if e = e₀ then true else F' e) n w v <;>
        cases h2 : reachBool edges F n w v
        · rfl
        · have := hiff.mpr (reachBool_to_walk edges F n w v h2)
          have := walk_to_reachBool_n edges _ this
          rw [h1] at this; exact absurd this (by decide)
        · have := hiff.mp (reachBool_to_walk edges _ n w v h1)
          have := walk_to_reachBool_n edges F this
          rw [h2] at this; exact absurd this (by decide)
        · rfl
      simp only [isLeader]
      have hfn : ∀ (r : Nat) (p q : Fin r → Bool), (∀ i, p i = q i) →
          anyEdgeBool r p = anyEdgeBool r q := by
        intro r
        induction r with
        | zero => intro _ _ _; rfl
        | succ r ihr =>
          intro p q hpq
          simp only [anyEdgeBool]
          rw [ihr _ _ (fun i => hpq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
            hpq ⟨r, Nat.lt_succ_self r⟩]
      rw [hfn n _ _ (fun w => by rw [hreach_eq w])]
    dsimp only at hstep
    rw [hlead_eq] at hstep
    have ih' := ih F' hF'_cnt hF'_for
    omega

private theorem forest_subgraph_bound {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (F : Fin m → Bool) (hF : IsForest edges F)
    (S : Fin n → Bool) (H : Fin m → Bool) (hSH : IsNonEmptySubgraph edges S H) :
    countFin m (fun e => H e && F e) + 1 ≤ countFin n S := by
  rcases hSH with ⟨hsub, ⟨v₀_any, hv₀_any⟩⟩
  let FS : Fin m → Bool := fun e => H e && F e
  have hFS_for : IsForest edges FS := by
    intro e he
    simp only [FS, Bool.and_eq_true] at he
    have hno := hF e he.2
    cases hr : reachBool edges (fun e' => if e' = e then false else FS e') n
        (edges e).1 (edges e).2
    · rfl
    · have hw1 := reachBool_to_walk edges _ n _ _ hr
      have hle : ∀ e', (if e' = e then false else FS e') = true →
          (if e' = e then false else F e') = true := by
        intro e' h'
        if h1 : e' = e then simp only [if_pos h1] at h'; exact absurd h' (by decide)
        else
          simp only [if_neg h1] at h' ⊢
          exact (Bool.and_eq_true _ _ |>.mp h').2
      have hr2 := walk_to_reachBool_n edges _ (walk_mono_F hle hw1)
      rw [hno] at hr2
      exact absurd hr2 (by decide)
  have heuler := forest_euler_formula edges (countFin m FS) FS rfl hFS_for
  have hwalk_in_S : ∀ {u v : Fin n}, Walk edges FS u v → S v = false → u = v := by
    intro u v hw hSv
    induction hw with
    | refl _ => rfl
    | step e hFe hadj _ ih =>
      have hHe : H e = true := (Bool.and_eq_true _ _ |>.mp hFe).1
      rcases hsub e hHe with ⟨h1, h2⟩
      have hmid := ih hSv
      subst hmid
      rcases hadj with ⟨_, hright⟩ | ⟨hleft, _⟩
      · rw [hright] at h2; rw [h2] at hSv; exact absurd hSv (by decide)
      · rw [hleft] at h1; rw [h1] at hSv; exact absurd hSv (by decide)
  have hout_lead : ∀ v : Fin n, S v = false → isLeader edges FS v = true := by
    intro v hSv
    rw [isLeader_true_iff]
    intro w hlt hw
    have heq := hwalk_in_S hw hSv
    subst heq
    omega
  have hmin_S : ∃ v₀ : Fin n, S v₀ = true ∧ ∀ w : Fin n, w.val < v₀.val → S w = false := by
    have hstrong : ∀ (bound : Nat) (x : Fin n), x.val < bound → S x = true →
        ∃ v₀ : Fin n, S v₀ = true ∧ ∀ w : Fin n, w.val < v₀.val → S w = false := by
      intro bound
      induction bound with
      | zero => intro x hx _; omega
      | succ b ih =>
        intro x hx hSx
        if hex : anyEdgeBool n (fun w => decide (w.val < x.val) && S w) = true then
          rcases (anyEdgeBool_eq_true_iff n _).mp hex with ⟨w, hw⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          exact ih w (by omega) hw.2
        else
          refine ⟨x, hSx, fun w hw => ?_⟩
          cases hSw : S w
          · rfl
          · exfalso; apply hex
            rw [anyEdgeBool_eq_true_iff]
            exact ⟨w, by rw [decide_eq_true hw, hSw]; rfl⟩
    exact hstrong n v₀_any v₀_any.isLt hv₀_any
  rcases hmin_S with ⟨v₀, hSv₀, hv₀_min⟩
  have hv₀_lead : isLeader edges FS v₀ = true := by
    rw [isLeader_true_iff]
    intro w hlt hw
    have hSw : S w = false := hv₀_min w hlt
    have heq := hwalk_in_S (walk_symm hw) hSw
    subst heq
    omega
  have hlt_lead : countFin n (fun v => !S v) < countFin n (isLeader edges FS) := by
    apply countFin_lt_of_le_and_strict
    · intro v hv
      simp only [Bool.not_eq_true'] at hv
      exact hout_lead v hv
    · exact ⟨v₀, hv₀_lead, by rw [hSv₀]; rfl⟩
  have hcompl := countFin_compl n S
  change countFin m FS + 1 ≤ countFin n S
  omega

private theorem part2_forest_validity (n m : Nat) (edges : Fin m → Fin n × Fin n)
    (F : Fin m → Bool) (hF : IsForest edges F) :
    (∀ (S : Fin n → Bool) (H : Fin m → Bool),
      IsNonEmptySubgraph edges S H →
      countFin m (fun e => H e && F e) + 1 ≤ countFin n S) ∧
    (∀ (D : Int) (z : Fin n → Int) (y : Fin m → Int),
      IsConvexCombSubgraphs edges D z y true → SatisfiesForestIneq F D z y) := by
  refine ⟨fun S H hSH => forest_subgraph_bound edges F hF S H hSH, ?_⟩
  rintro D z y ⟨terms, hsub, hsumD, hsumZ, hsumY⟩
  unfold SatisfiesForestIneq
  have hfold_sumFin : ∀ (k : Nat) (l : List (Nat × (Fin n → Bool) × (Fin m → Bool)))
      (proj : (Nat × (Fin n → Bool) × (Fin m → Bool)) → Fin k → Int),
      sumFin k (fun i => l.foldl (fun acc t => acc + proj t i) 0) =
      l.foldl (fun acc t => acc + sumFin k (proj t)) 0 := by
    intro k l
    induction l with
    | nil =>
      intro proj
      simp only [List.foldl]
      exact sumFin_zero k
    | cons t ts ih =>
      intro proj
      simp only [List.foldl]
      rw [foldl_add_shift (fun x => sumFin k (proj x)) ts]
      have hcongr : sumFin k (fun i =>
          ts.foldl (fun acc x => acc + proj x i) (0 + proj t i)) =
          sumFin k (fun i => proj t i + ts.foldl (fun acc x => acc + proj x i) 0) := by
        apply sumFin_congr
        intro i
        rw [foldl_add_shift (fun x => proj x i) ts (0 + proj t i)]
        omega
      rw [hcongr, sumFin_add, ih proj]
      omega
  have hterm_ineq : ∀ t ∈ terms,
      sumFin m (fun e => if F e then (t.1 : Int) * if t.2.2 e then 1 else 0 else 0) ≤
      sumFin n (fun v => (t.1 : Int) * if t.2.1 v then 1 else 0) - (t.1 : Int) := by
    intro t ht
    rcases hsub t ht with ⟨hsg, hne⟩
    have hbd := forest_subgraph_bound edges F hF t.2.1 t.2.2 ⟨hsg, hne rfl⟩
    have hlhs : sumFin m (fun e => if F e then (t.1 : Int) * if t.2.2 e then 1 else 0 else 0) =
        (t.1 : Int) * (countFin m (fun e => t.2.2 e && F e) : Int) := by
      rw [← sumFin_bool_eq_countFin, ← sumFin_mul_left]
      apply sumFin_congr
      intro e
      cases F e <;> cases t.2.2 e <;> simp
    have hrhs : sumFin n (fun v => (t.1 : Int) * if t.2.1 v then 1 else 0) =
        (t.1 : Int) * (countFin n t.2.1 : Int) := by
      rw [← sumFin_bool_eq_countFin, ← sumFin_mul_left]
    rw [hlhs, hrhs]
    have hdiff : ((countFin m (fun e => t.2.2 e && F e) : Int) + 1) ≤ (countFin n t.2.1 : Int) := by
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left hdiff (show (0 : Int) ≤ (t.1 : Int) by omega)
    rw [Int.mul_add, Int.mul_one] at hmul
    omega
  have hfold_le : ∀ (l : List (Nat × (Fin n → Bool) × (Fin m → Bool))),
      (∀ t ∈ l,
        sumFin m (fun e => if F e then (t.1 : Int) * if t.2.2 e then 1 else 0 else 0) ≤
        sumFin n (fun v => (t.1 : Int) * if t.2.1 v then 1 else 0) - (t.1 : Int)) →
      l.foldl (fun acc t =>
        acc + sumFin m (fun e => if F e then (t.1 : Int) * if t.2.2 e then 1 else 0 else 0)) 0 ≤
      l.foldl (fun acc t =>
        acc + sumFin n (fun v => (t.1 : Int) * if t.2.1 v then 1 else 0)) 0 -
      l.foldl (fun acc t => acc + (t.1 : Int)) 0 := by
    intro l
    induction l with
    | nil => intro _; simp only [List.foldl]; omega
    | cons t ts ih =>
      intro hall
      have ht := hall t (List.mem_cons_self ..)
      have hts := ih (fun x hx => hall x (List.mem_cons_of_mem t hx))
      simp only [List.foldl]
      rw [foldl_add_shift (fun x : Nat × (Fin n → Bool) × (Fin m → Bool) =>
        sumFin m (fun e => if F e then (x.1 : Int) * if x.2.2 e then 1 else 0 else 0)) ts,
        foldl_add_shift (fun x : Nat × (Fin n → Bool) × (Fin m → Bool) =>
          sumFin n (fun v => (x.1 : Int) * if x.2.1 v then 1 else 0)) ts,
        foldl_add_shift (fun x : Nat × (Fin n → Bool) × (Fin m → Bool) => (x.1 : Int)) ts]
      omega
  have h1 : sumFin m (fun e => if F e then y e else 0) =
      terms.foldl (fun acc t =>
        acc + sumFin m (fun e => if F e then (t.1 : Int) * if t.2.2 e then 1 else 0 else 0)) 0 := by
    rw [← hfold_sumFin m terms (fun t e => if F e then (t.1 : Int) * if t.2.2 e then 1 else 0 else 0)]
    apply sumFin_congr
    intro e
    cases hFe : F e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      clear hFe hsumY hsumZ hsumD hsub hterm_ineq
      induction terms with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.foldl]
        rw [foldl_add_shift (fun _ => (0 : Int)) ts]
        rw [← ih]
        omega
    · simp only [↓reduceIte]
      exact (hsumY e).symm
  have h2 : sumFin n z =
      terms.foldl (fun acc t =>
        acc + sumFin n (fun v => (t.1 : Int) * if t.2.1 v then 1 else 0)) 0 := by
    rw [← hfold_sumFin n terms (fun t v => (t.1 : Int) * if t.2.1 v then 1 else 0)]
    apply sumFin_congr
    intro v
    exact (hsumZ v).symm
  rw [h1, h2, ← hsumD]
  exact hfold_le terms hterm_ineq

/-! ### Part 3: Spanning-Tree Facets (Edge Count, Strict Irredundancy, Full-Dimensionality) -/

private theorem spanningTree_edge_count {n m : Nat} (edges : Fin m → Fin n × Fin n)
    (T : Fin m → Bool) (hn : 0 < n) (hT : IsSpanningTree edges T) :
    countFin m T + 1 = n := by
  have heuler := forest_euler_formula edges (countFin m T) T rfl hT.1
  have hlead : ∀ v : Fin n, isLeader edges T v = decide (v = ⟨0, hn⟩) := by
    intro v
    if hv0 : v = ⟨0, hn⟩ then
      subst hv0
      simp only [decide_true]
      rw [isLeader_true_iff]
      intro w hw _; exact Nat.not_lt_zero w.val hw
    else
      simp only [decide_eq_false hv0]
      cases hl : isLeader edges T v
      · rfl
      · have hv_pos : 0 < v.val := by
          have hne : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
          omega
        have hw := reachBool_to_walk edges T n ⟨0, hn⟩ v (hT.2 ⟨0, hn⟩ v)
        exact absurd hw ((isLeader_true_iff edges T v).mp hl ⟨0, hn⟩ hv_pos)
  rw [countFin_congr n (isLeader edges T) _ hlead, countFin_single] at heuler
  omega

private theorem part3_spanning_tree_facets (n m : Nat) (edges : Fin m → Fin n × Fin n)
    (T : Fin m → Bool) (hn : 2 ≤ n) (hT : IsSpanningTree edges T) :
    countFin m T + 1 = n ∧
    (let zSep : Fin n → Int := fun _ => 1
     let ySep : Fin m → Int := fun e => if T e then 1 else 0
     InSubgraphPolytope edges 2 zSep ySep ∧
     (∀ F : Fin m → Bool, IsForest edges F → (∃ e : Fin m, T e = true ∧ F e = false) →
       SatisfiesForestIneq F 2 zSep ySep) ∧
     ¬ SatisfiesForestIneq T 2 zSep ySep) ∧
    (let vertS (v : Fin n) : Fin n → Bool := fun w => decide (w = v)
     let vertH (_ : Fin n) : Fin m → Bool := fun _ => false
     let edgeS (e : Fin m) : Fin n → Bool := fun w =>
       if T e then decide (w = (edges e).1 ∨ w = (edges e).2) else true
     let edgeH (e : Fin m) : Fin m → Bool := fun e' =>
       if T e then decide (e' = e) else (T e' || decide (e' = e))
     (∀ v : Fin n, IsNonEmptySubgraph edges (vertS v) (vertH v) ∧
       sumFin m (fun e => if T e then (if vertH v e then 1 else 0) else 0) =
         sumFin n (fun w => if vertS v w then 1 else 0) - 1) ∧
     (∀ e : Fin m, IsNonEmptySubgraph edges (edgeS e) (edgeH e) ∧
       sumFin m (fun e' => if T e' then (if edgeH e e' then 1 else 0) else 0) =
         sumFin n (fun w => if edgeS e w then 1 else 0) - 1) ∧
     (∀ (α : Fin n → Int) (β : Fin m → Int),
       (∀ w : Fin n,
         sumFin n (fun v => α v * if vertS v w then 1 else 0) +
         sumFin m (fun e => β e * if edgeS e w then 1 else 0) = 0) →
       (∀ e' : Fin m,
         sumFin n (fun v => α v * if vertH v e' then 1 else 0) +
         sumFin m (fun e => β e * if edgeH e e' then 1 else 0) = 0) →
       (∀ v : Fin n, α v = 0) ∧ (∀ e : Fin m, β e = 0))) := by
  have hn0 : 0 < n := by omega
  have hTcnt : countFin m T + 1 = n := spanningTree_edge_count edges T hn0 hT
  refine ⟨hTcnt, ?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun _ => by dsimp only; exact ⟨by omega, by omega⟩, fun e => ?_⟩
      dsimp only
      cases T e <;> simp
    · intro F _ ⟨e₀, hTe₀, hFe₀⟩
      unfold SatisfiesForestIneq
      have hlhs : sumFin m (fun e => if F e then (if T e then (1 : Int) else 0) else 0) =
          (countFin m (fun e => F e && T e) : Int) := by
        rw [← sumFin_bool_eq_countFin]
        apply sumFin_congr
        intro e
        cases F e <;> cases T e <;> rfl
      have hlt : countFin m (fun e => F e && T e) < countFin m T := by
        apply countFin_lt_of_le_and_strict
        · intro e he; exact (Bool.and_eq_true _ _ |>.mp he).2
        · exact ⟨e₀, hTe₀, by rw [hFe₀]; rfl⟩
      rw [hlhs, sumFin_const]
      omega
    · intro hsat
      unfold SatisfiesForestIneq at hsat
      have hlhs : sumFin m (fun e => if T e then (if T e then (1 : Int) else 0) else 0) =
          (countFin m T : Int) := by
        rw [← sumFin_bool_eq_countFin]
        apply sumFin_congr
        intro e
        cases T e <;> rfl
      rw [hlhs, sumFin_const] at hsat
      omega
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro v
      refine ⟨⟨fun e he => Bool.noConfusion he, ⟨v, by simp⟩⟩, ?_⟩
      rw [sumFin_congr m _ (fun _ => 0) (fun e => by cases T e <;> rfl), sumFin_zero,
        sumFin_bool_eq_countFin, countFin_single]
      omega
    · intro e
      if hTe : T e = true then
        have hne_end : (edges e).1 ≠ (edges e).2 := by
          intro heq
          have hno := hT.1 e hTe
          rw [heq, reachBool_refl] at hno
          exact absurd hno (by decide)
        refine ⟨⟨fun e' he' => ?_, ⟨(edges e).1, by simp [hTe]⟩⟩, ?_⟩
        · simp only [hTe, ↓reduceIte] at he'
          have heq : e' = e := of_decide_eq_true he'
          subst heq
          exact ⟨by simp [hTe], by simp [hTe]⟩
        · simp only [hTe, ↓reduceIte]
          have hlhs : sumFin m (fun e' =>
              if T e' then (if decide (e' = e) then (1 : Int) else 0) else 0) = 1 := by
            have hcongr : sumFin m (fun e' =>
                if T e' then (if decide (e' = e) then (1 : Int) else 0) else 0) =
                sumFin m (fun e' => if e' = e then 1 else 0) := by
              apply sumFin_congr
              intro e'
              if heq : e' = e then
                subst heq; simp [hTe]
              else
                cases T e' <;> simp [if_neg heq]
            rw [hcongr, sumFin_single]
          rw [hlhs, sumFin_bool_eq_countFin, countFin_pair n _ _ hne_end]
          omega
      else
        have hTef : T e = false := Bool.eq_false_iff.mpr hTe
        refine ⟨⟨fun _ _ => ⟨by simp [hTef], by simp [hTef]⟩, ⟨⟨0, hn0⟩, by simp [hTef]⟩⟩, ?_⟩
        simp only [hTef, Bool.false_eq_true, ↓reduceIte]
        have hlhs : sumFin m (fun e' =>
            if T e' then (if (T e' || decide (e' = e)) then (1 : Int) else 0) else 0) =
            (countFin m T : Int) := by
          rw [← sumFin_bool_eq_countFin]
          apply sumFin_congr
          intro e'
          cases T e' <;> simp
        rw [hlhs, sumFin_const]
        omega
    · intro α β hW hE
      have hβ_nontree : ∀ e' : Fin m, T e' = false → β e' = 0 := by
        intro e' hTe'
        have h := hE e'
        have h1 : sumFin n (fun v => α v * (0 : Int)) = 0 := by
          rw [sumFin_congr n _ (fun _ => 0) (fun _ => Int.mul_zero _), sumFin_zero]
        have h2 : sumFin m (fun e => β e *
            if (if T e then decide (e' = e) else (T e' || decide (e' = e))) then 1 else 0) =
            β e' := by
          have hcongr : sumFin m (fun e => β e *
              if (if T e then decide (e' = e) else (T e' || decide (e' = e))) then 1 else 0) =
              sumFin m (fun e => if e = e' then β e' else 0) := by
            apply sumFin_congr
            intro e
            if heq : e = e' then
              subst heq
              simp [hTe']
            else
              have hne' : e' ≠ e := fun h => heq h.symm
              cases T e <;> simp [hTe', hne', heq]
          rw [hcongr, sumFin_single]
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [h1, h2] at h
        omega
      have hβ_all : ∀ e' : Fin m, β e' = 0 := by
        intro e'
        cases hTe' : T e'
        · exact hβ_nontree e' hTe'
        · have h := hE e'
          have h1 : sumFin n (fun v => α v * (0 : Int)) = 0 := by
            rw [sumFin_congr n _ (fun _ => 0) (fun _ => Int.mul_zero _), sumFin_zero]
          have h2 : sumFin m (fun e => β e *
              if (if T e then decide (e' = e) else (T e' || decide (e' = e))) then 1 else 0) =
              β e' := by
            have hcongr : sumFin m (fun e => β e *
                if (if T e then decide (e' = e) else (T e' || decide (e' = e))) then 1 else 0) =
                sumFin m (fun e => if e = e' then β e' else 0) := by
              apply sumFin_congr
              intro e
              if heq : e = e' then
                subst heq
                simp [hTe']
              else
                have hne' : e' ≠ e := fun h => heq h.symm
                cases hTe : T e
                · rw [hβ_nontree e hTe]; simp [heq]
                · simp [hne', heq]
            rw [hcongr, sumFin_single]
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [h1, h2] at h
          omega
      refine ⟨fun w => ?_, hβ_all⟩
      have h := hW w
      have h2 : sumFin m (fun e => β e *
          if (if T e then decide (w = (edges e).1 ∨ w = (edges e).2) else true)
          then 1 else 0) = 0 := by
        rw [sumFin_congr m _ (fun _ => 0) (fun e => by rw [hβ_all e, Int.zero_mul]), sumFin_zero]
      have h1 : sumFin n (fun v => α v * if decide (w = v) then 1 else 0) = α w := by
        have hcongr : sumFin n (fun v => α v * if decide (w = v) then 1 else 0) =
            sumFin n (fun v => if v = w then α w else 0) := by
          apply sumFin_congr
          intro v
          if hv : v = w then subst hv; simp
          else have hv' : w ≠ v := fun h => hv h.symm; simp [hv, hv']
        rw [hcongr, sumFin_single]
      rw [h1, h2] at h
      omega

/-! ### Part 4: Explicit `K_4` (16 Spanning Trees) and 3D Cube Witnesses -/

private theorem part4_explicit_witnesses :
    (k4SpanningTrees.length = 16 ∧
      (∀ T ∈ k4SpanningTrees, IsSpanningTree k4Edges T) ∧
      (∀ i j : Fin k4SpanningTrees.length, i.val < j.val →
        ∃ e : Fin 6, k4SpanningTrees[i] e ≠ k4SpanningTrees[j] e)) ∧
    ((∀ x y z : Int, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) →
      ¬ (x = 1 ∧ y = 1 ∧ z = 1) → x + y + z ≤ 2) ∧
     (∃ x y z : Int, 0 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 3 ∧ 0 ≤ z ∧ z ≤ 3 ∧ x + y + z > 6)) := by
  refine ⟨⟨rfl, ?_, by decide⟩, ?_, ⟨3, 3, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  · intro T hT
    simp only [k4SpanningTrees, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by unfold IsForest; decide, by decide⟩
  · intro x y z hx hy hz hne
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> omega

end OMA.S_mo_230328.Proof

theorem OMA.solution : type_of% @OMA.S_mo_230328.main :=
  ⟨OMA.S_mo_230328.Proof.part1_h_rep,
    OMA.S_mo_230328.Proof.part2_forest_validity,
    OMA.S_mo_230328.Proof.part3_spanning_tree_facets,
    OMA.S_mo_230328.Proof.part4_explicit_witnesses⟩
