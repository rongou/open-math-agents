import OMAStatements.S_mo_448515

namespace OMA.S_mo_448515.Proof

open OMA.S_mo_448515

/-! ## 1. Constructive Integer & Dot-Product Helpers -/

private theorem int_le_or_gt (a b : Int) : a ≤ b ∨ b < a := by
  by_cases h : a ≤ b
  · exact Or.inl h
  · exact Or.inr (Int.not_le.mp h)

private theorem int_lt_or_eq_or_gt (x : Int) : x < 0 ∨ x = 0 ∨ 0 < x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n => exact Or.inr (Or.inr (Int.ofNat_lt.mpr (Nat.zero_lt_succ n)))
  | negSucc n =>
    exact Or.inl (Int.negSucc_lt_zero n)

private theorem int_neg_of_pos {a : Int} (ha : 0 < a) : -a < 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (Int.lt_irrefl 0 ha)
    | succ n => exact Int.negSucc_lt_zero n
  | negSucc n =>
    exact False.elim (Int.lt_asymm ha (Int.negSucc_lt_zero n))

private theorem int_pos_of_neg {a : Int} (ha : a < 0) : 0 < -a := by
  cases a with
  | ofNat n =>
    exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg n) ha)
  | negSucc n =>
    exact Int.ofNat_lt.mpr (Nat.zero_lt_succ n)

private theorem int_le_antisymm_zero {a : Int} (h1 : 0 ≤ a) (h2 : 0 ≤ -a) : a = 0 := by
  rcases int_lt_or_eq_or_gt a with hlt | heq | hgt
  · exact False.elim (Int.not_lt.mpr h1 hlt)
  · exact heq
  · exact False.elim (Int.not_lt.mpr h2 (int_neg_of_pos hgt))

private theorem int_mul_pos_neg {a b : Int} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := Int.mul_pos ha (int_pos_of_neg hb)
  rw [Int.mul_neg] at h
  have h2 := int_neg_of_pos h
  rw [Int.neg_neg] at h2
  exact h2

private theorem int_le_of_mul_le_mul_right {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  rcases int_le_or_gt x y with hle | hgt
  · exact hle
  · have hdiff : 0 < x - y := Int.sub_pos.mpr hgt
    have hmul : 0 < (x - y) * c := Int.mul_pos hdiff hc
    rw [Int.sub_mul] at hmul
    have hgt2 : y * c < x * c := Int.sub_pos.mp hmul
    exact False.elim (Int.not_lt.mpr h hgt2)

private theorem int_one_le_of_pos {a : Int} (ha : 0 < a) : 1 ≤ a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (Int.lt_irrefl 0 ha)
    | succ n => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le n))
  | negSucc n =>
    exact False.elim (Int.lt_asymm ha (Int.negSucc_lt_zero n))

private theorem int_le_neg_one_of_neg {a : Int} (ha : a < 0) : a ≤ -1 := by
  cases a with
  | ofNat n =>
    exact False.elim (Int.not_lt.mpr (Int.natCast_nonneg n) ha)
  | negSucc n =>
    have h : Int.ofNat 1 ≤ Int.ofNat (n + 1) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le n))
    exact Int.neg_le_neg h

private theorem int_neg_natAbs_le (x : Int) : - Int.ofNat x.natAbs ≤ x := by
  cases x with
  | ofNat n =>
    exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)) (Int.natCast_nonneg n)
  | negSucc n =>
    exact Int.le_refl (Int.negSucc n)

private theorem int_le_natAbs (x : Int) : x ≤ Int.ofNat x.natAbs := by
  cases x with
  | ofNat n =>
    exact Int.le_refl (Int.ofNat n)
  | negSucc n =>
    exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg (n + 1))

private theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Int.add_assoc, Int.add_assoc, ← Int.add_assoc (finSumInt (fun i => g i.castSucc)),
        Int.add_comm (finSumInt (fun i => g i.castSucc)) (f (Fin.last n)), Int.add_assoc]

private theorem finSumInt_neg {n : Nat} (f : Fin n → Int) :
    finSumInt (fun i => - f i) = - finSumInt f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.neg_add]

private theorem finSumInt_smul {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem intDot_neg_right {r : Nat} (lam alpha : Fin r → Int) :
    intDot lam (fun k => - alpha k) = - intDot lam alpha := by
  unfold intDot
  have h : (fun k : Fin r => lam k * (- alpha k)) = (fun k => - (lam k * alpha k)) := by
    funext k; exact Int.mul_neg (lam k) (alpha k)
  rw [h, finSumInt_neg]

private theorem intDot_congr_right {r : Nat} (lam a1 a2 : Fin r → Int)
    (h : ∀ k, a1 k = a2 k) : intDot lam a1 = intDot lam a2 := by
  unfold intDot
  exact finSumInt_congr (fun k => congrArg (lam k * ·) (h k))

private theorem intDot_lincomb {r : Nat} (c1 c2 : Int) (l1 l2 alpha : Fin r → Int) :
    intDot (fun k => c1 * l1 k + c2 * l2 k) alpha =
      c1 * intDot l1 alpha + c2 * intDot l2 alpha := by
  unfold intDot
  have h1 : (fun k : Fin r => (c1 * l1 k + c2 * l2 k) * alpha k) =
      (fun k => c1 * (l1 k * alpha k) + c2 * (l2 k * alpha k)) := by
    funext k
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  rw [h1, finSumInt_add, finSumInt_smul, finSumInt_smul]

private theorem intDot_of_neg_root {r m : Nat} (Φ : FiniteRootSystem r m) (lam : Fin r → Int)
    {i j : Fin m} (hneg : ∀ k, Φ.root j k = - Φ.root i k) :
    intDot lam (Φ.root j) = - intDot lam (Φ.root i) := by
  rw [intDot_congr_right lam (Φ.root j) (fun k => - Φ.root i k) hneg]
  exact intDot_neg_right lam (Φ.root i)

/-! ## 2. Basic Properties of Parabolic Relations -/

private theorem associate_refl {r m : Nat} (Φ : FiniteRootSystem r m) (l : Fin r → Int) :
    Associate Φ l l :=
  fun _ => Iff.rfl

private theorem associate_trans {r m : Nat} {Φ : FiniteRootSystem r m} {l1 l2 l3 : Fin r → Int}
    (h12 : Associate Φ l1 l2) (h23 : Associate Φ l2 l3) : Associate Φ l1 l3 :=
  fun i => (h12 i).trans (h23 i)

private theorem leviSet_iff_parabolic_and_neg {r m : Nat} (Φ : FiniteRootSystem r m)
    (lam : Fin r → Int) (i : Fin m) :
    leviSet Φ lam i ↔
      (parabolicSet Φ lam i ∧ ∃ j : Fin m, (∀ k, Φ.root j k = - Φ.root i k) ∧ parabolicSet Φ lam j) := by
  obtain ⟨j0, hj0⟩ := Φ.negClosed i
  constructor
  · intro h0
    refine ⟨?_, j0, hj0, ?_⟩
    · unfold parabolicSet; rw [h0]; exact Int.le_refl 0
    · unfold parabolicSet; rw [intDot_of_neg_root Φ lam hj0, h0]; exact Int.le_refl 0
  · rintro ⟨hp, j, hj, hjn⟩
    unfold parabolicSet at hp hjn
    rw [intDot_of_neg_root Φ lam hj] at hjn
    exact int_le_antisymm_zero hp hjn

private theorem sameParabolic_associate {r m : Nat} {Φ : FiniteRootSystem r m} {l1 l2 : Fin r → Int}
    (hs : SameParabolic Φ l1 l2) : Associate Φ l1 l2 := by
  intro i
  rw [leviSet_iff_parabolic_and_neg Φ l1 i, leviSet_iff_parabolic_and_neg Φ l2 i]
  constructor
  · rintro ⟨h1, j, hj, h1j⟩
    exact ⟨(hs i).mp h1, j, hj, (hs j).mp h1j⟩
  · rintro ⟨h2, j, hj, h2j⟩
    exact ⟨(hs i).mpr h2, j, hj, (hs j).mpr h2j⟩

private theorem parabolic_total {r m : Nat} (Φ : FiniteRootSystem r m) (lam : Fin r → Int)
    (i : Fin m) :
    parabolicSet Φ lam i ∨ ∃ j : Fin m, (∀ k, Φ.root j k = - Φ.root i k) ∧ parabolicSet Φ lam j := by
  rcases int_le_or_gt 0 (intDot lam (Φ.root i)) with hge | hlt
  · exact Or.inl hge
  · obtain ⟨j, hj⟩ := Φ.negClosed i
    right
    refine ⟨j, hj, ?_⟩
    unfold parabolicSet
    rw [intDot_of_neg_root Φ lam hj]
    exact Int.le_of_lt (int_pos_of_neg hlt)

/-! ## 3. Separating Roots, Minimum Ratio, and Explicit Cocharacter Step -/

private def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => finSumNat (fun i => f i.castSucc) + f (Fin.last _)

private theorem le_finSumNat {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ finSumNat f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases h : i = Fin.last n
    · subst h; simp only [finSumNat]; exact Nat.le_add_left _ _
    · have hi : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun heq => h (Fin.ext heq))
      let i' : Fin n := ⟨i.val, hi⟩
      have hcast : i'.castSucc = i := Fin.ext rfl
      have hle := ih (fun k => f k.castSucc) i'
      rw [hcast] at hle
      simp only [finSumNat]
      exact Nat.le_trans hle (Nat.le_add_right _ _)

private theorem finSumNat_lt_of_le_of_lt {n : Nat} (f g : Fin n → Nat)
    (hle : ∀ i, f i ≤ g i) (i0 : Fin n) (hlt : f i0 < g i0) :
    finSumNat f < finSumNat g := by
  induction n with
  | zero => exact i0.elim0
  | succ n ih =>
    simp only [finSumNat]
    by_cases h : i0 = Fin.last n
    · subst h
      have hsum : finSumNat (fun i : Fin n => f i.castSucc) ≤ finSumNat (fun i : Fin n => g i.castSucc) := by
        clear hlt ih
        induction n with
        | zero => exact Nat.le_refl 0
        | succ k ihk =>
          simp only [finSumNat]
          exact Nat.add_le_add (ihk (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hle i.castSucc))
            (hle (Fin.last k).castSucc)
      exact Nat.add_lt_add_of_le_of_lt hsum hlt
    · have hi : i0.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) (fun heq => h (Fin.ext heq))
      let i0' : Fin n := ⟨i0.val, hi⟩
      have hcast : i0'.castSucc = i0 := Fin.ext rfl
      have hlt' : f i0'.castSucc < g i0'.castSucc := by rw [hcast]; exact hlt
      have hsub := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hle i.castSucc) i0' hlt'
      exact Nat.add_lt_add_of_lt_of_le hsub (hle (Fin.last n))

private def isSep {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) (i : Fin m) : Bool :=
  decide (0 < intDot l1 (Φ.root i)) && decide (intDot l2 (Φ.root i) < 0)

private theorem isSep_iff {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) (i : Fin m) :
    isSep Φ l1 l2 i = true ↔ (0 < intDot l1 (Φ.root i) ∧ intDot l2 (Φ.root i) < 0) := by
  unfold isSep
  simp

private abbrev sepRatioLe {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int)
    (i j : Fin m) : Prop :=
  intDot l1 (Φ.root i) * (- intDot l2 (Φ.root j)) ≤
    intDot l1 (Φ.root j) * (- intDot l2 (Φ.root i))

private theorem sepRatioLe_trans {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int)
    {i j k : Fin m}
    (hi : isSep Φ l1 l2 i = true) (hj : isSep Φ l1 l2 j = true) (hk : isSep Φ l1 l2 k = true)
    (hij : sepRatioLe Φ l1 l2 i j) (hjk : sepRatioLe Φ l1 l2 j k) :
    sepRatioLe Φ l1 l2 i k := by
  rcases (isSep_iff Φ l1 l2 i).mp hi with ⟨_, hbi_neg⟩
  rcases (isSep_iff Φ l1 l2 j).mp hj with ⟨_, hbj_neg⟩
  rcases (isSep_iff Φ l1 l2 k).mp hk with ⟨_, hbk_neg⟩
  have hbi : 0 < - intDot l2 (Φ.root i) := int_pos_of_neg hbi_neg
  have hbj : 0 < - intDot l2 (Φ.root j) := int_pos_of_neg hbj_neg
  have hbk : 0 < - intDot l2 (Φ.root k) := int_pos_of_neg hbk_neg
  unfold sepRatioLe at hij hjk ⊢
  have h1 : (intDot l1 (Φ.root i) * (- intDot l2 (Φ.root j))) * (- intDot l2 (Φ.root k)) ≤
      (intDot l1 (Φ.root j) * (- intDot l2 (Φ.root i))) * (- intDot l2 (Φ.root k)) :=
    Int.mul_le_mul_of_nonneg_right hij (Int.le_of_lt hbk)
  have h2 : (intDot l1 (Φ.root j) * (- intDot l2 (Φ.root k))) * (- intDot l2 (Φ.root i)) ≤
      (intDot l1 (Φ.root k) * (- intDot l2 (Φ.root j))) * (- intDot l2 (Φ.root i)) :=
    Int.mul_le_mul_of_nonneg_right hjk (Int.le_of_lt hbi)
  have heq1 : (intDot l1 (Φ.root j) * (- intDot l2 (Φ.root i))) * (- intDot l2 (Φ.root k)) =
      (intDot l1 (Φ.root j) * (- intDot l2 (Φ.root k))) * (- intDot l2 (Φ.root i)) := by
    rw [Int.mul_assoc, Int.mul_comm (- intDot l2 (Φ.root i)) (- intDot l2 (Φ.root k)), ← Int.mul_assoc]
  have h3 := Int.le_trans h1 (heq1 ▸ h2)
  have heqL : (intDot l1 (Φ.root i) * (- intDot l2 (Φ.root j))) * (- intDot l2 (Φ.root k)) =
      (intDot l1 (Φ.root i) * (- intDot l2 (Φ.root k))) * (- intDot l2 (Φ.root j)) := by
    rw [Int.mul_assoc, Int.mul_comm (- intDot l2 (Φ.root j)) (- intDot l2 (Φ.root k)), ← Int.mul_assoc]
  have heqR : (intDot l1 (Φ.root k) * (- intDot l2 (Φ.root j))) * (- intDot l2 (Φ.root i)) =
      (intDot l1 (Φ.root k) * (- intDot l2 (Φ.root i))) * (- intDot l2 (Φ.root j)) := by
    rw [Int.mul_assoc, Int.mul_comm (- intDot l2 (Φ.root j)) (- intDot l2 (Φ.root i)), ← Int.mul_assoc]
  rw [heqL, heqR] at h3
  exact int_le_of_mul_le_mul_right hbj h3

private def findMinSepAux {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) :
    (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    let cur : Fin m := ⟨k, hk⟩
    match findMinSepAux Φ l1 l2 k (Nat.le_of_lt hk) with
    | none => if isSep Φ l1 l2 cur then some cur else none
    | some best =>
      if isSep Φ l1 l2 cur then
        if decide (sepRatioLe Φ l1 l2 cur best) then some cur else some best
      else some best

private theorem findMinSepAux_spec {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) :
    ∀ (k : Nat) (hk : k ≤ m),
      match findMinSepAux Φ l1 l2 k hk with
      | none => ∀ i : Fin m, i.val < k → isSep Φ l1 l2 i = false
      | some best =>
          isSep Φ l1 l2 best = true ∧
          ∀ j : Fin m, j.val < k → isSep Φ l1 l2 j = true → sepRatioLe Φ l1 l2 best j := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [findMinSepAux]
    intro i hi
    exact False.elim (Nat.not_lt_zero i.val hi)
  | succ k ih =>
    have hspec := ih (Nat.le_of_lt hk)
    dsimp only [findMinSepAux]
    cases hrec : findMinSepAux Φ l1 l2 k (Nat.le_of_lt hk) with
    | none =>
      rw [hrec] at hspec
      cases hcur : isSep Φ l1 l2 ⟨k, hk⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact hspec i hlt
        · have hi' : i = ⟨k, hk⟩ := Fin.ext heq
          rw [hi']; exact hcur
      | true =>
        simp only [↓reduceIte]
        refine ⟨hcur, ?_⟩
        intro j hj hjsep
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · have hfalse := hspec j hlt
          rw [hfalse] at hjsep
          exact Bool.noConfusion hjsep
        · have hj' : j = ⟨k, hk⟩ := Fin.ext heq
          rw [hj']
          exact Int.le_refl _
    | some best =>
      rw [hrec] at hspec
      rcases hspec with ⟨hbest_sep, hbest_min⟩
      cases hcur : isSep Φ l1 l2 ⟨k, hk⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hbest_sep, ?_⟩
        intro j hj hjsep
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact hbest_min j hlt hjsep
        · have hj' : j = ⟨k, hk⟩ := Fin.ext heq
          rw [hj', hcur] at hjsep
          exact Bool.noConfusion hjsep
      | true =>
        simp only [↓reduceIte]
        by_cases hcmp : sepRatioLe Φ l1 l2 ⟨k, hk⟩ best
        · simp only [hcmp, decide_true, ↓reduceIte]
          refine ⟨hcur, ?_⟩
          intro j hj hjsep
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
          · exact sepRatioLe_trans Φ l1 l2 hcur hbest_sep hjsep hcmp (hbest_min j hlt hjsep)
          · have hj' : j = ⟨k, hk⟩ := Fin.ext heq
            rw [hj']
            exact Int.le_refl _
        · simp only [hcmp, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hbest_sep, ?_⟩
          intro j hj hjsep
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
          · exact hbest_min j hlt hjsep
          · have hj' : j = ⟨k, hk⟩ := Fin.ext heq
            rw [hj']
            unfold sepRatioLe at hcmp ⊢
            exact Int.le_of_lt (Int.not_le.mp hcmp)

private theorem exists_min_sep_or_same {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int)
    (hass : Associate Φ l1 l2) :
    SameParabolic Φ l1 l2 ∨
    ∃ i0 : Fin m,
      isSep Φ l1 l2 i0 = true ∧
      ∀ j : Fin m, isSep Φ l1 l2 j = true → sepRatioLe Φ l1 l2 i0 j := by
  have hspec := findMinSepAux_spec Φ l1 l2 m (Nat.le_refl m)
  cases hres : findMinSepAux Φ l1 l2 m (Nat.le_refl m) with
  | some best =>
    rw [hres] at hspec
    exact Or.inr ⟨best, hspec.1, fun j hj => hspec.2 j j.isLt hj⟩
  | none =>
    rw [hres] at hspec
    left
    intro i
    constructor
    · intro h1
      rcases int_lt_or_eq_or_gt (intDot l1 (Φ.root i)) with hlt | heq | hgt
      · exact False.elim (Int.not_lt.mpr h1 hlt)
      · have h2 : intDot l2 (Φ.root i) = 0 := (hass i).mp heq
        unfold parabolicSet; rw [h2]; exact Int.le_refl 0
      · rcases int_le_or_gt 0 (intDot l2 (Φ.root i)) with h2ge | h2lt
        · exact h2ge
        · have hsep : isSep Φ l1 l2 i = true := (isSep_iff Φ l1 l2 i).mpr ⟨hgt, h2lt⟩
          have hfalse := hspec i i.isLt
          rw [hfalse] at hsep
          exact Bool.noConfusion hsep
    · intro h2
      rcases int_lt_or_eq_or_gt (intDot l2 (Φ.root i)) with hlt | heq | hgt
      · exact False.elim (Int.not_lt.mpr h2 hlt)
      · have h1 : intDot l1 (Φ.root i) = 0 := (hass i).mpr heq
        unfold parabolicSet; rw [h1]; exact Int.le_refl 0
      · rcases int_le_or_gt 0 (intDot l1 (Φ.root i)) with h1ge | h1lt
        · exact h1ge
        · obtain ⟨j, hj⟩ := Φ.negClosed i
          have hj1 : 0 < intDot l1 (Φ.root j) := by
            rw [intDot_of_neg_root Φ l1 hj]; exact int_pos_of_neg h1lt
          have hj2 : intDot l2 (Φ.root j) < 0 := by
            rw [intDot_of_neg_root Φ l2 hj]; exact int_neg_of_pos hgt
          have hsep : isSep Φ l1 l2 j = true := (isSep_iff Φ l1 l2 j).mpr ⟨hj1, hj2⟩
          have hfalse := hspec j j.isLt
          rw [hfalse] at hsep
          exact Bool.noConfusion hsep

/-- Core step lemma: given associate `l1, l2` and a minimal separating root `i0`,
the explicit cocharacter `mu = b0 * l1 + a0 * l2` defines a containing parabolic `Q`
and `l1' = C * mu + l2` is associate to `l1`, somewhat opposite to `l1` via `Q`,
and strictly grows the intersection with `P_{l2}`. -/
private theorem step_from_min_sep {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int)
    (hass : Associate Φ l1 l2) (i0 : Fin m)
    (hi0 : isSep Φ l1 l2 i0 = true)
    (hmin : ∀ j : Fin m, isSep Φ l1 l2 j = true → sepRatioLe Φ l1 l2 i0 j) :
    ∃ (mu l1' : Fin r → Int),
      ParabolicSub Φ l1 mu ∧
      ParabolicSub Φ l1' mu ∧
      (∀ i : Fin m, leviSet Φ mu i →
        ((parabolicSet Φ l1 i ∧ parabolicSet Φ l1' i) ↔ leviSet Φ l1 i)) ∧
      Associate Φ l1 l1' ∧
      StrictIntersectionGrow Φ l2 l1 l1' ∧
      ¬ SameParabolic Φ l1 mu ∧
      (∀ i : Fin m, leviSet Φ mu i → (parabolicSet Φ l1 i ∧ parabolicSet Φ l2 i ↔ leviSet Φ l1 i)) := by
  rcases (isSep_iff Φ l1 l2 i0).mp hi0 with ⟨ha0, hb0_neg⟩
  let a0 : Int := intDot l1 (Φ.root i0)
  let b0 : Int := - intDot l2 (Φ.root i0)
  have hb0 : 0 < b0 := int_pos_of_neg hb0_neg
  let mu : Fin r → Int := fun k => b0 * l1 k + a0 * l2 k
  let C : Int := Int.ofNat (1 + finSumNat (fun j : Fin m => (intDot l2 (Φ.root j)).natAbs))
  let l1' : Fin r → Int := fun k => C * mu k + l2 k
  have hmu_dot : ∀ i : Fin m, intDot mu (Φ.root i) = b0 * intDot l1 (Φ.root i) + a0 * intDot l2 (Φ.root i) :=
    fun i => intDot_lincomb b0 a0 l1 l2 (Φ.root i)
  have hl1'_dot : ∀ i : Fin m, intDot l1' (Φ.root i) = C * intDot mu (Φ.root i) + intDot l2 (Φ.root i) := by
    intro i
    have hfun : l1' = fun k => C * mu k + 1 * l2 k := by
      funext k; dsimp only [l1']; rw [Int.one_mul]
    rw [hfun, intDot_lincomb, Int.one_mul]
  have hC_gt : ∀ i : Fin m, intDot l2 (Φ.root i) < C ∧ -C < intDot l2 (Φ.root i) := by
    intro i
    have hle_nat : (intDot l2 (Φ.root i)).natAbs ≤ finSumNat (fun j : Fin m => (intDot l2 (Φ.root j)).natAbs) :=
      le_finSumNat (fun j : Fin m => (intDot l2 (Φ.root j)).natAbs) i
    have hlt_nat : (intDot l2 (Φ.root i)).natAbs < 1 + finSumNat (fun j : Fin m => (intDot l2 (Φ.root j)).natAbs) :=
      Nat.lt_of_le_of_lt hle_nat (Nat.lt_add_of_pos_left Nat.zero_lt_one)
    have hlt_int : Int.ofNat (intDot l2 (Φ.root i)).natAbs < C := Int.ofNat_lt.mpr hlt_nat
    constructor
    · exact Int.lt_of_le_of_lt (int_le_natAbs (intDot l2 (Φ.root i))) hlt_int
    · have hneg_lt : -C < - Int.ofNat (intDot l2 (Φ.root i)).natAbs := Int.neg_lt_neg hlt_int
      exact Int.lt_of_lt_of_le hneg_lt (int_neg_natAbs_le (intDot l2 (Φ.root i)))
  have hl1'_pos_of_mu_pos : ∀ i : Fin m, 0 < intDot mu (Φ.root i) → 0 < intDot l1' (Φ.root i) := by
    intro i hpos
    rw [hl1'_dot i]
    have h1 : 1 ≤ intDot mu (Φ.root i) := int_one_le_of_pos hpos
    have hC0 : 0 ≤ C := Int.natCast_nonneg _
    have hmul : C ≤ C * intDot mu (Φ.root i) := by
      have := Int.mul_le_mul_of_nonneg_left h1 hC0
      rw [Int.mul_one] at this
      exact this
    have hneg_lt := (hC_gt i).2
    have hsum : 0 < C + intDot l2 (Φ.root i) := by
      have h := Int.add_lt_add_left hneg_lt C
      rw [Int.add_right_neg] at h
      exact h
    exact Int.lt_of_lt_of_le hsum (Int.add_le_add_right hmul (intDot l2 (Φ.root i)))
  have hl1'_neg_of_mu_neg : ∀ i : Fin m, intDot mu (Φ.root i) < 0 → intDot l1' (Φ.root i) < 0 := by
    intro i hneg
    rw [hl1'_dot i]
    have h1 : intDot mu (Φ.root i) ≤ -1 := int_le_neg_one_of_neg hneg
    have hC0 : 0 ≤ C := Int.natCast_nonneg _
    have hmul : C * intDot mu (Φ.root i) ≤ -C := by
      have := Int.mul_le_mul_of_nonneg_left h1 hC0
      rw [Int.mul_neg, Int.mul_one] at this
      exact this
    have hlt_C := (hC_gt i).1
    have hsum : -C + intDot l2 (Φ.root i) < 0 := by
      have h := Int.add_lt_add_left hlt_C (-C)
      rw [Int.add_left_neg] at h
      exact h
    exact Int.lt_of_le_of_lt (Int.add_le_add_right hmul (intDot l2 (Φ.root i))) hsum
  have hsub1 : ParabolicSub Φ l1 mu := by
    intro i h1
    unfold parabolicSet at h1 ⊢
    rw [hmu_dot i]
    rcases int_le_or_gt 0 (intDot l2 (Φ.root i)) with h2ge | h2lt
    · exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hb0) h1) (Int.mul_nonneg (Int.le_of_lt ha0) h2ge)
    · rcases int_lt_or_eq_or_gt (intDot l1 (Φ.root i)) with h1lt | h1eq | h1gt
      · exact False.elim (Int.not_lt.mpr h1 h1lt)
      · have h2eq : intDot l2 (Φ.root i) = 0 := (hass i).mp h1eq
        rw [h2eq] at h2lt
        exact False.elim (Int.lt_irrefl 0 h2lt)
      · have hsep : isSep Φ l1 l2 i = true := (isSep_iff Φ l1 l2 i).mpr ⟨h1gt, h2lt⟩
        have hle := hmin i hsep
        unfold sepRatioLe at hle
        have hrew : b0 * intDot l1 (Φ.root i) + a0 * intDot l2 (Φ.root i) =
            intDot l1 (Φ.root i) * (- intDot l2 (Φ.root i0)) -
              intDot l1 (Φ.root i0) * (- intDot l2 (Φ.root i)) := by
          dsimp only [a0, b0]
          rw [Int.mul_comm (- intDot l2 (Φ.root i0)) (intDot l1 (Φ.root i)),
              Int.mul_neg, Int.mul_neg, Int.sub_neg]
        rw [hrew]
        exact Int.sub_nonneg.mpr hle
  have hsub2 : ParabolicSub Φ l1' mu := by
    intro i h1'
    unfold parabolicSet at h1' ⊢
    rcases int_le_or_gt 0 (intDot mu (Φ.root i)) with hge | hlt
    · exact hge
    · exact False.elim (Int.not_lt.mpr h1' (hl1'_neg_of_mu_neg i hlt))
  have hass' : Associate Φ l1 l1' := by
    intro i
    unfold leviSet
    constructor
    · intro h10
      have h20 : intDot l2 (Φ.root i) = 0 := (hass i).mp h10
      have hmu0 : intDot mu (Φ.root i) = 0 := by rw [hmu_dot i, h10, h20, Int.mul_zero, Int.mul_zero, Int.add_zero]
      rw [hl1'_dot i, hmu0, h20, Int.mul_zero, Int.add_zero]
    · intro h1'0
      rcases int_lt_or_eq_or_gt (intDot mu (Φ.root i)) with hlt | hmu0 | hgt
      · have hneg := hl1'_neg_of_mu_neg i hlt
        rw [h1'0] at hneg
        exact False.elim (Int.lt_irrefl 0 hneg)
      · rw [hl1'_dot i, hmu0, Int.mul_zero, Int.zero_add] at h1'0
        exact (hass i).mpr h1'0
      · have hpos := hl1'_pos_of_mu_pos i hgt
        rw [h1'0] at hpos
        exact False.elim (Int.lt_irrefl 0 hpos)
  have hopp_l2 : ∀ i : Fin m, leviSet Φ mu i →
      ((parabolicSet Φ l1 i ∧ parabolicSet Φ l2 i) ↔ leviSet Φ l1 i) := by
    intro i hmu0
    unfold leviSet at hmu0 ⊢; unfold parabolicSet
    rw [hmu_dot i] at hmu0
    constructor
    · rintro ⟨h1, h2⟩
      rcases int_lt_or_eq_or_gt (intDot l1 (Φ.root i)) with hlt | heq | hgt
      · exact False.elim (Int.not_lt.mpr h1 hlt)
      · exact heq
      · have hpos : 0 < b0 * intDot l1 (Φ.root i) + a0 * intDot l2 (Φ.root i) :=
          Int.add_pos_of_pos_of_nonneg (Int.mul_pos hb0 hgt) (Int.mul_nonneg (Int.le_of_lt ha0) h2)
        rw [hmu0] at hpos
        exact False.elim (Int.lt_irrefl 0 hpos)
    · intro h10
      have h20 : intDot l2 (Φ.root i) = 0 := (hass i).mp h10
      rw [h10, h20]
      exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  have hopp_l1' : ∀ i : Fin m, leviSet Φ mu i →
      ((parabolicSet Φ l1 i ∧ parabolicSet Φ l1' i) ↔ leviSet Φ l1 i) := by
    intro i hmu0
    have hl1'_eq : intDot l1' (Φ.root i) = intDot l2 (Φ.root i) := by
      rw [hl1'_dot i, hmu0, Int.mul_zero, Int.zero_add]
    have hiff := hopp_l2 i hmu0
    unfold parabolicSet at hiff ⊢
    rw [hl1'_eq]
    exact hiff
  have hmu_i0 : intDot mu (Φ.root i0) = 0 := by
    rw [hmu_dot i0]
    dsimp only [a0, b0]
    rw [Int.neg_mul, Int.mul_comm (intDot l2 (Φ.root i0)) (intDot l1 (Φ.root i0)), Int.add_left_neg]
  obtain ⟨j0, hj0⟩ := Φ.negClosed i0
  have hgrow : StrictIntersectionGrow Φ l2 l1 l1' := by
    constructor
    · intro i ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      unfold parabolicSet at h1 h2 ⊢
      have hmu_ge : 0 ≤ intDot mu (Φ.root i) := hsub1 i h1
      rw [hl1'_dot i]
      exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hmu_ge) h2
    · refine ⟨j0, ?_, ?_⟩
      · intro ⟨h1j, _⟩
        unfold parabolicSet at h1j
        rw [intDot_of_neg_root Φ l1 hj0] at h1j
        exact Int.not_lt.mpr h1j (int_neg_of_pos ha0)
      · have hmuj : intDot mu (Φ.root j0) = 0 := by
          rw [intDot_of_neg_root Φ mu hj0, hmu_i0]; rfl
        have h2j : 0 < intDot l2 (Φ.root j0) := by
          rw [intDot_of_neg_root Φ l2 hj0]; exact hb0
        have h1'j : intDot l1' (Φ.root j0) = intDot l2 (Φ.root j0) := by
          rw [hl1'_dot j0, hmuj, Int.mul_zero, Int.zero_add]
        unfold parabolicSet
        rw [h1'j]
        exact ⟨Int.le_of_lt h2j, Int.le_of_lt h2j⟩
  have hne_mu : ¬ SameParabolic Φ l1 mu := by
    intro hsame
    have hmuj : parabolicSet Φ mu j0 := by
      unfold parabolicSet
      rw [intDot_of_neg_root Φ mu hj0, hmu_i0]
      exact Int.le_refl 0
    have h1j : parabolicSet Φ l1 j0 := (hsame j0).mpr hmuj
    unfold parabolicSet at h1j
    rw [intDot_of_neg_root Φ l1 hj0] at h1j
    exact Int.not_lt.mpr h1j (int_neg_of_pos ha0)
  exact ⟨mu, l1', hsub1, hsub2, hopp_l1', hass', hgrow, hne_mu, hopp_l2⟩

/-! ## 4. Part 1: Three Structural Warm-Ups from MO 448515 -/

private theorem warmup1_common_borel {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int)
    (hass : Associate Φ l1 l2) (rho : Fin r → Int) (_hb : IsBorel Φ rho)
    (h1 : ParabolicSub Φ rho l1) (h2 : ParabolicSub Φ rho l2) :
    SameParabolic Φ l1 l2 := by
  intro i
  constructor
  · intro hp1
    rcases parabolic_total Φ rho i with hrho | ⟨j, hj, hrhoj⟩
    · exact h2 i hrho
    · have hp1j : parabolicSet Φ l1 j := h1 j hrhoj
      have hlevi1 : leviSet Φ l1 i := (leviSet_iff_parabolic_and_neg Φ l1 i).mpr ⟨hp1, j, hj, hp1j⟩
      have hlevi2 : leviSet Φ l2 i := (hass i).mp hlevi1
      exact ((leviSet_iff_parabolic_and_neg Φ l2 i).mp hlevi2).1
  · intro hp2
    rcases parabolic_total Φ rho i with hrho | ⟨j, hj, hrhoj⟩
    · exact h1 i hrho
    · have hp2j : parabolicSet Φ l2 j := h2 j hrhoj
      have hlevi2 : leviSet Φ l2 i := (leviSet_iff_parabolic_and_neg Φ l2 i).mpr ⟨hp2, j, hj, hp2j⟩
      have hlevi1 : leviSet Φ l1 i := (hass i).mpr hlevi2
      exact ((leviSet_iff_parabolic_and_neg Φ l1 i).mp hlevi1).1

private theorem warmup2_submaximal {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int)
    (hass : Associate Φ l1 l2) (hsubmax : IsSubmaximal Φ l1) :
    SameParabolic Φ l1 l2 ∨ Opposite Φ l1 l2 := by
  rcases exists_min_sep_or_same Φ l1 l2 hass with hsame | ⟨i0, hi0, hmin⟩
  · exact Or.inl hsame
  · obtain ⟨mu, _, hsub1, _, _, _, _, hne_mu, hopp_l2⟩ := step_from_min_sep Φ l1 l2 hass i0 hi0 hmin
    rcases hsubmax.2 mu hsub1 with hsame_mu | hall_mu
    · exact False.elim (hne_mu hsame_mu)
    · right
      refine ⟨hass, ?_⟩
      intro i
      have hmu_levi : leviSet Φ mu i := by
        obtain ⟨j, hj⟩ := Φ.negClosed i
        exact (leviSet_iff_parabolic_and_neg Φ mu i).mpr ⟨hall_mu i, j, hj, hall_mu j⟩
      exact hopp_l2 i hmu_levi

private theorem warmup3_levi_projection {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int)
    (hass : Associate Φ l1 l2) (q : Fin r → Int)
    (_hq : ∀ i : Fin m, leviSet Φ l1 i → parabolicSet Φ q i)
    (i : Fin m) (_hi : leviSet Φ q i) :
    (parabolicSet Φ l1 i ∧ ∃ j, (∀ k, Φ.root j k = - Φ.root i k) ∧ parabolicSet Φ l1 j) ↔
    (parabolicSet Φ l2 i ∧ ∃ j, (∀ k, Φ.root j k = - Φ.root i k) ∧ parabolicSet Φ l2 j) := by
  rw [← leviSet_iff_parabolic_and_neg Φ l1 i, ← leviSet_iff_parabolic_and_neg Φ l2 i]
  exact hass i

/-! ## 5. Part 2: Main Theorem (Connectivity by Pairwise Somewhat-Opposite Parabolics) -/

private def nonMatchInd {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) (i : Fin m) : Nat :=
  if decide (0 ≤ intDot l1 (Φ.root i)) && decide (0 ≤ intDot l2 (Φ.root i)) then 0 else 1

private def nonMatchCount {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int) : Nat :=
  finSumNat (nonMatchInd Φ l1 l2)

private theorem nonMatchCount_lt_of_grow {r m : Nat} (Φ : FiniteRootSystem r m)
    (target l1 l1' : Fin r → Int) (hgrow : StrictIntersectionGrow Φ target l1 l1') :
    nonMatchCount Φ l1' target < nonMatchCount Φ l1 target := by
  rcases hgrow with ⟨hsub, i0, hnot1, h1'⟩
  unfold nonMatchCount
  refine finSumNat_lt_of_le_of_lt (nonMatchInd Φ l1' target) (nonMatchInd Φ l1 target) ?_ i0 ?_
  · intro i
    unfold nonMatchInd
    by_cases h1 : 0 ≤ intDot l1 (Φ.root i)
    · by_cases h2 : 0 ≤ intDot target (Φ.root i)
      · have h' : 0 ≤ intDot l1' (Φ.root i) := (hsub i ⟨h1, h2⟩).1
        simp only [h1, h2, h', decide_true, Bool.and_self, ↓reduceIte]
        exact Nat.le_refl 0
      · simp only [h2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl 1
    · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : (decide (0 ≤ intDot l1' (Φ.root i)) && decide (0 ≤ intDot target (Φ.root i))) = true
      · rw [if_pos hb]; exact Nat.zero_le 1
      · rw [if_neg hb]; exact Nat.le_refl 1
  · unfold nonMatchInd
    unfold parabolicSet at hnot1 h1'
    have h1not : ¬ (0 ≤ intDot l1 (Φ.root i0)) := fun h => hnot1 ⟨h, h1'.2⟩
    simp only [h1'.1, h1'.2, h1not, decide_true, decide_false, Bool.and_self, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact Nat.zero_lt_one

private theorem connect_aux {r m : Nat} (Φ : FiniteRootSystem r m) (l2 : Fin r → Int) :
    ∀ (n : Nat) (l1 : Fin r → Int),
      Associate Φ l1 l2 →
      nonMatchCount Φ l1 l2 ≤ n →
      ∃ chain : List (Fin r → Int),
        chain.head? = some l1 ∧
        (∃ last, chain.getLast? = some last ∧ SameParabolic Φ last l2) ∧
        (∀ lam ∈ chain, Associate Φ l1 lam) ∧
        SomewhatOppositeChain Φ l2 chain := by
  intro n
  induction n with
  | zero =>
    intro l1 hass hle
    rcases exists_min_sep_or_same Φ l1 l2 hass with hsame | ⟨i0, hi0, hmin⟩
    · refine ⟨[l1], rfl, ⟨l1, rfl, hsame⟩, ?_, trivial⟩
      intro lam hmem
      simp only [List.mem_singleton] at hmem
      rw [hmem]
      exact associate_refl Φ l1
    · obtain ⟨_, l1', _, _, _, _, hgrow, _, _⟩ := step_from_min_sep Φ l1 l2 hass i0 hi0 hmin
      have hlt := nonMatchCount_lt_of_grow Φ l2 l1 l1' hgrow
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle))
  | succ n ih =>
    intro l1 hass hle
    rcases exists_min_sep_or_same Φ l1 l2 hass with hsame | ⟨i0, hi0, hmin⟩
    · refine ⟨[l1], rfl, ⟨l1, rfl, hsame⟩, ?_, trivial⟩
      intro lam hmem
      simp only [List.mem_singleton] at hmem
      rw [hmem]
      exact associate_refl Φ l1
    · obtain ⟨mu, l1', hsub1, hsub2, hopp, hass', hgrow, _, _⟩ :=
        step_from_min_sep Φ l1 l2 hass i0 hi0 hmin
      have hass'_l2 : Associate Φ l1' l2 := associate_trans (fun i => (hass' i).symm) hass
      have hlt : nonMatchCount Φ l1' l2 < nonMatchCount Φ l1 l2 :=
        nonMatchCount_lt_of_grow Φ l2 l1 l1' hgrow
      have hle' : nonMatchCount Φ l1' l2 ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)
      obtain ⟨rest, hhead, ⟨last, hlast, hsame_last⟩, hall_ass, hchain⟩ := ih l1' hass'_l2 hle'
      cases rest with
      | nil => simp at hhead
      | cons r0 rs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨l1 :: r0 :: rs, rfl, ⟨last, ?_, hsame_last⟩, ?_, ?_⟩
        · simpa [List.getLast?_cons_cons] using hlast
        · intro lam hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact associate_refl Φ _
          · exact associate_trans hass' (hall_ass lam hmem')
        · exact ⟨⟨hass', mu, hsub1, hsub2, hopp⟩, hgrow, hchain⟩

private theorem main_connect {r m : Nat} (Φ : FiniteRootSystem r m) (l1 l2 : Fin r → Int)
    (hass : Associate Φ l1 l2) :
    ∃ chain : List (Fin r → Int),
      chain.head? = some l1 ∧
      (∃ last, chain.getLast? = some last ∧ SameParabolic Φ last l2) ∧
      (∀ lam ∈ chain, Associate Φ l1 lam) ∧
      SomewhatOppositeChain Φ l2 chain :=
  connect_aux Φ l2 (nonMatchCount Φ l1 l2) l1 hass (Nat.le_refl _)

/-! ## 6. Parts 3 & 4: Concrete Positive Witness and Negative Contrast in Type A_2 (SL_3) -/

private theorem fin6_forall (P : Fin 6 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) :
    ∀ i : Fin 6, P i := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

private def a2Roots : FiniteRootSystem 3 6 where
  root := a2Root
  nonzero := fin6_forall _
    ⟨⟨0, by decide⟩, by decide⟩ ⟨⟨0, by decide⟩, by decide⟩ ⟨⟨1, by decide⟩, by decide⟩
    ⟨⟨0, by decide⟩, by decide⟩ ⟨⟨0, by decide⟩, by decide⟩ ⟨⟨1, by decide⟩, by decide⟩
  negClosed := fin6_forall _
    ⟨⟨3, by decide⟩, fun k => by match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl⟩
    ⟨⟨4, by decide⟩, fun k => by match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl⟩
    ⟨⟨5, by decide⟩, fun k => by match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl⟩
    ⟨⟨0, by decide⟩, fun k => by match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl⟩
    ⟨⟨1, by decide⟩, fun k => by match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl⟩
    ⟨⟨2, by decide⟩, fun k => by match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl⟩

private def a2Mid : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

private def a2Mu1 : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private def a2Mu2 : Fin 3 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private theorem anyChain_preserves_associate {r m : Nat} (Φ : FiniteRootSystem r m) :
    ∀ (chain : List (Fin r → Int)) (a b : Fin r → Int),
      chain.head? = some a →
      chain.getLast? = some b →
      AnySomewhatOppositeChain Φ chain →
      Associate Φ a b := by
  intro chain
  induction chain with
  | nil =>
    intro _ _ hhead _ _
    simp at hhead
  | cons x xs ih =>
    intro a b hhead hlast hchain
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact associate_refl Φ _
    | cons y ys =>
      rcases hchain with ⟨hso, hrest⟩
      have hlast' : (y :: ys).getLast? = some b := by simpa [List.getLast?_cons_cons] using hlast
      exact associate_trans hso.1 (ih y b rfl hlast' hrest)

private theorem intDot_fin3 (mu a : Fin 3 → Int) :
    intDot mu a =
      mu ⟨0, by decide⟩ * a ⟨0, by decide⟩ +
      mu ⟨1, by decide⟩ * a ⟨1, by decide⟩ +
      mu ⟨2, by decide⟩ * a ⟨2, by decide⟩ := by
  show (0 + mu ⟨0, by decide⟩ * a ⟨0, by decide⟩) +
       mu ⟨1, by decide⟩ * a ⟨1, by decide⟩ +
       mu ⟨2, by decide⟩ * a ⟨2, by decide⟩ = _
  rw [Int.zero_add]

private theorem a2_intDot_eq (mu : Fin 3 → Int) :
    intDot mu (a2Root ⟨0, by decide⟩) = mu ⟨0, by decide⟩ - mu ⟨1, by decide⟩ ∧
    intDot mu (a2Root ⟨1, by decide⟩) = mu ⟨0, by decide⟩ - mu ⟨2, by decide⟩ ∧
    intDot mu (a2Root ⟨2, by decide⟩) = mu ⟨1, by decide⟩ - mu ⟨2, by decide⟩ ∧
    intDot mu (a2Root ⟨3, by decide⟩) = mu ⟨1, by decide⟩ - mu ⟨0, by decide⟩ ∧
    intDot mu (a2Root ⟨4, by decide⟩) = mu ⟨2, by decide⟩ - mu ⟨0, by decide⟩ ∧
    intDot mu (a2Root ⟨5, by decide⟩) = mu ⟨2, by decide⟩ - mu ⟨1, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [intDot_fin3]
    change mu ⟨0, by decide⟩ * 1 + mu ⟨1, by decide⟩ * (-1) + mu ⟨2, by decide⟩ * 0 = _
    rw [Int.mul_one, Int.mul_neg, Int.mul_one, Int.mul_zero, Int.add_zero]; rfl
  · rw [intDot_fin3]
    change mu ⟨0, by decide⟩ * 1 + mu ⟨1, by decide⟩ * 0 + mu ⟨2, by decide⟩ * (-1) = _
    rw [Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_neg, Int.mul_one]; rfl
  · rw [intDot_fin3]
    change mu ⟨0, by decide⟩ * 0 + mu ⟨1, by decide⟩ * 1 + mu ⟨2, by decide⟩ * (-1) = _
    rw [Int.mul_zero, Int.zero_add, Int.mul_one, Int.mul_neg, Int.mul_one]; rfl
  · rw [intDot_fin3]
    change mu ⟨0, by decide⟩ * (-1) + mu ⟨1, by decide⟩ * 1 + mu ⟨2, by decide⟩ * 0 = _
    rw [Int.mul_neg, Int.mul_one, Int.mul_one, Int.mul_zero, Int.add_zero,
        Int.add_comm (- mu ⟨0, by decide⟩) (mu ⟨1, by decide⟩)]; rfl
  · rw [intDot_fin3]
    change mu ⟨0, by decide⟩ * (-1) + mu ⟨1, by decide⟩ * 0 + mu ⟨2, by decide⟩ * 1 = _
    rw [Int.mul_neg, Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_one,
        Int.add_comm (- mu ⟨0, by decide⟩) (mu ⟨2, by decide⟩)]; rfl
  · rw [intDot_fin3]
    change mu ⟨0, by decide⟩ * 0 + mu ⟨1, by decide⟩ * (-1) + mu ⟨2, by decide⟩ * 1 = _
    rw [Int.mul_zero, Int.zero_add, Int.mul_neg, Int.mul_one, Int.mul_one,
        Int.add_comm (- mu ⟨1, by decide⟩) (mu ⟨2, by decide⟩)]; rfl

private theorem a2_witness_and_contrast :
    ∃ Φ : FiniteRootSystem 3 6,
      Φ.root = a2Root ∧
      Associate Φ a2Borel1 a2Borel2 ∧
      ¬ SameParabolic Φ a2Borel1 a2Borel2 ∧
      ¬ Opposite Φ a2Borel1 a2Borel2 ∧
      ¬ SomewhatOpposite Φ a2Borel1 a2Borel2 ∧
      ∃ mid : Fin 3 → Int,
        SomewhatOpposite Φ a2Borel1 mid ∧
        SomewhatOpposite Φ mid a2Borel2 ∧
        ¬ Associate Φ a2Borel1 a2MaxParabolic ∧
        ∀ chain : List (Fin 3 → Int),
          chain.head? = some a2Borel1 →
          (∃ last, chain.getLast? = some last ∧ SameParabolic Φ last a2MaxParabolic) →
          ¬ AnySomewhatOppositeChain Φ chain := by
  refine ⟨a2Roots, rfl, ?_, ?_, ?_, ?_, a2Mid, ?_, ?_, ?_, ?_⟩
  · exact fin6_forall _ (by unfold leviSet; decide) (by unfold leviSet; decide) (by unfold leviSet; decide)
      (by unfold leviSet; decide) (by unfold leviSet; decide) (by unfold leviSet; decide)
  · intro hsame
    have h0 := (hsame ⟨0, by decide⟩).mp (by unfold parabolicSet; decide)
    unfold parabolicSet at h0
    exact absurd h0 (by decide)
  · intro hopp
    have h2 := (hopp.2 ⟨2, by decide⟩).mp ⟨by unfold parabolicSet; decide, by unfold parabolicSet; decide⟩
    unfold leviSet at h2
    exact absurd h2 (by decide)
  · rintro ⟨_, mu, hsub1, hsub2, hopp⟩
    obtain ⟨h0, h1, h2, h3, h4, _⟩ := a2_intDot_eq mu
    have hge0 : 0 ≤ mu ⟨0, by decide⟩ - mu ⟨1, by decide⟩ := by
      have := hsub1 ⟨0, by decide⟩ (by unfold parabolicSet; decide)
      unfold parabolicSet a2Roots at this; dsimp only at this; rw [h0] at this; exact this
    have hge3 : 0 ≤ mu ⟨1, by decide⟩ - mu ⟨0, by decide⟩ := by
      have := hsub2 ⟨3, by decide⟩ (by unfold parabolicSet; decide)
      unfold parabolicSet a2Roots at this; dsimp only at this; rw [h3] at this; exact this
    have hge1 : 0 ≤ mu ⟨0, by decide⟩ - mu ⟨2, by decide⟩ := by
      have := hsub1 ⟨1, by decide⟩ (by unfold parabolicSet; decide)
      unfold parabolicSet a2Roots at this; dsimp only at this; rw [h1] at this; exact this
    have hge4 : 0 ≤ mu ⟨2, by decide⟩ - mu ⟨0, by decide⟩ := by
      have := hsub2 ⟨4, by decide⟩ (by unfold parabolicSet; decide)
      unfold parabolicSet a2Roots at this; dsimp only at this; rw [h4] at this; exact this
    have heq01 : mu ⟨0, by decide⟩ = mu ⟨1, by decide⟩ :=
      Int.le_antisymm (Int.sub_nonneg.mp hge3) (Int.sub_nonneg.mp hge0)
    have heq02 : mu ⟨0, by decide⟩ = mu ⟨2, by decide⟩ :=
      Int.le_antisymm (Int.sub_nonneg.mp hge4) (Int.sub_nonneg.mp hge1)
    have hmu2_zero : leviSet a2Roots mu ⟨2, by decide⟩ := by
      unfold leviSet a2Roots; dsimp only; rw [h2, ← heq01, heq02, Int.sub_self]
    have hlevi_b1 : leviSet a2Roots a2Borel1 ⟨2, by decide⟩ :=
      (hopp ⟨2, by decide⟩ hmu2_zero).mp ⟨by unfold parabolicSet; decide, by unfold parabolicSet; decide⟩
    unfold leviSet at hlevi_b1
    exact absurd hlevi_b1 (by decide)
  · refine ⟨?_, a2Mu1, ?_, ?_, ?_⟩
    · exact fin6_forall _ (by unfold leviSet; decide) (by unfold leviSet; decide) (by unfold leviSet; decide)
        (by unfold leviSet; decide) (by unfold leviSet; decide) (by unfold leviSet; decide)
    · exact fin6_forall _ (by unfold parabolicSet; decide) (by unfold parabolicSet; decide) (by unfold parabolicSet; decide)
        (by unfold parabolicSet; decide) (by unfold parabolicSet; decide) (by unfold parabolicSet; decide)
    · exact fin6_forall _ (by unfold parabolicSet; decide) (by unfold parabolicSet; decide) (by unfold parabolicSet; decide)
        (by unfold parabolicSet; decide) (by unfold parabolicSet; decide) (by unfold parabolicSet; decide)
    · exact fin6_forall _ (by unfold leviSet parabolicSet; decide) (by unfold leviSet parabolicSet; decide)
        (by unfold leviSet parabolicSet; decide) (by unfold leviSet parabolicSet; decide)
        (by unfold leviSet parabolicSet; decide) (by unfold leviSet parabolicSet; decide)
  · refine ⟨?_, a2Mu2, ?_, ?_, ?_⟩
    · exact fin6_forall _ (by unfold leviSet; decide) (by unfold leviSet; decide) (by unfold leviSet; decide)
        (by unfold leviSet; decide) (by unfold leviSet; decide) (by unfold leviSet; decide)
    · exact fin6_forall _ (by unfold parabolicSet; decide) (by unfold parabolicSet; decide) (by unfold parabolicSet; decide)
        (by unfold parabolicSet; decide) (by unfold parabolicSet; decide) (by unfold parabolicSet; decide)
    · exact fin6_forall _ (by unfold parabolicSet; decide) (by unfold parabolicSet; decide) (by unfold parabolicSet; decide)
        (by unfold parabolicSet; decide) (by unfold parabolicSet; decide) (by unfold parabolicSet; decide)
    · exact fin6_forall _ (by unfold leviSet parabolicSet; decide) (by unfold leviSet parabolicSet; decide)
        (by unfold leviSet parabolicSet; decide) (by unfold leviSet parabolicSet; decide)
        (by unfold leviSet parabolicSet; decide) (by unfold leviSet parabolicSet; decide)
  · intro hass
    have h0 := (hass ⟨0, by decide⟩).mpr (by unfold leviSet; decide)
    unfold leviSet at h0
    exact absurd h0 (by decide)
  · intro chain hhead ⟨last, hlast, hsame⟩ hchain
    have hass1 : Associate a2Roots a2Borel1 last :=
      anyChain_preserves_associate a2Roots chain a2Borel1 last hhead hlast hchain
    have hass2 : Associate a2Roots last a2MaxParabolic := sameParabolic_associate hsame
    have hass : Associate a2Roots a2Borel1 a2MaxParabolic := associate_trans hass1 hass2
    have h0 := (hass ⟨0, by decide⟩).mpr (by unfold leviSet; decide)
    unfold leviSet at h0
    exact absurd h0 (by decide)

end OMA.S_mo_448515.Proof

theorem OMA.solution : type_of% @OMA.S_mo_448515.main :=
  ⟨fun Φ l1 l2 hass =>
    ⟨fun rho hb h1 h2 => OMA.S_mo_448515.Proof.warmup1_common_borel Φ l1 l2 hass rho hb h1 h2,
     fun hsubmax => OMA.S_mo_448515.Proof.warmup2_submaximal Φ l1 l2 hass hsubmax,
     fun q hq i hi => OMA.S_mo_448515.Proof.warmup3_levi_projection Φ l1 l2 hass q hq i hi⟩,
   fun Φ l1 l2 hass => OMA.S_mo_448515.Proof.main_connect Φ l1 l2 hass,
   OMA.S_mo_448515.Proof.a2_witness_and_contrast⟩
