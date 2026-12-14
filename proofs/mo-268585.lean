import OMAStatements.S_mo_268585

/- Crux:
  ∀ (n : Nat) (lam : Partition n) (G : GTPattern n lam) (r c k : Nat),
    r < n → c < lam.part r → k < n →
      (gtToSsytEntry G r c ≤ k + 1 ↔ c < G.val k r).
-/

open OMA.S_mo_268585

private theorem count_le (b : Nat) (p : Nat → Bool) : countBelow b p ≤ b := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih =>
    simp only [countBelow]
    split <;> omega

private theorem count_prefix {P : Nat → Prop} [DecidablePred P] (b : Nat)
    (hP : ∀ a d, a ≤ d → d < b → P d → P a) :
    ∀ a, a < b → (a < countBelow b (fun j => decide (P j)) ↔ P a) := by
  induction b with
  | zero => intro a ha; omega
  | succ b ih =>
    have prev := ih (fun a d had hd => hP a d had (by omega))
    have bounded := count_le b (fun j => decide (P j))
    intro a ha
    by_cases hb : P b
    · have hc : countBelow b (fun j => decide (P j)) = b := by
        by_contra hne
        have hlt : countBelow b (fun j => decide (P j)) < b := by omega
        have hp := hP _ b (by omega) (by omega) hb
        exact (Nat.lt_irrefl _) ((prev _ hlt).mpr hp)
      have hap : P a := hP a b (by omega) (by omega) hb
      simp [countBelow, hb, hc, hap, ha]
    · have hc : countBelow (b + 1) (fun j => decide (P j)) =
          countBelow b (fun j => decide (P j)) := by simp [countBelow, hb]
      rw [hc]
      by_cases hab : a < b
      · exact prev a hab
      · have heq : a = b := by omega
        subst a
        simp [hb, Nat.not_lt_of_ge bounded]

private theorem count_split {P : Nat → Prop} [DecidablePred P] (r b : Nat)
    (h : ∀ k, k < b → k < r → P k) :
    countBelow b (fun k => decide (P k)) =
      min b r + countBelow b (fun k => decide (r ≤ k ∧ P k)) := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih =>
    have prev := ih (fun k hk hkr => h k (by omega) hkr)
    by_cases hr : b < r
    · have hp := h b (by omega) hr
      have hnr : ¬ r ≤ b := by omega
      simp [countBelow, hp, hnr, prev, Nat.min_eq_left (Nat.le_of_lt hr),
        Nat.min_eq_left (show b + 1 ≤ r by omega)]
      omega
    · have hle : r ≤ b := by omega
      simp [countBelow, hle, prev, Nat.min_eq_right hle,
        Nat.min_eq_right (show r ≤ b + 1 by omega), Nat.add_assoc]

private theorem gt_val_mono {n : Nat} {lam : Partition n} (G : GTPattern n lam)
    {a b r : Nat} (hab : a ≤ b) (hb : b < n) : G.val a r ≤ G.val b r := by
  induction b with
  | zero =>
    have heq : a = 0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · have step : G.val b r ≤ G.val (b + 1) r := by
        by_cases hr : r ≤ b
        · exact G.interlace_left b r hb hr
        · rw [G.zero_outside b r (Or.inr (by omega))]
          exact Nat.zero_le _
      exact Nat.le_trans (ih (by omega) (by omega)) step

private theorem entry_threshold {n : Nat} {lam : Partition n} (G : GTPattern n lam)
    {r c k : Nat} (hr : r < n) (hc : c < lam.part r) (hk : k < n) :
    gtToSsytEntry G r c ≤ k + 1 ↔ c < G.val k r := by
  have splitCount := count_split (P := fun a => G.val a r ≤ c) r n (by
    intro a _ ha
    rw [G.zero_outside a r (Or.inr ha)]
    exact Nat.zero_le _)
  rw [Nat.min_eq_right (Nat.le_of_lt hr)] at splitCount
  have counted := count_prefix (P := fun a => G.val a r ≤ c) n (by
    intro a d had hd hdc
    exact Nat.le_trans (gt_val_mono G had hd) hdc) k hk
  simp only [gtToSsytEntry, hr, hc, and_self, if_true]
  omega

private theorem count_mono {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (b : Nat) (h : ∀ c, c < b → P c → Q c) :
    countBelow b (fun c => decide (P c)) ≤ countBelow b (fun c => decide (Q c)) := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih =>
    have prev := ih (fun c hc => h c (by omega))
    by_cases hp : P b
    · have hq := h b (by omega) hp
      simpa [countBelow, hp, hq] using prev
    · simp [countBelow, hp]
      omega

private theorem count_bound_mono (p : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    countBelow a p ≤ countBelow b p := by
  induction b with
  | zero =>
    have heq : a = 0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · have prev := ih (by omega)
      simp only [countBelow]
      omega

private theorem count_cutoff (b t : Nat) :
    countBelow b (fun a => decide (a < t)) = min b t := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih =>
    by_cases h : b < t
    · simp [countBelow, ih, h, Nat.min_eq_left (Nat.le_of_lt h),
        Nat.min_eq_left (show b + 1 ≤ t by omega)]
    · simp [countBelow, ih, h, Nat.min_eq_right (show t ≤ b by omega),
        Nat.min_eq_right (show t ≤ b + 1 by omega)]

private theorem count_eq_cutoff {P : Nat → Prop} [DecidablePred P] {b t : Nat}
    (ht : t ≤ b) (h : ∀ c, c < b → (P c ↔ c < t)) :
    countBelow b (fun c => decide (P c)) = t := by
  have hle := count_mono (P := P) (Q := fun c => c < t) b
    (fun c hc => (h c hc).mp)
  have hge := count_mono (P := fun c => c < t) (Q := P) b
    (fun c hc => (h c hc).mpr)
  rw [count_cutoff, Nat.min_eq_right ht] at hle hge
  exact Nat.le_antisymm hle hge

private theorem gt_entry_range {n : Nat} {lam : Partition n} (G : GTPattern n lam)
    {r c : Nat} (hr : r < n) (hc : c < lam.part r) :
    1 ≤ gtToSsytEntry G r c ∧ gtToSsytEntry G r c ≤ n := by
  have ht : n - 1 < n := by omega
  have top := G.top_eq r hr
  have upper := (entry_threshold G hr hc ht).mpr (by omega)
  constructor
  · simp only [gtToSsytEntry, hr, hc, and_self, if_true]
    omega
  · omega

private def tableauOfGT {n : Nat} {lam : Partition n} (G : GTPattern n lam) :
    SSYT n lam where
  entry := gtToSsytEntry G
  in_range := fun _ _ hr hc => gt_entry_range G hr hc
  zero_outside := by
    intro r c h
    have hout : ¬ (r < n ∧ c < lam.part r) := by omega
    simp [gtToSsytEntry, hout]
  row_weak := by
    intro r c hr hc
    have hc' : c < lam.part r := by omega
    simp only [gtToSsytEntry, hr, hc, hc', and_self, if_true]
    have hmono := count_mono (P := fun k => r ≤ k ∧ G.val k r ≤ c)
      (Q := fun k => r ≤ k ∧ G.val k r ≤ c + 1) n (by
        intro k _ h
        exact ⟨h.1, by have := h.2; omega⟩)
    omega
  col_strict := by
    intro r c hr hc
    have hr' : r < n := by omega
    have hw := lam.antitone r (r + 1) (by omega) hr
    have hc' : c < lam.part r := by omega
    let e := gtToSsytEntry G (r + 1) c
    have hlow : r + 2 ≤ e := by
      simp only [e, gtToSsytEntry, hr, hc, and_self, if_true]
      omega
    have hup : e ≤ n := (gt_entry_range G hr hc).2
    let k := e - 2
    have hk : k + 1 < n := by dsimp [k]; omega
    have hrk : r ≤ k := by dsimp [k]; omega
    have he : e = (k + 1) + 1 := by dsimp [k]; omega
    have below := (entry_threshold G hr hc hk).mp (show e ≤ (k + 1) + 1 by omega)
    have interlace := G.interlace_right k r hk hrk
    have above := (entry_threshold G hr' hc' (show k < n by omega)).mpr (by omega)
    change gtToSsytEntry G r c < e
    omega

private theorem ssyt_entry_lower {n : Nat} {lam : Partition n} (T : SSYT n lam)
    {r c : Nat} (hr : r < n) (hc : c < lam.part r) : r + 1 ≤ T.entry r c := by
  induction r with
  | zero => exact (T.in_range 0 c hr hc).1
  | succ r ih =>
    have hr' : r < n := by omega
    have hw := lam.antitone r (r + 1) (by omega) hr
    have prev := ih hr' (by omega)
    have step := T.col_strict r c hr hc
    omega

private theorem ssyt_row_mono {n : Nat} {lam : Partition n} (T : SSYT n lam)
    {r a b : Nat} (hr : r < n) (hab : a ≤ b) (hb : b < lam.part r) :
    T.entry r a ≤ T.entry r b := by
  induction b with
  | zero =>
    have heq : a = 0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · exact Nat.le_trans (ih (by omega) (by omega)) (T.row_weak r b hr hb)

private def rowCount {n : Nat} {lam : Partition n} (T : SSYT n lam) (i r : Nat) : Nat :=
  countBelow (lam.part r) (fun c => decide (T.entry r c ≤ i))

private theorem rowCount_zero_of_le {n : Nat} {lam : Partition n} (T : SSYT n lam)
    {i r : Nat} (h : i ≤ r) : rowCount T i r = 0 := by
  by_cases hr : r < n
  · apply count_eq_cutoff (Nat.zero_le (lam.part r))
    intro c hc
    have hl := ssyt_entry_lower T hr hc
    omega
  · simp [rowCount, lam.zero_outside r (by omega), countBelow]

private theorem gtVal_eq_rowCount {n : Nat} {lam : Partition n} (T : SSYT n lam)
    {k r : Nat} (hk : k < n) : ssytToGtVal T k r = rowCount T (k + 1) r := by
  by_cases hr : r ≤ k
  · simp [ssytToGtVal, hk, hr, rowCount]
  · rw [rowCount_zero_of_le T (show k + 1 ≤ r by omega)]
    simp [ssytToGtVal, hr]

private def gtOfTableau {n : Nat} {lam : Partition n} (T : SSYT n lam) :
    GTPattern n lam where
  val := ssytToGtVal T
  top_eq := by
    intro j hj
    change ssytToGtVal T (n - 1) j = lam.part j
    rw [gtVal_eq_rowCount T (show n - 1 < n by omega)]
    apply count_eq_cutoff (Nat.le_refl (lam.part j))
    intro c hc
    have hu := (T.in_range j c hj hc).2
    omega
  interlace_left := by
    intro k j hk _
    change ssytToGtVal T k j ≤ ssytToGtVal T (k + 1) j
    rw [gtVal_eq_rowCount T (show k < n by omega), gtVal_eq_rowCount T hk]
    apply count_mono
    intro c _ h
    omega
  interlace_right := by
    intro k j hk hj
    change ssytToGtVal T (k + 1) (j + 1) ≤ ssytToGtVal T k j
    rw [gtVal_eq_rowCount T hk, gtVal_eq_rowCount T (show k < n by omega)]
    have hj' : j + 1 < n := by omega
    have widths := lam.antitone j (j + 1) (by omega) hj'
    have hcount := count_mono (P := fun c => T.entry (j + 1) c ≤ k + 1 + 1)
      (Q := fun c => T.entry j c ≤ k + 1) (lam.part (j + 1)) (by
        intro c hc h
        have strict := T.col_strict j c hj' hc
        omega)
    exact Nat.le_trans hcount (count_bound_mono _ widths)
  zero_outside := by
    intro k j h
    have hout : ¬ (k < n ∧ j ≤ k) := by omega
    simp [ssytToGtVal, hout]

private theorem gt_ext {n : Nat} {lam : Partition n} {G H : GTPattern n lam}
    (h : ∀ k j, G.val k j = H.val k j) : G = H := by
  have heq : G.val = H.val := funext fun k => funext (h k)
  cases G
  cases H
  cases heq
  rfl

private theorem ssyt_ext {n : Nat} {lam : Partition n} {T U : SSYT n lam}
    (h : ∀ r c, T.entry r c = U.entry r c) : T = U := by
  have heq : T.entry = U.entry := funext fun r => funext (h r)
  cases T
  cases U
  cases heq
  rfl

private theorem gt_tableau_inverse {n : Nat} {lam : Partition n} (G : GTPattern n lam) :
    gtOfTableau (tableauOfGT G) = G := by
  apply gt_ext
  intro k r
  change ssytToGtVal (tableauOfGT G) k r = G.val k r
  by_cases h : k < n ∧ r ≤ k
  · have hr : r < n := by omega
    have hv : G.val k r ≤ lam.part r := by
      rw [← G.top_eq r hr]
      exact gt_val_mono G (by omega) (by omega)
    rw [gtVal_eq_rowCount _ h.1]
    apply count_eq_cutoff hv
    intro c hc
    exact entry_threshold G hr hc h.1
  · have hout : n ≤ k ∨ k < r := by omega
    simp [ssytToGtVal, h, G.zero_outside k r hout]

private theorem tableau_gt_inverse {n : Nat} {lam : Partition n} (T : SSYT n lam) :
    tableauOfGT (gtOfTableau T) = T := by
  apply ssyt_ext
  intro r c
  let G := gtOfTableau T
  change gtToSsytEntry G r c = T.entry r c
  by_cases h : r < n ∧ c < lam.part r
  · have rangG := gt_entry_range G h.1 h.2
    have rangT := T.in_range r c h.1 h.2
    have threshold (k : Nat) (hk : k < n) :
        gtToSsytEntry G r c ≤ k + 1 ↔ T.entry r c ≤ k + 1 := by
      rw [entry_threshold G h.1 h.2 hk]
      change c < ssytToGtVal T k r ↔ T.entry r c ≤ k + 1
      rw [gtVal_eq_rowCount T hk]
      apply count_prefix (P := fun a => T.entry r a ≤ k + 1)
      · intro a b hab hb hbk
        exact Nat.le_trans (ssyt_row_mono T h.1 hab hb) hbk
      · exact h.2
    have fromT := threshold (T.entry r c - 1) (by omega)
    have fromG := threshold (gtToSsytEntry G r c - 1) (by omega)
    omega
  · have hout : n ≤ r ∨ lam.part r ≤ c := by omega
    simp [gtToSsytEntry, h, T.zero_outside r c hout]

private theorem count_succ_threshold (b i : Nat) (f : Nat → Nat) :
    countBelow b (fun c => decide (f c ≤ i + 1)) =
      countBelow b (fun c => decide (f c ≤ i)) +
      countBelow b (fun c => decide (f c = i + 1)) := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih =>
    by_cases hlo : f b ≤ i
    · have hhi : f b ≤ i + 1 := by omega
      have hne : f b ≠ i + 1 := by omega
      simp [countBelow, hlo, hhi, hne]
      omega
    · by_cases heq : f b = i + 1
      · have hn : ¬ i + 1 ≤ i := by omega
        simp [countBelow, heq, hn]
        omega
      · have hhi : ¬ f b ≤ i + 1 := by omega
        simpa [countBelow, hlo, heq, hhi] using ih

private theorem sum_add (m : Nat) (f g : Nat → Nat) :
    sumNat m (fun r => f r + g r) = sumNat m f + sumNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, ih]
    omega

private theorem sum_zero (m : Nat) : sumNat m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumNat, ih]

private theorem sum_trim (f : Nat → Nat) {a b : Nat} (hab : a ≤ b)
    (h : ∀ r, a < r → r ≤ b → f r = 0) : sumNat b f = sumNat a f := by
  induction b with
  | zero =>
    have heq : a = 0 := by omega
    rw [heq]
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · have hb : a ≤ b := by omega
      have last := h (b + 1) (by omega) (Nat.le_refl _)
      simp [sumNat, last, ih hb (fun r har hrb => h r har (by omega))]

private theorem total_row_count {n : Nat} {lam : Partition n} (T : SSYT n lam)
    {k : Nat} (hk : k < n) :
    sumNat (n - 1) (rowCount T (k + 1)) = sumNat k ((gtOfTableau T).val k) := by
  have same : rowCount T (k + 1) = (gtOfTableau T).val k := by
    funext r
    exact (gtVal_eq_rowCount T hk).symm
  rw [same]
  exact sum_trim _ (by omega) (fun r hr _ => (gtOfTableau T).zero_outside k r (Or.inr hr))

private theorem tableau_weight {n : Nat} {lam : Partition n} (T : SSYT n lam)
    {i : Nat} (hi : i < n) : ssytWeight T i = gtWeight (gtOfTableau T) i := by
  let eqCount := fun r => countBelow (lam.part r) (fun c => decide (T.entry r c = i + 1))
  have hstep : rowCount T (i + 1) = fun r => rowCount T i r + eqCount r := by
    funext r
    exact count_succ_threshold (lam.part r) i (T.entry r)
  have hweight : ssytWeight T i = sumNat (n - 1) eqCount := by
    cases n with
    | zero => omega
    | succ n => rfl
  have hsum : sumNat (n - 1) (rowCount T (i + 1)) =
      sumNat (n - 1) (rowCount T i) + ssytWeight T i := by
    rw [hstep, sum_add, hweight]
  have upper := total_row_count T hi
  by_cases heq : i = 0
  · subst i
    have hz : rowCount T 0 = fun _ => 0 :=
      funext fun r => rowCount_zero_of_le T (Nat.zero_le r)
    rw [hz, sum_zero, Nat.zero_add] at hsum
    simpa [gtWeight, sumNat] using hsum.symm.trans upper
  · have lower := total_row_count T (show i - 1 < n by omega)
    rw [show i - 1 + 1 = i by omega] at lower
    simp only [gtWeight, heq, if_false]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_268585.main := by
  refine ⟨?_, ?_⟩
  · intro n _ lam
    refine ⟨tableauOfGT, gtOfTableau, ?_, ?_, gt_tableau_inverse, tableau_gt_inverse, ?_⟩
    · intros
      rfl
    · intros
      rfl
    · intro G i hi
      simpa only [gt_tableau_inverse] using tableau_weight (tableauOfGT G) hi
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro c heq
    have second := congrArg Weight111Vec.c2 heq
    simp [gl2CasimirAction, Weight111Vec.smul, ssytVec1] at second
