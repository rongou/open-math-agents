import OMAStatements.S_mo_352188

namespace OMA.S_mo_352188

/-! ### Part 1: Cofinal Ideal Filtrations Have Isomorphic Completions -/

private theorem filtr_antitone_le {R : Type} [CommRing R] (F : IdealFiltration R)
    {m n : Nat} (h : m ≤ n) :
    ∀ x : R, (F.ideal n).mem x → (F.ideal m).mem x := by
  induction h with
  | refl => intro x hx; exact hx
  | @step k _ ih =>
      intro x hx
      exact ih x (F.antitone k x hx)

private def quotMap {R : Type} [CommRing R] {I J : RingIdeal R}
    (hIJ : ∀ x, I.mem x → J.mem x) : RingQuot I → RingQuot J :=
  Quot.lift (toQuot J) (fun _ _ h => Quot.sound (hIJ _ h))

private theorem invLim_compat_le {R : Type} [CommRing R] (F : IdealFiltration R)
    (x : InvLimit (filtrInvSystem F)) {m n : Nat} (h : m ≤ n) :
    quotMap (filtr_antitone_le F h) (x.1 n) = x.1 m := by
  induction h with
  | refl =>
      refine Quot.ind (β := fun q => quotMap (filtr_antitone_le F (Nat.le_refl m)) q = q)
        (fun _ => rfl) (x.1 m)
  | @step k hmk ih =>
      have hstep : filtrTrans F k (x.1 (k + 1)) = x.1 k := x.2 k
      rw [← ih, ← hstep]
      refine Quot.ind (β := fun q =>
        quotMap (filtr_antitone_le F (Nat.le_succ_of_le hmk)) q =
          quotMap (filtr_antitone_le F hmk) (filtrTrans F k q))
        (fun _ => rfl) (x.1 (k + 1))

private theorem part1 :
    ∀ (R : Type) [CommRing R] (M I : IdealFiltration R),
      CofinalFiltr M I →
      ∃ (toI : InvLimit (filtrInvSystem M) → InvLimit (filtrInvSystem I))
        (toM : InvLimit (filtrInvSystem I) → InvLimit (filtrInvSystem M)),
        (∀ x, toM (toI x) = x) ∧ (∀ y, toI (toM y) = y) := by
  intro R _ M I ⟨hMI, hIM⟩
  let kI : Nat → Nat := fun n => Classical.choose (hMI n)
  have hkI : ∀ n x, (M.ideal (kI n)).mem x → (I.ideal n).mem x :=
    fun n => Classical.choose_spec (hMI n)
  let kM : Nat → Nat := fun n => Classical.choose (hIM n)
  have hkM : ∀ n x, (I.ideal (kM n)).mem x → (M.ideal n).mem x :=
    fun n => Classical.choose_spec (hIM n)
  let toI : InvLimit (filtrInvSystem M) → InvLimit (filtrInvSystem I) := fun x =>
    ⟨fun n => quotMap (hkI n) (x.1 (kI n)), fun n => by
      let N := max (kI n) (kI (n + 1))
      have h1 : kI n ≤ N := Nat.le_max_left _ _
      have h2 : kI (n + 1) ≤ N := Nat.le_max_right _ _
      dsimp only [filtrInvSystem]
      rw [← invLim_compat_le M x h1, ← invLim_compat_le M x h2]
      refine Quot.ind (β := fun q =>
        filtrTrans I n (quotMap (hkI (n + 1)) (quotMap (filtr_antitone_le M h2) q)) =
          quotMap (hkI n) (quotMap (filtr_antitone_le M h1) q))
        (fun _ => rfl) (x.1 N)⟩
  let toM : InvLimit (filtrInvSystem I) → InvLimit (filtrInvSystem M) := fun y =>
    ⟨fun n => quotMap (hkM n) (y.1 (kM n)), fun n => by
      let N := max (kM n) (kM (n + 1))
      have h1 : kM n ≤ N := Nat.le_max_left _ _
      have h2 : kM (n + 1) ≤ N := Nat.le_max_right _ _
      dsimp only [filtrInvSystem]
      rw [← invLim_compat_le I y h1, ← invLim_compat_le I y h2]
      refine Quot.ind (β := fun q =>
        filtrTrans M n (quotMap (hkM (n + 1)) (quotMap (filtr_antitone_le I h2) q)) =
          quotMap (hkM n) (quotMap (filtr_antitone_le I h1) q))
        (fun _ => rfl) (y.1 N)⟩
  refine ⟨toI, toM, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext n
    dsimp only [toI, toM]
    let N := max n (kI (kM n))
    have h1 : n ≤ N := Nat.le_max_left _ _
    have h2 : kI (kM n) ≤ N := Nat.le_max_right _ _
    rw [← invLim_compat_le M x h1, ← invLim_compat_le M x h2]
    refine Quot.ind (β := fun q =>
      quotMap (hkM n) (quotMap (hkI (kM n)) (quotMap (filtr_antitone_le M h2) q)) =
        quotMap (filtr_antitone_le M h1) q)
      (fun _ => rfl) (x.1 N)
  · intro y
    apply Subtype.ext
    funext n
    dsimp only [toI, toM]
    let N := max n (kM (kI n))
    have h1 : n ≤ N := Nat.le_max_left _ _
    have h2 : kM (kI n) ≤ N := Nat.le_max_right _ _
    rw [← invLim_compat_le I y h1, ← invLim_compat_le I y h2]
    refine Quot.ind (β := fun q =>
      quotMap (hkI n) (quotMap (hkM (kI n)) (quotMap (filtr_antitone_le I h2) q)) =
        quotMap (filtr_antitone_le I h1) q)
      (fun _ => rfl) (y.1 N)

/-! ### Part 2: Exact Inverse-Limit Surjectivity Equivalence + Counterexample -/

private def downSeq {S : InvSystem} : (k : Nat) → S.obj k → (m : Nat) → m ≤ k → S.obj m
  | 0, y, 0, _ => y
  | k + 1, y, m, h =>
      if hm : m = k + 1 then
        hm ▸ y
      else
        downSeq k (S.trans k y) m (by omega)

private theorem downSeq_self {S : InvSystem} (k : Nat) (y : S.obj k) :
    downSeq k y k (Nat.le_refl k) = y := by
  cases k with
  | zero => rfl
  | succ k =>
      dsimp only [downSeq]
      rw [dif_pos rfl]

private theorem downSeq_trans {S : InvSystem} :
    ∀ (k : Nat) (y : S.obj k) (m : Nat) (h : m + 1 ≤ k),
      S.trans m (downSeq k y (m + 1) h) = downSeq k y m (Nat.le_of_succ_le h)
  | 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, y, m, h => by
      by_cases hm : m + 1 = k + 1
      · have hmk : m = k := Nat.succ.inj hm
        subst hmk
        have hne : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
        dsimp only [downSeq]
        rw [dif_pos rfl, dif_neg hne, downSeq_self]
      · have hne1 : m ≠ k + 1 := by omega
        dsimp only [downSeq]
        rw [dif_neg hm, dif_neg hne1]
        exact downSeq_trans k (S.trans k y) m (by omega)

private noncomputable def upSeq {S : InvSystem}
    (htrans : ∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y)
    (n0 : Nat) (y0 : S.obj n0) : (m : Nat) → n0 ≤ m → S.obj m
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ y0
  | m + 1, h =>
      if hm : n0 = m + 1 then
        hm ▸ y0
      else
        Classical.choose (htrans m (upSeq htrans n0 y0 m (by omega)))

private theorem upSeq_self {S : InvSystem}
    (htrans : ∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y)
    (n0 : Nat) (y0 : S.obj n0) :
    upSeq htrans n0 y0 n0 (Nat.le_refl n0) = y0 := by
  cases n0 with
  | zero => rfl
  | succ k =>
      dsimp only [upSeq]
      rw [dif_pos rfl]

private theorem upSeq_trans {S : InvSystem}
    (htrans : ∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y)
    (n0 : Nat) (y0 : S.obj n0) (m : Nat) (h : n0 ≤ m) :
    S.trans m (upSeq htrans n0 y0 (m + 1) (Nat.le_succ_of_le h)) =
      upSeq htrans n0 y0 m h := by
  have hne : n0 ≠ m + 1 := by omega
  dsimp only [upSeq]
  rw [dif_neg hne]
  exact Classical.choose_spec (htrans m (upSeq htrans n0 y0 m h))

private theorem invLim_surj_of_trans_surj (S : InvSystem)
    (htrans : ∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y)
    (n0 : Nat) (y0 : S.obj n0) :
    ∃ x : InvLimit S, invLimProj n0 x = y0 := by
  let seq : ∀ m, S.obj m := fun m =>
    if h : m ≤ n0 then downSeq n0 y0 m h
    else upSeq htrans n0 y0 m (by omega)
  have hcompat : ∀ m, S.trans m (seq (m + 1)) = seq m := by
    intro m
    by_cases h1 : m + 1 ≤ n0
    · have h0 : m ≤ n0 := Nat.le_of_succ_le h1
      dsimp only [seq]
      rw [dif_pos h1, dif_pos h0]
      exact downSeq_trans n0 y0 m h1
    · by_cases h0 : m ≤ n0
      · have hm : m = n0 := by omega
        subst hm
        dsimp only [seq]
        rw [dif_neg h1, dif_pos h0, downSeq_self]
        have hstep := upSeq_trans htrans m y0 m (Nat.le_refl m)
        rwa [upSeq_self] at hstep
      · dsimp only [seq]
        rw [dif_neg h1, dif_neg h0]
        exact upSeq_trans htrans n0 y0 m (by omega)
  refine ⟨⟨seq, hcompat⟩, ?_⟩
  dsimp only [invLimProj, seq]
  rw [dif_pos (Nat.le_refl n0), downSeq_self]

private theorem part2 :
    ((∀ (S : InvSystem),
        (∀ n y, ∃ x : InvLimit S, invLimProj n x = y) ↔
        (∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y)) ∧
      (¬ ∀ y : nonSurjSystem.obj 0, ∃ x : InvLimit nonSurjSystem, invLimProj 0 x = y)) := by
  refine ⟨?_, ?_⟩
  · intro S
    constructor
    · intro hproj n y
      rcases hproj n y with ⟨x, hx⟩
      exact ⟨x.1 (n + 1), (x.2 n).trans hx⟩
    · exact invLim_surj_of_trans_surj S
  · intro h
    rcases h true with ⟨x, hx⟩
    have h0 : invLimProj 0 x = false := (x.2 0).symm
    have htf : true = false := hx.symm.trans h0
    cases htf

/-! ### Part 3: Artin's Theorem 4 Surjectivity Deduction (`A / M_n ↠ H_n`) -/

private theorem part3 :
    ∀ (A : Type) [CommRing A] (M : IdealFiltration A) (S : InvSystem)
       (Φ : CompatibleQuotMaps M S),
      (∀ y : InvLimit S, ∃ x : InvLimit (filtrInvSystem M), inducedCompletionMap Φ x = y) →
      (∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y) →
      ∀ n y, ∃ q : RingQuot (M.ideal n), inducedQuotMap Φ n q = y := by
  intro A _ M S Φ hcomp htrans n y
  rcases invLim_surj_of_trans_surj S htrans n y with ⟨ys, hys⟩
  rcases hcomp ys with ⟨xs, hxs⟩
  refine ⟨xs.1 n, ?_⟩
  have heq : (inducedCompletionMap Φ xs).1 n = ys.1 n :=
    congrArg (fun z => z.1 n) hxs
  exact heq.trans hys

/-! ### Part 4: Diagram Chase on the OP's Commutative Diagram -/

private theorem add_sub_cancel' {G : Type} [AddCommGroup G] (x y : G) :
    x + (y - x) = y := by
  rw [sub_eq_add_neg, add_comm y (-x), ← add_assoc, add_neg_cancel, zero_add]

private theorem sub_self' {G : Type} [AddCommGroup G] (x : G) : x - x = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private theorem sub_zero' {G : Type} [AddCommGroup G] (x : G) : x - 0 = x := by
  rw [sub_eq_add_neg]
  have hneg0 : -(0 : G) = 0 := by
    calc -(0 : G) = -0 + 0 := (add_zero _).symm
      _ = 0 := neg_add_cancel 0
  rw [hneg0, add_zero]

private theorem map_zero_of_sub {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G → H) (hf : ∀ x y, f (x - y) = f x - f y) : f 0 = 0 := by
  calc f 0 = f (0 - 0) := by rw [sub_self']
    _ = f 0 - f 0 := hf 0 0
    _ = 0 := sub_self' _

private theorem map_add_of_sub {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G → H) (hf : ∀ x y, f (x - y) = f x - f y) (x y : G) :
    f (x + y) = f x + f y := by
  have hneg : ∀ z : G, f (-z) = -(f z) := by
    intro z
    have h0 : f 0 = 0 := map_zero_of_sub f hf
    calc f (-z) = f (0 - z) := by rw [sub_eq_add_neg, zero_add]
      _ = f 0 - f z := hf 0 z
      _ = 0 - f z := by rw [h0]
      _ = -(f z) := by rw [sub_eq_add_neg, zero_add]
  have hnegneg : ∀ z : G, -(-z) = z := by
    intro z
    calc -(-z) = -(-z) + 0 := (add_zero _).symm
      _ = -(-z) + (-z + z) := by rw [neg_add_cancel]
      _ = (-(-z) + -z) + z := (add_assoc _ _ _).symm
      _ = 0 + z := by rw [neg_add_cancel]
      _ = z := zero_add _
  calc f (x + y) = f (x - (-y)) := by rw [sub_eq_add_neg, hnegneg]
    _ = f x - f (-y) := hf x (-y)
    _ = f x - (-(f y)) := by rw [hneg]
    _ = f x + f y := by
          rw [sub_eq_add_neg]
          have hnn : -(-(f y)) = f y := by
            calc -(-(f y)) = -(-(f y)) + 0 := (add_zero _).symm
              _ = -(-(f y)) + (-(f y) + f y) := by rw [neg_add_cancel]
              _ = (-(-(f y)) + -(f y)) + f y := (add_assoc _ _ _).symm
              _ = 0 + f y := by rw [neg_add_cancel]
              _ = f y := zero_add _
          rw [hnn]

private theorem part4 :
    ∀ (KA A1 A0 KH H1 H0 : Type)
       [AddCommGroup KA] [AddCommGroup A1] [AddCommGroup A0]
       [AddCommGroup KH] [AddCommGroup H1] [AddCommGroup H0]
       (iA : KA → A1) (qA : A1 → A0) (iH : KH → H1) (qH : H1 → H0)
       (a : KA → KH) (b : A1 → H1) (c : A0 → H0),
      (∀ x y, qA (x - y) = qA x - qA y) →
      (∀ x y, b (x - y) = b x - b y) →
      (∀ x y, qH (x - y) = qH x - qH y) →
      (∀ x, b (iA x) = iH (a x)) →
      (∀ x, c (qA x) = qH (b x)) →
      ((∀ y, ∃ x, qA x = y) →
        (∀ h, qH h = 0 → ∃ k, iH k = h) →
        (∀ k, ∃ x, a x = k) →
        (∀ y, ∃ x, c x = y) →
        ∀ h, ∃ x, b x = h) ∧
      ((∀ x, qA x = 0 → ∃ k, iA k = x) →
        (∀ k₁ k₂, iH k₁ = iH k₂ → k₁ = k₂) →
        (∀ k, qH (iH k) = 0) →
        (∀ h, ∃ x, b x = h) →
        (∀ y, c y = 0 → ∃ x, b x = 0 ∧ qA x = y) →
        ∀ k, ∃ x, a x = k) := by
  intro KA A1 A0 KH H1 H0 _ _ _ _ _ _ iA qA iH qH a b c hqA hb hqH hcomm1 hcomm2
  refine ⟨?_, ?_⟩
  · intro hqAsurj hexH hasurj hcsurj h
    rcases hcsurj (qH h) with ⟨a0, ha0⟩
    rcases hqAsurj a0 with ⟨x1, hx1⟩
    have hdiff0 : qH (h - b x1) = 0 := by
      rw [hqH, ← hcomm2, hx1, ha0, sub_self']
    rcases hexH (h - b x1) hdiff0 with ⟨k, hk⟩
    rcases hasurj k with ⟨ka, hka⟩
    refine ⟨x1 + iA ka, ?_⟩
    rw [map_add_of_sub b hb, hcomm1, hka, hk, add_sub_cancel']
  · intro hexA hiHinj hcompH hbsurj hker k
    rcases hbsurj (iH k) with ⟨x1, hx1⟩
    have hcq : c (qA x1) = 0 := by
      rw [hcomm2, hx1, hcompH]
    rcases hker (qA x1) hcq with ⟨x0, hbx0, hqx0⟩
    have hqdiff : qA (x1 - x0) = 0 := by
      rw [hqA, hqx0, sub_self']
    rcases hexA (x1 - x0) hqdiff with ⟨ka, hka⟩
    refine ⟨ka, ?_⟩
    apply hiHinj
    calc iH (a ka) = b (iA ka) := (hcomm1 ka).symm
      _ = b (x1 - x0) := by rw [hka]
      _ = b x1 - b x0 := hb x1 x0
      _ = iH k - 0 := by rw [hx1, hbx0]
      _ = iH k := sub_zero' _

end OMA.S_mo_352188

theorem OMA.solution : type_of% @OMA.S_mo_352188.main :=
  ⟨OMA.S_mo_352188.part1, OMA.S_mo_352188.part2,
   OMA.S_mo_352188.part3, OMA.S_mo_352188.part4⟩
