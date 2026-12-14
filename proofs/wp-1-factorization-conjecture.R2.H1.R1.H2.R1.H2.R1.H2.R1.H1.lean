import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step H1 of wp-1-factorization-conjecture.R2.H1.R1.H2.R1.H2.R1.H2.R1: matching defects (odd n).
-- Credit: @PandaWill
-- Proof: index both halves by A through the cross matching f; label each half by ZMod n so that its defect pairs get
-- opposite residues (the untouched vertex z gets 0); colour each half by the rotational colouring (a, b) ↦ (a + b)/2,
-- whose diagonal colour of a vertex is its own label; give the cross edge a–f a the colour a and every other cross edge
-- the colour of z. The defect pairs are exactly the internal edges whose colour would be 0.

namespace OneFactorization.MatchingDefects

open SimpleGraph

private def colour {I : Type} [DecidableEq I] (zero : I)
    (left right : I → I → I) : Sum I I → Sum I I → I
  | .inl a, .inl b => left a b
  | .inr a, .inr b => right a b
  | .inl a, .inr b => if a = b then a else zero
  | .inr b, .inl a => if a = b then a else zero

private theorem incident {I : Type} [DecidableEq I] (zero : I)
    (inner : I → I → Prop) (cross : I → I → Prop) (c : I → I → I)
    (injectiveOnNeighbours : ∀ a b d, inner a b → inner a d → c a b = c a d → b = d)
    (avoidDiagonal : ∀ a b, inner a b → c a b ≠ a)
    (avoidZero : ∀ a b d, inner a b → cross a d → a ≠ d → c a b ≠ zero)
    (uniqueExtra : ∀ a b d, cross a b → cross a d → a ≠ b → a ≠ d → b = d)
    (zeroUntouched : ∀ b, cross zero b → zero = b)
    (a : I) (u v : Sum I I) :
    (Sum.elim (inner a) (cross a) u) → (Sum.elim (inner a) (cross a) v) →
    Sum.elim (c a) (fun b => if a = b then a else zero) u =
      Sum.elim (c a) (fun b => if a = b then a else zero) v → u = v := by
  cases u with
  | inl b =>
    cases v with
    | inl d =>
      intro hb hd he
      exact congrArg Sum.inl (injectiveOnNeighbours a b d hb hd he)
    | inr d =>
      intro hb hd he
      by_cases h : a = d
      · exact (avoidDiagonal a b hb (by simpa [h] using he)).elim
      · exact (avoidZero a b d hb hd h (by simpa [h] using he)).elim
  | inr b =>
    cases v with
    | inl d =>
      intro hb hd he
      by_cases h : a = b
      · exact (avoidDiagonal a d hd (by simpa [h] using he.symm)).elim
      · exact (avoidZero a d b hd hb h (by simpa [h] using he.symm)).elim
    | inr d =>
      intro hb hd he
      change cross a b at hb
      change cross a d at hd
      change (if a = b then a else zero) = (if a = d then a else zero) at he
      by_cases hab : a = b <;> by_cases had : a = d
      · exact congrArg Sum.inr (hab.symm.trans had)
      · have haz : a = zero := by simpa only [if_pos hab, if_neg had] using he
        exact (had (haz.trans (zeroUntouched d (haz ▸ hd)))).elim
      · have haz : a = zero := by simpa only [if_neg hab, if_pos had] using he.symm
        exact (hab (haz.trans (zeroUntouched b (haz ▸ hb)))).elim
      · exact congrArg Sum.inr (uniqueExtra a b d hb hd hab had)

private theorem rotational {I : Type} (j : ℕ) (e : I ≃ ZMod (2*j+1)) :
    ∃ c : I → I → I, (∀ a b, c a b = c b a) ∧
      (∀ a b d, c a b = c a d → b = d) ∧ (∀ a, c a a = a) ∧
      (∀ a b, c a b = e.symm 0 → e b = -(e a)) := by
  let h : ZMod (2*j+1) := ((j+1 : ℕ) : ZMod (2*j+1))
  have h2 : 2 * h = 1 := by
    have hz : ((2*j+1 : ℕ) : ZMod (2*j+1)) = 0 := ZMod.natCast_self _
    simp only [h]; push_cast at hz ⊢; linear_combination hz
  have cancel : Function.Injective (h * ·) := fun _ _ eq => by
    have he := congrArg (2 * ·) eq
    change 2 * (h * _) = 2 * (h * _) at he
    simpa only [← mul_assoc, h2, one_mul] using he
  refine ⟨fun a b => e.symm (h * (e a + e b)), ?_, ?_, ?_, ?_⟩
  · intro a b
    exact congrArg (fun z => e.symm (h * z)) (add_comm (e a) (e b))
  · intro a b d he
    exact e.injective (add_left_cancel (cancel (e.symm.injective he)))
  · intro a
    change e.symm (h * (e a + e a)) = a
    rw [← two_mul, ← mul_assoc, mul_comm h 2, h2, one_mul, e.symm_apply_apply]
  · intro a b he
    have hz : e a + e b = 0 := cancel (by simpa using e.symm.injective he)
    exact eq_neg_of_add_eq_zero_right hz

private def movedPairs {I : Type} [LinearOrder I] (m : I → I)
    (hm : Function.Involutive m) :
    {a // m a ≠ a} ≃ {a // a < m a} ⊕ {a // a < m a} where
  toFun a := if h : a.val < m a.val then .inl ⟨a.val, h⟩
    else .inr ⟨m a.val, by rw [hm]; exact lt_of_le_of_ne (le_of_not_gt h) a.property⟩
  invFun := Sum.elim (fun a => ⟨a.val, ne_of_gt a.property⟩)
    (fun a => ⟨m a.val, by rw [hm]; exact ne_of_lt a.property⟩)
  left_inv a := by
    dsimp
    split
    · rfl
    · exact Subtype.ext (hm a.val)
  right_inv a := by
    cases a with
    | inl a =>
      simp only [Sum.elim_inl]
      exact dif_pos a.property
    | inr a =>
      have h : ¬ m a.val < m (m a.val) := by rw [hm]; exact not_lt_of_gt a.property
      simp only [Sum.elim_inr]
      exact (dif_neg h).trans (congrArg Sum.inr (Subtype.ext (hm a.val)))

private theorem oppositeLabels {I : Type} [Fintype I] (j : ℕ)
    (hI : Fintype.card I = 2*j+1) (zero : I) (m : I → I)
    (hm : Function.Involutive m) (hz : m zero = zero) :
    ∃ e : I ≃ ZMod (2*j+1), e zero = 0 ∧ ∀ a, m a ≠ a → e (m a) = -(e a) := by
  classical
  let N := ZMod (2*j+1)
  let base : I ≃ N := Fintype.equivOfCardEq (hI.trans (ZMod.card _).symm)
  let : LinearOrder I := LinearOrder.lift' (fun a => (base a).val)
    (ZMod.val_injective _ |>.comp base.injective)
  let : LinearOrder N := LinearOrder.lift' ZMod.val (ZMod.val_injective _)
  let neg : N → N := fun a => -a
  have hn : Function.Involutive neg := neg_neg
  have nfixed (a : N) : neg a = a → a = 0 := by
    intro ha
    change -a = a at ha
    let half : ZMod (2*j+1) := ((j+1 : ℕ) : ZMod (2*j+1))
    have h2 : 2 * half = 1 := by
      have hcast : ((2*j+1 : ℕ) : ZMod (2*j+1)) = 0 := ZMod.natCast_self _
      simp only [half]; push_cast at hcast ⊢; linear_combination hcast
    have hd : (2 : N) * a = 0 := by linear_combination -ha
    calc
      a = half * (2 * a) := by rw [← mul_assoc, mul_comm half 2, h2, one_mul]
      _ = 0 := by rw [hd, mul_zero]
  let U := {a : I // m a ≠ a}
  let V := {a : N // neg a ≠ a}
  let A := {a : I // a < m a}
  let B := {a : N // a < neg a}
  let ep : U ≃ A ⊕ A := movedPairs m hm
  let fp : V ≃ B ⊕ B := movedPairs neg hn
  have hUV : Fintype.card U ≤ Fintype.card V := by
    let ez := base.trans (Equiv.swap (base zero) 0)
    have ez0 : ez zero = 0 := by simp [ez]
    let f (a : U) : V := ⟨ez a, fun h => a.property (by
      have he : ez a = ez zero := (nfixed _ h).trans ez0.symm
      exact (congrArg m (ez.injective he)).trans (hz.trans (ez.injective he).symm))⟩
    exact Fintype.card_le_of_injective f (fun a b h =>
      Subtype.ext (ez.injective (congrArg Subtype.val h)))
  have hAB : Fintype.card A ≤ Fintype.card B := by
    have a := Fintype.card_congr ep
    have b := Fintype.card_congr fp
    rw [Fintype.card_sum] at a b
    omega
  let emb : A → B := (Fintype.equivFin B).symm ∘
    Fin.castLEEmb hAB ∘ Fintype.equivFin A
  have emb_inj : Function.Injective emb :=
    (Fintype.equivFin B).symm.injective.comp
      ((Fin.castLEEmb hAB).injective.comp (Fintype.equivFin A).injective)
  let f (a : U) : V := fp.symm (Sum.map emb emb (ep a))
  have finj : Function.Injective f := fp.symm.injective.comp
    ((Sum.map_injective.mpr ⟨emb_inj, emb_inj⟩).comp ep.injective)
  have fneg (a : I) (ha : m a ≠ a) :
      (f ⟨m a, by rw [hm]; exact Ne.symm ha⟩ : N) = -(f ⟨a, ha⟩ : N) := by
    by_cases h : a < m a
    · have h' : ¬ m a < m (m a) := by rw [hm]; exact not_lt_of_gt h
      simp only [f, ep, fp, movedPairs, Equiv.coe_fn_mk, dif_pos h, dif_neg h', Sum.map_inl, Sum.map_inr,
        Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
      exact congrArg (fun b : A => -(emb b : N)) (Subtype.ext (hm a))
    · have h' : m a < m (m a) := by rw [hm]; exact lt_of_le_of_ne (le_of_not_gt h) ha
      simp only [f, ep, fp, movedPairs, Equiv.coe_fn_mk, dif_neg h, dif_pos h', Sum.map_inl, Sum.map_inr,
        Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr, neg]
      exact (neg_neg _).symm
  let prescribed (a : I) : N := if h : m a ≠ a then f ⟨a, h⟩ else 0
  let s : Set I := {a | m a ≠ a ∨ a = zero}
  have pinj : Set.InjOn prescribed s := by
    intro a ha b hb hab
    change m a ≠ a ∨ a = zero at ha
    change m b ≠ b ∨ b = zero at hb
    by_cases ma : m a ≠ a <;> by_cases mb : m b ≠ b
    · exact congrArg Subtype.val (finj (Subtype.ext (by simpa [prescribed, ma, mb] using hab)))
    · have hf : (f ⟨a, ma⟩ : N) = 0 := by simpa only [prescribed, dif_pos ma, dif_neg mb] using hab
      exact ((f ⟨a, ma⟩).property (by simp [hf, neg])).elim
    · have hf : (f ⟨b, mb⟩ : N) = 0 := by simpa only [prescribed, dif_neg ma, dif_pos mb] using hab.symm
      exact ((f ⟨b, mb⟩).property (by simp [hf, neg])).elim
    · exact (ha.resolve_left ma).trans (hb.resolve_left mb).symm
  have hc : Fintype.card I = (Finset.univ : Finset N).card := by
    simp [N, hI, ZMod.card]
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq hc
    (Finset.subset_univ (s.toFinset.image prescribed))
    (show Set.InjOn prescribed (s.toFinset : Set I) by simpa using pinj)
  let E := e.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hE (a : I) (ha : a ∈ s) : E a = prescribed a := he a (by simpa using ha)
  refine ⟨E, (hE zero (Or.inr rfl)).trans (dif_neg (not_not_intro hz)), ?_⟩
  intro a ha
  have hma : m (m a) ≠ m a := by rw [hm]; exact Ne.symm ha
  rw [hE _ (Or.inl hma), hE _ (Or.inl ha)]
  simpa only [prescribed, dif_pos ha, dif_pos hma] using fneg a ha

/-- The two sides use common colour names indexed by the specified cross matching.
Off-diagonal cross edges are given its distinguished colour. -/
theorem labelled_pair {I : Type} [Fintype I] [DecidableEq I] (j : ℕ)
    (G : SimpleGraph (Sum I I)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (2*j+1))
    (zero : I) (eL eR : I ≃ ZMod (2*j+1))
    (zeroL : eL zero = 0) (zeroR : eR zero = 0)
    (extraL : ∀ a b d : I, G.Adj (.inl a) (.inr b) → G.Adj (.inl a) (.inr d) →
      a ≠ b → a ≠ d → b = d)
    (extraR : ∀ a b d : I, G.Adj (.inr a) (.inl b) → G.Adj (.inr a) (.inl d) →
      a ≠ b → a ≠ d → b = d)
    (untouchedL : ∀ b : I, G.Adj (.inl zero) (.inr b) → zero = b)
    (untouchedR : ∀ b : I, G.Adj (.inr zero) (.inl b) → zero = b)
    (defectL : ∀ a b d : I, G.Adj (.inl a) (.inr d) → a ≠ d →
      eL b = -(eL a) → ¬ G.Adj (.inl a) (.inl b))
    (defectR : ∀ a b d : I, G.Adj (.inr a) (.inl d) → a ≠ d →
      eR b = -(eR a) → ¬ G.Adj (.inr a) (.inr b)) :
    ∃ c : Sum I I → Sum I I → I, (∀ a b, c a b = c b a) ∧
      ∀ a b d, G.Adj a b → G.Adj a d → c a b = c a d → b = d := by
  obtain ⟨l, ls, li, ld, lz⟩ := rotational j eL
  obtain ⟨r, rs, ri, rd, rz⟩ := rotational j eR
  have zeroLi : eL.symm 0 = zero := eL.symm_apply_eq.mpr zeroL.symm
  have zeroRi : eR.symm 0 = zero := eR.symm_apply_eq.mpr zeroR.symm
  have hs : ∀ a b, colour zero l r a b = colour zero l r b a := by
    rintro (a | a) (b | b)
    · exact ls a b
    · rfl
    · rfl
    · exact rs a b
  have hc : ∀ a b d, G.Adj a b → G.Adj a d →
      colour zero l r a b = colour zero l r a d → b = d := by
    intro a b d
    cases a with
    | inl a =>
      intro hab had he
      have h := incident zero (fun a b => G.Adj (.inl a) (.inl b))
        (fun a b => G.Adj (.inl a) (.inr b)) l
        (fun a b d _ _ => li a b d)
        (fun a b hab he => G.ne_of_adj hab (congrArg Sum.inl (li a b a (he.trans (ld a).symm)).symm))
        (fun a b d hab had hne he => defectL a b d had hne (lz a b (he.trans zeroLi.symm)) hab)
        extraL untouchedL a b d
      exact h (by cases b <;> exact hab) (by cases d <;> exact had)
        (by cases b <;> cases d <;> exact he)
    | inr a =>
      have eq (b : I) : (if b = a then b else zero) = if a = b then a else zero := by
        by_cases h : a = b
        · simp [h]
        · simp [h, Ne.symm h]
      have eqv (b : Sum I I) : colour zero l r (.inr a) b =
          Sum.elim (fun b => if a = b then a else zero) (r a) b := by
        cases b with
        | inl b => exact eq b
        | inr b => rfl
      intro hab had he
      have h := incident zero (fun a b => G.Adj (.inr a) (.inr b))
        (fun a b => G.Adj (.inr a) (.inl b)) r
        (fun a b d _ _ => ri a b d)
        (fun a b hab he => G.ne_of_adj hab (congrArg Sum.inr (ri a b a (he.trans (rd a).symm)).symm))
        (fun a b d hab had hne he => defectR a b d had hne (rz a b (he.trans zeroRi.symm)) hab)
        extraR untouchedR a b.swap d.swap
      have h' := h (by cases b <;> exact hab) (by cases d <;> exact had)
        (by rw [eqv b, eqv d] at he; cases b <;> cases d <;> exact he)
      simpa using congrArg Sum.swap h'
  exact ⟨colour zero l r, hs, hc⟩

private theorem sideLabels {I : Type} [Fintype I] (j : ℕ)
    (hI : Fintype.card I = 2*j+1) (zero : I) (inner cross : I → I → Prop)
    [DecidableRel inner] [DecidableRel cross]
    (symm : ∀ {a b}, inner a b → inner b a)
    (degree : ∀ a, Fintype.card {b // inner a b} + Fintype.card {b // cross a b} = 2*j+1)
    (diagonal : ∀ a, cross a a)
    (missing : ∀ a b d, a ≠ b → a ≠ d → ¬inner a b → ¬inner a d → b = d)
    (zeroComplete : ∀ b, zero ≠ b → inner zero b) :
    ∃ e : I ≃ ZMod (2*j+1), e zero = 0 ∧
      (∀ a b d, cross a b → cross a d → a ≠ b → a ≠ d → b = d) ∧
      (∀ b, cross zero b → zero = b) ∧
      (∀ a b d, cross a d → a ≠ d → e b = -(e a) → ¬inner a b) := by
  classical
  let m (a : I) : I := if h : ∃ b, a ≠ b ∧ ¬inner a b then h.choose else a
  have spec (a b : I) (hab : a ≠ b) (h : ¬inner a b) : m a = b := by
    have hex : ∃ b, a ≠ b ∧ ¬inner a b := ⟨b, hab, h⟩
    exact (dif_pos hex).trans
      (missing a _ b hex.choose_spec.1 hab hex.choose_spec.2 h)
  have mne (a : I) (ha : m a ≠ a) : ¬inner a (m a) := by
    by_cases h : ∃ b, a ≠ b ∧ ¬inner a b
    · have he : m a = h.choose := dif_pos h
      rw [he]
      exact h.choose_spec.2
    · exact (ha (dif_neg h)).elim
  have hm : Function.Involutive m := by
    intro a
    by_cases ha : m a = a
    · exact (congrArg m ha).trans ha
    · exact spec (m a) a ha (fun h => mne a ha (symm h))
  have mzero : m zero = zero := dif_neg (by
    rintro ⟨b, hb, h⟩
    exact h (zeroComplete b hb))
  have cardCross (a : I) :
      Fintype.card {b // cross a b} = Fintype.card {b // ¬inner a b} := by
    have h := Fintype.card_congr (Equiv.sumCompl (inner a))
    rw [Fintype.card_sum, hI] at h
    have hd := degree a
    omega
  have cardMissing (a : I) : Fintype.card {b // ¬inner a b} ≤ 2 := by
    let f (b : {b // ¬inner a b}) : Bool := decide (a = b.val)
    have inj : Function.Injective f := by
      intro b d he
      apply Subtype.ext
      have h : (a = (b : I)) ↔ a = (d : I) := by
        simpa only [f, decide_eq_decide] using he
      by_cases hb : a = b.val
      · exact hb.symm.trans (h.mp hb)
      · exact missing a b d hb (fun hd => hb (h.mpr hd)) b.property d.property
    simpa using Fintype.card_le_of_injective f inj
  have crossNe (a d : I) (hd : cross a d) (hne : a ≠ d) : m a ≠ a := by
    intro ha
    have missSubsingleton : Subsingleton {b // ¬inner a b} := ⟨fun b d => by
      have eq (b : {b // ¬inner a b}) : a = b.val := by
        by_contra h
        exact h (ha.symm.trans (spec a b h b.property))
      exact Subtype.ext ((eq b).symm.trans (eq d))⟩
    have hc : Fintype.card {b // cross a b} ≤ 1 :=
      (cardCross a).trans_le (Fintype.card_le_one_iff_subsingleton.mpr missSubsingleton)
    have : Subsingleton {b // cross a b} := Fintype.card_le_one_iff_subsingleton.mp hc
    exact hne (congrArg Subtype.val (Subsingleton.elim
      (⟨a, diagonal a⟩ : {b // cross a b}) ⟨d, hd⟩))
  obtain ⟨e, ez, em⟩ := oppositeLabels j hI zero m hm mzero
  refine ⟨e, ez, ?_, ?_, ?_⟩
  · intro a b d hb hd hab had
    by_contra hbd
    let f (i : Fin 3) : {b // cross a b} :=
      (![⟨a, diagonal a⟩, ⟨b, hb⟩, ⟨d, hd⟩] : Fin 3 → {b // cross a b}) i
    have inj : Function.Injective f := by
      intro i k h
      have hv := congrArg (Subtype.val : {b // cross a b} → I) h
      fin_cases i <;> fin_cases k <;> simp [f] at hv ⊢ <;> grind
    have hc := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin, cardCross] at hc
    have hBound := cardMissing a
    omega
  · intro b hb
    by_contra h
    exact crossNe zero b hb h mzero
  · intro a b d hd had he
    have ha := crossNe a d hd had
    have hb : m a = b := e.injective ((em a ha).trans he.symm)
    exact hb ▸ mne a ha

/-- The matching-defect construction on two equal sides, indexed so that the
cross perfect matching pairs equal indices. The distinguished index has
no missing internal edge on either side. -/
theorem matchingDefects_pair {I : Type} [Fintype I] [DecidableEq I]
    (j : ℕ) (hI : Fintype.card I = 2*j+1) (G : SimpleGraph (Sum I I))
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (2*j+1)) (zero : I)
    (crossMatching : ∀ a : I, G.Adj (.inl a) (.inr a))
    (missingL : ∀ a b d : I, a ≠ b → a ≠ d →
      ¬G.Adj (.inl a) (.inl b) → ¬G.Adj (.inl a) (.inl d) → b = d)
    (missingR : ∀ a b d : I, a ≠ b → a ≠ d →
      ¬G.Adj (.inr a) (.inr b) → ¬G.Adj (.inr a) (.inr d) → b = d)
    (zeroL : ∀ b : I, zero ≠ b → G.Adj (.inl zero) (.inl b))
    (zeroR : ∀ b : I, zero ≠ b → G.Adj (.inr zero) (.inr b)) :
    ∃ c : Sum I I → Sum I I → I, (∀ a b, c a b = c b a) ∧
      ∀ a b d, G.Adj a b → G.Adj a d → c a b = c a d → b = d := by
  have deg (v : Sum I I) :
      Fintype.card {b : I // G.Adj v (.inl b)} +
        Fintype.card {b : I // G.Adj v (.inr b)} = 2*j+1 := by
    have he := Fintype.card_congr (Equiv.subtypeSum (p := G.Adj v))
    rw [Fintype.card_sum] at he
    exact he.symm.trans ((G.card_neighborSet_eq_degree v).trans (hG.degree_eq v))
  obtain ⟨eL, ezL, extraL, untouchedL, defectL⟩ := sideLabels j hI zero
    (fun a b => G.Adj (.inl a) (.inl b)) (fun a b => G.Adj (.inl a) (.inr b))
    (fun h => G.adj_symm h) (fun a => deg (.inl a))
    crossMatching missingL zeroL
  obtain ⟨eR, ezR, extraR, untouchedR, defectR⟩ := sideLabels j hI zero
    (fun a b => G.Adj (.inr a) (.inr b)) (fun a b => G.Adj (.inr a) (.inl b))
    (fun h => G.adj_symm h)
    (fun a => (Nat.add_comm _ _).trans (deg (.inr a)))
    (fun a => G.adj_symm (crossMatching a)) missingR zeroR
  exact labelled_pair j G hG zero eL eR ezL ezR
    extraL extraR untouchedL untouchedR defectL defectR


lemma coloring_of_pair' {V α : Type*} (G : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z) :
    Nonempty (G.lineGraph.Coloring α) := by
  refine ⟨Coloring.mk (fun e => Sym2.lift ⟨c, hs⟩ e.val) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [Sym2.lift_mk] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl

/-- Matching defects, on the site's vertex type: a balanced split `A | Aᶜ` whose missing internal edges form a
matching on each side, a cross perfect matching `f : A → Aᶜ`, and a vertex `z ∈ A` such that `z` and `f z` are both
untouched. -/
theorem matching_defects_site : ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ (A : Finset (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)) (z : Fin (2 * n)), A.card = n →
        (∀ x ∈ A, f x ∉ A ∧ G.Adj x (f x)) → Set.InjOn f A →
        (∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ A, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) →
        (∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, ∀ w ∈ Aᶜ, x ≠ y → x ≠ w → ¬ G.Adj x y → ¬ G.Adj x w → y = w) →
        z ∈ A → (∀ y ∈ A, y ≠ z → G.Adj z y) → (∀ y ∈ Aᶜ, y ≠ f z → G.Adj (f z) y) →
          Nonempty (G.lineGraph.Coloring (Fin n)) := by
  intro n hodd _ G _ hreg A f z hA hf hinj hmA hmB hz hzA hzB
  classical
  obtain ⟨j, hj⟩ := hodd
  let I := {x // x ∈ A}
  have hIn : Fintype.card I = n := by simp [I, hA]
  have hI : Fintype.card I = 2 * j + 1 := hIn.trans hj
  have fout : ∀ a : I, f a.1 ∈ Aᶜ := fun a => Finset.mem_compl.2 (hf a.1 a.2).1
  let e : Sum I I → Fin (2 * n) := Sum.elim (fun a => a.1) (fun a => f a.1)
  have einj : Function.Injective e := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h' : a.1 = f b.1 := h
      exact ((hf b.1 b.2).1 (h' ▸ a.2)).elim
    · have h' : f a.1 = b.1 := h
      exact ((hf a.1 a.2).1 (h'.symm ▸ b.2)).elim
    · exact congrArg Sum.inr (Subtype.ext (hinj a.2 b.2 h))
  have ebij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨einj, ?_⟩
    simp only [Fintype.card_sum, hIn, Fintype.card_fin]; ring
  let E := Equiv.ofBijective e ebij
  have hE : ∀ u, E u = e u := fun _ => rfl
  let G' : SimpleGraph (Sum I I) := G.comap e
  have hreg' : G'.IsRegularOfDegree (2 * j + 1) := by
    intro u
    have hdeg : G'.degree u = G.degree (e u) := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_congr (Equiv.subtypeEquiv E (fun v => Iff.rfl))
    rw [hdeg, hreg (e u), hj]
  have ne_of : ∀ a b : I, a ≠ b → a.1 ≠ b.1 := fun a b h h' => h (Subtype.ext h')
  have fne_of : ∀ a b : I, a ≠ b → f a.1 ≠ f b.1 := fun a b h h' => h (Subtype.ext (hinj a.2 b.2 h'))
  obtain ⟨c, hcs, hcp⟩ := matchingDefects_pair j hI G' hreg' ⟨z, hz⟩
    (fun a => (hf a.1 a.2).2)
    (fun a b d hab had h1 h2 => Subtype.ext (hmA a.1 a.2 b.1 b.2 d.1 d.2 (ne_of a b hab) (ne_of a d had) h1 h2))
    (fun a b d hab had h1 h2 => Subtype.ext (hinj b.2 d.2 (hmB _ (fout a) _ (fout b) _ (fout d)
      (fne_of a b hab) (fne_of a d had) h1 h2)))
    (fun b hb => hzA b.1 b.2 (fun h => hb (Subtype.ext h.symm)))
    (fun b hb => hzB (f b.1) (fout b) (fun h => hb (Subtype.ext (hinj hz b.2 h.symm))))
  let q : I ≃ Fin n := Fintype.equivFinOfCardEq hIn
  refine coloring_of_pair' G (fun x y => q (c (E.symm x) (E.symm y))) (fun x y => by rw [hcs]) ?_
  intro v y w hvy hvw h
  have h' := q.injective h
  have ad : ∀ x : Fin (2 * n), G.Adj v x → G'.Adj (E.symm v) (E.symm x) := by
    intro x hx
    change G.Adj (e (E.symm v)) (e (E.symm x))
    rw [← hE, ← hE, E.apply_symm_apply, E.apply_symm_apply]; exact hx
  have := hcp _ _ _ (ad y hvy) (ad w hvw) h'
  simpa using congrArg E this

end OneFactorization.MatchingDefects

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OneFactorization.MatchingDefects.matching_defects_site
