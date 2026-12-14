import OMAReductions.R_mo_161434_R2

-- Credit: @longvvy

/-! A branching prefix marks the boundary between its two child cones.
The lower set associated with a path records which boundaries lie before it.
Conversely, a lower set determines which child to take at each branching node. -/

open OMA.S_mo_161434
open Encodable Set

private def bitDigit (b : Bool) : ℕ := if b then 2 else 0
private def marker (w : List Bool) (i : ℕ) : ℕ :=
  (w[i]?.map bitDigit).getD 1

private def initial (p : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => p i)

private theorem initial_succ (p : ℕ → Bool) (n : ℕ) :
    initial p (n+1) = initial p n ++ [p n] := by
  unfold initial
  rw [List.ofFn_succ_last]
  rfl

private theorem initial_get (p : ℕ → Bool) {i n : ℕ}
    (h : i < (initial p n).length) : (initial p n)[i] = p i := by
  unfold initial at h ⊢
  exact List.getElem_ofFn h

private theorem marker_initial (p : ℕ → Bool) {i n : ℕ} (hi : i < n) :
    marker (initial p n) i = bitDigit (p i) := by
  have h : i < (initial p n).length := by simpa [initial] using hi
  unfold marker
  rw [List.getElem?_eq_getElem h]
  exact congrArg bitDigit (initial_get p h)

private theorem marker_end (w : List Bool) {i : ℕ} (hi : w.length ≤ i) :
    marker w i = 1 := by simp [marker, List.getElem?_eq_none hi]

private theorem marker_injective : Function.Injective marker := by
  intro u v h
  apply List.ext_getElem?
  intro i
  have hi := congrFun h i
  unfold marker at hi
  cases hu : u[i]? <;> cases hv : v[i]? <;> simp [hu, hv] at *
  all_goals
    rename_i a
    cases a <;> simp [bitDigit] at *
  all_goals
    rename_i b
    cases b <;> simp [bitDigit] at *

private def word (n : ℕ) : List Bool := (decode n).getD []

private def cutLex (u v : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i < n, (∀ j < i, u j = v j) ∧ u i < v i

private theorem cutLex_iff {u v : ℕ → ℕ} {n : ℕ}
    (hb : ∀ i, n ≤ i → u i = v i ∨ ∃ j < n, u j ≠ v j) :
    cutLex u v n ↔ toLex u < toLex v := by
  change cutLex u v n ↔ ∃ i, (∀ j < i, u j = v j) ∧ u i < v i
  constructor
  · rintro ⟨i, _, h, hlt⟩
    exact ⟨i, h, hlt⟩
  · rintro ⟨i, h, hlt⟩
    refine ⟨i, ?_, h, hlt⟩
    by_contra! hi
    rcases hb i hi with he | ⟨j, hj, hne⟩
    · exact hlt.ne he
    · exact hne (h j (hj.trans_le hi))

private theorem computable_exists_below {A : Type} [Primcodable A]
    {P : A → ℕ → Prop} [DecidableRel P] (hP : Computable₂ (fun a i => decide (P a i)))
    {bound : A → ℕ} (hb : Computable bound) :
    ComputablePred (fun a => ∃ i < bound a, P a i) := by
  let f (a : A) (n : ℕ) : Bool :=
    Nat.rec false (fun i old => old || decide (P a i)) n
  have hf : Computable₂ f := by
    change Computable (fun z : A × ℕ => f z.1 z.2)
    exact Computable.nat_rec Computable.snd (Computable.const false)
      (Computable.to₂ (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
        (hP.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))))
  refine ComputablePred.computable_iff.mpr ⟨fun a => f a (bound a),
    hf.comp Computable.id hb, ?_⟩
  funext a
  apply propext
  suffices ∀ n, f a n = true ↔ ∃ i < n, P a i from (this (bound a)).symm
  intro n
  induction n with
  | zero => simp [f]
  | succ n ih => simp [f, show f a (n+1) = (f a n || decide (P a n)) from rfl,
      ← show Nat.rec false (fun i old => old || decide (P a i)) n = f a n from rfl,
      ih, Nat.lt_succ_iff, le_iff_lt_or_eq]

private theorem computable_cutLex {A : Type} [Primcodable A]
    {u v : A → ℕ → ℕ} {bound : A → ℕ}
    (hu : Computable₂ u) (hv : Computable₂ v) (hn : Computable bound) :
    ComputablePred (fun a => cutLex (u a) (v a) (bound a)) := by
  letI : DecidableRel (fun (z : A × ℕ) j => u z.1 j ≠ v z.1 j) := fun _ _ => inferInstance
  have lack : ComputablePred (fun z : A × ℕ => ∃ j < z.2, u z.1 j ≠ v z.1 j) := by
    apply computable_exists_below _ Computable.snd
    change Computable (fun z : (A × ℕ) × ℕ => decide (u z.1.1 z.2 ≠ v z.1.1 z.2))
    exact (Primrec.not.to_comp.comp ((Primrec.eq (α := ℕ)).decide.to_comp.comp
      (hu.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (hv.comp (Computable.fst.comp Computable.fst) Computable.snd))).of_eq (by simp)
  have leading : ComputablePred (fun z : A × ℕ => ∀ j < z.2, u z.1 j = v z.1 j) :=
    lack.not.of_eq (by intro z; push Not; rfl)
  have cmp : Computable (fun z : A × ℕ => decide (u z.1 z.2 < v z.1 z.2)) :=
    Primrec.nat_lt.decide.to_comp.comp hu hv
  classical
  exact computable_exists_below (show Computable₂ (fun a i =>
    decide ((∀ j < i, u a j = v a j) ∧ u a i < v a i)) from
    (Primrec.and.to_comp.comp leading.decide cmp).of_eq (by
      intro z
      by_cases h : ∀ j < z.2, u z.1 j = v z.1 j <;> simp [h])) hn

private theorem word_computable : Computable word :=
  Computable.decode.option_getD (Computable.const [])

private theorem marker_computable : Computable₂ marker :=
  ((Primrec.option_getD.comp₂
    (Primrec.option_map₁ (Primrec.dom_bool bitDigit) |>.comp₂ Primrec.list_getElem?)
    (Primrec₂.const 1)).to_comp)

private theorem marker_path_split (p : ℕ → Bool) (n : ℕ) :
    toLex (marker (initial p n)) < toLex (bitDigit ∘ p) ↔ p n = true := by
  have hend : marker (initial p n) n = 1 := marker_end _ (by simp [initial])
  have hag i (hi : i < n) : marker (initial p n) i = (bitDigit ∘ p) i :=
    marker_initial p hi
  cases h : p n with
  | false =>
    have hrev : toLex (bitDigit ∘ p) < toLex (marker (initial p n)) := by
      exact ⟨n, fun i hi => (hag i hi).symm, by simp [hend, h, bitDigit]⟩
    exact ⟨fun hh => (hrev.asymm hh).elim, fun h => Bool.false_ne_true h |>.elim⟩
  | true =>
    have hlt : toLex (marker (initial p n)) < toLex (bitDigit ∘ p) :=
      ⟨n, hag, by simp [hend, h, bitDigit]⟩
    simp [hlt]

theorem OMA.solution : OMA.R_mo_161434_R2.H1 := by
  classical
  intro T pac ⟨p₀, hp₀⟩
  let sur (w : List Bool) := w ++ [false] ∈ T ∧ w ++ [true] ∈ T
  let I : Set ℕ := {n | encode (word n) = n ∧ sur (word n)}
  let node (w : List Bool) (h : sur w) : I :=
    ⟨encode w, by simpa [I, word, encodek] using h⟩
  have node_word w h : word (node w h).1 = w := by simp [node, word, encodek]
  let key (n : I) := toLex (marker (word n.1))
  let ord : LinearOrder I := LinearOrder.lift' key (fun a b hab => by
    have hw := marker_injective (congrArg ofLex hab)
    exact Subtype.ext (a.2.1.symm.trans ((congrArg encode hw).trans b.2.1)))
  letI : LinearOrder I := ord
  letI : PartialOrder I := ord.toPartialOrder
  letI : Preorder I := ord.toPreorder
  letI : LT I := ord.toLT
  letI : LE I := ord.toLE
  let R (z : ℕ × ℕ) := cutLex (marker (word z.1)) (marker (word z.2))
    (max (word z.1).length (word z.2).length + 1)
  have R_spec (z : ℕ × ℕ) : R z ↔ toLex (marker (word z.1)) < toLex (marker (word z.2)) :=
    cutLex_iff fun i hi => Or.inl ((marker_end _ (by omega : (word z.1).length ≤ i)).trans
      (marker_end _ (by omega : (word z.2).length ≤ i)).symm)
  have Ic : ComputablePred (fun n => n ∈ I) := by
    have cc (b : Bool) : Computable (fun n => decide (word n ++ [b] ∈ T)) :=
      pac.1.decide.comp (Computable.list_append.comp word_computable (Computable.const [b]))
    have canonical : Computable (fun n => decide (encode (word n) = n)) :=
      (Primrec.eq (α := ℕ)).decide.to_comp.comp
        (Computable.encode.comp word_computable) Computable.id
    apply Computable.computablePred
    exact (Primrec.and.to_comp.comp canonical
      (Primrec.and.to_comp.comp (cc false) (cc true))).of_eq (by
        intro n
        by_cases h₀ : word n ++ [false] ∈ T <;>
          by_cases h₁ : word n ++ [true] ∈ T <;> simp [I, sur, h₀, h₁])
  have Rc : ComputablePred R := by
    let L := Computable.list_length.comp word_computable
    exact computable_cutLex
      (marker_computable.comp (word_computable.comp (Computable.fst.comp Computable.fst))
        Computable.snd).to₂
      (marker_computable.comp (word_computable.comp (Computable.snd.comp Computable.fst))
        Computable.snd).to₂
      (Computable.succ.comp (Primrec.nat_max.to_comp.comp (L.comp Computable.fst)
        (L.comp Computable.snd)))
  let P := {p : ℕ → Bool // IsPath T p}
  let C := {c : Set I // IsLowerSet c}
  let pkey (p : ℕ → Bool) := toLex (bitDigit ∘ p)
  let lower (p : P) : C :=
    ⟨{n | key n < pkey p.1}, fun {a b} h hab =>
      (show key b ≤ key a from h).trans_lt (show key a < pkey p.1 from hab)⟩
  have key_mono (p q : ℕ → Bool) : LexLess p q ↔ pkey p < pkey q := by
    change LexLess p q ↔ ∃ i, (∀ j < i, bitDigit (p j) = bitDigit (q j)) ∧
      bitDigit (p i) < bitDigit (q i)
    have he (a b : Bool) : bitDigit a = bitDigit b ↔ a = b := by
      cases a <;> cases b <;> decide
    have hl (a b : Bool) : bitDigit a < bitDigit b ↔ a = false ∧ b = true := by
      cases a <;> cases b <;> decide
    simp [LexLess, he, hl]
  have lo_strict (p q : P) (h : LexLess p.1 q.1) : (lower p).1 ⊂ (lower q).1 := by
    have hlt := (key_mono _ _).mp h
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun n hn => (show key n < pkey p.1 from hn).trans hlt, ?_⟩
    obtain ⟨i, hi, hp, hq⟩ := h
    let w := initial p.1 i
    have hw : w = initial q.1 i := by
      exact congrArg List.ofFn (funext fun j : Fin i => hi j j.2)
    have hs : sur w := by
      constructor
      · rw [show w ++ [false] = initial p.1 (i+1) by rw [initial_succ, hp]]
        exact p.2 _
      · rw [hw, ← hq, ← initial_succ]
        exact q.2 _
    let n := node w hs
    have hnP : n ∉ (lower p).1 := by
      change ¬ toLex (marker (word n.1)) < pkey p.1
      rw [show word n.1 = w from node_word w hs, marker_path_split, hp]
      decide
    have hnQ : n ∈ (lower q).1 := by
      change toLex (marker (word n.1)) < pkey q.1
      rw [show word n.1 = w from node_word w hs, hw, marker_path_split, hq]
    exact fun he => hnP (he ▸ hnQ)
  have totalP (p q : P) : LexLess p.1 q.1 ∨ p = q ∨ LexLess q.1 p.1 := by
    have he (p q : P) : LexLess p.1 q.1 ↔ toLex p.1 < toLex q.1 := by
      change (∃ n, (∀ i < n, p.1 i = q.1 i) ∧ p.1 n = false ∧ q.1 n = true) ↔
        ∃ n, (∀ i < n, p.1 i = q.1 i) ∧ p.1 n < q.1 n
      simp [Bool.lt_iff]
    rcases lt_trichotomy (toLex p.1) (toLex q.1) with h | h | h
    · exact Or.inl ((he p q).mpr h)
    · exact Or.inr (Or.inl (Subtype.ext (congrArg ofLex h)))
    · exact Or.inr (Or.inr ((he q p).mpr h))
  have lower_inj : Function.Injective lower := by
    intro p q h
    rcases totalP p q with hp | rfl | hq
    · exact ((lo_strict _ _ hp).ne (congrArg Subtype.val h)).elim
    · rfl
    · exact ((lo_strict _ _ hq).ne (congrArg Subtype.val h.symm)).elim
  have lower_surj : Function.Surjective lower := by
    intro c
    let next (w : List Bool) : Bool :=
      if h : sur w then decide (node w h ∈ c.1) else decide (w ++ [true] ∈ T)
    let build (n : ℕ) : List Bool := Nat.rec [] (fun _ w => w ++ [next w]) n
    let p (n : ℕ) := next (build n)
    have bp n : build n = initial p n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [initial_succ, ← ih]
    have bT n : build n ∈ T := by
      induction n with
      | zero => exact hp₀ 0
      | succ n ih =>
        change build n ++ [next (build n)] ∈ T
        dsimp only [next]
        split
        · rename_i h
          cases decide (node (build n) h ∈ c.1)
          · exact h.1
          · exact h.2
        · by_cases h : build n ++ [true] ∈ T
          · simpa [h]
          · obtain ⟨b, hb⟩ := pac.2.2.1 _ ih
            cases b <;> simp_all
    have hp : IsPath T p := by
      intro n
      change initial p n ∈ T
      rw [← bp]
      exact bT n
    refine ⟨⟨p, hp⟩, Subtype.ext (Set.ext fun n => ?_)⟩
    let w := word n.1
    have hsur : sur w := n.2.2
    have idNode : node w hsur = n := Subtype.ext n.2.1
    have step (j : ℕ) (hs : sur (build j)) :
        p j = true ↔ node (build j) hs ∈ c.1 := by simp [p, next, hs]
    change toLex (marker w) < pkey p ↔ n ∈ c.1
    by_cases mismatch : ∃ j, ∃ hj : j < w.length, w[j] ≠ p j
    · let j := Nat.find mismatch
      obtain ⟨hj, hdiff⟩ := Nat.find_spec mismatch
      change j < w.length at hj
      change w[j] ≠ p j at hdiff
      have agree i (hi : i < j) (hwi : i < w.length) : w[i] = p i := by
        by_contra hh
        exact (Nat.find_min' mismatch ⟨hwi, hh⟩).not_gt hi
      have plen : (initial p j).length = j := by simp [initial]
      have pref : build j ++ [w[j]] <+: w := by
        rw [bp]
        apply List.prefix_iff_getElem.mpr
        refine ⟨by simp [plen]; omega, ?_⟩
        intro i hi
        by_cases hij : i < j
        · rw [List.getElem_append_left (by simpa [plen] using hij)]
          rw [initial_get]
          exact (agree i hij (by omega)).symm
        · have hle : i < j + 1 := by simpa [plen] using hi
          have he : i = j := by omega
          subst i
          rw [List.getElem_append_right (by simp [plen])]
          simp [plen]
      have m₁ : build j ++ [w[j]] ∈ T :=
        pac.2.1 _ _ (pref.trans (List.prefix_append _ _)) hsur.1
      have m₂ : build j ++ [p j] ∈ T := bT (j+1)
      have hs : sur (build j) := by
        cases hwj : w[j] <;> cases hpj : p j
        · exact (hdiff (hwj.trans hpj.symm)).elim
        · exact ⟨hwj ▸ m₁, hpj ▸ m₂⟩
        · exact ⟨hpj ▸ m₂, hwj ▸ m₁⟩
        · exact (hdiff (hwj.trans hpj.symm)).elim
      let z := node (build j) hs
      have keyz : key z = toLex (marker (initial p j)) := by
        change toLex (marker (word (node (build j) hs).1)) = _
        rw [node_word (build j) hs, bp]
      have lw i (hi : i < j) : marker w i = bitDigit (p i) := by
        rw [marker, List.getElem?_eq_getElem (by omega : i < w.length),
          agree i hi (by omega)]
        rfl
      have mw : marker w j = bitDigit w[j] := by
        unfold marker
        rw [List.getElem?_eq_getElem hj]
        rfl
      have mz : marker (initial p j) j = 1 := marker_end _ (by simp [plen])
      have sz (i : ℕ) (hi : i < j) : marker w i = marker (initial p j) i :=
        (lw i hi).trans (marker_initial p hi).symm
      cases hwj : w[j] <;> cases hpj : p j
      · exact (hdiff (hwj.trans hpj.symm)).elim
      · have hzn : key n < key z := by
          rw [keyz]
          change toLex (marker w) < toLex (marker (initial p j))
          exact ⟨j, sz, by simp [mw, mz, hwj, bitDigit]⟩
        have hzp : key z < pkey p := by
          rw [keyz, marker_path_split]
          exact hpj
        have hzC : z ∈ c.1 := (step j hs).mp hpj
        exact ⟨fun _ => c.2 (show n ≤ z from hzn.le) hzC, fun _ => hzn.trans hzp⟩
      · have hzn : key z < key n := by
          rw [keyz]
          change toLex (marker (initial p j)) < toLex (marker w)
          exact ⟨j, fun i hi => (sz i hi).symm, by simp [mw, mz, hwj, bitDigit]⟩
        have hpn : pkey p < key n := by
          change toLex (bitDigit ∘ p) < toLex (marker w)
          exact ⟨j, fun i hi => (lw i hi).symm, by simp [mw, hwj, hpj, bitDigit]⟩
        have hzC : z ∉ c.1 := fun h => Bool.false_ne_true (hpj.symm.trans ((step j hs).mpr h))
        exact ⟨fun h => (hpn.not_gt h).elim, fun h => (hzC (c.2 (show z ≤ n from hzn.le) h)).elim⟩
      · exact (hdiff (hwj.trans hpj.symm)).elim
    · have hw : w = initial p w.length := by
        apply List.ext_getElem
        · simp [initial]
        · intro j hj hj'
          rw [initial_get]
          exact not_ne_iff.mp (fun h => mismatch ⟨j, hj, h⟩)
      let j := w.length
      have hz : build j = w := (bp j).trans hw.symm
      have hsz : sur (build j) := hz.symm ▸ hsur
      have hn : node (build j) hsz = n := by
        apply Subtype.ext
        change encode (build j) = n.1
        rw [hz]
        exact n.2.1
      exact ((congrArg (fun l => toLex (marker l) < pkey p) hw).to_iff.trans
        (marker_path_split p j)).trans (hn ▸ step j hsz)
  have cutComp (c : C) : ∃ A : Set ℕ, ComputablePred (fun n => n ∈ A) ∧
      ∀ n : I, n ∈ c.1 ↔ n.1 ∈ A := by
    obtain ⟨p, rfl⟩ := lower_surj c
    let A : Set ℕ := {n | cutLex (marker (word n)) (bitDigit ∘ p.1) ((word n).length + 1)}
    have hp := pac.2.2.2 _ p.2
    have hu : Computable₂ (fun (n i : ℕ) => marker (word n) i) :=
      (marker_computable.comp (word_computable.comp Computable.fst) Computable.snd).to₂
    have hv : Computable₂ (fun (_ : ℕ) i => bitDigit (p.1 i)) :=
      ((Primrec.dom_bool bitDigit).to_comp.comp (hp.comp Computable.snd)).to₂
    refine ⟨A, computable_cutLex hu hv
      (Computable.succ.comp (Computable.list_length.comp word_computable)), fun n => ?_⟩
    exact (cutLex_iff fun i hi => Or.inr ⟨(word n.1).length, by omega, by
      rw [marker_end _ le_rfl]
      change 1 ≠ bitDigit (p.1 (word n.1).length)
      cases p.1 (word n.1).length <;> decide⟩).symm
  refine ⟨I, ord, R, Ic, Rc, fun a b => (R_spec (a.1, b.1)).symm, ?_, ?_⟩
  · intro c hc
    exact cutComp ⟨c, hc⟩
  · refine ⟨Equiv.ofBijective lower ⟨lower_inj, lower_surj⟩, fun p q => ?_⟩
    change LexLess p.1 q.1 ↔ (lower p).1 ⊂ (lower q).1
    refine ⟨lo_strict p q, fun h => ?_⟩
    rcases totalP p q with hp | rfl | hq
    · exact hp
    · exact (lt_irrefl _ h).elim
    · exact (lo_strict _ _ hq).asymm h |>.elim
