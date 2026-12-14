import OMAStatements.S_arxiv_2007_12527

-- Credit: @AgenticEdge-CA
open OMA.S_arxiv_2007_12527

namespace LexCompletion

variable {n : ℕ} {L : Set (Fin n → SignType)}

def signs (s : Finset (Fin n)) (i : Fin n) : SignType :=
  if i ∈ s then 1 else -1

def Supports (L : Set (Fin n → SignType)) (J s : Finset (Fin n)) : Prop :=
  ∃ W ∈ L, (∃ i ∈ J, W i ≠ 0) ∧ ∀ i ∈ J, W i ≠ 0 → W i = signs s i

-- Permit an unsupported trace only if its first sign is positive
-- and there is a covector vanishing on the entire trace domain.
def Allowed (L : Set (Fin n → SignType)) (s : Finset (Fin n)) : Prop :=
  ∀ J : Finset (Fin n), ∀ m ∈ J, (∀ j ∈ J, m ≤ j) →
    Supports L J s ∨ (m ∈ s ∧ ∃ X ∈ L, ∀ j ∈ J, X j = 0)

open Classical
noncomputable def family (L : Set (Fin n → SignType)) :=
  Finset.univ.filter (Allowed L)

theorem trace {A : Finset (Finset (Fin n))} {J : Finset (Fin n)}
    (h : A.Shatters J) (s : Finset (Fin n)) :
    ∃ t ∈ A, ∀ i ∈ J, i ∈ t ↔ i ∈ s := by
  obtain ⟨t, ht, he⟩ := h (show J ∩ s ⊆ J from fun _ hi => (Finset.mem_inter.mp hi).1)
  refine ⟨t, ht, ?_⟩
  intro i hi
  have eq : i ∈ J ∩ t ↔ i ∈ J ∩ s := by rw [he]
  simpa [hi] using eq

theorem supported (hL : IsCOM L) {J : Finset (Fin n)}
    (h : (family L).Shatters J) (hne : J.Nonempty) (s : Finset (Fin n)) :
    Supports L J s := by
  let m := J.min' hne
  have hm : m ∈ J := J.min'_mem hne
  have least : ∀ j ∈ J, m ≤ j := fun j hj => J.min'_le j hj
  obtain ⟨t, ht, he⟩ := trace h s
  rcases (Finset.mem_filter.mp ht).2 J m hm least with ⟨W, hw, hn, ha⟩ | ⟨hp, X, hx, hz⟩
  · exact ⟨W, hw, hn, fun i hi hwi => (ha i hi hwi).trans (by simp [signs, he i hi])⟩
  · obtain ⟨u, hu, hu'⟩ := trace h (J \ s)
    have opp : ∀ i ∈ J, i ∈ u ↔ i ∉ s := by
      intro i hi
      simp [hu' i hi, hi]
    rcases (Finset.mem_filter.mp hu).2 J m hm least with ⟨W, hw, hn, ha⟩ | ⟨hp', _⟩
    · refine ⟨comp X (-W), hL.2.1 X hx W hw, ?_, ?_⟩
      · obtain ⟨i, hi, hwi⟩ := hn
        refine ⟨i, hi, ?_⟩
        change (if X i ≠ 0 then X i else -(W i)) ≠ 0
        rw [if_neg (by simp [hz i hi])]
        intro heq
        exact hwi ((show ∀ a : SignType, -a = 0 → a = 0 by decide) _ heq)
      · intro i hi hwi
        change (if X i ≠ 0 then X i else -(W i)) ≠ 0 at hwi
        change (if X i ≠ 0 then X i else -(W i)) = _
        rw [if_neg (by simp [hz i hi])] at hwi ⊢
        have nz : W i ≠ 0 := by
          intro heq
          rw [heq] at hwi
          exact hwi rfl
        rw [ha i hi nz]
        by_cases his : i ∈ s <;> simp [signs, opp i hi, his]
    · exact False.elim ((opp m hm).mp hp' ((he m hm).mp hp))

theorem compose_mem (hL : IsCOM L) {X Y : Fin n → SignType} (hx : X ∈ L) (hy : Y ∈ L) :
    comp X Y ∈ L := by
  have eq : comp X (-(comp X (-Y))) = comp X Y := by
    funext i
    by_cases hi : X i = 0
    · change (if X i ≠ 0 then X i else -(comp X (-Y) i)) = _
      have inv : ∀ a : SignType, - -a = a := by decide
      simp [comp, hi, inv]
    · simp [comp, hi]
  rw [← eq]
  exact hL.2.1 _ hx _ (hL.2.1 _ hx _ hy)

theorem signs_ne (s : Finset (Fin n)) (i : Fin n) : signs s i ≠ 0 := by
  unfold signs
  split <;> decide

theorem fill (hL : IsCOM L) (ht : (topes L).Nonempty) {J : Finset (Fin n)}
    (h : (family L).Shatters J) (s : Finset (Fin n)) :
    ∃ V ∈ L, (∀ i, V i ≠ 0) ∧ ∀ i ∈ J, V i = signs s i := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hn : J.Nonempty
    · obtain ⟨W, hw, ⟨j, hj, hwj⟩, ha⟩ := supported hL h hn s
      obtain ⟨V, hv, nz, hv'⟩ := ih (J.erase j) (Finset.erase_ssubset hj)
        (Finset.Shatters.mono_right (Finset.erase_subset j J) h)
      refine ⟨comp W V, compose_mem hL hw hv, ?_, ?_⟩
      · intro i
        unfold comp
        split
        · assumption
        · exact nz i
      · intro i hi
        unfold comp
        split
        · exact ha i hi (by assumption)
        · apply hv' i
          exact Finset.mem_erase.mpr ⟨by grind, hi⟩
    · obtain ⟨t, htm⟩ := ht
      exact ⟨signs t, (Finset.mem_filter.mp htm).2, signs_ne t,
        fun i hi => False.elim (hn ⟨i, hi⟩)⟩

theorem reflects (hL : IsCOM L) (ht : (topes L).Nonempty) {J : Finset (Fin n)}
    (h : (family L).Shatters J) : (topes L).Shatters J := by
  intro s hs
  obtain ⟨V, hv, nz, hv'⟩ := fill hL ht h s
  let t := Finset.univ.filter (fun i => V i = 1)
  have eq : signs t = V := by
    funext i
    have aux : ∀ a : SignType, a ≠ 0 → (if a = 1 then (1 : SignType) else -1) = a := by decide
    simpa [signs, t] using aux (V i) (nz i)
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · change signs t ∈ L
    rwa [eq]
  · ext i
    by_cases hi : i ∈ J
    · by_cases his : i ∈ s <;> simp [t, hi, hv' i hi, signs, his]
    · have his : i ∉ s := fun hm => hi (hs hm)
      simp [hi, his]

-- Eliminate any prescribed subset of a shattered set, keeping all
-- the other prescribed signs. In particular this supplies unit directions.
theorem prescribe (hL : IsCOM L) {I : Finset (Fin n)} (h : (topes L).Shatters I)
    (K s : Finset (Fin n)) (hk : K ⊆ I) :
    ∃ X ∈ L, ∀ j ∈ I, X j = if j ∈ K then 0 else signs s j := by
  induction K using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨t, ht, he⟩ := trace h s
    refine ⟨signs t, (Finset.mem_filter.mp ht).2, ?_⟩
    intro j hj
    simp [signs, he j hj]
  | @insert e K he ih =>
    have hei := hk (Finset.mem_insert.mpr (Or.inl rfl))
    have hk' : K ⊆ I := fun _ hj => hk (Finset.mem_insert.mpr (Or.inr hj))
    obtain ⟨X, hx, ex⟩ := ih (insert e s) hk'
    obtain ⟨Y, hy, ey⟩ := ih (s.erase e) hk'
    have sep : OMA.S_arxiv_2007_12527.Sep X Y e := by
      simp [OMA.S_arxiv_2007_12527.Sep, ex e hei, ey e hei, he, signs]
    obtain ⟨Z, hz, ez, agree⟩ := hL.2.2 X hx Y hy e sep
    refine ⟨Z, hz, ?_⟩
    intro j hj
    by_cases hje : j = e
    · subst j
      simp [ez]
    · have eq : Y j = X j := by rw [ey j hj, ex j hj]; simp [signs, hje]
      have ns : ¬ OMA.S_arxiv_2007_12527.Sep X Y j := by
        rintro ⟨hne, hneg⟩
        exact hne (SignType.neg_eq_self_iff.mp (hneg.symm.trans eq))
      rw [agree j ns]
      simp [comp, eq, ex j hj, signs, hje]

-- At j, take the earliest nonzero direction before j, defaulting to positive.
def active (I : Finset (Fin n)) (W : Fin n → Fin n → SignType) (j : Fin n) :=
  I.filter (fun i => i < j ∧ W i j ≠ 0)

def chooseSign (I : Finset (Fin n)) (W : Fin n → Fin n → SignType) (j : Fin n) : SignType :=
  if h : (active I W j).Nonempty then W ((active I W j).min' h) j else 1

theorem choose_first {I : Finset (Fin n)} {W : Fin n → Fin n → SignType} {i j : Fin n}
    (hi : i ∈ I) (hij : i < j) (hne : W i j ≠ 0)
    (first : ∀ k ∈ I, W k j ≠ 0 → i ≤ k) :
    chooseSign I W j = W i j := by
  have ha : i ∈ active I W j := Finset.mem_filter.mpr ⟨hi, hij, hne⟩
  have hn : (active I W j).Nonempty := ⟨i, ha⟩
  obtain ⟨hk, _, hw⟩ := Finset.mem_filter.mp ((active I W j).min'_mem hn)
  have he : (active I W j).min' hn = i :=
    le_antisymm ((active I W j).min'_le i ha) (first _ hk hw)
  simp [chooseSign, hn, he]

theorem cubes (hL : IsCOM L) {I : Finset (Fin n)} (h : (topes L).Shatters I) :
    StronglyShatters (family L) I := by
  obtain ⟨X, hx, ex⟩ := prescribe hL h I ∅ (fun _ hi => hi)
  have zero : ∀ j ∈ I, X j = 0 := fun j hj => by simpa [hj] using ex j hj
  have dirs : ∀ i : Fin n, ∃ V ∈ L, ∀ j ∈ I, V j = if j = i then -1 else 0 := by
    intro i
    obtain ⟨V, hv, ev⟩ := prescribe hL h (I.erase i) ∅ (Finset.erase_subset i I)
    refine ⟨V, hv, ?_⟩
    intro j hj
    rw [ev j hj]
    by_cases hji : j = i <;> simp [hj, hji, signs]
  choose W hw ew using dirs
  let b := fun j => if X j ≠ 0 then X j else chooseSign I W j
  let Y := Finset.univ.filter (fun j => j ∉ I ∧ b j = 1)
  refine ⟨Y, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro j hj hy
    exact (Finset.mem_filter.mp hy).2.1 hj
  intro Z hz
  have background (j : Fin n) (hj : j ∉ I) (hn : b j ≠ 0) :
      signs (Z ∪ Y) j = b j := by
    have nj : j ∉ Z := fun he => hj (hz he)
    have aux : ∀ a : SignType, a ≠ 0 → (if a = 1 then (1 : SignType) else -1) = a := by decide
    simpa [signs, Y, nj, hj] using aux (b j) hn
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro J m hm least
  by_cases hxj : ∃ j ∈ J, X j ≠ 0
  · refine Or.inl ⟨X, hx, hxj, ?_⟩
    intro j _ hn
    have bj : b j = X j := if_pos hn
    exact (bj.symm.trans (background j (fun hi => hn (zero j hi)) (by rwa [bj])).symm)
  have van : ∀ j ∈ J, X j = 0 := by
    intro j hj
    by_contra hn
    exact hxj ⟨j, hj, hn⟩
  by_cases hp : m ∈ Z ∪ Y
  · exact Or.inr ⟨hp, X, hx, van⟩
  -- The least coordinate is negative. Some direction must act by then.
  let D := I.filter (fun i => ∃ j ∈ J, W i j ≠ 0)
  have early : ∃ k ∈ D, k ≤ m := by
    by_cases hmi : m ∈ I
    · exact ⟨m, Finset.mem_filter.mpr ⟨hmi, m, hm, by simp [ew m m hmi]⟩, le_rfl⟩
    by_cases ha : (active I W m).Nonempty
    · obtain ⟨k, hk⟩ := ha
      obtain ⟨hki, hkm, hn⟩ := Finset.mem_filter.mp hk
      exact ⟨k, Finset.mem_filter.mpr ⟨hki, m, hm, hn⟩, hkm.le⟩
    · have bm : b m = 1 := by simp [b, van m hm, chooseSign, ha]
      exact False.elim (hp (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi, bm⟩))))
  obtain ⟨k, hk, hkm⟩ := early
  have hd : D.Nonempty := ⟨k, hk⟩
  let i := D.min' hd
  have him : i ≤ m := (D.min'_le k hk).trans hkm
  have hid : i ∈ D := D.min'_mem hd
  obtain ⟨hi, hit⟩ := Finset.mem_filter.mp hid
  refine Or.inl ⟨W i, hw i, hit, ?_⟩
  intro j hj hn
  by_cases hji : j = i
  · subst j
    have he : i = m := le_antisymm him (least i hj)
    rw [ew i i hi, if_pos rfl]
    simp [signs, he, hp]
  · have hni : j ∉ I := by
      intro hj'
      exact hn (by rw [ew i j hj', if_neg hji])
    have hij := lt_of_le_of_ne (him.trans (least j hj)) (Ne.symm hji)
    have first : ∀ r ∈ I, W r j ≠ 0 → i ≤ r := by
      intro r hr hnr
      exact D.min'_le r (Finset.mem_filter.mpr ⟨hr, j, hj, hnr⟩)
    have bj : b j = W i j := by
      simp [b, van j hj, choose_first hi hij hn first]
    exact bj.symm.trans (background j hni (by rwa [bj])).symm

theorem contained (L : Set (Fin n → SignType)) : topes L ⊆ family L := by
  intro s hs
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro J m hm _
  exact Or.inl ⟨signs s, (Finset.mem_filter.mp hs).2, ⟨m, hm, signs_ne _ _⟩, fun _ _ _ => rfl⟩

end LexCompletion

open LexCompletion

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_12527.main := by
  intro n L hL
  by_cases ht : (topes L).Nonempty
  · refine ⟨family L, fun J h => cubes hL (reflects hL ht h), contained L, ?_⟩
    apply Finset.sup_le
    intro J hj
    exact (reflects hL ht (Finset.mem_shatterer.mp hj)).card_le_vcDim
  · refine ⟨topes L, ?_, fun _ h => h, le_rfl⟩
    intro J hj
    obtain ⟨t, ht', _⟩ := trace hj ∅
    exact False.elim (ht ⟨t, ht'⟩)
