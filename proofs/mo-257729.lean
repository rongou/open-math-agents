import OMAStatements.S_mo_257729

noncomputable section

private lemma omega1_cof : (Cardinal.aleph 1).ord.cof = Cardinal.aleph 1 :=
  (Cardinal.isRegular_aleph_one).cof_ord

private lemma iSup_nat_lt_omega1 (f : ℕ → OMA.S_mo_257729.CountableOrd) :
    (⨆ n, (f n).val) < (Cardinal.aleph 1).ord := by
  refine Ordinal.iSup_lt_of_lt_cof ?_ (fun n => (f n).property)
  rw [omega1_cof]
  exact lt_of_le_of_lt (Cardinal.mk_le_aleph0) (Cardinal.aleph0_lt_aleph_one)

private lemma iSup_lt_omega1 {ι : Type 1} [Countable ι] [Nonempty ι]
    (f : ι → OMA.S_mo_257729.CountableOrd) :
    (⨆ i, (f i).val) < (Cardinal.aleph 1).ord := by
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  have heq : (⨆ i, (f i).val) = ⨆ n : ℕ, (f (g n)).val := by
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      obtain ⟨n, rfl⟩ := hg i
      exact le_ciSup Ordinal.bddAbove_of_small n
    · exact ciSup_le fun n => le_ciSup Ordinal.bddAbove_of_small (g n)
  rw [heq]
  exact iSup_nat_lt_omega1 (fun n => f (g n))

private lemma countable_Iio_of_countableOrd (α : OMA.S_mo_257729.CountableOrd) :
    Countable { β : Ordinal.{0} // β < α.val } := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have hlt : α.val.card < Order.succ Cardinal.aleph0 := by
    rw [Cardinal.succ_aleph0]
    exact Cardinal.lt_ord.mp α.property
  have hle : α.val.card ≤ Cardinal.aleph0 := Order.le_of_lt_succ hlt
  change Cardinal.mk ↑(Set.Iio α.val) ≤ Cardinal.aleph0.{1}
  rw [Cardinal.mk_Iio_ordinal]
  simpa [Cardinal.lift_aleph0] using (Cardinal.lift_le.{1, 0}.mpr hle)

private lemma isSuccLimit_of_iSup_strictMono (seq : ℕ → OMA.S_mo_257729.CountableOrd)
    (hmono : StrictMono seq) :
    Order.IsSuccLimit (⨆ n, (seq n).val) := by
  have hlt : ∀ n, (seq n).val < ⨆ k, (seq k).val := fun n =>
    lt_of_lt_of_le (hmono (Nat.lt_succ_self n)) (le_ciSup Ordinal.bddAbove_of_small (n + 1))
  refine ⟨?_, ?_⟩
  · intro hmin
    have h0 := hlt 0
    exact not_lt_of_ge (hmin (le_of_lt h0)) h0
  · intro β hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hβ.1
    exact hβ.2 hn (hlt n)

private lemma exists_strictMono_lub (α : OMA.S_mo_257729.CountableOrd)
    (hlim : Order.IsSuccLimit α.val) :
    ∃ s : ℕ → OMA.S_mo_257729.CountableOrd,
      StrictMono s ∧ IsLUB (Set.range s) α := by
  have : Countable { β : Ordinal.{0} // β < α.val } := countable_Iio_of_countableOrd α
  have hpos : (0 : Ordinal.{0}) < α.val := hlim.bot_lt
  have : Nonempty { β : Ordinal.{0} // β < α.val } := ⟨⟨0, hpos⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat { β : Ordinal.{0} // β < α.val }
  let aux : ℕ → { β : Ordinal.{0} // β < α.val } :=
    Nat.rec (g 0) fun n prev =>
      ⟨max (Order.succ prev.val) (g (n + 1)).val,
        max_lt (hlim.succ_lt prev.property) (g (n + 1)).property⟩
  refine ⟨fun n => ⟨(aux n).val, lt_trans (aux n).property α.property⟩, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    change (aux n).val < (aux (n + 1)).val
    exact lt_of_lt_of_le (Order.lt_succ (aux n).val) (le_max_left _ _)
  · constructor
    · rintro _ ⟨n, rfl⟩
      exact le_of_lt (aux n).property
    · intro u hu
      change α.val ≤ u.val
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := hg ⟨u.val, hlt⟩
      have hle' : (g n).val ≤ (aux n).val := by
        cases n with
        | zero => exact le_rfl
        | succ k => exact le_max_right _ _
      have heq : (g n).val = u.val := congr_arg Subtype.val hn
      have hsucc : (aux n).val < (aux (n + 1)).val :=
        lt_of_lt_of_le (Order.lt_succ (aux n).val) (le_max_left _ _)
      have hle2 : (aux (n + 1)).val ≤ u.val := hu ⟨n + 1, rfl⟩
      exact not_lt_of_ge hle2 (lt_of_le_of_lt (by rw [← heq]; exact hle') hsucc)

private lemma exists_strictMono_subseq_or_const {α : Type*} [LinearOrder α]
    (f : ℕ → α) (hf : Monotone f) :
    (∃ N, ∀ n ≥ N, f n = f N) ∨
    (∃ k : ℕ → ℕ, StrictMono k ∧ StrictMono (f ∘ k) ∧ ∀ n, ∃ m, f n ≤ f (k m)) := by
  by_cases h : ∃ N, ∀ n ≥ N, f n = f N
  · exact Or.inl h
  · right
    push Not at h
    have hstep : ∀ n, ∃ m > n, f n < f m := by
      intro n
      obtain ⟨m, hm, hne⟩ := h n
      have hlt : f n < f m := lt_of_le_of_ne (hf hm) (Ne.symm hne)
      have hmn : n < m := lt_of_le_of_ne hm (fun heq => hne (by rw [heq]))
      exact ⟨m, hmn, hlt⟩
    let k : ℕ → ℕ := Nat.rec 0 fun _ prev => Classical.choose (hstep prev)
    have hk_spec : ∀ n, k n < k (n + 1) ∧ f (k n) < f (k (n + 1)) := fun n =>
      Classical.choose_spec (hstep (k n))
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun n => (hk_spec n).1
    have hfk_mono : StrictMono (f ∘ k) := strictMono_nat_of_lt_succ fun n => (hk_spec n).2
    refine ⟨k, hk_mono, hfk_mono, fun n => ⟨n, hf (hk_mono.id_le n)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_257729.main := by
  intro P _ e he_mono he_cofinal he_cont A S hwin
  let closedAt (α : OMA.S_mo_257729.CountableOrd) : Prop :=
    Order.IsSuccLimit α.val ∧
    ∀ l : List P, (∀ x ∈ l, ∃ β : OMA.S_mo_257729.CountableOrd, β < α ∧ x = e β) →
      ∃ γ : OMA.S_mo_257729.CountableOrd, γ < α ∧ S l ≤ e γ
  let C : Set P := { x | ∃ α : OMA.S_mo_257729.CountableOrd, closedAt α ∧ x = e α }
  refine ⟨C, ?_, ?_, ?_⟩
  · -- C ⊆ A
    rintro x ⟨α, ⟨hlim, hcl⟩, rfl⟩
    obtain ⟨s, hs_mono, hs_lub⟩ := exists_strictMono_lub α hlim
    have hs_lt : ∀ n, s n < α := fun n =>
      lt_of_lt_of_le (hs_mono (Nat.lt_succ_self n)) (hs_lub.1 ⟨n + 1, rfl⟩)
    let nextMove : ∀ n, (Fin n → { β : OMA.S_mo_257729.CountableOrd // β < α }) →
        { β : OMA.S_mo_257729.CountableOrd // β < α } := fun n prev =>
      let l : List P := List.ofFn (fun i : Fin n => e (prev i).val)
      have hl : ∀ z ∈ l, ∃ β : OMA.S_mo_257729.CountableOrd, β < α ∧ z = e β := by
        intro z hz
        rw [List.mem_ofFn] at hz
        obtain ⟨i, rfl⟩ := hz
        exact ⟨(prev i).val, (prev i).property, rfl⟩
      ⟨max (s n) (Classical.choose (hcl l hl)),
        max_lt (hs_lt n) (Classical.choose_spec (hcl l hl)).1⟩
    let playVec : ∀ n, Fin n → { β : OMA.S_mo_257729.CountableOrd // β < α } :=
      Nat.rec Fin.elim0 fun n prev => Fin.snoc prev (nextMove n prev)
    have hplayVec_cast : ∀ n (i : Fin n), playVec (n + 1) i.castSucc = playVec n i := by
      intro n i
      simp [playVec]
    have hplayVec_eq : ∀ n m (h : n ≤ m) (i : Fin n),
        playVec m (Fin.castLE h i) = playVec n i := by
      intro n m h
      induction h with
      | refl => intro i; rfl
      | @step m h ih =>
        intro i
        exact (hplayVec_cast m (Fin.castLE h i)).trans (ih i)
    let play : ℕ → { β : OMA.S_mo_257729.CountableOrd // β < α } :=
      fun n => nextMove n (playVec n)
    have hplay_vec : ∀ n (i : Fin n), playVec n i = play i.val := by
      intro n i
      have h1 : i.val + 1 ≤ n := i.isLt
      have h2 := hplayVec_eq (i.val + 1) n h1 (Fin.last i.val)
      have h3 : Fin.castLE h1 (Fin.last i.val) = i := by ext; rfl
      rw [h3] at h2
      rw [h2]
      simp [playVec, play]
    let y : ℕ → P := fun n => e (play n).val
    have hy_resp : ∀ n, S (List.ofFn (fun i : Fin n => y i)) ≤ y n := by
      intro n
      have hlist : List.ofFn (fun i : Fin n => y i) =
          List.ofFn (fun i : Fin n => e (playVec n i).val) := by
        congr 1
        funext i
        dsimp only [y]
        rw [hplay_vec n i]
      rw [hlist]
      have hl : ∀ z ∈ List.ofFn (fun i : Fin n => e (playVec n i).val),
          ∃ β : OMA.S_mo_257729.CountableOrd, β < α ∧ z = e β := by
        intro z hz
        rw [List.mem_ofFn] at hz
        obtain ⟨i, rfl⟩ := hz
        exact ⟨(playVec n i).val, (playVec n i).property, rfl⟩
      dsimp only [y, play, nextMove]
      exact le_trans (Classical.choose_spec (hcl _ hl)).2 (he_mono.monotone (le_max_right _ _))
    have hy_lub : IsLUB (Set.range y) (e α) := by
      have he_lub : IsLUB (Set.range (fun n => e (s n))) (e α) :=
        he_cont s α hs_mono hs_lub
      constructor
      · rintro _ ⟨n, rfl⟩
        exact le_of_lt (he_mono (play n).property)
      · intro u hu
        apply he_lub.2
        rintro _ ⟨n, rfl⟩
        have hle : e (s n) ≤ y n :=
          he_mono.monotone (le_max_left _ _)
        exact le_trans hle (hu ⟨n, rfl⟩)
    exact hwin y (e α) hy_resp hy_lub
  · -- Unboundedness of C
    intro p
    obtain ⟨α0, hα0⟩ := he_cofinal p
    have hstep : ∀ α : OMA.S_mo_257729.CountableOrd,
        ∃ β : OMA.S_mo_257729.CountableOrd,
          α < β ∧
          ∀ l : List { γ : Ordinal.{0} // γ < α.val },
            S (l.map (fun γ => e ⟨γ.val, lt_trans γ.property α.property⟩)) ≤ e β := by
      intro α
      have : Countable { γ : Ordinal.{0} // γ < α.val } := countable_Iio_of_countableOrd α
      have : Countable (List { γ : Ordinal.{0} // γ < α.val }) := inferInstance
      let f : List { γ : Ordinal.{0} // γ < α.val } → OMA.S_mo_257729.CountableOrd :=
        fun l => Classical.choose (he_cofinal (S (l.map (fun γ => e ⟨γ.val, lt_trans γ.property α.property⟩))))
      have hf : ∀ l, S (l.map (fun γ => e ⟨γ.val, lt_trans γ.property α.property⟩)) ≤ e (f l) :=
        fun l => Classical.choose_spec (he_cofinal _)
      have hsup_lt : (⨆ l, (f l).val) < (Cardinal.aleph 1).ord := iSup_lt_omega1 f
      have hsucc_lt : Order.succ α.val < (Cardinal.aleph 1).ord := by
        rw [Cardinal.lt_ord, Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
        have hlt : α.val.card < Order.succ Cardinal.aleph0 := by
          rw [Cardinal.succ_aleph0]
          exact Cardinal.lt_ord.mp α.property
        have hle : α.val.card ≤ Cardinal.aleph0 := Order.le_of_lt_succ hlt
        calc
          α.val.card + 1 ≤ Cardinal.aleph0 + Cardinal.aleph0 :=
            add_le_add hle (le_of_lt Cardinal.one_lt_aleph0)
          _ = Cardinal.aleph0 := Cardinal.aleph0_add_aleph0
          _ < Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one
      refine ⟨⟨max (Order.succ α.val) (⨆ l, (f l).val), max_lt hsucc_lt hsup_lt⟩, ?_, ?_⟩
      · change α.val < max (Order.succ α.val) (⨆ l, (f l).val)
        exact lt_of_lt_of_le (Order.lt_succ α.val) (le_max_left _ _)
      · intro l
        refine le_trans (hf l) (he_mono.monotone ?_)
        change (f l).val ≤ max (Order.succ α.val) (⨆ l, (f l).val)
        exact le_trans (le_ciSup (Ordinal.bddAbove_of_small (s := Set.range (fun l => (f l).val))) l)
          (le_max_right _ _)
    let seq : ℕ → OMA.S_mo_257729.CountableOrd :=
      Nat.rec α0 fun _ prev => Classical.choose (hstep prev)
    have hseq_spec : ∀ n, seq n < seq (n + 1) ∧
        ∀ l : List { γ : Ordinal.{0} // γ < (seq n).val },
          S (l.map (fun γ => e ⟨γ.val, lt_trans γ.property (seq n).property⟩)) ≤ e (seq (n + 1)) :=
      fun n => Classical.choose_spec (hstep (seq n))
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun n => (hseq_spec n).1
    let lam : OMA.S_mo_257729.CountableOrd := ⟨⨆ n, (seq n).val, iSup_nat_lt_omega1 seq⟩
    have hseq_lt : ∀ n, seq n < lam := fun n =>
      lt_of_lt_of_le (hseq_mono (Nat.lt_succ_self n)) (le_ciSup Ordinal.bddAbove_of_small (n + 1))
    have hlam_lim : Order.IsSuccLimit lam.val := isSuccLimit_of_iSup_strictMono seq hseq_mono
    refine ⟨e lam, ⟨lam, ⟨hlam_lim, ?_⟩, rfl⟩, le_trans hα0 (he_mono.monotone (le_of_lt (hseq_lt 0)))⟩
    intro l hl
    have hex_n : ∃ n, ∀ x ∈ l, ∃ γ : { γ : Ordinal.{0} // γ < (seq n).val },
        x = e ⟨γ.val, lt_trans γ.property (seq n).property⟩ := by
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons a rest ih =>
        obtain ⟨β, hβ, rfl⟩ := hl a (by simp)
        obtain ⟨n1, hn1⟩ := Ordinal.lt_iSup_iff.mp hβ
        obtain ⟨n2, hn2⟩ := ih (fun x hx => hl x (by simp [hx]))
        refine ⟨max n1 n2, fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · refine ⟨⟨β.val, lt_of_lt_of_le hn1 (hseq_mono.monotone (le_max_left n1 n2))⟩, rfl⟩
        · obtain ⟨γ, rfl⟩ := hn2 x hx
          refine ⟨⟨γ.val, lt_of_lt_of_le γ.property (hseq_mono.monotone (le_max_right n1 n2))⟩, rfl⟩
    obtain ⟨n, hn⟩ := hex_n
    let l' : List { γ : Ordinal.{0} // γ < (seq n).val } :=
      l.attach.map (fun ⟨x, hx⟩ => Classical.choose (hn x hx))
    have hl' : l'.map (fun γ => e ⟨γ.val, lt_trans γ.property (seq n).property⟩) = l := by
      dsimp only [l']
      rw [List.map_map]
      have hmap : (List.map ((fun γ : { γ : Ordinal.{0} // γ < (seq n).val } =>
          e ⟨γ.val, lt_trans γ.property (seq n).property⟩) ∘
          fun x : { x // x ∈ l } => Classical.choose (hn x.val x.property)) l.attach) =
          List.map (fun x : { x // x ∈ l } => x.val) l.attach := by
        congr 1
        funext ⟨x, hx⟩
        exact (Classical.choose_spec (hn x hx)).symm
      rw [hmap]
      simp
    refine ⟨seq (n + 1), hseq_lt (n + 1), ?_⟩
    rw [← hl']
    exact (hseq_spec n).2 l'
  · -- Closedness of C
    intro f x hf_mono hf_mem hf_lub
    let α : ℕ → OMA.S_mo_257729.CountableOrd := fun n => Classical.choose (hf_mem n)
    have hα_cl : ∀ n, closedAt (α n) := fun n => (Classical.choose_spec (hf_mem n)).1
    have hα_eq : ∀ n, f n = e (α n) := fun n => (Classical.choose_spec (hf_mem n)).2
    have hα_mono : Monotone α := fun a b hab =>
      he_mono.le_iff_le.mp (by rw [← hα_eq a, ← hα_eq b]; exact hf_mono hab)
    rcases exists_strictMono_subseq_or_const α hα_mono with ⟨N, hN⟩ | ⟨k, hk_mono, hαk_mono, hk_cof⟩
    · have hx_eq : x = f N := by
        apply hf_lub.unique
        constructor
        · rintro _ ⟨n, rfl⟩
          by_cases hn : N ≤ n
          · rw [hα_eq n, hN n hn, ← hα_eq N]
          · exact hf_mono (le_of_not_ge hn)
        · intro u hu
          exact hu ⟨N, rfl⟩
      rw [hx_eq]
      exact hf_mem N
    · let lam : OMA.S_mo_257729.CountableOrd := ⟨⨆ n, (α (k n)).val, iSup_nat_lt_omega1 (α ∘ k)⟩
      have hαk_lt : ∀ n, α (k n) < lam := fun n =>
        lt_of_lt_of_le (hαk_mono (Nat.lt_succ_self n)) (le_ciSup Ordinal.bddAbove_of_small (n + 1))
      have hlam_lub : IsLUB (Set.range (α ∘ k)) lam := by
        constructor
        · rintro _ ⟨n, rfl⟩
          exact le_of_lt (hαk_lt n)
        · intro u hu
          change (⨆ n, (α (k n)).val) ≤ u.val
          exact ciSup_le fun n => hu ⟨n, rfl⟩
      have he_lub : IsLUB (Set.range (fun n => e (α (k n)))) (e lam) :=
        he_cont (α ∘ k) lam hαk_mono hlam_lub
      have hx_eq : x = e lam := by
        apply hf_lub.unique
        constructor
        · rintro _ ⟨n, rfl⟩
          obtain ⟨m, hm⟩ := hk_cof n
          rw [hα_eq n]
          exact le_trans (he_mono.monotone hm) (he_lub.1 ⟨m, rfl⟩)
        · intro u hu
          apply he_lub.2
          rintro _ ⟨m, rfl⟩
          dsimp only
          rw [← hα_eq (k m)]
          exact hu ⟨k m, rfl⟩
      rw [hx_eq]
      refine ⟨lam, ⟨isSuccLimit_of_iSup_strictMono (α ∘ k) hαk_mono, ?_⟩, rfl⟩
      intro l hl
      have hex_n : ∃ n, ∀ z ∈ l, ∃ β : OMA.S_mo_257729.CountableOrd, β < α (k n) ∧ z = e β := by
        induction l with
        | nil => exact ⟨0, by simp⟩
        | cons a rest ih =>
          obtain ⟨β, hβ, rfl⟩ := hl a (by simp)
          obtain ⟨n1, hn1⟩ := Ordinal.lt_iSup_iff.mp hβ
          obtain ⟨n2, hn2⟩ := ih (fun z hz => hl z (by simp [hz]))
          refine ⟨max n1 n2, fun z hz => ?_⟩
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ⟨β, lt_of_lt_of_le hn1 (hαk_mono.monotone (le_max_left n1 n2)), rfl⟩
          · obtain ⟨γ, hγ, rfl⟩ := hn2 z hz
            exact ⟨γ, lt_of_lt_of_le hγ (hαk_mono.monotone (le_max_right n1 n2)), rfl⟩
      obtain ⟨n, hn⟩ := hex_n
      obtain ⟨γ, hγ, hS⟩ := (hα_cl (k n)).2 l hn
      exact ⟨γ, lt_trans hγ (hαk_lt n), hS⟩

end
