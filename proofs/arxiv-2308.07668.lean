import OMAStatements.S_arxiv_2308_07668

open OMA.S_arxiv_2308_07668

private theorem countMono {X : Type} [LinearOrder X] (wf : WellFounded ((· < ·) : X → X → Prop))
    (S : Set X) (f : X → ℝ) (hf : StrictMonoOn f S) : S.Countable := by
  classical
  have h (a : S) : ∃ q : Option ℚ,
      (∀ r : ℚ, q = some r → f a < (r : ℝ)) ∧
      (∀ b ∈ S, (a : X) < b → ∃ r : ℚ, q = some r ∧ (r : ℝ) < f b) := by
    by_cases he : Set.Nonempty {b ∈ S | (a : X) < b}
    · obtain ⟨b, hb, hmin⟩ := wf.has_min _ he
      have hab : f a < f b := hf a.property hb.1 hb.2
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hab
      refine ⟨some r, ?_, ?_⟩
      · intro t ht
        cases ht
        exact hr
      · intro d hd had
        have hbd : b ≤ d := le_of_not_gt (hmin d ⟨hd, had⟩)
        exact ⟨r, rfl, hr'.trans_le (hf.monotoneOn hb.1 hd hbd)⟩
    · refine ⟨none, by simp, ?_⟩
      intro b hb hab
      exact (he ⟨b, hb, hab⟩).elim
  choose q hq hq' using h
  have hinj : Function.Injective q := by
    intro a b eq
    apply Subtype.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hab | hba
    · obtain ⟨r, hr, hr'⟩ := hq' a b b.property hab
      exact (not_lt_of_gt hr') (hq b r (eq.symm.trans hr))
    · obtain ⟨r, hr, hr'⟩ := hq' b a a.property hba
      exact (not_lt_of_gt hr') (hq a r (eq.trans hr))
  exact (Function.Embedding.mk q hinj).countable

private theorem colorsEq {X Y : Type*} {c : Sym2 X → Y} {S : Set X}
    {v : Y} (h : c '' pairs S = {v}) {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : c s(a,b) = v := by
  have hm : c s(a,b) ∈ c '' pairs S := ⟨s(a,b), ⟨a,ha,b,hb,hab,rfl⟩,rfl⟩
  rw [h] at hm
  exact hm

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_07668.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X c hc
    have lo (x y : X) (h : x ≠ y) : 1 ≤ dC c x y := by
      have := (hc s(x,y)).1
      simp only [dC, if_neg h]
      linarith
    have hi (x y : X) : dC c x y ≤ 2 := by
      have := (hc s(x,y)).2
      by_cases h : x = y <;> simp [dC,h] <;> linarith
    have self (x : X) : dC c x x = 0 := by simp [dC]
    have comm (x y : X) : dC c x y = dC c y x := by
      by_cases h : x = y
      · subst y; rfl
      · simp [dC,h,Ne.symm h,Sym2.eq_swap]
    have nonneg (x y : X) : 0 ≤ dC c x y := by
      by_cases h : x = y
      · subst y; simp [self]
      · linarith [lo x y h]
    refine ⟨⟨{ dist := dC c
               dist_self := self
               dist_comm := comm
               dist_triangle := ?_
               eq_of_dist_eq_zero := ?_ }, fun _ _ => rfl⟩, hi⟩
    · intro x y z
      by_cases h : x = y
      · subst y; simp [self]
      by_cases h' : y = z
      · subst z; simp [self]
      linarith [lo x y h, lo y z h',hi x z]
    · intro x y hh
      by_contra hn
      linarith [lo x y hn]
  · intro X hX
    obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans Cardinal.mk_real.symm)
    obtain ⟨ord,wf⟩ := exists_wellFoundedLT X
    letI : LinearOrder X := ord
    let c : Sym2 X → Bool := Sym2.lift ⟨fun a b =>
      if (a < b ∧ e a < e b) ∨ (b < a ∧ e b < e a) then true else false,
      by intro a b; simp only [or_comm]⟩
    refine ⟨c, ?_⟩
    intro S ⟨v,hv⟩
    have hc (a b : X) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
        (if e a < e b then true else false) = v := by
      simpa [c, hab, not_lt_of_gt hab] using
        colorsEq hv ha hb hab.ne
    cases v
    · apply countMono wf.wf S (fun a => -e a)
      intro a ha b hb hab
      have hh := hc a b ha hb hab
      have hn : ¬ e a < e b := by
        intro hlt
        simp [hlt] at hh
      have hne : e a ≠ e b := fun he => hab.ne (e.injective he)
      exact neg_lt_neg (lt_of_le_of_ne (le_of_not_gt hn) hne.symm)
    · apply countMono wf.wf S e
      intro a ha b hb hab
      have hh := hc a b ha hb hab
      by_contra hn
      simp [hn] at hh
  · intro X hX
    let I := Set.Icc (0 : ℝ) 1
    have hI : Cardinal.mk I = Cardinal.continuum := Cardinal.mk_Icc_real zero_lt_one
    have hf : Cardinal.mk (I → Bool) = 2 ^ Cardinal.continuum := by
      simp [Cardinal.mk_arrow, Cardinal.mk_bool, hI]
    obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans hf.symm)
    have hex (a b : X) (h : a ≠ b) : ∃ i : I, e a i ≠ e b i := by
      by_contra hn
      push_neg at hn
      exact h (e.injective (funext hn))
    let d (a b : X) : I :=
      if h : a ≠ b then Classical.choose (hex a b h) else ⟨0, by simp [I]⟩
    have hd (a b : X) (h : a ≠ b) : e a (d a b) ≠ e b (d a b) := by
      simp only [d, dif_pos h]
      exact Classical.choose_spec (hex a b h)
    have hs (a b : X) : d a b = d b a := by
      by_cases h : a = b
      · subst b; rfl
      · simp only [d, dif_pos h, dif_pos (Ne.symm h)]
        congr 1
        funext i
        exact propext ne_comm
    let c : Sym2 X → ℝ := Sym2.lift ⟨fun a b => (d a b : ℝ), by
      intro a b; exact congrArg Subtype.val (hs a b)⟩
    refine ⟨c, Sym2.ind (fun a b => (d a b).property), ?_⟩
    intro S hS ⟨v,hv⟩
    obtain ⟨a,b,z,hab,haz,hbz,rfl⟩ := Set.ncard_eq_three.mp hS
    have h1 := colorsEq hv (a := a) (b := b) (by simp) (by simp) hab
    have h2 := colorsEq hv (a := a) (b := z) (by simp) (by simp) haz
    have h3 := colorsEq hv (a := b) (b := z) (by simp) (by simp) hbz
    have eq2 : d a b = d a z := Subtype.ext (h1.trans h2.symm)
    have eq3 : d a b = d b z := Subtype.ext (h1.trans h3.symm)
    have p := hd a b hab
    have q := hd a z haz
    have r := hd b z hbz
    rw [← eq2] at q
    rw [← eq3] at r
    generalize e a (d a b) = A at p q
    generalize e b (d a b) = B at p r
    generalize e z (d a b) = C at q r
    cases A <;> cases B <;> cases C <;> contradiction
