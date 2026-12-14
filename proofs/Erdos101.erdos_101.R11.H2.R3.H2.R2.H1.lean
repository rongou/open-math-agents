import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3_H2_R2

/-! Dualize a finite complex point configuration after an injective real projection. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2.H1 := by
  classical
  intro W Q hfive hQ
  let bad := (W ×ˢ W).image (fun p => (p.2.re - p.1.re) / (p.1.im - p.2.im))
  obtain ⟨t, ht⟩ := Finset.exists_notMem bad
  let s := fun z : ℂ => z.re + t * z.im
  have hs : Set.InjOn s (W : Set ℂ) := by
    intro a ha b hb he
    change a.re + t * a.im = b.re + t * b.im at he
    by_cases hi : a.im = b.im
    · refine Complex.ext ?_ hi
      rw [hi] at he
      linarith
    · exfalso
      apply ht
      apply Finset.mem_image.mpr
      refine ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr hi)).2
      linarith only [he, mul_sub t a.im b.im]
  let line := fun z : ℂ => (s z, z.im)
  have hl : Set.InjOn line (W : Set ℂ) := fun a ha b hb h => hs ha hb (congrArg Prod.fst h)
  let L := W.image line
  let fiber := fun p : ℝ × ℝ => W.filter fun z => p.2 = s z * p.1 + z.im
  have transfer (p : ℝ × ℝ) :
      (L.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = (fiber p).card := by
    have e : L.filter (fun l => p.2 = l.1 * p.1 + l.2) = (fiber p).image line := by
      ext l
      simp only [L, fiber, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,he⟩
        exact ⟨z,⟨hz,he⟩,rfl⟩
      · rintro ⟨z,⟨hz,he⟩,rfl⟩
        exact ⟨⟨z,hz,rfl⟩,he⟩
    rw [e]
    exact Finset.card_image_of_injOn (hl.mono (Finset.filter_subset _ _))
  have bound (p : ℝ × ℝ) : (fiber p).card ≤ 4 := by
    by_contra! h
    obtain ⟨G,hG,hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (fiber p).card by omega)
    apply hfive G (hG.trans (Finset.filter_subset _ _)) hcard
    intro a ha b hb c hc
    have eqn (z) (hz : z ∈ G) := (Finset.mem_filter.mp (hG hz)).2
    have ea := eqn a ha
    have eb := eqn b hb
    have ec := eqn c hc
    simp only [s] at ea eb ec
    simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]
    linear_combination (c.re - a.re + t * (c.im-a.im)) * (ea-eb) -
      (b.re - a.re + t * (b.im-a.im)) * (ea-ec)
  have realize (F) (hF : F ∈ Q) : ∃ p, fiber p = F := by
    obtain ⟨sub,card,col⟩ := hQ F hF
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
    have hn : s b - s a ≠ 0 := sub_ne_zero.mpr (fun e => hab (hs (sub ha) (sub hb) e.symm))
    let x := (a.im-b.im)/(s b-s a)
    let p := (x,s a*x+a.im)
    refine ⟨p, Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm⟩
    · intro c hc
      apply Finset.mem_filter.mpr
      refine ⟨sub hc, ?_⟩
      change s a*x+a.im = s c*x+c.im
      dsimp only [x]
      field_simp [hn]
      have h := col a ha b hb c hc
      simp [Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
      dsimp only [s]
      linear_combination h
    · simpa only [card] using bound p
  choose point hp using realize
  let v := fun F => if h : F ∈ Q then point F h else (0,0)
  have recover (F) (h : F ∈ Q) : fiber (v F) = F := by simpa [v,h] using hp F h
  refine ⟨L,Q.image v,Finset.card_image_of_injOn hl,Finset.card_image_of_injOn ?_,?_,?_,?_⟩
  · intro F hF G hG e
    exact (recover F hF).symm.trans ((congrArg fiber e).trans (recover G hG))
  · intro l hl' m hm e
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
    exact congrArg line (hs ha hb e)
  · intro x y
    exact (transfer (x,y)).trans_le (bound (x,y))
  · intro p h
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp h
    rw [transfer, recover F hF]
    exact (hQ F hF).2.1
