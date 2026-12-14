import OMAStatements.S_mo_199444

open OMA.S_mo_199444 Set

lemma approx (f : ℝ × ℝ → ℝ) (l e : ℝ) (he : 0 < e) :
    ∃ x : ℝ, 0 ≤ x ∧ f (x,l) < g f l + e := by
  have hn : ((fun x : ℝ => f (x,l)) '' Ici 0).Nonempty := ⟨_,0,by simp,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hu⟩ := exists_lt_of_csInf_lt hn (show g f l < g f l+e by linarith)
  exact ⟨x,hx,hu⟩

theorem OMA.solution : type_of% @OMA.S_mo_199444.main := by
  rintro ⟨f,hn,_,_,hc,hz,_,hsub⟩
  have h2 : g f 2 < 2*g f 1 := by simpa using hsub 1 (by norm_num) 2 (by norm_num)
  let e := (2*g f 1 - g f 2)/4
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨x,hx,hfx⟩ := approx f 0 e he
  obtain ⟨y,hy,hfy⟩ := approx f 2 e he
  have hbound : BddBelow ((fun t : ℝ => f (t,1)) '' Ici 0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hn _ ⟨ht,by norm_num⟩
  have jensen := hc.2
  have hmid := @jensen (x,0) ⟨hx,by norm_num⟩
    (y,2) ⟨hy,by norm_num⟩
    (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num) (by norm_num)
  change f (1/2*x+1/2*y,1/2*0+1/2*2) ≤ 1/2*f (x,0)+1/2*f (y,2) at hmid
  norm_num only at hmid
  have hl : g f 1 ≤ f (1/2*x+1/2*y,1) :=
    csInf_le hbound ⟨_,show 0 ≤ 1/2*x+1/2*y by positivity,rfl⟩
  rw [hz] at hfx
  dsimp [e] at hfx hfy
  linarith
