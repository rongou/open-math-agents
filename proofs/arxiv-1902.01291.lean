import OMAStatements.S_arxiv_1902_01291

open OMA.S_arxiv_1902_01291

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01291.main := by
  classical
  intro α _ W hap hrec
  have hp (d : ℕ) (hd : 0 < d) : ∃ k, W k ≠ W (k+d) := by
    by_contra! h
    exact hap ⟨0,d,hd,fun n _ => (h n).symm⟩
  have long (n : ℕ) : ∃ L : ℕ, ∀ d, 0 < d → d ≤ n →
      ∃ k, k+d < L ∧ W k ≠ W (k+d) := by
    induction n with
    | zero => exact ⟨0,by omega⟩
    | succ n ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨k,hk⟩ := hp (n+1) (by omega)
      refine ⟨max L (k+n+2), ?_⟩
      intro d hd hdn
      by_cases h : d ≤ n
      · obtain ⟨x,hx,hx'⟩ := hL d hd h
        exact ⟨x,by omega,hx'⟩
      · have he : d = n+1 := by omega
        subst d
        exact ⟨k,by omega,hk⟩
  obtain ⟨L,hL⟩ := long 40
  let occ (i : ℕ) := ∀ k < L, W (i+k) = W k
  have sep (i r : ℕ) (hi : occ i) (hir : occ (i+r)) (hr : 0 < r)
      (hr' : r ≤ 40) : False := by
    obtain ⟨k,hk,hne⟩ := hL r hr hr'
    have h1 := hi (k+r) hk
    have h2 := hir k (by omega)
    exact hne (by rw [← h2, ← h1]; congr 1 <;> omega)
  obtain ⟨d,hd,hdw⟩ := hrec 0 L (L+1000)
  have od : occ d := by
    intro k hk
    simpa using hdw k hk
  obtain ⟨e,he,hew⟩ := hrec 0 (d+L) (12*d)
  obtain ⟨s,hs,hsw⟩ := hrec 0 (e+d+L) (e+L+1000)
  have ow (t : ℕ) (ht : t = 0 ∨ t = d ∨ t = e ∨ t = e+d) : occ (s+t) := by
    intro k hk
    have h := hsw (t+k) (by rcases ht with h|h|h|h <;> omega)
    have hh : W (s+t+k) = W (t+k) := by simpa [Nat.add_assoc] using h
    rw [hh]
    rcases ht with h|h|h|h
    · simp [h]
    · exact h ▸ od k hk
    · subst t
      simpa using hew k (by omega)
    · subst t
      have h' := hew (d+k) (by omega)
      simpa [Nat.add_assoc, od k hk] using h'
  let D := e/2
  let base := s+L+100-D
  have anchors (a : Fin 5) (ha : a.val < 4) :
      ∃ t, occ t ∧ ∀ c : Fin 11,
        base+a.val*(D+c.val) ≤ t ∧
        t+L ≤ base+a.val*(D+c.val)+(D+c.val) := by
    fin_cases a
    · refine ⟨s+0,ow 0 (Or.inl rfl),?_⟩
      intro c
      have hc := c.isLt
      simp only [Fin.val_zero, zero_mul, add_zero]
      dsimp [base,D]
      omega
    · refine ⟨s+d,ow d (Or.inr (Or.inl rfl)),?_⟩
      intro c
      have hc := c.isLt
      simp only [Fin.val_one, one_mul]
      dsimp [base,D]
      omega
    · refine ⟨s+e,ow e (Or.inr (Or.inr (Or.inl rfl))),?_⟩
      intro c
      have hc := c.isLt
      change base+2*(D+c.val) ≤ s+e ∧ s+e+L ≤ base+2*(D+c.val)+(D+c.val)
      dsimp [base,D]
      omega
    · refine ⟨s+(e+d),ow (e+d) (Or.inr (Or.inr (Or.inr rfl))),?_⟩
      intro c
      have hc := c.isLt
      change base+3*(D+c.val) ≤ s+(e+d) ∧ s+(e+d)+L ≤ base+3*(D+c.val)+(D+c.val)
      dsimp [base,D]
      omega
    · change 4 < 4 at ha
      omega
  let B (c : Fin 11) (a : Fin 5) (x : Fin (D+c.val)) :=
    W (base+a.val*(D+c.val)+x.val)
  have unique (a b : Fin 5) (hab : a < b) (c c' : Fin 11) (hcc : c < c')
      (h : B c a = B c b) (h' : B c' a = B c' b) : False := by
    have ha : a.val < 4 := by have := b.isLt; omega
    obtain ⟨t,ht,htc⟩ := anchors a ha
    let r := b.val-a.val
    have hr : 0 < r := by dsimp [r]; omega
    have hr4 : r ≤ 4 := by dsimp [r]; have := b.isLt; omega
    have hrab : a.val+r = b.val := by dsimp [r]; omega
    have transfer (z : Fin 11) (hz : B z a = B z b) : occ (t+r*(D+z.val)) := by
      intro k hk
      obtain ⟨hl,hu⟩ := htc z
      let x := t-(base+a.val*(D+z.val))+k
      have hx : x < D+z.val := by dsimp [x]; omega
      have hval := congrFun hz ⟨x,hx⟩
      change W (base+a.val*(D+z.val)+x) = W (base+b.val*(D+z.val)+x) at hval
      have hm : a.val*(D+z.val)+r*(D+z.val) = b.val*(D+z.val) := by
        rw [← Nat.add_mul, hrab]
      have hleft : base+a.val*(D+z.val)+x = t+k := by dsimp [x]; omega
      have hright : base+b.val*(D+z.val)+x = t+r*(D+z.val)+k := by dsimp [x]; omega
      rw [hleft,hright] at hval
      exact hval.symm.trans (ht k hk)
    have o1 := transfer c h
    have o2 := transfer c' h'
    let delta := r*(c'.val-c.val)
    have hdelta : 0 < delta := Nat.mul_pos hr (by omega)
    have hdelta40 : delta ≤ 40 :=
      Nat.mul_le_mul hr4 (show c'.val-c.val ≤ 10 from by have := c'.isLt; omega)
    have hsum : t+r*(D+c.val)+delta = t+r*(D+c'.val) := by
      dsimp [delta]
      rw [Nat.add_assoc, ← Nat.mul_add]
      congr 2
      omega
    exact sep _ delta o1 (hsum ▸ o2) hdelta hdelta40
  by_contra hn
  have bad (c : Fin 11) : ∃ a b : Fin 5, a < b ∧ B c a = B c b := by
    have h : ¬ Function.Injective (B c) := fun hi => hn ⟨base,D+c.val,hi⟩
    obtain ⟨a,b,heq,hne⟩ := Function.not_injective_iff.mp h
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨a,b,hlt,heq⟩
    · exact ⟨b,a,hlt,heq.symm⟩
  choose a b hab heq using bad
  let f (c : Fin 11) : {p : Fin 5 × Fin 5 // p.1 < p.2} :=
    ⟨(a c,b c),hab c⟩
  have hf : Function.Injective f := by
    intro c c' hh
    have h1 : a c = a c' := congrArg (fun p => p.val.1) hh
    have h2 : b c = b c' := congrArg (fun p => p.val.2) hh
    have he' := heq c'
    rw [← h1,← h2] at he'
    rcases lt_trichotomy c c' with hlt|he|hlt
    · exact (unique _ _ (hab c) _ _ hlt (heq c) he').elim
    · exact he
    · exact (unique _ _ (hab c) _ _ hlt he' (heq c)).elim
  have hh := Fintype.card_le_of_injective f hf
  have hc : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide
  rw [Fintype.card_fin,hc] at hh
  omega
