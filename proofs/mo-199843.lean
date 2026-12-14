import OMAStatements.S_mo_199843

private abbrev FPFInv (n : ℕ) :=
  {f : Equiv.Perm (Fin (2 * n)) // Function.Involutive f ∧ ∀ x, f x ≠ x}

private def embed (n : ℕ) (j : Fin (2 * n + 1)) (k : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  if h : k.val < j.val then
    ⟨k.val, by omega⟩
  else
    ⟨k.val + 1, by omega⟩

private def unembed (n : ℕ) (j : Fin (2 * n + 1)) (x : Fin (2 * (n + 1)))
    (hx1 : x.val ≠ 2 * n + 1) (hx2 : x.val ≠ j.val) : Fin (2 * n) :=
  if h : x.val < j.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by omega⟩

private lemma embed_ne_last (n : ℕ) (j : Fin (2 * n + 1)) (k : Fin (2 * n)) :
    (embed n j k).val ≠ 2 * n + 1 := by
  unfold embed
  split_ifs <;> dsimp <;> omega

private lemma embed_ne_j (n : ℕ) (j : Fin (2 * n + 1)) (k : Fin (2 * n)) :
    (embed n j k).val ≠ j.val := by
  unfold embed
  split_ifs <;> dsimp <;> omega

private lemma unembed_embed (n : ℕ) (j : Fin (2 * n + 1)) (k : Fin (2 * n)) :
    unembed n j (embed n j k) (embed_ne_last n j k) (embed_ne_j n j k) = k := by
  ext
  by_cases h : k.val < j.val
  · simp [embed, unembed, h]
  · have h2 : ¬ k.val + 1 < j.val := by omega
    simp [embed, unembed, h, h2]

private lemma embed_unembed (n : ℕ) (j : Fin (2 * n + 1)) (x : Fin (2 * (n + 1)))
    (hx1 : x.val ≠ 2 * n + 1) (hx2 : x.val ≠ j.val) :
    embed n j (unembed n j x hx1 hx2) = x := by
  ext
  unfold embed unembed
  split_ifs <;> simp_all <;> omega

private def lastFin (n : ℕ) : Fin (2 * (n + 1)) :=
  ⟨2 * n + 1, by omega⟩

private def jFin (n : ℕ) (j : Fin (2 * n + 1)) : Fin (2 * (n + 1)) :=
  ⟨j.val, by omega⟩

private def toPair (n : ℕ) (f : FPFInv (n + 1)) : Fin (2 * n + 1) × FPFInv n :=
  let fl := f.1 (lastFin n)
  have hfl : fl.val ≠ 2 * n + 1 := by
    intro h
    apply f.2.2 (lastFin n)
    exact Fin.ext h
  let j : Fin (2 * n + 1) := ⟨fl.val, by omega⟩
  have hfj : f.1 (jFin n j) = lastFin n := by
    have h1 : jFin n j = fl := Fin.ext rfl
    rw [h1]
    exact f.2.1 (lastFin n)
  have hstep : ∀ k : Fin (2 * n),
      (f.1 (embed n j k)).val ≠ 2 * n + 1 ∧ (f.1 (embed n j k)).val ≠ j.val := by
    intro k
    constructor
    · intro h
      have h1 : f.1 (embed n j k) = lastFin n := Fin.ext h
      have h2 := congrArg f.1 h1
      rw [f.2.1] at h2
      have h3 : (embed n j k).val = j.val := congrArg Fin.val h2
      exact embed_ne_j n j k h3
    · intro h
      have h1 : f.1 (embed n j k) = jFin n j := Fin.ext h
      have h2 := congrArg f.1 h1
      rw [f.2.1, hfj] at h2
      have h3 : (embed n j k).val = 2 * n + 1 := congrArg Fin.val h2
      exact embed_ne_last n j k h3
  let gfun : Fin (2 * n) → Fin (2 * n) := fun k =>
    unembed n j (f.1 (embed n j k)) (hstep k).1 (hstep k).2
  have hg_inv : Function.Involutive gfun := by
    intro k
    dsimp [gfun]
    simp only [embed_unembed]
    have h1 : f.1 (f.1 (embed n j k)) = embed n j k := f.2.1 (embed n j k)
    simp only [h1, unembed_embed]
  have hg_fpf : ∀ k, gfun k ≠ k := by
    intro k h
    have h1 := congrArg (embed n j) h
    dsimp [gfun] at h1
    rw [embed_unembed] at h1
    exact f.2.2 (embed n j k) h1
  (j, ⟨⟨gfun, gfun, hg_inv, hg_inv⟩, hg_inv, hg_fpf⟩)

private def fromPair (n : ℕ) (p : Fin (2 * n + 1) × FPFInv n) : FPFInv (n + 1) :=
  let j := p.1
  let g := p.2
  let ffun : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) := fun x =>
    if hx1 : x.val = 2 * n + 1 then
      jFin n j
    else if hx2 : x.val = j.val then
      lastFin n
    else
      embed n j (g.1 (unembed n j x hx1 hx2))
  have hf_inv : Function.Involutive ffun := by
    intro x
    dsimp [ffun]
    by_cases hx1 : x.val = 2 * n + 1
    · rw [dif_pos hx1]
      have hj1 : (jFin n j).val ≠ 2 * n + 1 := by dsimp [jFin]; omega
      have hj2 : (jFin n j).val = j.val := rfl
      rw [dif_neg hj1, dif_pos hj2]
      exact Fin.ext hx1.symm
    · rw [dif_neg hx1]
      by_cases hx2 : x.val = j.val
      · rw [dif_pos hx2]
        have hl1 : (lastFin n).val = 2 * n + 1 := rfl
        rw [dif_pos hl1]
        exact Fin.ext hx2.symm
      · rw [dif_neg hx2]
        have he1 := embed_ne_last n j (g.1 (unembed n j x hx1 hx2))
        have he2 := embed_ne_j n j (g.1 (unembed n j x hx1 hx2))
        rw [dif_neg he1, dif_neg he2, unembed_embed, g.2.1, embed_unembed]
  have hf_fpf : ∀ x, ffun x ≠ x := by
    intro x h
    dsimp [ffun] at h
    by_cases hx1 : x.val = 2 * n + 1
    · rw [dif_pos hx1] at h
      have := congrArg Fin.val h
      dsimp [jFin] at this
      omega
    · rw [dif_neg hx1] at h
      by_cases hx2 : x.val = j.val
      · rw [dif_pos hx2] at h
        have := congrArg Fin.val h
        dsimp [lastFin] at this
        omega
      · rw [dif_neg hx2] at h
        have h2 : unembed n j (embed n j (g.1 (unembed n j x hx1 hx2)))
            (embed_ne_last n j _) (embed_ne_j n j _) = unembed n j x hx1 hx2 := by
          congr 1
        rw [unembed_embed] at h2
        exact g.2.2 _ h2
  ⟨⟨ffun, ffun, hf_inv, hf_inv⟩, hf_inv, hf_fpf⟩

private def fpfEquiv (n : ℕ) : FPFInv (n + 1) ≃ Fin (2 * n + 1) × FPFInv n where
  toFun := toPair n
  invFun := fromPair n
  left_inv f := by
    apply Subtype.ext
    ext x
    dsimp [fromPair, toPair]
    by_cases hx1 : x.val = 2 * n + 1
    · rw [dif_pos hx1]
      have hx : x = lastFin n := Fin.ext hx1
      rw [hx]
      rfl
    · rw [dif_neg hx1]
      by_cases hx2 : x.val = (f.1 (lastFin n)).val
      · rw [dif_pos hx2]
        have hx : x = f.1 (lastFin n) := Fin.ext hx2
        rw [hx, f.2.1]
      · rw [dif_neg hx2]
        rw [embed_unembed, embed_unembed]
  right_inv p := by
    rcases p with ⟨j, g⟩
    apply Prod.ext
    · ext
      simp [toPair, fromPair, lastFin, jFin]
    · apply Subtype.ext
      ext k
      simp [toPair, fromPair, lastFin, jFin, embed_ne_last, embed_ne_j, unembed_embed]

theorem OMA.solution : type_of% @OMA.S_mo_199843.main := by
  intro n
  induction n with
  | zero =>
    rw [Finset.prod_range_zero]
    have h1 : Unique (FPFInv 0) :=
      { default := ⟨1, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
        uniq := fun f => by
          apply Subtype.ext
          ext x
          exact Fin.elim0 x }
    exact Nat.card_unique
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.card_congr (fpfEquiv n), Nat.card_prod, Nat.card_fin, ih,
      mul_comm]
