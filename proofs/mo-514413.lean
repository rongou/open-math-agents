import OMAStatements.S_mo_514413

open OMA.S_mo_514413

private theorem artinEq_invW_left (w : List Lit) : ArtinEq (invW w ++ w) [] := by
  induction w with
  | nil => exact ArtinEq.refl []
  | cons l t ih =>
    have hl : ArtinEq ([l.inv] ++ [l]) [] := by
      cases l with | pos g => exact ArtinEq.cancel_np g | neg g => exact ArtinEq.cancel_pn g
    have hstep : ArtinEq (invW t ++ (([l.inv] ++ [l]) ++ t)) (invW t ++ ([] ++ t)) :=
      ArtinEq.congr_append (ArtinEq.refl _) (ArtinEq.congr_append hl (ArtinEq.refl _))
    exact ArtinEq.trans (by simpa [invW, List.append_assoc] using hstep) ih
private theorem artinEq_invW_right (w : List Lit) : ArtinEq (w ++ invW w) [] := by
  induction w with
  | nil => exact ArtinEq.refl []
  | cons l t ih =>
    have hl : ArtinEq ([l] ++ [l.inv]) [] := by
      cases l with | pos g => exact ArtinEq.cancel_pn g | neg g => exact ArtinEq.cancel_np g
    have hstep : ArtinEq ([l] ++ ((t ++ invW t) ++ [l.inv])) ([l] ++ ([] ++ [l.inv])) :=
      ArtinEq.congr_append (ArtinEq.refl _) (ArtinEq.congr_append ih (ArtinEq.refl _))
    exact ArtinEq.trans (by simpa [invW, List.append_assoc] using hstep) hl
private theorem phiW_cubed (w : List Lit) : phiW (phiW (phiW w)) = w := by
  simp only [phiW, List.map_map]
  have h : (phiLit ∘ phiLit ∘ phiLit) = id := by
    funext l; cases l with | pos g => cases g <;> rfl | neg g => cases g <;> rfl
  simp [h]
private theorem phiW_invW (w : List Lit) : phiW (invW w) = invW (phiW w) := by
  simp only [phiW, invW, List.map_reverse, List.map_map]
  have h : (phiLit ∘ Lit.inv) = (Lit.inv ∘ phiLit) := by funext l; cases l <;> rfl
  rw [h]
private theorem artinEq_phiW {u v : List Lit} (h : ArtinEq u v) : ArtinEq (phiW u) (phiW v) := by
  induction h with
  | refl _ => exact ArtinEq.refl _ | symm _ ih => exact ArtinEq.symm ih
  | trans _ _ ih1 ih2 => exact ArtinEq.trans ih1 ih2
  | congr_append _ _ ih1 ih2 => simpa [phiW, List.map_append] using ArtinEq.congr_append ih1 ih2
  | cancel_pn g => exact ArtinEq.cancel_pn (phiGen g) | cancel_np g => exact ArtinEq.cancel_np (phiGen g)
  | @braid x y hxy => exact ArtinEq.braid (by intro h; apply hxy; cases x <;> cases y <;> simp_all [phiGen])
private theorem expSum_append (u v : List Lit) : expSum (u ++ v) = expSum u + expSum v := by
  induction u with | nil => simp [expSum] | cons l t ih => cases l <;> simp [expSum, ih, Int.add_assoc]
private theorem expSum_invW (w : List Lit) : expSum (invW w) = -expSum w := by
  induction w with
  | nil => rfl
  | cons l t ih => cases l <;> (simp only [invW, List.map_cons, List.reverse_cons, expSum_append, expSum, Lit.inv]; rw [← invW, ih]; omega)
private theorem expSum_phiW (w : List Lit) : expSum (phiW w) = expSum w := by
  induction w with | nil => rfl | cons l t ih => cases l <;> (simp only [phiW, List.map_cons, phiLit, expSum]; rw [← phiW, ih])
private theorem artinEq_expSum {u v : List Lit} (h : ArtinEq u v) : expSum u = expSum v := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 => simp [expSum_append, ih1, ih2]
  | cancel_pn _ => rfl | cancel_np _ => rfl | braid _ => rfl
private theorem s3_assoc (a b c : S3) : S3.mul (S3.mul a b) c = S3.mul a (S3.mul b c) := by cases a <;> cases b <;> cases c <;> rfl
private theorem toS3_append (u v : List Lit) : toS3 (u ++ v) = S3.mul (toS3 u) (toS3 v) := by
  induction u with | nil => simp [toS3, S3.mul] | cons l t ih => cases l <;> simp [toS3, ih, s3_assoc]
private theorem artinEq_toS3 {u v : List Lit} (h : ArtinEq u v) : toS3 u = toS3 v := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr_append _ _ ih1 ih2 => simp [toS3_append, ih1, ih2]
  | cancel_pn g => cases g <;> rfl | cancel_np g => cases g <;> rfl
  | @braid x y hxy => cases x <;> cases y <;> first | exact absurd rfl hxy | rfl
private theorem psiW_append (α u v : List Lit) : psiW α (u ++ v) = psiW α u ++ psiW α v := by
  induction u with | nil => rfl | cons l t ih => cases l <;> simp [psiW, ih, List.append_assoc]
private theorem psiW_phiW (α w : List Lit) : psiW α (phiW w) = phiW (psiW α w) := by
  have hg : ∀ g, psiGen α (phiGen g) = phiW (psiGen α g) := fun g => by cases g <;> simp [psiGen, phiGen, phiW_cubed]
  induction w with
  | nil => rfl
  | cons l t ih =>
    cases l with
    | pos g => rw [phiW, List.map_cons, phiLit, psiW, ← phiW, ih, psiW, hg]; simp only [phiW, List.map_append]
    | neg g => rw [phiW, List.map_cons, phiLit, psiW, ← phiW, ih, psiW, hg, ← phiW_invW]; simp only [phiW, List.map_append]
private theorem artinEq_psiW {α : List Lit} (hα : BraidCond α) {u v : List Lit}
    (h : ArtinEq u v) : ArtinEq (psiW α u) (psiW α v) := by
  induction h with
  | refl _ => exact ArtinEq.refl _ | symm _ ih => exact ArtinEq.symm ih
  | trans _ _ ih1 ih2 => exact ArtinEq.trans ih1 ih2
  | congr_append _ _ ih1 ih2 => simpa [psiW_append] using ArtinEq.congr_append ih1 ih2
  | cancel_pn g => simpa [psiW] using artinEq_invW_right (psiGen α g)
  | cancel_np g => simpa [psiW] using artinEq_invW_left (psiGen α g)
  | @braid x y hxy =>
    have h1 : BraidCond (phiW α) := by simpa [BraidCond, phiW, List.map_append] using artinEq_phiW hα
    have h2 : BraidCond (phiW (phiW α)) := by simpa [BraidCond, phiW, List.map_append] using artinEq_phiW h1
    cases x <;> cases y <;> first
      | exact absurd rfl hxy
      | simpa [psiW, psiGen, BraidCond, phiW_cubed, List.append_assoc] using hα
      | simpa [psiW, psiGen, BraidCond, phiW_cubed, List.append_assoc] using ArtinEq.symm hα
      | simpa [psiW, psiGen, BraidCond, phiW_cubed, List.append_assoc] using h1
      | simpa [psiW, psiGen, BraidCond, phiW_cubed, List.append_assoc] using ArtinEq.symm h1
      | simpa [psiW, psiGen, BraidCond, phiW_cubed, List.append_assoc] using h2
      | simpa [psiW, psiGen, BraidCond, phiW_cubed, List.append_assoc] using ArtinEq.symm h2
private theorem expSum_psiW (α w : List Lit) : expSum (psiW α w) = expSum α * expSum w := by
  have hg : ∀ g, expSum (psiGen α g) = expSum α := fun g => by cases g <;> simp [psiGen, expSum_phiW]
  induction w with
  | nil => simp [psiW, expSum]
  | cons l t ih => cases l with
    | pos g => simp [psiW, expSum, expSum_append, hg, ih, Int.mul_add]
    | neg g => simp [psiW, expSum, expSum_append, expSum_invW, hg, ih, Int.mul_add]
private def s3Inv : S3 → S3 | .r1 => .r2 | .r2 => .r1 | x => x
private def s3Conj : S3 → S3 | .s01 => .s12 | .s12 => .s02 | .s02 => .s01 | x => x
private def s3Odd : S3 → Bool | .s01 | .s12 | .s02 => true | _ => false
private theorem toS3_invW (w : List Lit) : toS3 (invW w) = s3Inv (toS3 w) := by
  have hm : ∀ a b, s3Inv (S3.mul a b) = S3.mul (s3Inv b) (s3Inv a) := fun a b => by cases a <;> cases b <;> rfl
  induction w with
  | nil => rfl
  | cons l t ih =>
    cases l with
    | pos g => simp only [invW, List.map_cons, List.reverse_cons, toS3_append, toS3, Lit.inv]; rw [← invW, ih, hm]; cases g <;> rfl
    | neg g => simp only [invW, List.map_cons, List.reverse_cons, toS3_append, toS3, Lit.inv]; rw [← invW, ih, hm]; cases g <;> rfl
private theorem toS3_phiW (w : List Lit) : toS3 (phiW w) = s3Conj (toS3 w) := by
  have hm : ∀ a b, s3Conj (S3.mul a b) = S3.mul (s3Conj a) (s3Conj b) := fun a b => by cases a <;> cases b <;> rfl
  induction w with
  | nil => rfl
  | cons l t ih =>
    cases l with
    | pos g => simp only [phiW, List.map_cons, phiLit, toS3, hm]; rw [← phiW, ih]; cases g <;> rfl
    | neg g => simp only [phiW, List.map_cons, phiLit, toS3, hm]; rw [← phiW, ih]; cases g <;> rfl
private theorem toS3_isOdd (w : List Lit) : s3Odd (toS3 w) = (expSum w % 2 != 0) := by
  have hm : ∀ g s, s3Odd (S3.mul (toS3Gen g) s) = !s3Odd s := fun g s => by cases g <;> cases s <;> rfl
  induction w with | nil => rfl | cons l t ih =>
    cases l <;> (simp only [toS3, expSum, hm, ih]; refine Bool.eq_iff_iff.mpr ?_; simp; omega)
private def negW (w : List Lit) : List Lit := w.map Lit.inv
private theorem artinEq_negW {u v : List Lit} (h : ArtinEq u v) : ArtinEq (negW u) (negW v) := by
  induction h with
  | refl _ => exact ArtinEq.refl _ | symm _ ih => exact ArtinEq.symm ih
  | trans _ _ ih1 ih2 => exact ArtinEq.trans ih1 ih2
  | congr_append _ _ ih1 ih2 => simpa [negW, List.map_append] using ArtinEq.congr_append ih1 ih2
  | cancel_pn g => exact ArtinEq.cancel_np g | cancel_np g => exact ArtinEq.cancel_pn g
  | @braid x y hxy =>
    have s1 : ArtinEq (invW [.pos x, .pos y, .pos x])
        (invW [.pos x, .pos y, .pos x] ++ ([.pos y, .pos x, .pos y] ++ invW [.pos y, .pos x, .pos y])) := by
      simpa using ArtinEq.congr_append (ArtinEq.refl _) (ArtinEq.symm (artinEq_invW_right [.pos y, .pos x, .pos y]))
    have s2 : ArtinEq ((invW [.pos x, .pos y, .pos x] ++ [.pos y, .pos x, .pos y]) ++ invW [.pos y, .pos x, .pos y])
        ((invW [.pos x, .pos y, .pos x] ++ [.pos x, .pos y, .pos x]) ++ invW [.pos y, .pos x, .pos y]) :=
      ArtinEq.congr_append (ArtinEq.congr_append (ArtinEq.refl _) (ArtinEq.symm (ArtinEq.braid hxy))) (ArtinEq.refl _)
    have s3 : ArtinEq ((invW [.pos x, .pos y, .pos x] ++ [.pos x, .pos y, .pos x]) ++ invW [.pos y, .pos x, .pos y])
        ([] ++ invW [.pos y, .pos x, .pos y]) :=
      ArtinEq.congr_append (artinEq_invW_left [.pos x, .pos y, .pos x]) (ArtinEq.refl _)
    exact ArtinEq.trans s1 (ArtinEq.trans (by simpa [List.append_assoc] using s2) s3)
private theorem psiW_eq_map (α : List Lit) (f : Lit → Lit)
    (hp : ∀ g, psiGen α g = [f (.pos g)]) (hn : ∀ g, invW (psiGen α g) = [f (.neg g)])
    (w : List Lit) : psiW α w = w.map f := by
  induction w with | nil => rfl | cons l t ih => cases l with | pos g => simp [psiW, hp, ih] | neg g => simp [psiW, hn, ih]
private theorem toS3_psiW_hom (α : List Lit) (f : S3 → S3) (hfe : f .e = .e)
    (hf : ∀ a b, f (S3.mul a b) = S3.mul (f a) (f b))
    (hfp : ∀ g, toS3 (psiGen α g) = f (toS3Gen g)) (hfn : ∀ g, toS3 (invW (psiGen α g)) = f (toS3Gen g))
    (w : List Lit) : toS3 (psiW α w) = f (toS3 w) := by
  induction w with
  | nil => simp [psiW, toS3, hfe]
  | cons l t ih => cases l with | pos g => rw [psiW, toS3_append, toS3, hfp, ih, hf] | neg g => rw [psiW, toS3_append, toS3, hfn, ih, hf]

theorem OMA.solution : type_of% @OMA.S_mo_514413.main := by
  refine ⟨fun u v h => ⟨artinEq_expSum h, artinEq_toS3 h, artinEq_phiW h⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    refine ⟨fun u v h => artinEq_psiW hα h, psiW_append α,
      fun w => by rw [psiW_phiW]; exact ArtinEq.refl _, ArtinEq.refl [], ?_, ?_, ?_, ?_⟩
    · intro u v hu hv; rw [InKerPsi, psiW_append]; exact ArtinEq.congr_append hu hv
    · intro w hw
      have h1 := ArtinEq.congr_append (ArtinEq.refl (psiW α (invW w))) (ArtinEq.symm hw)
      have h2 := artinEq_psiW hα (artinEq_invW_left w)
      exact ArtinEq.trans (by simpa using h1) (by simpa [psiW_append, psiW] using h2)
    · intro g w hw
      have h1 := ArtinEq.congr_append (ArtinEq.congr_append (ArtinEq.refl (psiW α g)) hw) (ArtinEq.refl (psiW α (invW g)))
      have h2 := artinEq_psiW hα (artinEq_invW_right g)
      simpa [InKerPsi, psiW_append] using ArtinEq.trans h1 (by simpa [psiW_append, psiW] using h2)
    · intro w; constructor
      · intro h; have h2 := artinEq_phiW (artinEq_phiW h); rw [psiW_phiW, phiW_cubed] at h2; exact h2
      · intro h; rw [InKerPsi, psiW_phiW]; exact artinEq_phiW h
  · intro α _
    refine ⟨expSum_psiW α, fun hne => ⟨fun w hw => ?_, fun ha => ?_⟩⟩
    · have h0 : expSum α * expSum w = 0 := by rw [← expSum_psiW α w]; exact artinEq_expSum hw
      cases Int.mul_eq_zero.mp h0 with | inl h => exact absurd h hne | inr h => exact h
    · have h0 : expSum α * expSum genA = 0 := by rw [← expSum_psiW α genA]; exact artinEq_expSum ha
      exact hne (by simpa [genA, expSum] using h0)
  · intro α _ hodd
    have hs : s3Odd (toS3 α) = true := by rw [toS3_isOdd]; simp [hodd]
    have hmul : ∀ a b, s3Conj (S3.mul a b) = S3.mul (s3Conj a) (s3Conj b) := fun a b => by cases a <;> cases b <;> rfl
    have hker : ∀ w, InKerPsi α w → toS3 w = S3.e := by
      intro w hw; have he : toS3 (psiW α w) = S3.e := artinEq_toS3 hw
      cases hta : toS3 α with
      | e | r1 | r2 => simp [hta, s3Odd] at hs
      | s01 =>
        have hEq := toS3_psiW_hom α id rfl (fun _ _ => rfl)
          (fun g => by cases g <;> simp [psiGen, toS3Gen, toS3_phiW, hta, s3Conj])
          (fun g => by cases g <;> simp [psiGen, toS3Gen, toS3_invW, toS3_phiW, hta, s3Conj, s3Inv]) w
        exact hEq.symm.trans he
      | s12 =>
        have hEq := toS3_psiW_hom α s3Conj rfl hmul
          (fun g => by cases g <;> simp [psiGen, toS3Gen, toS3_phiW, hta, s3Conj])
          (fun g => by cases g <;> simp [psiGen, toS3Gen, toS3_invW, toS3_phiW, hta, s3Conj, s3Inv]) w
        have h0 : s3Conj (toS3 w) = S3.e := hEq.symm.trans he; cases htw : toS3 w <;> simp_all [s3Conj]
      | s02 =>
        have hEq := toS3_psiW_hom α (fun s => s3Conj (s3Conj s)) rfl (fun a b => by simp [hmul])
          (fun g => by cases g <;> simp [psiGen, toS3Gen, toS3_phiW, hta, s3Conj])
          (fun g => by cases g <;> simp [psiGen, toS3Gen, toS3_invW, toS3_phiW, hta, s3Conj, s3Inv]) w
        have h0 : s3Conj (s3Conj (toS3 w)) = S3.e := hEq.symm.trans he; cases htw : toS3 w <;> simp_all [s3Conj]
    exact ⟨hker, fun h => by have := hker _ h; exact S3.noConfusion this⟩
  · intro α _ heven
    have hs : s3Odd (toS3 α) = false := by rw [toS3_isOdd]; simp [heven]
    have hmul_inv : ∀ s, s3Odd s = false → S3.mul s (s3Inv (s3Conj s)) = S3.e := fun s hs => by
      cases s <;> simp_all [s3Odd, s3Conj, s3Inv, S3.mul]
    change toS3 (psiW α [.pos .a, .neg .b]) = S3.e
    simp only [psiW, psiGen, List.append_nil, toS3_append, toS3_invW, toS3_phiW]
    exact hmul_inv (toS3 α) hs
  · refine ⟨ArtinEq.refl [], fun w => ?_⟩
    have hnil : psiW [] w = [] := by
      induction w with | nil => rfl | cons l t ih => cases l with | pos g => cases g <;> exact ih | neg g => cases g <;> exact ih
    rw [InKerPsi, hnil]; exact ArtinEq.refl []
  · have hneg_invol : ∀ w, negW (negW w) = w := fun w => by
      simp only [negW, List.map_map]; have h : Lit.inv ∘ Lit.inv = id := by funext l; cases l <;> rfl
      simp [h]
    have hphi_iff : ∀ w, ArtinEq (phiW w) [] ↔ ArtinEq w [] := fun w =>
      ⟨fun h => by have h2 := artinEq_phiW (artinEq_phiW h); rw [phiW_cubed] at h2; exact h2, fun h => artinEq_phiW h⟩
    have hneg_iff : ∀ w, ArtinEq (negW w) [] ↔ ArtinEq w [] := fun w =>
      ⟨fun h => by have h2 := artinEq_negW h; rw [hneg_invol] at h2; exact h2, fun h => artinEq_negW h⟩
    intro α hmem
    have hcases : α = genA ∨ α = genB ∨ α = genC ∨ α = invW genA ∨ α = invW genB ∨ α = invW genC := by simpa using hmem
    cases hcases with
    | inl h => subst h; refine ⟨ArtinEq.braid (by decide), fun w => ?_⟩
               rw [InKerPsi, psiW_eq_map genA id (fun g => by cases g <;> rfl) (fun g => by cases g <;> rfl), List.map_id]
    | inr h => cases h with
    | inl h => subst h; refine ⟨ArtinEq.braid (by decide), fun w => ?_⟩
               rw [InKerPsi, psiW_eq_map genB phiLit (fun g => by cases g <;> rfl) (fun g => by cases g <;> rfl)]; exact hphi_iff w
    | inr h => cases h with
    | inl h => subst h; refine ⟨ArtinEq.braid (by decide), fun w => ?_⟩
               rw [InKerPsi, psiW_eq_map genC (phiLit ∘ phiLit) (fun g => by cases g <;> rfl) (fun g => by cases g <;> rfl), ← List.map_map]; exact (hphi_iff _).trans (hphi_iff w)
    | inr h => cases h with
    | inl h => subst h; refine ⟨by simpa [BraidCond, invW, genA, phiW, phiLit, phiGen, negW, Lit.inv] using artinEq_negW (ArtinEq.braid (x := .a) (y := .b) (by decide)), fun w => ?_⟩
               rw [InKerPsi, psiW_eq_map (invW genA) Lit.inv (fun g => by cases g <;> rfl) (fun g => by cases g <;> rfl)]; exact hneg_iff w
    | inr h => cases h with
    | inl h => subst h; refine ⟨by simpa [BraidCond, invW, genB, phiW, phiLit, phiGen, negW, Lit.inv] using artinEq_negW (ArtinEq.braid (x := .b) (y := .c) (by decide)), fun w => ?_⟩
               rw [InKerPsi, psiW_eq_map (invW genB) (Lit.inv ∘ phiLit) (fun g => by cases g <;> rfl) (fun g => by cases g <;> rfl), ← List.map_map]; exact (hneg_iff _).trans (hphi_iff w)
    | inr h => subst h; refine ⟨by simpa [BraidCond, invW, genC, phiW, phiLit, phiGen, negW, Lit.inv] using artinEq_negW (ArtinEq.braid (x := .c) (y := .a) (by decide)), fun w => ?_⟩
               rw [InKerPsi, psiW_eq_map (invW genC) (Lit.inv ∘ phiLit ∘ phiLit) (fun g => by cases g <;> rfl) (fun g => by cases g <;> rfl), ← List.map_map, ← List.map_map]; exact (hneg_iff _).trans ((hphi_iff _).trans (hphi_iff w))
