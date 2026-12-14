import OMAStatements.S_mo_432075

namespace OMA.S_mo_432075

-- ============================================================================
-- 1. Basic Combinatorial, Path, and Homotopy Groupoid Lemmas
-- ============================================================================

private lemma edge_length {m : Nat} {w₁ w₂ : List (Fin m)} (e : BraidEdge m w₁ w₂) :
    w₁.length = w₂.length := by
  induction e with
  | headComm _ _ _ _ => rfl
  | headBraid _ _ _ _ => rfl
  | cons _ _ ih => simp [ih]

private lemma path_length {m : Nat} {w₁ w₂ : List (Fin m)} (p : BraidPath m w₁ w₂) :
    w₁.length = w₂.length := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (edge_length e).trans ih

private lemma fin_trichotomy {m : Nat} (i j : Fin m) :
    i = j ∨ Adj i j ∨ NonAdj i j := by
  rcases Decidable.em (i.val = j.val) with h1 | h1
  · exact Or.inl (Fin.ext h1)
  · rcases Decidable.em (i.val + 1 = j.val ∨ j.val + 1 = i.val) with h2 | h2
    · exact Or.inr (Or.inl h2)
    · rcases Decidable.em (i.val < j.val) with h3 | h3
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

private lemma adj_ne {m : Nat} {i j : Fin m} (h : Adj i j) : i ≠ j := by
  intro heq; subst heq; rcases h with h | h <;> omega

private lemma nonAdj_ne {m : Nat} {i j : Fin m} (h : NonAdj i j) : i ≠ j := by
  intro heq; subst heq; rcases h with h | h <;> omega

private lemma adj_not_nonAdj {m : Nat} {i j : Fin m} (ha : Adj i j) (hn : NonAdj i j) : False := by
  rcases ha with h1 | h1 <;> rcases hn with h2 | h2 <;> omega

private lemma adj_adj_nonAdj {m : Nat} {i j k : Fin m}
    (hij : Adj i j) (hjk : Adj j k) (hik : i ≠ k) : NonAdj i k := by
  have hval : i.val ≠ k.val := fun h => hik (Fin.ext h)
  rcases hij with h1 | h1 <;> rcases hjk with h2 | h2 <;>
    first | exact Or.inl (by omega) | exact Or.inr (by omega)

private lemma BraidPath.append_nil {m : Nat} {w₁ w₂ : List (Fin m)} (p : BraidPath m w₁ w₂) :
    p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [BraidPath.append, ih]

private lemma BraidPath.append_assoc {m : Nat} {w₁ w₂ w₃ w₄ : List (Fin m)}
    (p : BraidPath m w₁ w₂) (q : BraidPath m w₂ w₃) (r : BraidPath m w₃ w₄) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [BraidPath.append, ih]

private lemma BraidPath.single_append {m : Nat} {w₁ w₂ w₃ : List (Fin m)}
    (e : BraidEdge m w₁ w₂) (p : BraidPath m w₂ w₃) :
    (BraidPath.single e).append p = .cons e p := rfl

private lemma BraidPath.mapCons_append {m : Nat} (s : Fin m) {w₁ w₂ w₃ : List (Fin m)}
    (p : BraidPath m w₁ w₂) (q : BraidPath m w₂ w₃) :
    (p.append q).mapCons s = (p.mapCons s).append (q.mapCons s) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [BraidPath.append, BraidPath.mapCons, ih]

private lemma BraidPath.mapCons_single {m : Nat} (s : Fin m) {w₁ w₂ : List (Fin m)}
    (e : BraidEdge m w₁ w₂) :
    (BraidPath.single e).mapCons s = .single (.cons s e) := rfl

private lemma BraidEdge.symm_symm {m : Nat} {w₁ w₂ : List (Fin m)} (e : BraidEdge m w₁ w₂) :
    e.symm.symm = e := by
  induction e with
  | headComm _ _ _ _ => rfl
  | headBraid _ _ _ _ => rfl
  | cons _ _ ih => simp [BraidEdge.symm, ih]

private lemma braidEquiv_refl {m : Nat} (w : List (Fin m)) : BraidEquiv m w w :=
  ⟨.nil⟩

private lemma braidEquiv_symm {m : Nat} {w₁ w₂ : List (Fin m)} (h : BraidEquiv m w₁ w₂) :
    BraidEquiv m w₂ w₁ :=
  let ⟨p⟩ := h; ⟨p.rev⟩

private lemma braidEquiv_trans {m : Nat} {w₁ w₂ w₃ : List (Fin m)}
    (h₁ : BraidEquiv m w₁ w₂) (h₂ : BraidEquiv m w₂ w₃) : BraidEquiv m w₁ w₃ :=
  let ⟨p⟩ := h₁; let ⟨q⟩ := h₂; ⟨p.append q⟩

private lemma braidEquiv_mapCons {m : Nat} (s : Fin m) {w₁ w₂ : List (Fin m)}
    (h : BraidEquiv m w₁ w₂) : BraidEquiv m (s :: w₁) (s :: w₂) :=
  let ⟨p⟩ := h; ⟨p.mapCons s⟩

private lemma braidEquiv_headComm {m : Nat} (i j : Fin m) (h : NonAdj i j) (v : List (Fin m)) :
    BraidEquiv m (i :: j :: v) (j :: i :: v) :=
  ⟨.single (.headComm i j h v)⟩

private lemma braidEquiv_headBraid {m : Nat} (i j : Fin m) (h : Adj i j) (v : List (Fin m)) :
    BraidEquiv m (i :: j :: i :: v) (j :: i :: j :: v) :=
  ⟨.single (.headBraid i j h v)⟩

private lemma hom_cons {m : Nat} {w₁ w₂ w₃ : List (Fin m)} (e : BraidEdge m w₁ w₂)
    {p q : BraidPath m w₂ w₃} (h : PathHomotopy m p q) :
    PathHomotopy m (.cons e p) (.cons e q) :=
  PathHomotopy.congrAppend (.refl (BraidPath.single e)) h

private lemma hom_rev_cancel_right {m : Nat} {w₁ w₂ : List (Fin m)} (p : BraidPath m w₁ w₂) :
    PathHomotopy m (p.append p.rev) .nil := by
  induction p with
  | nil => exact .refl .nil
  | cons e p ih =>
    change PathHomotopy m (.cons e (p.append (p.rev.append (BraidPath.single e.symm)))) .nil
    rw [← BraidPath.append_assoc]
    have h1 : PathHomotopy m (.cons e ((p.append p.rev).append (BraidPath.single e.symm)))
        (.cons e (BraidPath.nil.append (BraidPath.single e.symm))) :=
      hom_cons e (.congrAppend ih (.refl (BraidPath.single e.symm)))
    exact .trans h1 (.backtrack e)

private lemma hom_rev_cancel_left {m : Nat} {w₁ w₂ : List (Fin m)} (p : BraidPath m w₁ w₂) :
    PathHomotopy m (p.rev.append p) .nil := by
  induction p with
  | nil => exact .refl .nil
  | cons e p ih =>
    change PathHomotopy m ((p.rev.append (BraidPath.single e.symm)).append (.cons e p)) .nil
    rw [BraidPath.append_assoc]
    have h1 : PathHomotopy m (p.rev.append ((BraidPath.single e.symm).append (.cons e p)))
        (p.rev.append (BraidPath.nil.append p)) := by
      have hb : PathHomotopy m (.cons e.symm (BraidPath.single e)) .nil := by
        have h := PathHomotopy.backtrack e.symm
        rw [BraidEdge.symm_symm] at h
        exact h
      have hmid : PathHomotopy m ((BraidPath.single e.symm).append (.cons e p)) (BraidPath.nil.append p) := by
        change PathHomotopy m ((BraidPath.cons e.symm (BraidPath.single e)).append p) (BraidPath.nil.append p)
        exact .congrAppend hb (.refl p)
      exact .congrAppend (.refl p.rev) hmid
    exact .trans h1 ih

private lemma hom_cancel_left {m : Nat} {w₁ w₂ w₃ : List (Fin m)}
    (p : BraidPath m w₁ w₂) {q₁ q₂ : BraidPath m w₂ w₃}
    (h : PathHomotopy m (p.append q₁) (p.append q₂)) : PathHomotopy m q₁ q₂ := by
  have h1 : PathHomotopy m (p.rev.append (p.append q₁)) (p.rev.append (p.append q₂)) :=
    .congrAppend (.refl p.rev) h
  rw [← BraidPath.append_assoc, ← BraidPath.append_assoc] at h1
  have hL : PathHomotopy m ((p.rev.append p).append q₁) q₁ :=
    .congrAppend (hom_rev_cancel_left p) (.refl q₁)
  have hR : PathHomotopy m ((p.rev.append p).append q₂) q₂ :=
    .congrAppend (hom_rev_cancel_left p) (.refl q₂)
  exact .trans (.symm hL) (.trans h1 hR)

private lemma hom_cancel_right {m : Nat} {w₁ w₂ w₃ : List (Fin m)}
    {p₁ p₂ : BraidPath m w₁ w₂} (q : BraidPath m w₂ w₃)
    (h : PathHomotopy m (p₁.append q) (p₂.append q)) : PathHomotopy m p₁ p₂ := by
  have h1 : PathHomotopy m ((p₁.append q).append q.rev) ((p₂.append q).append q.rev) :=
    .congrAppend h (.refl q.rev)
  rw [BraidPath.append_assoc, BraidPath.append_assoc] at h1
  have hL : PathHomotopy m (p₁.append (q.append q.rev)) p₁ := by
    have h0 := PathHomotopy.congrAppend (.refl p₁) (hom_rev_cancel_right q)
    rw [BraidPath.append_nil] at h0
    exact h0
  have hR : PathHomotopy m (p₂.append (q.append q.rev)) p₂ := by
    have h0 := PathHomotopy.congrAppend (.refl p₂) (hom_rev_cancel_right q)
    rw [BraidPath.append_nil] at h0
    exact h0
  exact .trans (.symm hL) (.trans h1 hR)

private lemma hom_of_loop {m : Nat} {w₁ w₂ : List (Fin m)} {p q : BraidPath m w₁ w₂}
    (h : PathHomotopy m (p.append q.rev) .nil) : PathHomotopy m p q := by
  apply hom_cancel_right q.rev
  exact .trans h (.symm (hom_rev_cancel_right q))

private lemma hom_move_right {m : Nat} {w₁ w₂ w₃ : List (Fin m)}
    {p : BraidPath m w₁ w₂} {q : BraidPath m w₂ w₃} {r : BraidPath m w₁ w₃}
    (h : PathHomotopy m (p.append q) r) : PathHomotopy m p (r.append q.rev) := by
  apply hom_cancel_right q
  rw [BraidPath.append_assoc]
  have hr : PathHomotopy m (r.append (q.rev.append q)) r := by
    have h0 := PathHomotopy.congrAppend (.refl r) (hom_rev_cancel_left q)
    rw [BraidPath.append_nil] at h0
    exact h0
  exact .trans h (.symm hr)

private lemma hom_move_left {m : Nat} {w₁ w₂ w₃ : List (Fin m)}
    {p : BraidPath m w₁ w₂} {q : BraidPath m w₂ w₃} {r : BraidPath m w₁ w₃}
    (h : PathHomotopy m (p.append q) r) : PathHomotopy m q (p.rev.append r) := by
  apply hom_cancel_left p
  rw [← BraidPath.append_assoc]
  have hr : PathHomotopy m ((p.append p.rev).append r) r :=
    .congrAppend (hom_rev_cancel_right p) (.refl r)
  exact .trans h (.symm hr)

private lemma hom_rotate_loop {m : Nat} {w₁ w₂ : List (Fin m)}
    {p : BraidPath m w₁ w₂} {q : BraidPath m w₂ w₁}
    (h : PathHomotopy m (p.append q) .nil) : PathHomotopy m (q.append p) .nil := by
  have h1 : PathHomotopy m (p.rev.append ((p.append q).append p)) (p.rev.append (BraidPath.nil.append p)) :=
    .congrAppend (.refl p.rev) (.congrAppend h (.refl p))
  rw [← BraidPath.append_assoc, ← BraidPath.append_assoc] at h1
  have hL : PathHomotopy m (((p.rev.append p).append q).append p) (q.append p) :=
    .congrAppend (.congrAppend (hom_rev_cancel_left p) (.refl q)) (.refl p)
  exact .trans (.symm hL) (.trans h1 (hom_rev_cancel_left p))

private lemma hom_rev_loop {m : Nat} {w : List (Fin m)} {p : BraidPath m w w}
    (h : PathHomotopy m p .nil) : PathHomotopy m p.rev .nil := by
  apply hom_cancel_left p
  rw [BraidPath.append_nil]
  exact .trans (hom_rev_cancel_right p) (.symm h)

-- Path-level disjoint commutation (commuting a head move past an arbitrary tail path).
private lemma hom_disjointComm_path {m : Nat} (i j : Fin m) (h : NonAdj i j)
    {v₁ v₂ : List (Fin m)} (p : BraidPath m v₁ v₂) :
    PathHomotopy m
      ((BraidPath.single (.headComm i j h v₁)).append ((p.mapCons i).mapCons j))
      (((p.mapCons j).mapCons i).append (BraidPath.single (.headComm i j h v₂))) := by
  induction p with
  | nil => exact .refl (BraidPath.single (.headComm i j h _))
  | cons e p ih =>
    change PathHomotopy m
      ((BraidPath.cons (.headComm i j h _) (BraidPath.single (.cons j (.cons i e)))).append ((p.mapCons i).mapCons j))
      (BraidPath.cons (.cons i (.cons j e)) (((p.mapCons j).mapCons i).append (BraidPath.single (.headComm i j h _))))
    have h1 : PathHomotopy m
        ((BraidPath.cons (.headComm i j h _) (BraidPath.single (.cons j (.cons i e)))).append ((p.mapCons i).mapCons j))
        ((BraidPath.cons (.cons i (.cons j e)) (BraidPath.single (.headComm i j h _))).append ((p.mapCons i).mapCons j)) :=
      .congrAppend (.disjointComm i j h e) (.refl _)
    exact .trans h1 (hom_cons (.cons i (.cons j e)) ih)

private lemma hom_disjointBraid_path {m : Nat} (i j : Fin m) (h : Adj i j)
    {v₁ v₂ : List (Fin m)} (p : BraidPath m v₁ v₂) :
    PathHomotopy m
      ((BraidPath.single (.headBraid i j h v₁)).append (((p.mapCons j).mapCons i).mapCons j))
      ((((p.mapCons i).mapCons j).mapCons i).append (BraidPath.single (.headBraid i j h v₂))) := by
  induction p with
  | nil => exact .refl (BraidPath.single (.headBraid i j h _))
  | cons e p ih =>
    change PathHomotopy m
      ((BraidPath.cons (.headBraid i j h _) (BraidPath.single (.cons j (.cons i (.cons j e))))).append (((p.mapCons j).mapCons i).mapCons j))
      (BraidPath.cons (.cons i (.cons j (.cons i e))) ((((p.mapCons i).mapCons j).mapCons i).append (BraidPath.single (.headBraid i j h _))))
    have h1 : PathHomotopy m
        ((BraidPath.cons (.headBraid i j h _) (BraidPath.single (.cons j (.cons i (.cons j e))))).append (((p.mapCons j).mapCons i).mapCons j))
        ((BraidPath.cons (.cons i (.cons j (.cons i e))) (BraidPath.single (.headBraid i j h _))).append (((p.mapCons j).mapCons i).mapCons j)) :=
      .congrAppend (.disjointBraid i j h e) (.refl _)
    exact .trans h1 (hom_cons (.cons i (.cons j (.cons i e))) ih)

-- ============================================================================
-- 2. Part 2: Brieskorn-Saito / Garside Left-Cancellation and Left-LCM Theorem
-- ============================================================================

private def LeftDivProp (m : Nat) (s t : Fin m) (u v : List (Fin m)) : Prop :=
  (s = t ∧ BraidEquiv m u v) ∨
  (NonAdj s t ∧ ∃ r : List (Fin m), BraidEquiv m u (t :: r) ∧ BraidEquiv m v (s :: r)) ∨
  (Adj s t ∧ ∃ r : List (Fin m), BraidEquiv m u (t :: s :: r) ∧ BraidEquiv m v (s :: t :: r))

private lemma leftDiv_extract_eq {m : Nat} {s : Fin m} {u v : List (Fin m)}
    (h : LeftDivProp m s s u v) : BraidEquiv m u v := by
  rcases h with ⟨_, huv⟩ | ⟨hn, _⟩ | ⟨ha, _⟩
  · exact huv
  · exact False.elim (nonAdj_ne hn rfl)
  · exact False.elim (adj_ne ha rfl)

private lemma leftDiv_extract_nonAdj {m : Nat} {s t : Fin m} {u v : List (Fin m)}
    (hn : NonAdj s t) (h : LeftDivProp m s t u v) :
    ∃ r : List (Fin m), BraidEquiv m u (t :: r) ∧ BraidEquiv m v (s :: r) := by
  rcases h with ⟨heq, _⟩ | ⟨_, hr⟩ | ⟨ha, _⟩
  · exact False.elim (nonAdj_ne hn heq)
  · exact hr
  · exact False.elim (adj_not_nonAdj ha hn)

private lemma leftDiv_extract_adj {m : Nat} {s t : Fin m} {u v : List (Fin m)}
    (ha : Adj s t) (h : LeftDivProp m s t u v) :
    ∃ r : List (Fin m), BraidEquiv m u (t :: s :: r) ∧ BraidEquiv m v (s :: t :: r) := by
  rcases h with ⟨heq, _⟩ | ⟨hn, _⟩ | ⟨_, hr⟩
  · exact False.elim (adj_ne ha heq)
  · exact False.elim (adj_not_nonAdj ha hn)
  · exact hr

-- Strong induction on u.length proves LeftDivProp for all positive braid words!
private lemma leftDiv_all :
    ∀ (L : Nat) (m : Nat) (s t : Fin m) (u v : List (Fin m)),
      u.length = L → BraidEquiv m (s :: u) (t :: v) → LeftDivProp m s t u v := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ihL =>
    intro m s t u v huLen hEquiv
    have hCancel : ∀ {a : Fin m} {x y : List (Fin m)},
        x.length < L → BraidEquiv m (a :: x) (a :: y) → BraidEquiv m x y :=
      fun {a x y} hx h => leftDiv_extract_eq (ihL _ hx m a a x y rfl h)
    have hLcmNA : ∀ {a b : Fin m} {x y : List (Fin m)},
        x.length < L → NonAdj a b → BraidEquiv m (a :: x) (b :: y) →
        ∃ r, BraidEquiv m x (b :: r) ∧ BraidEquiv m y (a :: r) :=
      fun {a b x y} hx hna h => leftDiv_extract_nonAdj hna (ihL _ hx m a b x y rfl h)
    have hLcmA : ∀ {a b : Fin m} {x y : List (Fin m)},
        x.length < L → Adj a b → BraidEquiv m (a :: x) (b :: y) →
        ∃ r, BraidEquiv m x (b :: a :: r) ∧ BraidEquiv m y (a :: b :: r) :=
      fun {a b x y} hx ha h => leftDiv_extract_adj ha (ihL _ hx m a b x y rfl h)
    rcases hEquiv with ⟨p⟩
    -- Induct on the path p : BraidPath m w (t :: v) with w = s :: u
    have hPath : ∀ {w w_end : List (Fin m)} (p : BraidPath m w w_end),
        w_end = t :: v → ∀ (s : Fin m) (u : List (Fin m)), w = s :: u → u.length = L → LeftDivProp m s t u v := by
      intro w w_end p
      induction p with
      | nil =>
        intro hend s u hw _
        rw [hend] at hw
        injection hw with hst huv
        subst hst; subst huv
        exact Or.inl ⟨rfl, braidEquiv_refl _⟩
      | cons e p' ihp =>
        intro hend s u hw huL
        have ihp := ihp hend
        subst hw
        cases e with
        | cons _ e' =>
          have hIH := ihp s _ rfl ((edge_length e').symm.trans huL)
          have he' : BraidEquiv m u _ := ⟨.single e'⟩
          rcases hIH with ⟨hst, hxv⟩ | ⟨hn, r, hxr, hvr⟩ | ⟨ha, r, hxr, hvr⟩
          · exact Or.inl ⟨hst, braidEquiv_trans he' hxv⟩
          · exact Or.inr (Or.inl ⟨hn, r, braidEquiv_trans he' hxr, hvr⟩)
          · exact Or.inr (Or.inr ⟨ha, r, braidEquiv_trans he' hxr, hvr⟩)
        | headComm _ a hsa r =>
          -- u = a :: r, next word is a :: s :: r
          have hrLen : r.length < L := by simp at huL; omega
          have hIH := ihp a (s :: r) rfl (by simp at huL; simp; omega)
          -- Compose headComm(s, a) with LeftDivProp m a t (s :: r) v
          rcases hIH with ⟨hat, hxv⟩ | ⟨hnat, r2, hxr2, hvr2⟩ | ⟨haat, r2, hxr2, hvr2⟩
          · -- a = t
            subst hat
            exact Or.inr (Or.inl ⟨hsa, r, braidEquiv_refl _, braidEquiv_symm hxv⟩)
          · -- NonAdj a t, s :: r ≡ t :: r2, v ≡ a :: r2
            rcases fin_trichotomy s t with rfl | hstA | hstNA
            · -- s = t: s :: r ≡ s :: r2
              have hrr2 : BraidEquiv m r r2 := hCancel hrLen hxr2
              exact Or.inl ⟨rfl, braidEquiv_trans (braidEquiv_mapCons a hrr2) (braidEquiv_symm hvr2)⟩
            · -- Adj s t, NonAdj s a, NonAdj a t (A_2 x A_1)
              rcases hLcmA hrLen hstA hxr2 with ⟨z, hrz, hr2z⟩
              refine Or.inr (Or.inr ⟨hstA, a :: z, ?_, ?_⟩)
              · -- a :: r ≡ t :: s :: a :: z
                exact braidEquiv_trans (braidEquiv_mapCons a hrz)
                  (braidEquiv_trans (braidEquiv_headComm a t hnat (s :: z))
                    (braidEquiv_mapCons t (braidEquiv_headComm a s hsa.symm z)))
              · -- v ≡ s :: t :: a :: z
                exact braidEquiv_trans hvr2
                  (braidEquiv_trans (braidEquiv_mapCons a hr2z)
                    (braidEquiv_trans (braidEquiv_headComm a s hsa.symm (t :: z))
                      (braidEquiv_mapCons s (braidEquiv_headComm a t hnat z))))
            · -- NonAdj s t, NonAdj s a, NonAdj a t (A_1^3)
              rcases hLcmNA hrLen hstNA hxr2 with ⟨z, hrz, hr2z⟩
              refine Or.inr (Or.inl ⟨hstNA, a :: z, ?_, ?_⟩)
              · exact braidEquiv_trans (braidEquiv_mapCons a hrz) (braidEquiv_headComm a t hnat z)
              · exact braidEquiv_trans hvr2
                  (braidEquiv_trans (braidEquiv_mapCons a hr2z) (braidEquiv_headComm a s hsa.symm z))
          · -- Adj a t, s :: r ≡ t :: a :: r2, v ≡ a :: t :: r2
            rcases fin_trichotomy s t with rfl | hstA | hstNA
            · exact False.elim (adj_not_nonAdj haat hsa.symm)
            · -- Adj s t, Adj a t, NonAdj s a (A_3 with t in the middle!)
              rcases hLcmA hrLen hstA hxr2 with ⟨z1, hrz1, har2z1⟩
              have har2Len : (a :: r2).length = r.length := by
                rcases hxr2 with ⟨px⟩; have := path_length px; simp at this ⊢; omega
              have hr2Len : r2.length < L := by simp at har2Len; omega
              rcases hLcmNA hr2Len hsa.symm har2z1 with ⟨z2, hr2z2, htz1z2⟩
              have hz1Len : z1.length < L := by
                rcases hrz1 with ⟨pz⟩; have := path_length pz; simp at this; omega
              rcases hLcmA hz1Len haat.symm htz1z2 with ⟨z, hz1z, hz2z⟩
              refine Or.inr (Or.inr ⟨hstA, a :: t :: s :: z, ?_, ?_⟩)
              · -- a :: r ≡ t :: s :: a :: t :: s :: z
                have h1 : BraidEquiv m (a :: r) (a :: t :: s :: a :: t :: z) :=
                  braidEquiv_mapCons a (braidEquiv_trans hrz1
                    (braidEquiv_mapCons t (braidEquiv_mapCons s hz1z)))
                have h2 : BraidEquiv m (a :: t :: s :: a :: t :: z) (t :: a :: t :: s :: t :: z) :=
                  braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons t (braidEquiv_headComm s a hsa (t :: z))))
                    (braidEquiv_headBraid a t haat (s :: t :: z))
                have h3 : BraidEquiv m (t :: a :: t :: s :: t :: z) (t :: s :: a :: t :: s :: z) :=
                  braidEquiv_mapCons t
                    (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_headBraid t s hstA.symm z))
                      (braidEquiv_headComm a s hsa.symm (t :: s :: z)))
                exact braidEquiv_trans h1 (braidEquiv_trans h2 h3)
              · -- v ≡ s :: t :: a :: t :: s :: z
                have h1 : BraidEquiv m v (a :: t :: s :: t :: a :: z) :=
                  braidEquiv_trans hvr2 (braidEquiv_mapCons a (braidEquiv_mapCons t
                    (braidEquiv_trans hr2z2 (braidEquiv_mapCons s hz2z))))
                have h2 : BraidEquiv m (a :: t :: s :: t :: a :: z) (s :: a :: t :: s :: a :: z) :=
                  braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_headBraid t s hstA.symm (a :: z)))
                    (braidEquiv_headComm a s hsa.symm (t :: s :: a :: z))
                have h3 : BraidEquiv m (s :: a :: t :: s :: a :: z) (s :: t :: a :: t :: s :: z) :=
                  braidEquiv_mapCons s
                    (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons t (braidEquiv_headComm s a hsa z)))
                      (braidEquiv_headBraid a t haat (s :: z)))
                exact braidEquiv_trans h1 (braidEquiv_trans h2 h3)
            · -- NonAdj s t, Adj a t, NonAdj s a (A_2 x A_1)
              rcases hLcmNA hrLen hstNA hxr2 with ⟨z1, hrz1, har2z1⟩
              have har2Len : (a :: r2).length = r.length := by
                rcases hxr2 with ⟨px⟩; have := path_length px; simp at this ⊢; omega
              have hr2Len : r2.length < L := by simp at har2Len; omega
              rcases hLcmNA hr2Len hsa.symm har2z1 with ⟨z, hr2z, hz1z⟩
              refine Or.inr (Or.inl ⟨hstNA, a :: t :: z, ?_, ?_⟩)
              · -- a :: r ≡ t :: a :: t :: z
                exact braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_trans hrz1 (braidEquiv_mapCons t hz1z)))
                  (braidEquiv_headBraid a t haat z)
              · -- v ≡ s :: a :: t :: z
                exact braidEquiv_trans hvr2
                  (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons t hr2z))
                    (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_headComm t s hstNA.symm z))
                      (braidEquiv_headComm a s hsa.symm (t :: z))))
        | headBraid _ a hsa r =>
          -- u = a :: s :: r, next word is a :: s :: a :: r
          have hsrLen : (a :: r).length < L := by simp at huL; simp; omega
          have hrLen : r.length < L := by simp at huL; omega
          have hIH := ihp a (s :: a :: r) rfl (by simp at huL; simp; omega)
          rcases hIH with ⟨hat, hxv⟩ | ⟨hnat, r2, hxr2, hvr2⟩ | ⟨haat, r2, hxr2, hvr2⟩
          · -- a = t
            subst hat
            exact Or.inr (Or.inr ⟨hsa, r, braidEquiv_refl _, braidEquiv_symm hxv⟩)
          · -- NonAdj a t, s :: a :: r ≡ t :: r2, v ≡ a :: r2
            rcases fin_trichotomy s t with rfl | hstA | hstNA
            · exact False.elim (adj_not_nonAdj hsa hnat.symm)
            · -- Adj s t, Adj s a, NonAdj a t (A_3 with s in the middle!)
              rcases hLcmA hsrLen hstA hxr2 with ⟨z1, harz1, hr2z1⟩
              rcases hLcmNA hrLen hnat harz1 with ⟨z2, hrz2, hsz1z2⟩
              have hz1Len : z1.length < L := by
                rcases harz1 with ⟨pz⟩; have := path_length pz; simp at this; omega
              rcases hLcmA hz1Len hsa hsz1z2 with ⟨z, hz1z, hz2z⟩
              refine Or.inr (Or.inr ⟨hstA, a :: s :: t :: z, ?_, ?_⟩)
              · -- a :: s :: r ≡ t :: s :: a :: s :: t :: z
                have h1 : BraidEquiv m (a :: s :: r) (a :: s :: t :: s :: a :: z) :=
                  braidEquiv_mapCons a (braidEquiv_mapCons s
                    (braidEquiv_trans hrz2 (braidEquiv_mapCons t hz2z)))
                have h2 : BraidEquiv m (a :: s :: t :: s :: a :: z) (t :: a :: s :: t :: a :: z) :=
                  braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_headBraid s t hstA (a :: z)))
                    (braidEquiv_headComm a t hnat (s :: t :: a :: z))
                have h3 : BraidEquiv m (t :: a :: s :: t :: a :: z) (t :: s :: a :: s :: t :: z) :=
                  braidEquiv_mapCons t
                    (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons s (braidEquiv_headComm t a hnat.symm z)))
                      (braidEquiv_headBraid a s hsa.symm (t :: z)))
                exact braidEquiv_trans h1 (braidEquiv_trans h2 h3)
              · -- v ≡ s :: t :: a :: s :: t :: z
                have h1 : BraidEquiv m v (a :: s :: t :: a :: s :: z) :=
                  braidEquiv_trans hvr2 (braidEquiv_mapCons a
                    (braidEquiv_trans hr2z1 (braidEquiv_mapCons s (braidEquiv_mapCons t hz1z))))
                have h2 : BraidEquiv m (a :: s :: t :: a :: s :: z) (s :: a :: s :: t :: s :: z) :=
                  braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons s (braidEquiv_headComm t a hnat.symm (s :: z))))
                    (braidEquiv_headBraid a s hsa.symm (t :: s :: z))
                have h3 : BraidEquiv m (s :: a :: s :: t :: s :: z) (s :: t :: a :: s :: t :: z) :=
                  braidEquiv_mapCons s
                    (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_headBraid s t hstA z))
                      (braidEquiv_headComm a t hnat (s :: t :: z)))
                exact braidEquiv_trans h1 (braidEquiv_trans h2 h3)
            · -- NonAdj s t, NonAdj a t, Adj s a (A_2 x A_1)
              rcases hLcmNA hsrLen hstNA hxr2 with ⟨z1, harz1, hr2z1⟩
              rcases hLcmNA hrLen hnat harz1 with ⟨z, hrz, hz1z⟩
              refine Or.inr (Or.inl ⟨hstNA, a :: s :: z, ?_, ?_⟩)
              · -- a :: s :: r ≡ t :: a :: s :: z
                exact braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons s hrz))
                  (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_headComm s t hstNA z))
                    (braidEquiv_headComm a t hnat (s :: z)))
              · -- v ≡ s :: a :: s :: z
                exact braidEquiv_trans hvr2
                  (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_trans hr2z1 (braidEquiv_mapCons s hz1z)))
                    (braidEquiv_headBraid a s hsa.symm z))
          · -- Adj a t, s :: a :: r ≡ t :: a :: r2, v ≡ a :: t :: r2
            rcases fin_trichotomy s t with rfl | hstA | hstNA
            · -- s = t: s :: a :: r ≡ s :: a :: r2
              have h1 : BraidEquiv m (a :: r) (a :: r2) := hCancel hsrLen hxr2
              have h2 : BraidEquiv m r r2 := hCancel hrLen h1
              exact Or.inl ⟨rfl, braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons s h2)) (braidEquiv_symm hvr2)⟩
            · -- Adj s t, Adj s a, Adj a t: IMPOSSIBLE in type A!
              exfalso
              rcases hsa with h1 | h1 <;> rcases haat with h2 | h2 <;> rcases hstA with h3 | h3 <;> omega
            · -- NonAdj s t, Adj s a, Adj a t (A_3 with a in the middle!)
              rcases hLcmNA hsrLen hstNA hxr2 with ⟨z1, harz1, har2z1⟩
              rcases hLcmA hrLen haat harz1 with ⟨z2, hrz2, hz1z2⟩
              have har2Len : (a :: r2).length = (a :: r).length := by
                rcases hxr2 with ⟨px⟩; have := path_length px; simp at this ⊢; omega
              have hr2Len : r2.length < L := by simp at har2Len; simp at huL; omega
              have har2_s : BraidEquiv m (a :: r2) (s :: a :: t :: z2) :=
                braidEquiv_trans har2z1 (braidEquiv_mapCons s hz1z2)
              rcases hLcmA hr2Len hsa.symm har2_s with ⟨z3, hr2z3, hatz2z3⟩
              have htz2Len : (t :: z2).length < L := by
                rcases hrz2 with ⟨pz⟩; have := path_length pz; simp at this; simp at huL; simp; omega
              have htz2_sz3 : BraidEquiv m (t :: z2) (s :: z3) := hCancel htz2Len hatz2z3
              have hz2Len : z2.length < L := by simp at htz2Len; omega
              rcases hLcmNA hz2Len hstNA.symm htz2_sz3 with ⟨z, hz2z, hz3z⟩
              refine Or.inr (Or.inl ⟨hstNA, a :: t :: s :: a :: z, ?_, ?_⟩)
              · -- a :: s :: r ≡ t :: a :: t :: s :: a :: z
                have h1 : BraidEquiv m (a :: s :: r) (a :: s :: t :: a :: s :: z) :=
                  braidEquiv_mapCons a (braidEquiv_mapCons s
                    (braidEquiv_trans hrz2 (braidEquiv_mapCons t (braidEquiv_mapCons a hz2z))))
                have h2 : BraidEquiv m (a :: s :: t :: a :: s :: z) (t :: a :: t :: s :: a :: z) :=
                  braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_headComm s t hstNA (a :: s :: z)))
                    (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons t (braidEquiv_headBraid s a hsa z)))
                      (braidEquiv_trans (braidEquiv_headBraid a t haat (s :: a :: z)) (braidEquiv_refl _)))
                exact braidEquiv_trans h1 h2
              · -- v ≡ s :: a :: t :: s :: a :: z
                have h1 : BraidEquiv m v (a :: t :: s :: a :: t :: z) :=
                  braidEquiv_trans hvr2 (braidEquiv_mapCons a (braidEquiv_mapCons t
                    (braidEquiv_trans hr2z3 (braidEquiv_mapCons s (braidEquiv_mapCons a hz3z)))))
                have h2 : BraidEquiv m (a :: t :: s :: a :: t :: z) (s :: a :: t :: s :: a :: z) :=
                  braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_headComm t s hstNA.symm (a :: t :: z)))
                    (braidEquiv_trans (braidEquiv_mapCons a (braidEquiv_mapCons s (braidEquiv_headBraid t a haat.symm z)))
                      (braidEquiv_trans (braidEquiv_headBraid a s hsa.symm (t :: a :: z))
                        (braidEquiv_mapCons s (braidEquiv_mapCons a (braidEquiv_headComm s t hstNA (a :: z))))))
                exact braidEquiv_trans h1 h2
    exact hPath p rfl s u rfl huLen

private lemma braid_left_cancel {m : Nat} {s : Fin m} {u v : List (Fin m)}
    (h : BraidEquiv m (s :: u) (s :: v)) : BraidEquiv m u v :=
  leftDiv_extract_eq (leftDiv_all u.length m s s u v rfl h)

private lemma braid_left_lcm_nonAdj {m : Nat} {s t : Fin m} {u v : List (Fin m)}
    (hn : NonAdj s t) (h : BraidEquiv m (s :: u) (t :: v)) :
    ∃ r : List (Fin m), BraidEquiv m u (t :: r) ∧ BraidEquiv m v (s :: r) :=
  leftDiv_extract_nonAdj hn (leftDiv_all u.length m s t u v rfl h)

private lemma braid_left_lcm_adj {m : Nat} {s t : Fin m} {u v : List (Fin m)}
    (ha : Adj s t) (h : BraidEquiv m (s :: u) (t :: v)) :
    ∃ r : List (Fin m), BraidEquiv m u (t :: s :: r) ∧ BraidEquiv m v (s :: t :: r) :=
  leftDiv_extract_adj ha (leftDiv_all u.length m s t u v rfl h)

-- ============================================================================
-- 3. Part 1: Deligne's Generating-Cycles Theorem for pi_1 of Tits' Graph
-- ============================================================================

-- Canonical 1-head-move retraction from w to a word starting with s₀.
private inductive IsHeadRetract {m : Nat} (s₀ : Fin m) :
    (w u : List (Fin m)) → BraidPath m w (s₀ :: u) → Prop where
  | eq (u : List (Fin m)) : IsHeadRetract s₀ (s₀ :: u) u .nil
  | comm (t : Fin m) (h : NonAdj t s₀) (v r : List (Fin m)) (α : BraidPath m v (s₀ :: r)) :
      IsHeadRetract s₀ (t :: v) (t :: r)
        ((α.mapCons t).append (BraidPath.single (.headComm t s₀ h r)))
  | braid (t : Fin m) (h : Adj t s₀) (v r : List (Fin m)) (α : BraidPath m v (s₀ :: t :: r)) :
      IsHeadRetract s₀ (t :: v) (t :: s₀ :: r)
        ((α.mapCons t).append (BraidPath.single (.headBraid t s₀ h r)))

private lemma headRetract_exists {m : Nat} {s₀ : Fin m} {w u₀ : List (Fin m)}
    (h : BraidEquiv m w (s₀ :: u₀)) :
    ∃ (u : List (Fin m)) (ρ : BraidPath m w (s₀ :: u)), IsHeadRetract s₀ w u ρ := by
  cases w with
  | nil =>
    rcases h with ⟨p⟩
    exact Nat.noConfusion (path_length p)
  | cons t v =>
    rcases fin_trichotomy t s₀ with rfl | ha | hn
    · exact ⟨v, .nil, .eq v⟩
    · rcases braid_left_lcm_adj ha h with ⟨r, ⟨α⟩, _⟩
      exact ⟨t :: s₀ :: r, (α.mapCons t).append (BraidPath.single (.headBraid t s₀ ha r)),
             .braid t ha v r α⟩
    · rcases braid_left_lcm_nonAdj hn h with ⟨r, ⟨α⟩, _⟩
      exact ⟨t :: r, (α.mapCons t).append (BraidPath.single (.headComm t s₀ hn r)),
             .comm t hn v r α⟩

-- Uniqueness of IsHeadRetract up to a tail path in length < w.length, assuming IH(< L).
private lemma headRetract_unique {m : Nat} {L : Nat}
    (ih : ∀ (w₁ w₂ : List (Fin m)) (p q : BraidPath m w₁ w₂),
      w₁.length < L → PathHomotopy m p q)
    {s₀ : Fin m} {w u₁ u₂ : List (Fin m)}
    {ρ₁ : BraidPath m w (s₀ :: u₁)} {ρ₂ : BraidPath m w (s₀ :: u₂)}
    (hw : w.length = L)
    (h₁ : IsHeadRetract s₀ w u₁ ρ₁) (h₂ : IsHeadRetract s₀ w u₂ ρ₂) :
    ∃ q : BraidPath m u₁ u₂, PathHomotopy m (ρ₁.append (q.mapCons s₀)) ρ₂ := by
  cases h₁ with
  | eq v =>
    cases h₂ with
    | eq _ => exact ⟨.nil, .refl .nil⟩
    | comm _ hn _ _ _ => exact False.elim (nonAdj_ne hn rfl)
    | braid _ ha _ _ _ => exact False.elim (adj_ne ha rfl)
  | comm t hn v r₁ α₁ =>
    cases h₂ with
    | eq _ => exact False.elim (nonAdj_ne hn rfl)
    | braid _ ha _ _ _ => exact False.elim (adj_not_nonAdj ha hn)
    | comm _ _ _ r₂ α₂ =>
      have hvL : v.length < L := by simp at hw; omega
      rcases braid_left_cancel (braidEquiv_trans (braidEquiv_symm ⟨α₁⟩) ⟨α₂⟩) with ⟨β⟩
      have hα : PathHomotopy m (α₁.append (β.mapCons s₀)) α₂ := ih v _ _ _ hvL
      refine ⟨β.mapCons t, ?_⟩
      rw [BraidPath.append_assoc]
      have hsq := hom_disjointComm_path t s₀ hn β
      have hstep1 : PathHomotopy m
          ((α₁.mapCons t).append ((BraidPath.single (.headComm t s₀ hn r₁)).append ((β.mapCons t).mapCons s₀)))
          ((α₁.mapCons t).append (((β.mapCons s₀).mapCons t).append (BraidPath.single (.headComm t s₀ hn r₂)))) :=
        .congrAppend (.refl _) hsq
      rw [← BraidPath.append_assoc (α₁.mapCons t) ((β.mapCons s₀).mapCons t), ← BraidPath.mapCons_append] at hstep1
      exact .trans hstep1 (.congrAppend (.mapCons t hα) (.refl _))
  | braid t ha v r₁ α₁ =>
    cases h₂ with
    | eq _ => exact False.elim (adj_ne ha rfl)
    | comm _ hn _ _ _ => exact False.elim (adj_not_nonAdj ha hn)
    | braid _ _ _ r₂ α₂ =>
      have hvL : v.length < L := by simp at hw; omega
      rcases braid_left_cancel (braid_left_cancel (braidEquiv_trans (braidEquiv_symm ⟨α₁⟩) ⟨α₂⟩)) with ⟨β⟩
      have hα : PathHomotopy m (α₁.append ((β.mapCons t).mapCons s₀)) α₂ := ih v _ _ _ hvL
      refine ⟨(β.mapCons s₀).mapCons t, ?_⟩
      rw [BraidPath.append_assoc]
      have hsq := hom_disjointBraid_path t s₀ ha β
      have hstep1 : PathHomotopy m
          ((α₁.mapCons t).append ((BraidPath.single (.headBraid t s₀ ha r₁)).append (((β.mapCons s₀).mapCons t).mapCons s₀)))
          ((α₁.mapCons t).append ((((β.mapCons t).mapCons s₀).mapCons t).append (BraidPath.single (.headBraid t s₀ ha r₂)))) :=
        .congrAppend (.refl _) hsq
      rw [← BraidPath.append_assoc (α₁.mapCons t) (((β.mapCons t).mapCons s₀).mapCons t), ← BraidPath.mapCons_append] at hstep1
      exact .trans hstep1 (.congrAppend (.mapCons t hα) (.refl _))

-- Transferring an edge square from one canonical pair (ρ₁*, ρ₂*) to any pair (ρ₁, ρ₂).
private lemma headRetract_edge_transfer {m : Nat} {L : Nat}
    (ih : ∀ (w₁ w₂ : List (Fin m)) (p q : BraidPath m w₁ w₂),
      w₁.length < L → PathHomotopy m p q)
    {s₀ : Fin m} {w₁ w₂ u₁ u₂ u₁' u₂' : List (Fin m)}
    (e : BraidEdge m w₁ w₂) (hw₁ : w₁.length = L)
    {ρ₁ : BraidPath m w₁ (s₀ :: u₁)} {ρ₂ : BraidPath m w₂ (s₀ :: u₂)}
    {ρ₁' : BraidPath m w₁ (s₀ :: u₁')} {ρ₂' : BraidPath m w₂ (s₀ :: u₂')}
    (h₁ : IsHeadRetract s₀ w₁ u₁ ρ₁) (h₂ : IsHeadRetract s₀ w₂ u₂ ρ₂)
    (h₁' : IsHeadRetract s₀ w₁ u₁' ρ₁') (h₂' : IsHeadRetract s₀ w₂ u₂' ρ₂')
    (q' : BraidPath m u₁' u₂')
    (hsq' : PathHomotopy m (ρ₁'.append (q'.mapCons s₀)) ((BraidPath.single e).append ρ₂')) :
    ∃ q : BraidPath m u₁ u₂, PathHomotopy m (ρ₁.append (q.mapCons s₀)) ((BraidPath.single e).append ρ₂) := by
  have hw₂ : w₂.length = L := (edge_length e).symm.trans hw₁
  rcases headRetract_unique ih hw₁ h₁ h₁' with ⟨q₁, hq₁⟩
  rcases headRetract_unique ih hw₂ h₂' h₂ with ⟨q₂, hq₂⟩
  refine ⟨q₁.append (q'.append q₂), ?_⟩
  rw [BraidPath.mapCons_append, BraidPath.mapCons_append, ← BraidPath.append_assoc]
  have hA : PathHomotopy m ((ρ₁.append (q₁.mapCons s₀)).append ((q'.mapCons s₀).append (q₂.mapCons s₀)))
      (ρ₁'.append ((q'.mapCons s₀).append (q₂.mapCons s₀))) :=
    .congrAppend hq₁ (.refl _)
  rw [← BraidPath.append_assoc ρ₁'] at hA
  have hB : PathHomotopy m ((ρ₁'.append (q'.mapCons s₀)).append (q₂.mapCons s₀))
      (((BraidPath.single e).append ρ₂').append (q₂.mapCons s₀)) :=
    .congrAppend hsq' (.refl _)
  rw [BraidPath.append_assoc (BraidPath.single e)] at hB
  have hC : PathHomotopy m ((BraidPath.single e).append (ρ₂'.append (q₂.mapCons s₀)))
      ((BraidPath.single e).append ρ₂) :=
    .congrAppend (.refl _) hq₂
  exact .trans hA (.trans hB hC)

-- Symmetry of edge compatibility: if e satisfies the square, so does e.symm.
private lemma headRetract_edge_symm {m : Nat} {s₀ : Fin m} {w₁ w₂ u₁ u₂ : List (Fin m)}
    {e : BraidEdge m w₁ w₂}
    {ρ₁ : BraidPath m w₁ (s₀ :: u₁)} {ρ₂ : BraidPath m w₂ (s₀ :: u₂)}
    {q : BraidPath m u₁ u₂}
    (hsq : PathHomotopy m (ρ₁.append (q.mapCons s₀)) ((BraidPath.single e).append ρ₂)) :
    PathHomotopy m (ρ₂.append (q.rev.mapCons s₀)) ((BraidPath.single e.symm).append ρ₁) := by
  have h1 : PathHomotopy m ((BraidPath.single e.symm).append (ρ₁.append (q.mapCons s₀)))
      ((BraidPath.single e.symm).append ((BraidPath.single e).append ρ₂)) :=
    .congrAppend (.refl _) hsq
  rw [← BraidPath.append_assoc] at h1
  have hb : PathHomotopy m (((BraidPath.single e.symm).append (BraidPath.single e)).append ρ₂) ρ₂ := by
    have h0 : PathHomotopy m (.cons e.symm (BraidPath.single e)) .nil := by
      have := PathHomotopy.backtrack e.symm
      rw [BraidEdge.symm_symm] at this
      exact this
    exact .congrAppend h0 (.refl ρ₂)
  have h2 : PathHomotopy m (((BraidPath.single e.symm).append ρ₁).append (q.mapCons s₀)) ρ₂ :=
    .trans h1 hb
  have h3 : PathHomotopy m ((BraidPath.single e.symm).append ρ₁) (ρ₂.append (q.mapCons s₀).rev) :=
    hom_move_right h2
  have hrev : ∀ {a b : List (Fin m)} (p : BraidPath m a b), (p.mapCons s₀).rev = p.rev.mapCons s₀ := by
    intro a b p
    induction p with
    | nil => rfl
    | cons e' q' ihq =>
      simp [BraidPath.mapCons, BraidPath.rev, BraidPath.mapCons_append, ihq, BraidPath.single, BraidEdge.symm]
  rw [hrev q] at h3
  exact .symm h3

-- Local A_3 square for headBraid j k with s₀ = i (dist i j = 1, dist j k = 1, dist i k = 2).
-- Directly extracted from zamolodchikovLoop (steps 6..14 and steps 1..5)!
private lemma a3_headBraid_square {m : Nat} (i j k : Fin m)
    (hij : Adj i j) (hjk : Adj j k) (hik : NonAdj i k) (v : List (Fin m)) :
    let w₁ := j :: k :: j :: i :: j :: k :: v
    let w₂ := k :: j :: k :: i :: j :: k :: v
    -- Wait: let's match the EXACT steps of zamolodchikovLoop in reverse/forward!
    -- Steps 1..5 of zamolodchikovLoop go from (i,j,i,k,j,i) to (j,k,j,i,j,k) with step 1 = headBraid i j!
    -- So the reverse of steps 1..5 is:
    --   (j,k,j,i,j,k) --[4 steps fixing head j]--> (j,i,j,k,j,i) --[headBraid j i]--> (i,j,i,k,j,i)!!
    -- AND steps 7..10 go from (k,j,k,i,j,k) to (i,k,j,i,k,j) with step 10 = headComm k i!
    --   (k,j,k,i,j,k) --[3 steps fixing head k]--> (k,i,j,i,k,j) --[headComm k i]--> (i,k,j,i,k,j)!!
    -- AND steps 11..14 go from (i,k,j,i,k,j) to (i,j,i,k,j,i) ALL FIXING HEAD i!!
    ∃ (u₁ u₂ : List (Fin m)) (ρ₁ : BraidPath m w₁ (i :: u₁)) (ρ₂ : BraidPath m w₂ (i :: u₂))
      (q : BraidPath m u₁ u₂),
      IsHeadRetract i w₁ u₁ ρ₁ ∧ IsHeadRetract i w₂ u₂ ρ₂ ∧
      PathHomotopy m (ρ₁.append (q.mapCons i))
        ((BraidPath.single (.headBraid j k hjk (i :: j :: k :: v))).append ρ₂) := by
  -- Define the exact segments of zamolodchikovLoop i j k hij hjk hik v!
  let e1 : BraidEdge m (i :: j :: i :: k :: j :: i :: v) (j :: i :: j :: k :: j :: i :: v) :=
    .headBraid i j hij (k :: j :: i :: v)
  let p25_tail : BraidPath m (i :: j :: k :: j :: i :: v) (k :: j :: i :: j :: k :: v) :=
    .cons (.cons i (.headBraid j k hjk (i :: v)))
    (BraidPath.cons (.headComm i k hik (j :: k :: i :: v))
    (.cons (.cons k (.cons i (.cons j (.headComm k i hik.symm v))))
    (BraidPath.single (.cons k (.headBraid i j hij (k :: v))))))
  let e6 : BraidEdge m (j :: k :: j :: i :: j :: k :: v) (k :: j :: k :: i :: j :: k :: v) :=
    .headBraid j k hjk (i :: j :: k :: v)
  let p79_tail : BraidPath m (j :: k :: i :: j :: k :: v) (i :: j :: i :: k :: j :: v) :=
    .cons (.cons j (.headComm k i hik.symm (j :: k :: v)))
    (.cons (.cons j (.cons i (.headBraid k j hjk.symm v)))
    (BraidPath.single (.headBraid j i hij.symm (k :: j :: v))))
  let e10 : BraidEdge m (k :: i :: j :: i :: k :: j :: v) (i :: k :: j :: i :: k :: j :: v) :=
    .headComm k i hik.symm (j :: i :: k :: j :: v)
  let p1114_tail : BraidPath m (k :: j :: i :: k :: j :: v) (j :: i :: k :: j :: i :: v) :=
    .cons (.cons k (.cons j (.headComm i k hik (j :: v))))
    (BraidPath.cons (.headBraid k j hjk.symm (i :: j :: v))
    (.cons (.cons j (.cons k (.headBraid j i hij.symm v)))
    (BraidPath.single (.cons j (.headComm k i hik.symm (j :: i :: v))))))
  -- Notice: zamolodchikovLoop = e1 :: (p25_tail.mapCons j) ++ (e6 :: (p79_tail.mapCons k) ++ (e10 :: p1114_tail.mapCons i))
  have hzam : PathHomotopy m
      (((BraidPath.single e1).append (p25_tail.mapCons j)).append
        (((BraidPath.single e6).append ((p79_tail.mapCons k).append (BraidPath.single e10))).append (p1114_tail.mapCons i))) .nil :=
    PathHomotopy.zamolodchikov14 i j k hij hjk hik v
  let ρ₁ : BraidPath m (j :: k :: j :: i :: j :: k :: v) (i :: j :: i :: k :: j :: i :: v) :=
    (p25_tail.rev.mapCons j).append (BraidPath.single (.headBraid j i hij.symm (k :: j :: i :: v)))
  let ρ₂ : BraidPath m (k :: j :: k :: i :: j :: k :: v) (i :: k :: j :: i :: k :: j :: v) :=
    (p79_tail.mapCons k).append (BraidPath.single e10)
  refine ⟨j :: i :: k :: j :: i :: v, k :: j :: i :: k :: j :: v, ρ₁, ρ₂, p1114_tail.rev,
    .braid j hij.symm _ _ p25_tail.rev,
    .comm k hik.symm _ _ p79_tail, ?_⟩
  -- Rotate hzam so that (e6 ++ ρ₂) is at the front!
  have hrot := hom_rotate_loop hzam
  -- hrot : ((e6 ++ ρ₂) ++ p1114_tail.mapCons i) ++ (e1 ++ p25_tail.mapCons j) ~ nil
  rw [BraidPath.append_assoc] at hrot
  -- Move ((p1114_tail.mapCons i) ++ (e1 ++ p25_tail.mapCons j)) to RHS?
  -- Better: (e6 ++ ρ₂) ~ ((p1114_tail.mapCons i) ++ (e1 ++ p25_tail.mapCons j)).rev!
  have hstep : PathHomotopy m
      (ρ₁.append (p1114_tail.rev.mapCons i))
      ((BraidPath.single e6).append ρ₂) := by
    apply hom_of_loop
    -- Need: (ρ₁ ++ p1114_tail.rev.mapCons i) ++ (e6 ++ ρ₂).rev ~ nil
    -- Wait: easier! Show ((e6 ++ ρ₂) ++ (p1114_tail.mapCons i)) ++ (e1 ++ p25_tail.mapCons j) ~ nil
    -- means ρ₁ = (e1 ++ p25_tail.mapCons j).rev!
    have hρ₁ : ρ₁ = ((BraidPath.single e1).append (p25_tail.mapCons j)).rev := by
      have hmap : ∀ {a b : List (Fin m)} (p : BraidPath m a b),
          (p.mapCons j).rev = p.rev.mapCons j := by
        intro a b p
        induction p with
        | nil => rfl
        | cons e' p' ihp =>
          simp [BraidPath.mapCons, BraidPath.rev, BraidPath.mapCons_append, ihp, BraidPath.single]
          rfl
      change (p25_tail.rev.mapCons j).append (BraidPath.single e1.symm) = (p25_tail.mapCons j).rev.append (BraidPath.single e1.symm)
      rw [hmap]
    have hq : p1114_tail.rev.mapCons i = (p1114_tail.mapCons i).rev := by
      have hmap : ∀ {a b : List (Fin m)} (p : BraidPath m a b),
          (p.mapCons i).rev = p.rev.mapCons i := by
        intro a b p
        induction p with
        | nil => rfl
        | cons e' p' ihp =>
          simp [BraidPath.mapCons, BraidPath.rev, BraidPath.mapCons_append, ihp, BraidPath.single]
          rfl
      exact (hmap p1114_tail).symm
    rw [hρ₁, hq]
    -- Now goal is: (A.rev ++ B.rev) ++ C.rev ~ nil where C ++ (B ++ A) ~ nil!
    -- Wait: let A = e1 ++ p25_tail.mapCons j, B = p1114_tail.mapCons i, C = e6 ++ ρ₂.
    -- hrot says: C ++ (B ++ A) ~ nil!
    -- We want: (A.rev ++ B.rev) ++ C.rev ~ nil!
    -- Cancel on the left by C ++ (B ++ A):
    -- Wait: (A.rev ++ B.rev) ++ C.rev = (C ++ (B ++ A)).rev? Let's prove rev_append!
    have hrev_app : ∀ {x y z : List (Fin m)} (p : BraidPath m x y) (q : BraidPath m y z),
        (p.append q).rev = q.rev.append p.rev := by
      intro x y z p q
      induction p with
      | nil => simp [BraidPath.append, BraidPath.rev, BraidPath.append_nil]
      | cons e' p' ihp =>
        simp [BraidPath.append, BraidPath.rev, ihp, BraidPath.append_assoc]
    rw [← hrev_app, ← hrev_app]
    exact hom_rev_loop hrot
  exact hstep

-- Local A_3 square for headComm k i with s₀ = j (dist i j = 1, dist j k = 1, dist i k = 2).
-- Directly extracted from the SAME zamolodchikovLoop (step 10 = headComm k i)!
private lemma a3_headComm_square {m : Nat} (i j k : Fin m)
    (hij : Adj i j) (hjk : Adj j k) (hik : NonAdj i k) (v : List (Fin m)) :
    let w₁ := k :: i :: j :: i :: k :: j :: v
    let w₂ := i :: k :: j :: i :: k :: j :: v
    ∃ (u₁ u₂ : List (Fin m)) (ρ₁ : BraidPath m w₁ (j :: u₁)) (ρ₂ : BraidPath m w₂ (j :: u₂))
      (q : BraidPath m u₁ u₂),
      IsHeadRetract j w₁ u₁ ρ₁ ∧ IsHeadRetract j w₂ u₂ ρ₂ ∧
      PathHomotopy m (ρ₁.append (q.mapCons j))
        ((BraidPath.single (.headComm k i hik.symm (j :: i :: k :: j :: v))).append ρ₂) := by
  let e1 : BraidEdge m (i :: j :: i :: k :: j :: i :: v) (j :: i :: j :: k :: j :: i :: v) :=
    .headBraid i j hij (k :: j :: i :: v)
  let p25_tail : BraidPath m (i :: j :: k :: j :: i :: v) (k :: j :: i :: j :: k :: v) :=
    .cons (.cons i (.headBraid j k hjk (i :: v)))
    (BraidPath.cons (.headComm i k hik (j :: k :: i :: v))
    (.cons (.cons k (.cons i (.cons j (.headComm k i hik.symm v))))
    (BraidPath.single (.cons k (.headBraid i j hij (k :: v))))))
  let e6 : BraidEdge m (j :: k :: j :: i :: j :: k :: v) (k :: j :: k :: i :: j :: k :: v) :=
    .headBraid j k hjk (i :: j :: k :: v)
  let p79_tail : BraidPath m (j :: k :: i :: j :: k :: v) (i :: j :: i :: k :: j :: v) :=
    .cons (.cons j (.headComm k i hik.symm (j :: k :: v)))
    (.cons (.cons j (.cons i (.headBraid k j hjk.symm v)))
    (BraidPath.single (.headBraid j i hij.symm (k :: j :: v))))
  let e10 : BraidEdge m (k :: i :: j :: i :: k :: j :: v) (i :: k :: j :: i :: k :: j :: v) :=
    .headComm k i hik.symm (j :: i :: k :: j :: v)
  let p1114_tail : BraidPath m (k :: j :: i :: k :: j :: v) (j :: i :: k :: j :: i :: v) :=
    .cons (.cons k (.cons j (.headComm i k hik (j :: v))))
    (BraidPath.cons (.headBraid k j hjk.symm (i :: j :: v))
    (.cons (.cons j (.cons k (.headBraid j i hij.symm v)))
    (BraidPath.single (.cons j (.headComm k i hik.symm (j :: i :: v))))))
  have hzam : PathHomotopy m
      ((((BraidPath.single e1).append (p25_tail.mapCons j)).append
        ((BraidPath.single e6).append (p79_tail.mapCons k))).append
        ((BraidPath.single e10).append (p1114_tail.mapCons i))) .nil :=
    PathHomotopy.zamolodchikov14 i j k hij hjk hik v
  -- ρ₁ : (k,i,j,i,k,j) --[p79_tail.rev.mapCons k]--> (k,j,k,i,j,k) --[e6.symm]--> (j,k,j,i,j,k)
  -- ρ₂ : (i,k,j,i,k,j) --[p1114_tail.mapCons i]--> (i,j,i,k,j,i) --[e1]--> (j,i,j,k,j,i)
  -- q  : p25_tail.rev : (k,j,i,j,k) -> (i,j,k,j,i)
  let ρ₁ : BraidPath m (k :: i :: j :: i :: k :: j :: v) (j :: k :: j :: i :: j :: k :: v) :=
    (p79_tail.rev.mapCons k).append (BraidPath.single (.headBraid k j hjk.symm (i :: j :: k :: v)))
  let ρ₂ : BraidPath m (i :: k :: j :: i :: k :: j :: v) (j :: i :: j :: k :: j :: i :: v) :=
    (p1114_tail.mapCons i).append (BraidPath.single e1)
  refine ⟨k :: j :: i :: j :: k :: v, i :: j :: k :: j :: i :: v, ρ₁, ρ₂, p25_tail.rev,
    .braid k hjk.symm _ _ p79_tail.rev,
    .braid i hij _ _ p1114_tail, ?_⟩
  have hmap_rev : ∀ (s : Fin m) {a b : List (Fin m)} (p : BraidPath m a b),
      (p.mapCons s).rev = p.rev.mapCons s := by
    intro s a b p
    induction p with
    | nil => rfl
    | cons e' p' ihp =>
      simp [BraidPath.mapCons, BraidPath.rev, BraidPath.mapCons_append, ihp, BraidPath.single]
      rfl
  have hrev_app : ∀ {x y z : List (Fin m)} (p : BraidPath m x y) (q : BraidPath m y z),
      (p.append q).rev = q.rev.append p.rev := by
    intro x y z p q
    induction p with
    | nil => simp [BraidPath.append, BraidPath.rev, BraidPath.append_nil]
    | cons e' p' ihp =>
      simp [BraidPath.append, BraidPath.rev, ihp, BraidPath.append_assoc]
  -- Rotate hzam to put (e10 ++ p1114_tail.mapCons i ++ e1) first!
  -- First re-associate hzam: e1 ++ (p25 ++ (e6 ++ p79) ++ (e10 ++ p1114)) ~ nil
  rw [BraidPath.append_assoc, BraidPath.append_assoc, BraidPath.append_assoc] at hzam
  have hrot1 := hom_rotate_loop hzam
  have hrot1' : PathHomotopy m
      (((p25_tail.mapCons j).append ((BraidPath.single e6).append (p79_tail.mapCons k))).append
        ((BraidPath.single e10).append ρ₂)) .nil := by
    simpa only [ρ₂, BraidPath.append_assoc] using hrot1
  have hrot2 := hom_rotate_loop hrot1'
  have hρ₁ : ρ₁ = ((BraidPath.single e6).append (p79_tail.mapCons k)).rev := by
    change (p79_tail.rev.mapCons k).append (BraidPath.single e6.symm) = (p79_tail.mapCons k).rev.append (BraidPath.single e6.symm)
    rw [hmap_rev]
  apply hom_of_loop
  rw [hρ₁, ← hmap_rev j p25_tail, ← hrev_app, ← hrev_app]
  exact hom_rev_loop hrot2

-- Local A_2 x A_1 square for headBraid t t' with s₀ = k (distant from both t, t').
private lemma a2a1_headBraid_square {m : Nat} (t t' k : Fin m)
    (htt' : Adj t t') (htk : NonAdj t k) (ht'k : NonAdj t' k) (v : List (Fin m)) :
    let w₁ := t :: t' :: t :: k :: v
    let w₂ := t' :: t :: t' :: k :: v
    ∃ (u₁ u₂ : List (Fin m)) (ρ₁ : BraidPath m w₁ (k :: u₁)) (ρ₂ : BraidPath m w₂ (k :: u₂))
      (q : BraidPath m u₁ u₂),
      IsHeadRetract k w₁ u₁ ρ₁ ∧ IsHeadRetract k w₂ u₂ ρ₂ ∧
      PathHomotopy m (ρ₁.append (q.mapCons k))
        ((BraidPath.single (.headBraid t t' htt' (k :: v))).append ρ₂) := by
  let α₁ : BraidPath m (t' :: t :: k :: v) (k :: t' :: t :: v) :=
    .cons (.cons t' (.headComm t k htk v)) (BraidPath.single (.headComm t' k ht'k (t :: v)))
  let α₂ : BraidPath m (t :: t' :: k :: v) (k :: t :: t' :: v) :=
    .cons (.cons t (.headComm t' k ht'k v)) (BraidPath.single (.headComm t k htk (t' :: v)))
  refine ⟨t :: t' :: t :: v, t' :: t :: t' :: v,
    (α₁.mapCons t).append (BraidPath.single (.headComm t k htk (t' :: t :: v))),
    (α₂.mapCons t').append (BraidPath.single (.headComm t' k ht'k (t :: t' :: v))),
    .single (.headBraid t t' htt' v),
    .comm t htk _ _ α₁, .comm t' ht'k _ _ α₂, ?_⟩
  exact .symm (.braidCommOctagon t t' k htt' htk ht'k v)

-- Local A_2 x A_1 square for headComm t k with s₀ = t' (Adj t t', NonAdj t k, NonAdj t' k).
private lemma a2a1_headComm_square {m : Nat} (t t' k : Fin m)
    (htt' : Adj t t') (htk : NonAdj t k) (ht'k : NonAdj t' k) (v : List (Fin m)) :
    let w₁ := k :: t :: t' :: t :: v
    let w₂ := t :: k :: t' :: t :: v
    ∃ (u₁ u₂ : List (Fin m)) (ρ₁ : BraidPath m w₁ (t' :: u₁)) (ρ₂ : BraidPath m w₂ (t' :: u₂))
      (q : BraidPath m u₁ u₂),
      IsHeadRetract t' w₁ u₁ ρ₁ ∧ IsHeadRetract t' w₂ u₂ ρ₂ ∧
      PathHomotopy m (ρ₁.append (q.mapCons t'))
        ((BraidPath.single (.headComm k t htk.symm (t' :: t :: v))).append ρ₂) := by
  -- From braidCommOctagon t t' k:
  -- Left:  (t,t',t,k) --[braid]--> (t',t,t',k) --[3 comms]--> (k,t',t,t')
  -- Right: (t,t',t,k) --[2 comms fixing t]--> (t,k,t',t) --[headComm t k]--> (k,t,t',t) --[braid fixing k]--> (k,t',t,t')
  -- Invert Left and Right to read from (k,t,t',t) -> (t,k,t',t)!
  let α₁ : BraidPath m (t :: t' :: t :: v) (t' :: t :: t' :: v) :=
    .single (.headBraid t t' htt' v)
  let α₂ : BraidPath m (k :: t' :: t :: v) (t' :: t :: k :: v) :=
    .cons (.headComm k t' ht'k.symm (t :: v)) (BraidPath.single (.cons t' (.headComm k t htk.symm v)))
  let q : BraidPath m (k :: t :: t' :: v) (t :: t' :: k :: v) :=
    .cons (.headComm k t htk.symm (t' :: v)) (BraidPath.single (.cons t (.headComm k t' ht'k.symm v)))
  refine ⟨k :: t :: t' :: v, t :: t' :: k :: v,
    (α₁.mapCons k).append (BraidPath.single (.headComm k t' ht'k.symm (t :: t' :: v))),
    (α₂.mapCons t).append (BraidPath.single (.headBraid t t' htt' (k :: v))),
    q,
    .comm k ht'k.symm _ _ α₁, .braid t htt' _ _ α₂, ?_⟩
  -- Let hoct : braidCommOctLeft t t' k htt' htk ht'k v ~ braidCommOctRight t t' k htt' htk ht'k v
  have hoct := PathHomotopy.braidCommOctagon t t' k htt' htk ht'k v
  -- Split Left = eB :: (q.rev.mapCons t' ++ eK.symm) -- wait:
  -- Left  = headBraid t t' :: (t',t,t',k) --[q.rev.mapCons t']--> (t',k,t,t') --[headComm t' k]--> (k,t',t,t')
  -- Right = (α₂.rev.mapCons t) ++ (headComm t k :: (k,t,t',t) --[α₁.mapCons k]--> (k,t',t,t'))
  let eB : BraidEdge m (t :: t' :: t :: k :: v) (t' :: t :: t' :: k :: v) := .headBraid t t' htt' (k :: v)
  let eK : BraidEdge m (k :: t' :: t :: t' :: v) (t' :: k :: t :: t' :: v) := .headComm k t' ht'k.symm (t :: t' :: v)
  let eC : BraidEdge m (k :: t :: t' :: t :: v) (t :: k :: t' :: t :: v) := .headComm k t htk.symm (t' :: t :: v)
  have hL : braidCommOctLeft t t' k htt' htk ht'k v =
      (BraidPath.single eB).append ((q.rev.mapCons t').append (BraidPath.single eK.symm)) := rfl
  have hR : braidCommOctRight t t' k htt' htk ht'k v =
      (α₂.rev.mapCons t).append ((BraidPath.single eC.symm).append (α₁.mapCons k)) := rfl
  rw [hL, hR] at hoct
  -- hoct : eB ++ (q.rev.mapCons t' ++ eK.symm) ~ α₂.rev.mapCons t ++ (eC.symm ++ α₁.mapCons k)
  -- Move α₂.rev.mapCons t to left (as α₂.mapCons t) and eK.symm to right (as eK):
  have hmap_rev : ∀ (s : Fin m) {a b : List (Fin m)} (p : BraidPath m a b),
      (p.mapCons s).rev = p.rev.mapCons s := by
    intro s a b p
    induction p with
    | nil => rfl
    | cons e' p' ihp =>
      simp [BraidPath.mapCons, BraidPath.rev, BraidPath.mapCons_append, ihp, BraidPath.single]
      rfl
  have hrev_rev : ∀ {a b : List (Fin m)} (p : BraidPath m a b), p.rev.rev = p := by
    intro a b p
    induction p with
    | nil => rfl
    | cons e' p' ihp =>
      have hrev_app : ∀ {x y z : List (Fin m)} (p1 : BraidPath m x y) (p2 : BraidPath m y z),
          (p1.append p2).rev = p2.rev.append p1.rev := by
        intro x y z p1 p2
        induction p1 with
        | nil => simp [BraidPath.append, BraidPath.rev, BraidPath.append_nil]
        | cons e1 p1' ih1 => simp [BraidPath.append, BraidPath.rev, ih1, BraidPath.append_assoc]
      simp [BraidPath.rev, hrev_app, ihp, BraidPath.single, BraidEdge.symm_symm, BraidPath.append]
  -- Move eC.symm ++ α₁.mapCons k from hoct:
  have h1 : PathHomotopy m
      (((α₂.mapCons t).append (BraidPath.single eB)).append ((q.rev.mapCons t').append (BraidPath.single eK.symm)))
      ((BraidPath.single eC.symm).append (α₁.mapCons k)) := by
    rw [BraidPath.append_assoc]
    have hm := hom_move_left (.symm hoct)
    rw [hmap_rev, hrev_rev] at hm
    exact .symm hm
  -- Now h1 : ρ₂ ++ (q.rev.mapCons t' ++ eK.symm) ~ eC.symm ++ α₁.mapCons k
  -- Multiply on left by eC and on right by eK:
  have h2 : PathHomotopy m
      (((BraidPath.single eC).append ((α₂.mapCons t).append (BraidPath.single eB))).append ((q.rev.mapCons t').append (BraidPath.single eK.symm)))
      (α₁.mapCons k) := by
    rw [BraidPath.append_assoc]
    have hmul := PathHomotopy.congrAppend (.refl (BraidPath.single eC)) h1
    rw [← BraidPath.append_assoc (BraidPath.single eC)] at hmul
    exact .trans hmul (.congrAppend (.backtrack eC) (.refl _))
  -- Append eK on the right:
  have h3 : PathHomotopy m
      (((BraidPath.single eC).append ((α₂.mapCons t).append (BraidPath.single eB))).append (q.rev.mapCons t'))
      ((α₁.mapCons k).append (BraidPath.single eK)) := by
    have hmul := PathHomotopy.congrAppend h2 (.refl (BraidPath.single eK))
    rw [BraidPath.append_assoc, BraidPath.append_assoc] at hmul
    have hbk : PathHomotopy m ((BraidPath.single eK.symm).append (BraidPath.single eK)) .nil := by
      have := PathHomotopy.backtrack eK.symm
      rw [BraidEdge.symm_symm] at this
      exact this
    have hsimp : PathHomotopy m
        (((BraidPath.single eC).append ((α₂.mapCons t).append (BraidPath.single eB))).append
          ((q.rev.mapCons t').append ((BraidPath.single eK.symm).append (BraidPath.single eK))))
        (((BraidPath.single eC).append ((α₂.mapCons t).append (BraidPath.single eB))).append (q.rev.mapCons t')) := by
      have h0 := PathHomotopy.congrAppend (.refl (q.rev.mapCons t')) hbk
      rw [BraidPath.append_nil] at h0
      exact .congrAppend (.refl _) h0
    exact .trans (.symm hsimp) hmul
  -- Finally move q.rev.mapCons t' to the right (as q.mapCons t')!
  have h4 := hom_move_right h3
  rw [hmap_rev, hrev_rev] at h4
  exact .symm h4

-- Local A_1^3 square for headComm t t' with s₀ = k (pairwise non-adjacent).
private lemma a1a1a1_headComm_square {m : Nat} (t t' k : Fin m)
    (htt' : NonAdj t t') (htk : NonAdj t k) (ht'k : NonAdj t' k) (v : List (Fin m)) :
    let w₁ := t :: t' :: k :: v
    let w₂ := t' :: t :: k :: v
    ∃ (u₁ u₂ : List (Fin m)) (ρ₁ : BraidPath m w₁ (k :: u₁)) (ρ₂ : BraidPath m w₂ (k :: u₂))
      (q : BraidPath m u₁ u₂),
      IsHeadRetract k w₁ u₁ ρ₁ ∧ IsHeadRetract k w₂ u₂ ρ₂ ∧
      PathHomotopy m (ρ₁.append (q.mapCons k))
        ((BraidPath.single (.headComm t t' htt' (k :: v))).append ρ₂) := by
  let α₁ : BraidPath m (t' :: k :: v) (k :: t' :: v) := .single (.headComm t' k ht'k v)
  let α₂ : BraidPath m (t :: k :: v) (k :: t :: v) := .single (.headComm t k htk v)
  refine ⟨t :: t' :: v, t' :: t :: v,
    (α₁.mapCons t).append (BraidPath.single (.headComm t k htk (t' :: v))),
    (α₂.mapCons t').append (BraidPath.single (.headComm t' k ht'k (t :: v))),
    .single (.headComm t t' htt' v),
    .comm t htk _ _ α₁, .comm t' ht'k _ _ α₂, ?_⟩
  exact .symm (.commHexagon t t' k htt' htk ht'k v)

-- Main Single-Edge Compatibility Lemma (all cases!) assuming IH(< L).
private lemma headRetract_edge {m : Nat} {L : Nat}
    (ih : ∀ (w₁ w₂ : List (Fin m)) (p q : BraidPath m w₁ w₂),
      w₁.length < L → PathHomotopy m p q)
    {s₀ : Fin m} {w₁ w₂ u₁ u₂ : List (Fin m)}
    (e : BraidEdge m w₁ w₂) (hw₁ : w₁.length = L)
    {ρ₁ : BraidPath m w₁ (s₀ :: u₁)} {ρ₂ : BraidPath m w₂ (s₀ :: u₂)}
    (h₁ : IsHeadRetract s₀ w₁ u₁ ρ₁) (h₂ : IsHeadRetract s₀ w₂ u₂ ρ₂) :
    ∃ q : BraidPath m u₁ u₂, PathHomotopy m (ρ₁.append (q.mapCons s₀)) ((BraidPath.single e).append ρ₂) := by
  cases e with
  | @cons t v₁ v₂ e' =>
    -- Edge does not touch position 0!
    cases h₁ with
    | eq v₁ =>
      cases h₂ with
      | eq v₂ =>
        exact ⟨.single e', by rw [BraidPath.append_nil]; exact .refl _⟩
      | comm _ hn _ _ _ => exact False.elim (nonAdj_ne hn rfl)
      | braid _ ha _ _ _ => exact False.elim (adj_ne ha rfl)
    | comm _ hn _ r₁ α₁ =>
      cases h₂ with
      | eq _ => exact False.elim (nonAdj_ne hn rfl)
      | braid _ ha _ _ _ => exact False.elim (adj_not_nonAdj ha hn)
      | comm _ _ _ r₂ α₂ =>
        have hvL : v₁.length < L := by simp at hw₁; omega
        rcases braid_left_cancel (braidEquiv_trans (braidEquiv_symm ⟨α₁⟩) (braidEquiv_trans ⟨.single e'⟩ ⟨α₂⟩)) with ⟨β⟩
        have hα : PathHomotopy m (α₁.append (β.mapCons s₀)) (.cons e' α₂) := ih v₁ _ _ _ hvL
        refine ⟨β.mapCons t, ?_⟩
        rw [BraidPath.append_assoc]
        have hsq := hom_disjointComm_path t s₀ hn β
        have hstep1 : PathHomotopy m
            ((α₁.mapCons t).append ((BraidPath.single (.headComm t s₀ hn r₁)).append ((β.mapCons t).mapCons s₀)))
            ((α₁.mapCons t).append (((β.mapCons s₀).mapCons t).append (BraidPath.single (.headComm t s₀ hn r₂)))) :=
          .congrAppend (.refl _) hsq
        rw [← BraidPath.append_assoc (α₁.mapCons t) ((β.mapCons s₀).mapCons t), ← BraidPath.mapCons_append] at hstep1
        exact .trans hstep1 (.congrAppend (.mapCons t hα) (.refl _))
    | braid _ ha _ r₁ α₁ =>
      cases h₂ with
      | eq _ => exact False.elim (adj_ne ha rfl)
      | comm _ hn _ _ _ => exact False.elim (adj_not_nonAdj ha hn)
      | braid _ _ _ r₂ α₂ =>
        have hvL : v₁.length < L := by simp at hw₁; omega
        rcases braid_left_cancel (braid_left_cancel
            (braidEquiv_trans (braidEquiv_symm ⟨α₁⟩) (braidEquiv_trans ⟨.single e'⟩ ⟨α₂⟩))) with ⟨β⟩
        have hα : PathHomotopy m (α₁.append ((β.mapCons t).mapCons s₀)) (.cons e' α₂) := ih v₁ _ _ _ hvL
        refine ⟨(β.mapCons s₀).mapCons t, ?_⟩
        rw [BraidPath.append_assoc]
        have hsq := hom_disjointBraid_path t s₀ ha β
        have hstep1 : PathHomotopy m
            ((α₁.mapCons t).append ((BraidPath.single (.headBraid t s₀ ha r₁)).append (((β.mapCons s₀).mapCons t).mapCons s₀)))
            ((α₁.mapCons t).append ((((β.mapCons t).mapCons s₀).mapCons t).append (BraidPath.single (.headBraid t s₀ ha r₂)))) :=
          .congrAppend (.refl _) hsq
        rw [← BraidPath.append_assoc (α₁.mapCons t) (((β.mapCons t).mapCons s₀).mapCons t), ← BraidPath.mapCons_append] at hstep1
        exact .trans hstep1 (.congrAppend (.mapCons t hα) (.refl _))
  | headComm t t' htt' r =>
    -- Edge is headComm t t' at position 0!
    rcases Decidable.em (t = s₀) with ht | ht
    · -- t = s₀: trivial backtrack!
      subst ht
      have h1' : IsHeadRetract t (t :: t' :: r) (t' :: r) .nil := .eq (t' :: r)
      have h2' : IsHeadRetract t (t' :: t :: r) (t' :: r)
          ((BraidPath.nil.mapCons t').append (BraidPath.single (.headComm t' t htt'.symm r))) :=
        .comm t' htt'.symm (t :: r) r .nil
      exact headRetract_edge_transfer ih (.headComm t t' htt' r) hw₁ h₁ h₂ h1' h2' .nil
        (.symm (.backtrack (.headComm t t' htt' r)))
    · by_cases ht' : t' = s₀
      · -- t' = s₀: symmetric backtrack!
        subst ht'
        have h1' : IsHeadRetract t' (t :: t' :: r) (t :: r)
            ((BraidPath.nil.mapCons t).append (BraidPath.single (.headComm t t' htt' r))) :=
          .comm t htt' (t' :: r) r .nil
        have h2' : IsHeadRetract t' (t' :: t :: r) (t :: r) .nil := .eq (t :: r)
        exact headRetract_edge_transfer ih (.headComm t t' htt' r) hw₁ h₁ h₂ h1' h2' .nil
          (by rw [BraidPath.append_nil]; exact .refl _)
      · -- t ≠ s₀ and t' ≠ s₀: rank-3 case!
        -- Helper: if we have a tail path γ : r ~> prefix ++ z, commute γ past headComm t t'!
        have hTailLift : ∀ {r' u₁' u₂' : List (Fin m)} (γ : BraidPath m r r')
            {ρ₁' : BraidPath m (t :: t' :: r') (s₀ :: u₁')}
            {ρ₂' : BraidPath m (t' :: t :: r') (s₀ :: u₂')}
            (h₁' : IsHeadRetract s₀ (t :: t' :: r') u₁' ρ₁')
            (h₂' : IsHeadRetract s₀ (t' :: t :: r') u₂' ρ₂')
            (q' : BraidPath m u₁' u₂')
            (hsq' : PathHomotopy m (ρ₁'.append (q'.mapCons s₀))
              ((BraidPath.single (.headComm t t' htt' r')).append ρ₂')),
            ∃ q : BraidPath m u₁ u₂,
              PathHomotopy m (ρ₁.append (q.mapCons s₀))
                ((BraidPath.single (.headComm t t' htt' r)).append ρ₂) := by
          intro r' u₁' u₂' γ ρ₁' ρ₂' h₁' h₂' q' hsq'
          -- Prepend (γ.mapCons t').mapCons t to ρ₁' and (γ.mapCons t).mapCons t' to ρ₂'
          have h1_ext : ∃ ρ₁₀, IsHeadRetract s₀ (t :: t' :: r) u₁' ρ₁₀ ∧
              PathHomotopy m ρ₁₀ (((γ.mapCons t').mapCons t).append ρ₁') := by
            cases h₁' with
            | eq _ => exact False.elim (ht rfl)
            | comm _ hn _ r1 α1 =>
              refine ⟨(((γ.mapCons t').append α1).mapCons t).append (BraidPath.single (.headComm t s₀ hn r1)),
                .comm t hn _ r1 ((γ.mapCons t').append α1), ?_⟩
              rw [BraidPath.mapCons_append, BraidPath.append_assoc]; exact .refl _
            | braid _ ha _ r1 α1 =>
              refine ⟨(((γ.mapCons t').append α1).mapCons t).append (BraidPath.single (.headBraid t s₀ ha r1)),
                .braid t ha _ r1 ((γ.mapCons t').append α1), ?_⟩
              rw [BraidPath.mapCons_append, BraidPath.append_assoc]; exact .refl _
          have h2_ext : ∃ ρ₂₀, IsHeadRetract s₀ (t' :: t :: r) u₂' ρ₂₀ ∧
              PathHomotopy m ρ₂₀ (((γ.mapCons t).mapCons t').append ρ₂') := by
            cases h₂' with
            | eq _ => exact False.elim (ht' rfl)
            | comm _ hn _ r2 α2 =>
              refine ⟨(((γ.mapCons t).append α2).mapCons t').append (BraidPath.single (.headComm t' s₀ hn r2)),
                .comm t' hn _ r2 ((γ.mapCons t).append α2), ?_⟩
              rw [BraidPath.mapCons_append, BraidPath.append_assoc]; exact .refl _
            | braid _ ha _ r2 α2 =>
              refine ⟨(((γ.mapCons t).append α2).mapCons t').append (BraidPath.single (.headBraid t' s₀ ha r2)),
                .braid t' ha _ r2 ((γ.mapCons t).append α2), ?_⟩
              rw [BraidPath.mapCons_append, BraidPath.append_assoc]; exact .refl _
          rcases h1_ext with ⟨ρ₁₀, hρ₁₀, hE1⟩
          rcases h2_ext with ⟨ρ₂₀, hρ₂₀, hE2⟩
          apply headRetract_edge_transfer ih (.headComm t t' htt' r) hw₁ h₁ h₂ hρ₁₀ hρ₂₀ q'
          have hStep1 : PathHomotopy m (ρ₁₀.append (q'.mapCons s₀))
              (((γ.mapCons t').mapCons t).append ((BraidPath.single (.headComm t t' htt' r')).append ρ₂')) := by
            have h0 := PathHomotopy.congrAppend hE1 (.refl (q'.mapCons s₀))
            rw [BraidPath.append_assoc] at h0
            exact .trans h0 (.congrAppend (.refl _) hsq')
          rw [← BraidPath.append_assoc] at hStep1
          have hStep2 : PathHomotopy m
              ((((γ.mapCons t').mapCons t).append (BraidPath.single (.headComm t t' htt' r'))).append ρ₂')
              (((BraidPath.single (.headComm t t' htt' r)).append ((γ.mapCons t).mapCons t')).append ρ₂') :=
            .congrAppend (.symm (hom_disjointComm_path t t' htt' γ)) (.refl _)
          rw [BraidPath.append_assoc (BraidPath.single (.headComm t t' htt' r))] at hStep2
          exact .trans hStep1 (.trans hStep2 (.congrAppend (.refl _) (.symm hE2)))
        -- Now split on relation of s₀ with t and t'
        have hws₀ : BraidEquiv m (t :: t' :: r) (s₀ :: u₁) := ⟨ρ₁⟩
        rcases fin_trichotomy t s₀ with rfl | hts₀A | hts₀NA
        · exact False.elim (ht rfl)
        · rcases fin_trichotomy t' s₀ with rfl | ht's₀A | ht's₀NA
          · exact False.elim (ht' rfl)
          · -- Adj t s₀, Adj t' s₀, NonAdj t t' -> A_3 with s₀ in the middle!
            -- Extract r ≡ s₀ :: t :: t' :: s₀ :: z (actually t :: t' :: r ≡ t :: t' :: s₀ :: t :: t' :: s₀? No, w₁ = k :: i :: j :: i :: k :: j :: z!)
            -- Using k = t, i = t', j = s₀: w₁ = t :: t' :: s₀ :: t' :: t :: s₀ :: z!
            rcases braid_left_lcm_adj hts₀A hws₀ with ⟨z1, hz1, _⟩
            rcases braid_left_lcm_adj ht's₀A hz1 with ⟨z2, hrz2, htz1z2⟩
            rcases braid_left_lcm_nonAdj htt' htz1z2 with ⟨z3, hz1z3, htz2z3⟩
            rcases braid_left_lcm_adj hts₀A.symm htz2z3 with ⟨z, hz2z, _⟩
            -- Check: r ≡ s₀ :: t' :: z2 ≡ s₀ :: t' :: t :: s₀ :: z!
            have hr_eq : BraidEquiv m r (s₀ :: t' :: t :: s₀ :: z) :=
              braidEquiv_trans hrz2 (braidEquiv_mapCons s₀ (braidEquiv_mapCons t' hz2z))
            rcases hr_eq with ⟨γ⟩
            rcases a3_headComm_square t' s₀ t ht's₀A hts₀A.symm htt'.symm z with
              ⟨u₁', u₂', ρ₁', ρ₂', q', h₁', h₂', hsq'⟩
            exact hTailLift γ h₁' h₂' q' hsq'
          · -- Adj t s₀, NonAdj t' s₀, NonAdj t t' -> A_2 x A_1! (t', s₀, t -> comm with t', braid with t)
            -- Mirror of a2a1_headComm_square (use symmetry on t ↔ t')!
            rcases braid_left_lcm_adj hts₀A hws₀ with ⟨z1, hz1, _⟩
            rcases braid_left_lcm_nonAdj ht's₀NA hz1 with ⟨z, hrz, _⟩
            -- t' :: r ≡ s₀ :: t :: z1 => r ≡ s₀ :: z, t :: z1 ≡ t' :: z => actually r ≡ s₀ :: t :: z?
            -- Let's check: from hz1 : t' :: r ≡ s₀ :: t :: z1, NonAdj t' s₀ gives r ≡ s₀ :: z2 and t :: z1 ≡ t' :: z2.
            -- NonAdj t t' on t :: z1 ≡ t' :: z2 gives z2 ≡ t :: z!
            -- So r ≡ s₀ :: t :: z, meaning w₁ = t :: t' :: s₀ :: t :: z (which is w₂ of a2a1_headComm_square t s₀ t'!)
            rcases braid_left_lcm_nonAdj ht's₀NA hz1 with ⟨z2, hrz2, htz1z2⟩
            rcases braid_left_lcm_nonAdj htt' htz1z2 with ⟨z, _, hz2z⟩
            have hr_eq : BraidEquiv m r (s₀ :: t :: z) :=
              braidEquiv_trans hrz2 (braidEquiv_mapCons s₀ hz2z)
            rcases hr_eq with ⟨γ⟩
            rcases a2a1_headComm_square t s₀ t' hts₀A htt' ht's₀NA.symm z with
              ⟨u₂', u₁', ρ₂', ρ₁', q', h₂', h₁', hsq'⟩
            exact hTailLift γ h₁' h₂' q'.rev (headRetract_edge_symm hsq')
        · rcases fin_trichotomy t' s₀ with rfl | ht's₀A | ht's₀NA
          · exact False.elim (ht' rfl)
          · -- NonAdj t s₀, Adj t' s₀, NonAdj t t' -> A_2 x A_1 (direct a2a1_headComm_square t' s₀ t!)
            rcases braid_left_lcm_nonAdj hts₀NA hws₀ with ⟨z1, hz1, _⟩
            rcases braid_left_lcm_adj ht's₀A hz1 with ⟨z, hrz, _⟩
            -- r ≡ s₀ :: t' :: z, so w₁ = t :: t' :: s₀ :: t' :: z (wait: a2a1_headComm_square has w₁ = k :: t' :: s₀ :: t' :: z!)
            rcases hrz with ⟨γ⟩
            rcases a2a1_headComm_square t' s₀ t ht's₀A htt'.symm hts₀NA.symm z with
              ⟨u₁', u₂', ρ₁', ρ₂', q', h₁', h₂', hsq'⟩
            exact hTailLift γ h₁' h₂' q' hsq'
          · -- NonAdj t s₀, NonAdj t' s₀, NonAdj t t' -> A_1^3!
            rcases braid_left_lcm_nonAdj hts₀NA hws₀ with ⟨z1, hz1, _⟩
            rcases braid_left_lcm_nonAdj ht's₀NA hz1 with ⟨z, hrz, _⟩
            rcases hrz with ⟨γ⟩
            rcases a1a1a1_headComm_square t t' s₀ htt' hts₀NA ht's₀NA z with
              ⟨u₁', u₂', ρ₁', ρ₂', q', h₁', h₂', hsq'⟩
            exact hTailLift γ h₁' h₂' q' hsq'
  | headBraid t t' htt' r =>
    -- Edge is headBraid t t' at position 0!
    rcases Decidable.em (t = s₀) with ht | ht
    · subst ht
      have h1' : IsHeadRetract t (t :: t' :: t :: r) (t' :: t :: r) .nil := .eq (t' :: t :: r)
      have h2' : IsHeadRetract t (t' :: t :: t' :: r) (t' :: t :: r)
          ((BraidPath.nil.mapCons t').append (BraidPath.single (.headBraid t' t htt'.symm r))) :=
        .braid t' htt'.symm (t :: t' :: r) r .nil
      exact headRetract_edge_transfer ih (.headBraid t t' htt' r) hw₁ h₁ h₂ h1' h2' .nil
        (.symm (.backtrack (.headBraid t t' htt' r)))
    · by_cases ht' : t' = s₀
      · subst ht'
        have h1' : IsHeadRetract t' (t :: t' :: t :: r) (t :: t' :: r)
            ((BraidPath.nil.mapCons t).append (BraidPath.single (.headBraid t t' htt' r))) :=
          .braid t htt' (t' :: t :: r) r .nil
        have h2' : IsHeadRetract t' (t' :: t :: t' :: r) (t :: t' :: r) .nil := .eq (t :: t' :: r)
        exact headRetract_edge_transfer ih (.headBraid t t' htt' r) hw₁ h₁ h₂ h1' h2' .nil
          (by rw [BraidPath.append_nil]; exact .refl _)
      · -- t ≠ s₀ and t' ≠ s₀: rank-3 case!
        have hTailLift : ∀ {r' u₁' u₂' : List (Fin m)} (γ : BraidPath m r r')
            {ρ₁' : BraidPath m (t :: t' :: t :: r') (s₀ :: u₁')}
            {ρ₂' : BraidPath m (t' :: t :: t' :: r') (s₀ :: u₂')}
            (h₁' : IsHeadRetract s₀ (t :: t' :: t :: r') u₁' ρ₁')
            (h₂' : IsHeadRetract s₀ (t' :: t :: t' :: r') u₂' ρ₂')
            (q' : BraidPath m u₁' u₂')
            (hsq' : PathHomotopy m (ρ₁'.append (q'.mapCons s₀))
              ((BraidPath.single (.headBraid t t' htt' r')).append ρ₂')),
            ∃ q : BraidPath m u₁ u₂,
              PathHomotopy m (ρ₁.append (q.mapCons s₀))
                ((BraidPath.single (.headBraid t t' htt' r)).append ρ₂) := by
          intro r' u₁' u₂' γ ρ₁' ρ₂' h₁' h₂' q' hsq'
          have h1_ext : ∃ ρ₁₀, IsHeadRetract s₀ (t :: t' :: t :: r) u₁' ρ₁₀ ∧
              PathHomotopy m ρ₁₀ ((((γ.mapCons t).mapCons t').mapCons t).append ρ₁') := by
            cases h₁' with
            | eq _ => exact False.elim (ht rfl)
            | comm _ hn _ r1 α1 =>
              refine ⟨((((γ.mapCons t).mapCons t').append α1).mapCons t).append (BraidPath.single (.headComm t s₀ hn r1)),
                .comm t hn _ r1 (((γ.mapCons t).mapCons t').append α1), ?_⟩
              rw [BraidPath.mapCons_append, BraidPath.append_assoc]; exact .refl _
            | braid _ ha _ r1 α1 =>
              refine ⟨((((γ.mapCons t).mapCons t').append α1).mapCons t).append (BraidPath.single (.headBraid t s₀ ha r1)),
                .braid t ha _ r1 (((γ.mapCons t).mapCons t').append α1), ?_⟩
              rw [BraidPath.mapCons_append, BraidPath.append_assoc]; exact .refl _
          have h2_ext : ∃ ρ₂₀, IsHeadRetract s₀ (t' :: t :: t' :: r) u₂' ρ₂₀ ∧
              PathHomotopy m ρ₂₀ ((((γ.mapCons t').mapCons t).mapCons t').append ρ₂') := by
            cases h₂' with
            | eq _ => exact False.elim (ht' rfl)
            | comm _ hn _ r2 α2 =>
              refine ⟨((((γ.mapCons t').mapCons t).append α2).mapCons t').append (BraidPath.single (.headComm t' s₀ hn r2)),
                .comm t' hn _ r2 (((γ.mapCons t').mapCons t).append α2), ?_⟩
              rw [BraidPath.mapCons_append, BraidPath.append_assoc]; exact .refl _
            | braid _ ha _ r2 α2 =>
              refine ⟨((((γ.mapCons t').mapCons t).append α2).mapCons t').append (BraidPath.single (.headBraid t' s₀ ha r2)),
                .braid t' ha _ r2 (((γ.mapCons t').mapCons t).append α2), ?_⟩
              rw [BraidPath.mapCons_append, BraidPath.append_assoc]; exact .refl _
          rcases h1_ext with ⟨ρ₁₀, hρ₁₀, hE1⟩
          rcases h2_ext with ⟨ρ₂₀, hρ₂₀, hE2⟩
          apply headRetract_edge_transfer ih (.headBraid t t' htt' r) hw₁ h₁ h₂ hρ₁₀ hρ₂₀ q'
          have hStep1 : PathHomotopy m (ρ₁₀.append (q'.mapCons s₀))
              ((((γ.mapCons t).mapCons t').mapCons t).append ((BraidPath.single (.headBraid t t' htt' r')).append ρ₂')) := by
            have h0 := PathHomotopy.congrAppend hE1 (.refl (q'.mapCons s₀))
            rw [BraidPath.append_assoc] at h0
            exact .trans h0 (.congrAppend (.refl _) hsq')
          rw [← BraidPath.append_assoc] at hStep1
          have hStep2 : PathHomotopy m
              (((((γ.mapCons t).mapCons t').mapCons t).append (BraidPath.single (.headBraid t t' htt' r'))).append ρ₂')
              (((BraidPath.single (.headBraid t t' htt' r)).append (((γ.mapCons t').mapCons t).mapCons t')).append ρ₂') :=
            .congrAppend (.symm (hom_disjointBraid_path t t' htt' γ)) (.refl _)
          rw [BraidPath.append_assoc (BraidPath.single (.headBraid t t' htt' r))] at hStep2
          exact .trans hStep1 (.trans hStep2 (.congrAppend (.refl _) (.symm hE2)))
        have hws₀ : BraidEquiv m (t :: t' :: t :: r) (s₀ :: u₁) := ⟨ρ₁⟩
        rcases fin_trichotomy t s₀ with rfl | hts₀A | hts₀NA
        · exact False.elim (ht rfl)
        · rcases fin_trichotomy t' s₀ with rfl | ht's₀A | ht's₀NA
          · exact False.elim (ht' rfl)
          · -- Adj t s₀, Adj t' s₀, Adj t t': IMPOSSIBLE in type A!
            exfalso
            rcases hts₀A with h1 | h1 <;> rcases ht's₀A with h2 | h2 <;> rcases htt' with h3 | h3 <;> omega
          · -- Adj t s₀, NonAdj t' s₀, Adj t t' -> A_3 with t in the middle! (direct a3_headBraid_square s₀ t t'!)
            rcases braid_left_lcm_adj hts₀A hws₀ with ⟨z1, hz1, _⟩
            -- t' :: t :: r ≡ s₀ :: t :: z1
            rcases braid_left_lcm_nonAdj ht's₀NA hz1 with ⟨z2, htrz2, htz1z2⟩
            -- t :: r ≡ s₀ :: z2, t :: z1 ≡ t' :: z2
            rcases braid_left_lcm_adj hts₀A htrz2 with ⟨z3, hrz3, hz2z3⟩
            -- r ≡ s₀ :: t :: z3, z2 ≡ t :: s₀ :: z3
            have ht_z1 : BraidEquiv m (t :: z1) (t' :: t :: s₀ :: z3) :=
              braidEquiv_trans htz1z2 (braidEquiv_mapCons t' hz2z3)
            rcases braid_left_lcm_adj htt' ht_z1 with ⟨z4, _, hs₀z3z4⟩
            -- s₀ :: z3 ≡ t :: z4
            -- Wait: ht_z1 gives t :: z1 ≡ t' :: t :: s₀ :: z3 => z1 ≡ t' :: t :: z4 and t :: s₀ :: z3 ≡ t :: t' :: z4!
            -- Left-cancel t: s₀ :: z3 ≡ t' :: z4!
            have hs₀z3 : BraidEquiv m (s₀ :: z3) (t' :: z4) := braid_left_cancel hs₀z3z4
            rcases braid_left_lcm_nonAdj ht's₀NA.symm hs₀z3 with ⟨z, hz3z, _⟩
            have hr_eq : BraidEquiv m r (s₀ :: t :: t' :: z) :=
              braidEquiv_trans hrz3 (braidEquiv_mapCons s₀ (braidEquiv_mapCons t hz3z))
            rcases hr_eq with ⟨γ⟩
            rcases a3_headBraid_square s₀ t t' hts₀A.symm htt' ht's₀NA.symm z with
              ⟨u₁', u₂', ρ₁', ρ₂', q', h₁', h₂', hsq'⟩
            exact hTailLift γ h₁' h₂' q' hsq'
        · rcases fin_trichotomy t' s₀ with rfl | ht's₀A | ht's₀NA
          · exact False.elim (ht' rfl)
          · -- NonAdj t s₀, Adj t' s₀, Adj t t' -> A_3 with t' in the middle! (symm of a3_headBraid_square s₀ t' t!)
            have hws₀' : BraidEquiv m (t' :: t :: t' :: r) (s₀ :: u₂) := ⟨ρ₂⟩
            rcases braid_left_lcm_adj ht's₀A hws₀' with ⟨z1, hz1, _⟩
            rcases braid_left_lcm_nonAdj hts₀NA hz1 with ⟨z2, ht'rz2, ht'z1z2⟩
            rcases braid_left_lcm_adj ht's₀A ht'rz2 with ⟨z3, hrz3, hz2z3⟩
            have ht'_z1 : BraidEquiv m (t' :: z1) (t :: t' :: s₀ :: z3) :=
              braidEquiv_trans ht'z1z2 (braidEquiv_mapCons t hz2z3)
            rcases braid_left_lcm_adj htt'.symm ht'_z1 with ⟨z4, _, hs₀z3z4⟩
            have hs₀z3 : BraidEquiv m (s₀ :: z3) (t :: z4) := braid_left_cancel hs₀z3z4
            rcases braid_left_lcm_nonAdj hts₀NA.symm hs₀z3 with ⟨z, hz3z, _⟩
            have hr_eq : BraidEquiv m r (s₀ :: t' :: t :: z) :=
              braidEquiv_trans hrz3 (braidEquiv_mapCons s₀ (braidEquiv_mapCons t' hz3z))
            rcases hr_eq with ⟨γ⟩
            rcases a3_headBraid_square s₀ t' t ht's₀A.symm htt'.symm hts₀NA.symm z with
              ⟨u₂', u₁', ρ₂', ρ₁', q', h₂', h₁', hsq'⟩
            exact hTailLift γ h₁' h₂' q'.rev (headRetract_edge_symm hsq')
          · -- NonAdj t s₀, NonAdj t' s₀, Adj t t' -> A_2 x A_1!
            rcases braid_left_lcm_nonAdj hts₀NA hws₀ with ⟨z1, hz1, _⟩
            rcases braid_left_lcm_nonAdj ht's₀NA hz1 with ⟨z2, htrz2, _⟩
            rcases braid_left_lcm_nonAdj hts₀NA htrz2 with ⟨z, hrz, _⟩
            rcases hrz with ⟨γ⟩
            rcases a2a1_headBraid_square t t' s₀ htt' hts₀NA ht's₀NA z with
              ⟨u₁', u₂', ρ₁', ρ₂', q', h₁', h₂', hsq'⟩
            exact hTailLift γ h₁' h₂' q' hsq'

-- Lift edge compatibility to arbitrary paths p : BraidPath m w₁ w₂!
private lemma headRetract_path {m : Nat} {L : Nat}
    (ih : ∀ (w₁ w₂ : List (Fin m)) (p q : BraidPath m w₁ w₂),
      w₁.length < L → PathHomotopy m p q)
    {s₀ : Fin m} {w₁ w₂ : List (Fin m)} (p : BraidPath m w₁ w₂) :
    ∀ {u₁ u₂ : List (Fin m)}
      {ρ₁ : BraidPath m w₁ (s₀ :: u₁)} {ρ₂ : BraidPath m w₂ (s₀ :: u₂)},
      w₁.length = L →
      IsHeadRetract s₀ w₁ u₁ ρ₁ → IsHeadRetract s₀ w₂ u₂ ρ₂ →
      ∃ q : BraidPath m u₁ u₂, PathHomotopy m (ρ₁.append (q.mapCons s₀)) (p.append ρ₂) := by
  induction p with
  | nil =>
    intro u₁ u₂ ρ₁ ρ₂ hw₁ h₁ h₂
    exact headRetract_unique ih hw₁ h₁ h₂
  | cons e p' ihp =>
    intro u₁ u₂ ρ₁ ρ₂ hw₁ h₁ h₂
    have hw_mid : _ = L := (edge_length e).symm.trans hw₁
    have hmid_div : BraidEquiv m _ (s₀ :: u₂) := ⟨p'.append ρ₂⟩
    rcases headRetract_exists hmid_div with ⟨u_mid, ρ_mid, h_mid⟩
    rcases headRetract_edge ih e hw₁ h₁ h_mid with ⟨q₁, hq₁⟩
    rcases ihp hw_mid h_mid h₂ with ⟨q₂, hq₂⟩
    refine ⟨q₁.append q₂, ?_⟩
    rw [BraidPath.mapCons_append, ← BraidPath.append_assoc]
    have hA : PathHomotopy m ((ρ₁.append (q₁.mapCons s₀)).append (q₂.mapCons s₀))
        (((BraidPath.single e).append ρ_mid).append (q₂.mapCons s₀)) :=
      .congrAppend hq₁ (.refl _)
    rw [BraidPath.append_assoc (BraidPath.single e)] at hA
    exact .trans hA (.congrAppend (.refl (BraidPath.single e)) hq₂)

-- Full Deligne Generating-Cycles Theorem by strong induction on w.length!
private lemma deligne_all_paths :
    ∀ (L : Nat) (m : Nat) (w₁ w₂ : List (Fin m)) (p q : BraidPath m w₁ w₂),
      w₁.length = L → PathHomotopy m p q := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ihL =>
    intro m w₁ w₂ p q hw₁
    apply hom_of_loop
    -- Suffices to show any loop r : BraidPath m w₁ w₁ is homotopic to nil!
    let r := p.append q.rev
    change PathHomotopy m r .nil
    cases w₁ with
    | nil =>
      -- No edges leave []!
      cases r with
      | nil => exact .refl .nil
      | cons e _ => cases e
    | cons s₀ u₀ =>
      have ih : ∀ (a b : List (Fin m)) (p1 p2 : BraidPath m a b),
          a.length < L → PathHomotopy m p1 p2 :=
        fun a b p1 p2 ha => ihL a.length ha m a b p1 p2 rfl
      rcases headRetract_path ih r hw₁ (.eq u₀) (.eq u₀) with ⟨q₀, hq₀⟩
      -- hq₀ : nil.append (q₀.mapCons s₀) ~ r.append nil
      rw [BraidPath.append_nil] at hq₀
      have hu₀L : u₀.length < L := by simp at hw₁; omega
      have hq₀_nil : PathHomotopy m q₀ .nil := ih u₀ u₀ q₀ .nil hu₀L
      exact .trans (.symm hq₀) (.mapCons s₀ hq₀_nil)

private lemma deligne_theorem (m : Nat) (w : List (Fin m)) (p : BraidPath m w w) :
    PathHomotopy m p .nil :=
  deligne_all_paths w.length m w w p .nil rfl

-- ============================================================================
-- 4. Parts 3 & 4: Concrete Non-Degeneracy Witnesses
-- ============================================================================

-- Part 3: Knutson's 4-cycle is non-trivial in FreeHomotopy, yet trivial in PathHomotopy.
private def knutsonW1 : List (Fin 9) := [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩]
private def knutsonW2 : List (Fin 9) := [⟨2, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩]

private def knutsonEdgeWeight {w₁ w₂ : List (Fin 9)} (_ : BraidEdge 9 w₁ w₂) : Int :=
  if w₁ == knutsonW1 && w₂ == knutsonW2 then 1
  else if w₁ == knutsonW2 && w₂ == knutsonW1 then -1
  else 0

private def knutsonPathWeight {w₁ w₂ : List (Fin 9)} : BraidPath 9 w₁ w₂ → Int
  | .nil => 0
  | .cons e p => knutsonEdgeWeight e + knutsonPathWeight p

private lemma knutsonPathWeight_append {w₁ w₂ w₃ : List (Fin 9)}
    (p : BraidPath 9 w₁ w₂) (q : BraidPath 9 w₂ w₃) :
    knutsonPathWeight (p.append q) = knutsonPathWeight p + knutsonPathWeight q := by
  induction p with
  | nil => simp [BraidPath.append, knutsonPathWeight]
  | cons e p ih => simp [BraidPath.append, knutsonPathWeight, ih, Int.add_assoc]

private lemma knutsonEdgeWeight_symm {w₁ w₂ : List (Fin 9)} (e : BraidEdge 9 w₁ w₂) :
    knutsonEdgeWeight e + knutsonEdgeWeight e.symm = 0 := by
  unfold knutsonEdgeWeight
  rcases Decidable.em ((w₁ == knutsonW1 && w₂ == knutsonW2) = true) with h1 | h1
  · have h1' : w₁ = knutsonW1 ∧ w₂ = knutsonW2 := by
      simp [Bool.and_eq_true] at h1; exact h1
    rcases h1' with ⟨rfl, rfl⟩
    decide
  · rcases Decidable.em ((w₁ == knutsonW2 && w₂ == knutsonW1) = true) with h2 | h2
    · have h2' : w₁ = knutsonW2 ∧ w₂ = knutsonW1 := by
        simp [Bool.and_eq_true] at h2; exact h2
      rcases h2' with ⟨rfl, rfl⟩
      decide
    · have h3 : (w₂ == knutsonW1 && w₁ == knutsonW2) = false := by
        cases hc : (w₂ == knutsonW1 && w₁ == knutsonW2)
        · rfl
        · exfalso; apply h2; simp [Bool.and_eq_true] at hc ⊢; exact ⟨hc.2, hc.1⟩
      have h4 : (w₂ == knutsonW2 && w₁ == knutsonW1) = false := by
        cases hc : (w₂ == knutsonW2 && w₁ == knutsonW1)
        · rfl
        · exfalso; apply h1; simp [Bool.and_eq_true] at hc ⊢; exact ⟨hc.2, hc.1⟩
      simp [h1, h2, h3, h4]

private lemma knutsonPathWeight_freeHomotopy {w₁ w₂ : List (Fin 9)} {p q : BraidPath 9 w₁ w₂}
    (h : FreeHomotopy 9 p q) : knutsonPathWeight p = knutsonPathWeight q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrAppend _ _ ih1 ih2 => rw [knutsonPathWeight_append, knutsonPathWeight_append, ih1, ih2]
  | backtrack e =>
    change knutsonEdgeWeight e + (knutsonEdgeWeight e.symm + 0) = 0
    rw [Int.add_zero]
    exact knutsonEdgeWeight_symm e

private lemma knutson_witness :
    ¬ FreeHomotopy 9 knutson4Cycle .nil ∧ PathHomotopy 9 knutson4Cycle .nil := by
  refine ⟨?_, deligne_theorem 9 knutsonWord knutson4Cycle⟩
  intro h
  have hw := knutsonPathWeight_freeHomotopy h
  have h1 : knutsonPathWeight knutson4Cycle = 1 := by decide
  have h0 : knutsonPathWeight (BraidPath.nil (m := 9) (w := knutsonWord)) = 0 := rfl
  rw [h1, h0] at hw
  cases hw

-- Part 4: The A_3 Zamolodchikov 14-cycle on Delta_4 is NOT null-homotopic in PathHomotopyNoA3!
private def d4W1 : List (Fin 3) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
private def d4W2 : List (Fin 3) :=
  [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]

private def d4EdgeWeight {w₁ w₂ : List (Fin 3)} (_ : BraidEdge 3 w₁ w₂) : Int :=
  if w₁ == d4W1 && w₂ == d4W2 then 1
  else if w₁ == d4W2 && w₂ == d4W1 then -1
  else 0

private def d4PathWeight {w₁ w₂ : List (Fin 3)} : BraidPath 3 w₁ w₂ → Int
  | .nil => 0
  | .cons e p => d4EdgeWeight e + d4PathWeight p

private lemma d4PathWeight_append {w₁ w₂ w₃ : List (Fin 3)}
    (p : BraidPath 3 w₁ w₂) (q : BraidPath 3 w₂ w₃) :
    d4PathWeight (p.append q) = d4PathWeight p + d4PathWeight q := by
  induction p with
  | nil => simp [BraidPath.append, d4PathWeight]
  | cons e p ih => simp [BraidPath.append, d4PathWeight, ih, Int.add_assoc]

private lemma d4EdgeWeight_cons {s : Fin 3} {w₁ w₂ : List (Fin 3)} (e : BraidEdge 3 w₁ w₂) :
    d4EdgeWeight (.cons s e) = 0 := by
  unfold d4EdgeWeight
  have h1 : ((s :: w₁) == d4W1 && (s :: w₂) == d4W2) = false := by
    cases hc : ((s :: w₁) == d4W1 && (s :: w₂) == d4W2)
    · rfl
    · exfalso
      simp [Bool.and_eq_true, d4W1, d4W2] at hc
      have hs1 := congrArg Fin.val hc.1.1
      have hs2 := congrArg Fin.val hc.2.1
      omega
  have h2 : ((s :: w₁) == d4W2 && (s :: w₂) == d4W1) = false := by
    cases hc : ((s :: w₁) == d4W2 && (s :: w₂) == d4W1)
    · rfl
    · exfalso
      simp [Bool.and_eq_true, d4W1, d4W2] at hc
      have hs1 := congrArg Fin.val hc.1.1
      have hs2 := congrArg Fin.val hc.2.1
      omega
  simp [h1, h2]

private lemma d4PathWeight_mapCons (s : Fin 3) {w₁ w₂ : List (Fin 3)} (p : BraidPath 3 w₁ w₂) :
    d4PathWeight (p.mapCons s) = 0 := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp [BraidPath.mapCons, d4PathWeight, d4EdgeWeight_cons, ih]

private lemma d4EdgeWeight_symm {w₁ w₂ : List (Fin 3)} (e : BraidEdge 3 w₁ w₂) :
    d4EdgeWeight e + d4EdgeWeight e.symm = 0 := by
  unfold d4EdgeWeight
  rcases Decidable.em ((w₁ == d4W1 && w₂ == d4W2) = true) with h1 | h1
  · have h1' : w₁ = d4W1 ∧ w₂ = d4W2 := by simp [Bool.and_eq_true] at h1; exact h1
    rcases h1' with ⟨rfl, rfl⟩; decide
  · rcases Decidable.em ((w₁ == d4W2 && w₂ == d4W1) = true) with h2 | h2
    · have h2' : w₁ = d4W2 ∧ w₂ = d4W1 := by simp [Bool.and_eq_true] at h2; exact h2
      rcases h2' with ⟨rfl, rfl⟩; decide
    · have h3 : (w₂ == d4W1 && w₁ == d4W2) = false := by
        cases hc : (w₂ == d4W1 && w₁ == d4W2)
        · rfl
        · exfalso; apply h2; simp [Bool.and_eq_true] at hc ⊢; exact ⟨hc.2, hc.1⟩
      have h4 : (w₂ == d4W2 && w₁ == d4W1) = false := by
        cases hc : (w₂ == d4W2 && w₁ == d4W1)
        · rfl
        · exfalso; apply h1; simp [Bool.and_eq_true] at hc ⊢; exact ⟨hc.2, hc.1⟩
      simp [h1, h2, h3, h4]

private lemma no_edge_from_210 {v : List (Fin 3)}
    (e : BraidEdge 3 [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] v) : False := by
  cases e with
  | headComm i j h _ => rcases h with h | h <;> simp at h
  | cons _ e1 =>
    cases e1 with
    | headComm i j h _ => rcases h with h | h <;> simp at h
    | cons _ e2 =>
      cases e2 with
      | cons _ e3 => cases e3

private lemma d4EdgeWeight_headComm (i j : Fin 3) (h : NonAdj i j) (v : List (Fin 3)) :
    d4EdgeWeight (.headComm i j h v) = 0 := by
  unfold d4EdgeWeight
  have h1 : ((i :: j :: v) == d4W1 && (j :: i :: v) == d4W2) = false := by
    cases hc : ((i :: j :: v) == d4W1 && (j :: i :: v) == d4W2)
    · rfl
    · exfalso
      simp [Bool.and_eq_true, d4W1, d4W2] at hc
      have hi := congrArg Fin.val hc.1.1
      have hj := congrArg Fin.val hc.1.2.1
      rcases h with h | h <;> omega
  have h2 : ((i :: j :: v) == d4W2 && (j :: i :: v) == d4W1) = false := by
    cases hc : ((i :: j :: v) == d4W2 && (j :: i :: v) == d4W1)
    · rfl
    · exfalso
      simp [Bool.and_eq_true, d4W1, d4W2] at hc
      have hi := congrArg Fin.val hc.1.1
      have hj := congrArg Fin.val hc.1.2.1
      rcases h with h | h <;> omega
  simp [h1, h2]

private lemma d4EdgeWeight_headBraid_of_tail_edge (i j : Fin 3) (h : Adj i j)
    {v₁ v₂ : List (Fin 3)} (e : BraidEdge 3 v₁ v₂) :
    d4EdgeWeight (.headBraid i j h v₁) = 0 := by
  unfold d4EdgeWeight
  have h1 : ((i :: j :: i :: v₁) == d4W1 && (j :: i :: j :: v₁) == d4W2) = false := by
    cases hc : ((i :: j :: i :: v₁) == d4W1 && (j :: i :: j :: v₁) == d4W2)
    · rfl
    · exfalso
      simp [Bool.and_eq_true, d4W1, d4W2] at hc
      have hv : v₁ = [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := hc.1.2.2.2
      subst hv
      exact no_edge_from_210 e
  have h2 : ((i :: j :: i :: v₁) == d4W2 && (j :: i :: j :: v₁) == d4W1) = false := by
    cases hc : ((i :: j :: i :: v₁) == d4W2 && (j :: i :: j :: v₁) == d4W1)
    · rfl
    · exfalso
      simp [Bool.and_eq_true, d4W1, d4W2] at hc
      have hv : v₁ = [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := hc.1.2.2.2
      subst hv
      exact no_edge_from_210 e
  simp [h1, h2]

private lemma d4PathWeight_noA3 {w₁ w₂ : List (Fin 3)} {p q : BraidPath 3 w₁ w₂}
    (h : PathHomotopyNoA3 3 p q) : d4PathWeight p = d4PathWeight q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrAppend _ _ ih1 ih2 => rw [d4PathWeight_append, d4PathWeight_append, ih1, ih2]
  | mapCons s _ _ => rw [d4PathWeight_mapCons, d4PathWeight_mapCons]
  | backtrack e =>
    change d4EdgeWeight e + (d4EdgeWeight e.symm + 0) = 0
    rw [Int.add_zero]
    exact d4EdgeWeight_symm e
  | disjointComm i j h e =>
    change d4EdgeWeight (.headComm i j h _) + (d4EdgeWeight (.cons j (.cons i e)) + 0) =
      d4EdgeWeight (.cons i (.cons j e)) + (d4EdgeWeight (.headComm i j h _) + 0)
    rw [d4EdgeWeight_headComm, d4EdgeWeight_headComm, d4EdgeWeight_cons, d4EdgeWeight_cons]
  | disjointBraid i j h e =>
    change d4EdgeWeight (.headBraid i j h _) + (d4EdgeWeight (.cons j (.cons i (.cons j e))) + 0) =
      d4EdgeWeight (.cons i (.cons j (.cons i e))) + (d4EdgeWeight (.headBraid i j h _) + 0)
    rw [d4EdgeWeight_headBraid_of_tail_edge i j h e,
        d4EdgeWeight_headBraid_of_tail_edge i j h e.symm,
        d4EdgeWeight_cons, d4EdgeWeight_cons]
  | commHexagon i j k hij hik hjk _ =>
    exfalso
    rcases hij with h1 | h1 <;> rcases hik with h2 | h2 <;> rcases hjk with h3 | h3 <;> omega
  | braidCommOctagon i j k hij hik hjk _ =>
    exfalso
    rcases hij with h1 | h1 <;> rcases hik with h2 | h2 <;> rcases hjk with h3 | h3 <;> omega

private lemma delta4_witness : ¬ PathHomotopyNoA3 3 delta4Loop .nil := by
  intro h
  have hw := d4PathWeight_noA3 h
  have h1 : d4PathWeight delta4Loop = 1 := by decide
  have h0 : d4PathWeight (BraidPath.nil (m := 3) (w := delta4Word)) = 0 := rfl
  rw [h1, h0] at hw
  cases hw

end OMA.S_mo_432075

theorem OMA.solution : type_of% @OMA.S_mo_432075.main :=
  ⟨OMA.S_mo_432075.deligne_theorem,
   fun m s t u v h => OMA.S_mo_432075.leftDiv_all u.length m s t u v rfl h,
   OMA.S_mo_432075.knutson_witness,
   OMA.S_mo_432075.delta4_witness⟩
