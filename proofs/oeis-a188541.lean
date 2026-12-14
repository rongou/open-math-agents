import OMAStatements.S_oeis_a188541

open OMA.S_oeis_a188541

private def G (l : List ℕ) : Prop := ∀ x ∈ l.tail, x ≤ l.headI
private def E (l : List ℕ) : Prop := Even l.headI ∧ ∀ x ∈ l.tail, 2*x ≤ l.headI
private def V (n : ℕ) (p : List ℕ → Prop) (l : List ℕ) : Prop :=
  (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ p l
private def T (n : ℕ) (p : List ℕ → Prop) := {l // V n p l}

private def step (b : Bool) (l : List ℕ) : List ℕ ⊕ List ℕ :=
  if b then
    match l with
    | [] => Sum.inr []
    | h::t =>
      match t.reverse with
      | [] => Sum.inl [h+1]
      | k::r => if k = h then Sum.inr ((2*h)::r.reverse)
                else Sum.inl (h::(r.reverse ++ [k+1]))
  else Sum.inl (l ++ [1])

private def back : List ℕ ⊕ List ℕ → Bool × List ℕ
  | Sum.inr [] => (true, [])
  | Sum.inr (h::t) => (true, (h/2)::(t ++ [h/2]))
  | Sum.inl l =>
    match l.reverse with
    | [] => (false, [])
    | 0::r => (false, r.reverse)
    | 1::r => (false, r.reverse)
    | (k+2)::r => (true, r.reverse ++ [k+1])

private def W (n : ℕ) : List ℕ ⊕ List ℕ → Prop
  | Sum.inl l => V (n+1) G l
  | Sum.inr l => V n E l

private theorem forward (n : ℕ) (b : Bool) (l : List ℕ) (hv : V n G l) :
    W n (step b l) ∧ back (step b l) = (b,l) := by
  cases l with
  | nil =>
    simp [V,G] at hv
    subst n
    cases b <;> simp [step, back, W, V, G, E]
  | cons h t =>
    cases b with
    | false =>
      simp [V,G,or_imp,forall_and] at hv
      simp [step,back,W,V,G,List.reverse_append,hv,or_imp,forall_and]
      exact ⟨hv.1.2, by have := hv.2.1; omega, hv.2.2, hv.1.1⟩
    | true =>
      induction t using List.reverseRecOn with
      | nil =>
        simp [V,G] at hv
        cases h with
        | zero => simp at hv
        | succ h =>
          have hs := hv.2
          subst n
          simp [step,back,W,V,G]
      | append_singleton m k ih =>
        simp [V,G,List.sum_append,or_imp,forall_and] at hv
        by_cases hk : k = h
        · subst k
          have ht : ∀ x ∈ m, 2*x ≤ 2*h := by
            intro x hx
            have := hv.2.2.1 x hx
            omega
          simp [step,back,W,V,E,List.reverse_append,List.sum_append,hv,ht,or_imp,forall_and]
          exact ⟨hv.1.2.1, by have := hv.2.1; omega, hv.2.2.1⟩
        · cases k with
          | zero => simp at hv
          | succ k =>
            have hk' : k+1+1 ≤ h := by omega
            simp [step,back,W,V,G,List.reverse_append,List.sum_append,hv,hk,hk',or_imp,forall_and]
            exact ⟨hv.1.2.1, by have := hv.2.1; omega, hv.2.2.1⟩

private theorem backward (n : ℕ) (s : List ℕ ⊕ List ℕ) (hv : W n s) :
    V n G (back s).2 ∧ step (back s).1 (back s).2 = s := by
  cases s with
  | inr l =>
    cases l with
    | nil => simpa [W,V,E,G,step,back] using hv
    | cons h t =>
      simp [W,V,E] at hv
      obtain ⟨f,hf⟩ := hv.2.2.1
      have he : h = 2*f := by omega
      subst h
      have hp : 0 < f := by omega
      have hd : (f+f)/2 = f := by omega
      have ht : ∀ x ∈ t, x ≤ f := by
        intro x hx
        have := hv.2.2.2 x hx
        omega
      simp [step,back,V,G,List.reverse_append,List.sum_append,hv,hd,hp,ht,he,or_imp,forall_and]
      exact ⟨hv.1.2, by have := hv.2.1; omega, ht⟩
  | inl l =>
    induction l using List.reverseRecOn with
    | nil => simp [W,V] at hv
    | append_singleton m k ih =>
      cases m with
      | nil =>
        simp [W,V,G] at hv
        cases k with
        | zero => simp at hv
        | succ k =>
          cases k with
          | zero => simp [back,step,V,G] at *; omega
          | succ k =>
            simp [back,step,V,G] at *
            omega
      | cons h t =>
        simp [W,V,G,List.sum_append,or_imp,forall_and] at hv
        cases k with
        | zero => simp at hv
        | succ k =>
          cases k with
          | zero =>
            simp [back,step,V,G,List.reverse_append,hv,hv.1.2.1,hv.2.2.1,or_imp,forall_and]
            exact ⟨hv.1.2.1, by have := hv.2.1; omega, hv.2.2.1⟩
          | succ k =>
            have hk : k+1 ≠ h := by omega
            simp [back,step,V,G,List.reverse_append,List.sum_append,hv,hv.1.2.1,hv.2.2.1,hk,or_imp,forall_and]
            exact ⟨hv.1.2.1, by have := hv.2.1; omega, hv.2.2.1, by have := hv.2.2.2; omega⟩

private def equivT (n : ℕ) (p : List ℕ → Prop) :
    T n p ≃ {c : Composition n // p c.blocks} where
  toFun l := ⟨⟨l.1, l.2.1 _, l.2.2.1⟩, l.2.2.2⟩
  invFun c := ⟨c.1.blocks, fun _ hx => c.1.blocks_pos hx, c.1.blocks_sum, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def equivW (n : ℕ) : {s // W n s} ≃ T (n+1) G ⊕ T n E where
  toFun
    | ⟨Sum.inl l,h⟩ => Sum.inl ⟨l,h⟩
    | ⟨Sum.inr l,h⟩ => Sum.inr ⟨l,h⟩
  invFun
    | Sum.inl l => ⟨Sum.inl l.1,l.2⟩
    | Sum.inr l => ⟨Sum.inr l.1,l.2⟩
  left_inv := by rintro ⟨l,h⟩; cases l <;> rfl
  right_inv := by intro l; cases l <;> rfl

private def equivRaw (n : ℕ) : Bool × T n G ≃ {s // W n s} where
  toFun x := ⟨step x.1 x.2.1, (forward n x.1 x.2.1 x.2.2).1⟩
  invFun x := ((back x.1).1, ⟨(back x.1).2, (backward n x.1 x.2).1⟩)
  left_inv x := by
    have h := (forward n x.1 x.2.1 x.2.2).2
    apply Prod.ext
    · exact congrArg (fun p : Bool × List ℕ => p.1) h
    · apply Subtype.ext
      exact congrArg (fun p : Bool × List ℕ => p.2) h
  right_inv x := Subtype.ext (backward n x.1 x.2).2

theorem OMA.solution : type_of% @OMA.S_oeis_a188541.main := by
  intro n
  classical
  letI : Fintype (T n G) := Fintype.ofEquiv _ (equivT n G).symm
  letI : Fintype (T (n+1) G) := Fintype.ofEquiv _ (equivT (n+1) G).symm
  letI : Fintype (T n E) := Fintype.ofEquiv _ (equivT n E).symm
  have h := Fintype.card_congr ((equivRaw n).trans (equivW n))
  rw [Fintype.card_prod, Fintype.card_sum] at h
  have h1 := Fintype.card_congr (equivT n G)
  have h2 := Fintype.card_congr (equivT (n+1) G)
  have h3 := Fintype.card_congr (equivT n E)
  rw [Fintype.card_subtype] at h1 h2 h3
  have h1' : Fintype.card (T n G) = a079500 n := by
    rw [h1]
    unfold a079500
    congr 1
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have h2' : Fintype.card (T (n+1) G) = a079500 (n+1) := by
    rw [h2]
    unfold a079500
    congr 1
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have h3' : Fintype.card (T n E) = evenHeadCount n := by
    rw [h3]
    unfold evenHeadCount
    congr 1
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  simp only [Fintype.card_bool, h1', h2', h3'] at h
  unfold a188541
  omega
