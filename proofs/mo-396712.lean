import OMAStatements.S_mo_396712

open OMA.S_mo_396712

namespace OMA.P_mo_396712

def sat (P : Prop) : (ℕ → ℕ) → Form → Prop
  | e, .aEq t u => termVal e t = termVal e u
  | e, .aNeq t u => termVal e t ≠ termVal e u
  | _, .triv => True
  | e, .conj φ ψ => sat P e φ ∧ sat P e ψ
  | e, .imp φ ψ => sat P e φ → sat P e ψ
  | e, .allB k φ => ∀ i : ℕ, i < k → sat P (shiftEnv e i) φ
  | e, .exB k φ => ∃ i : ℕ, i < k ∧ sat P (shiftEnv e i) φ
  | e, .allU φ => ∀ i : ℕ, sat P (shiftEnv e i) φ
  | e, .exU φ => ∃ i : ℕ, sat P (shiftEnv e i) φ
  | _, .stepR _ _ _ _ => P
  | _, .lenR _ _ => P
  | _, .concatR _ _ _ => P
  | _, .polyR _ _ _ => P

def ins (e : ℕ → ℕ) (i v : ℕ) : ℕ → ℕ :=
  fun j => if j < i then e j else if j = i then v else e (j - 1)

lemma termVal_subst (s : Term) (i : ℕ) (t : Term) (e : ℕ → ℕ) :
    termVal e (substTerm s i t) = termVal (ins e i (termVal e t)) s := by
  induction s with
  | var j =>
    unfold substTerm
    split_ifs <;> simp [termVal, ins, *]
  | zero => rfl
  | succ v ih => simp [substTerm, termVal, ih]
  | plus a b iha ihb => simp [substTerm, termVal, iha, ihb]
  | times a b iha ihb => simp [substTerm, termVal, iha, ihb]

lemma termVal_lift (s : Term) (k : ℕ) (e : ℕ → ℕ) :
    termVal e (liftTerm s k) = termVal (fun j => e (if k ≤ j then j + 1 else j)) s := by
  induction s with
  | var j =>
    unfold liftTerm
    split_ifs with h1 <;> simp [termVal, h1]
  | zero => rfl
  | succ v ih => simp [liftTerm, termVal, ih]
  | plus a b iha ihb => simp [liftTerm, termVal, iha, ihb]
  | times a b iha ihb => simp [liftTerm, termVal, iha, ihb]

lemma shift_lift (e : ℕ → ℕ) (k i : ℕ) :
    (fun j => shiftEnv e i (if k + 1 ≤ j then j + 1 else j)) =
      shiftEnv (fun j => e (if k ≤ j then j + 1 else j)) i := by
  funext j
  rcases j with _ | j
  · simp [shiftEnv]
  · by_cases h : k ≤ j
    · have h' : k + 1 ≤ j + 1 := by omega
      simp [shiftEnv, h, h']
    · have h' : ¬ (k + 1 ≤ j + 1) := by omega
      simp [shiftEnv, h, h']

lemma sat_lift (P : Prop) (φ : Form) : ∀ (k : ℕ) (e : ℕ → ℕ),
    sat P e (liftForm φ k) ↔ sat P (fun j => e (if k ≤ j then j + 1 else j)) φ := by
  induction φ with
  | aEq t u => intro k e; simp [liftForm, sat, termVal_lift]
  | aNeq t u => intro k e; simp [liftForm, sat, termVal_lift]
  | triv => intro k e; simp [liftForm, sat]
  | conj φ ψ ih1 ih2 => intro k e; simp [liftForm, sat, ih1, ih2]
  | imp φ ψ ih1 ih2 => intro k e; simp [liftForm, sat, ih1, ih2]
  | allB n φ ih => intro k e; simp only [liftForm, sat, ih, shift_lift]
  | exB n φ ih => intro k e; simp only [liftForm, sat, ih, shift_lift]
  | allU φ ih => intro k e; simp only [liftForm, sat, ih, shift_lift]
  | exU φ ih => intro k e; simp only [liftForm, sat, ih, shift_lift]
  | stepR a b c d => intro k e; simp [liftForm, sat]
  | lenR a b => intro k e; simp [liftForm, sat]
  | concatR a b c => intro k e; simp [liftForm, sat]
  | polyR a b c => intro k e; simp [liftForm, sat]

lemma shift_ins (e : ℕ → ℕ) (i v a : ℕ) :
    ins (shiftEnv e a) (i + 1) v = shiftEnv (ins e i v) a := by
  funext j
  rcases j with _ | j
  · simp [ins, shiftEnv]
  · rcases j with _ | j
    · rcases i with _ | i <;> simp [ins, shiftEnv]
    · simp only [ins, shiftEnv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma termVal_lift0 (s : Term) (e : ℕ → ℕ) (a : ℕ) :
    termVal (shiftEnv e a) (liftTerm s 0) = termVal e s := by
  rw [termVal_lift]
  congr 1

lemma sat_subst (P : Prop) (φ : Form) : ∀ (i : ℕ) (s : Term) (e : ℕ → ℕ),
    sat P e (substForm φ i s) ↔ sat P (ins e i (termVal e s)) φ := by
  induction φ with
  | aEq t u => intro i s e; simp [substForm, sat, termVal_subst]
  | aNeq t u => intro i s e; simp [substForm, sat, termVal_subst]
  | triv => intro i s e; simp [substForm, sat]
  | conj φ ψ ih1 ih2 => intro i s e; simp [substForm, sat, ih1, ih2]
  | imp φ ψ ih1 ih2 => intro i s e; simp [substForm, sat, ih1, ih2]
  | allB n φ ih => intro i s e; simp [substForm, sat, ih, termVal_lift0, shift_ins]
  | exB n φ ih => intro i s e; simp [substForm, sat, ih, termVal_lift0, shift_ins]
  | allU φ ih => intro i s e; simp [substForm, sat, ih, termVal_lift0, shift_ins]
  | exU φ ih => intro i s e; simp [substForm, sat, ih, termVal_lift0, shift_ins]
  | stepR a b c d => intro i s e; simp [substForm, sat]
  | lenR a b => intro i s e; simp [substForm, sat]
  | concatR a b c => intro i s e; simp [substForm, sat]
  | polyR a b c => intro i s e; simp [substForm, sat]

lemma ins_zero (e : ℕ → ℕ) (v : ℕ) : ins e 0 v = shiftEnv e v := by
  funext j
  simp [ins, shiftEnv]

lemma ins_lift (e : ℕ → ℕ) (n v : ℕ) :
    (fun j => ins (shiftEnv e n) 1 v (if 0 ≤ j then j + 1 else j)) = shiftEnv e v := by
  funext j
  rcases j with _ | j
  · simp [ins, shiftEnv]
  · simp [ins, shiftEnv]

lemma termVal_congr (t : Term) (e e' : ℕ → ℕ) (h : ∀ j ∈ fvTerm t, e j = e' j) :
    termVal e t = termVal e' t := by
  induction t with
  | var j => simp [fvTerm] at h; simp [termVal, h]
  | zero => rfl
  | succ v ih => simp [fvTerm] at h; simp [termVal, ih h]
  | plus a b iha ihb =>
    simp only [fvTerm, List.mem_append] at h
    simp [termVal, iha (fun j hj => h j (Or.inl hj)), ihb (fun j hj => h j (Or.inr hj))]
  | times a b iha ihb =>
    simp only [fvTerm, List.mem_append] at h
    simp [termVal, iha (fun j hj => h j (Or.inl hj)), ihb (fun j hj => h j (Or.inr hj))]

lemma shift_agree (φ : Form) (e e' : ℕ → ℕ) (i : ℕ)
    (h : ∀ j ∈ ((freeFormVars φ).filter (fun j => 1 ≤ j)).map (fun j => j - 1), e j = e' j) :
    ∀ j ∈ freeFormVars φ, shiftEnv e i j = shiftEnv e' i j := by
  intro j hj
  rcases j with _ | j
  · simp [shiftEnv]
  · simp only [shiftEnv]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    apply h
    simp only [List.mem_map, List.mem_filter]
    exact ⟨j + 1, ⟨hj, by simp⟩, by simp⟩

lemma sat_congr (P : Prop) (φ : Form) : ∀ (e e' : ℕ → ℕ),
    (∀ j ∈ freeFormVars φ, e j = e' j) → (sat P e φ ↔ sat P e' φ) := by
  induction φ with
  | aEq t u =>
    intro e e' h
    simp only [freeFormVars, List.mem_append] at h
    simp [sat, termVal_congr t e e' (fun j hj => h j (Or.inl hj)),
      termVal_congr u e e' (fun j hj => h j (Or.inr hj))]
  | aNeq t u =>
    intro e e' h
    simp only [freeFormVars, List.mem_append] at h
    simp [sat, termVal_congr t e e' (fun j hj => h j (Or.inl hj)),
      termVal_congr u e e' (fun j hj => h j (Or.inr hj))]
  | triv => intro e e' _; simp [sat]
  | conj φ ψ ih1 ih2 =>
    intro e e' h
    simp only [freeFormVars, List.mem_append] at h
    simp [sat, ih1 e e' (fun j hj => h j (Or.inl hj)), ih2 e e' (fun j hj => h j (Or.inr hj))]
  | imp φ ψ ih1 ih2 =>
    intro e e' h
    simp only [freeFormVars, List.mem_append] at h
    simp [sat, ih1 e e' (fun j hj => h j (Or.inl hj)), ih2 e e' (fun j hj => h j (Or.inr hj))]
  | allB n φ ih =>
    intro e e' h
    simp only [sat]
    exact forall_congr' fun i => imp_congr_right fun _ =>
      ih _ _ (shift_agree φ e e' i h)
  | exB n φ ih =>
    intro e e' h
    simp only [sat]
    exact exists_congr fun i => and_congr_right fun _ =>
      ih _ _ (shift_agree φ e e' i h)
  | allU φ ih =>
    intro e e' h
    simp only [sat]
    exact forall_congr' fun i => ih _ _ (shift_agree φ e e' i h)
  | exU φ ih =>
    intro e e' h
    simp only [sat]
    exact exists_congr fun i => ih _ _ (shift_agree φ e e' i h)
  | stepR a b c d => intro e e' _; simp [sat]
  | lenR a b => intro e e' _; simp [sat]
  | concatR a b c => intro e e' _; simp [sat]
  | polyR a b c => intro e e' _; simp [sat]

lemma axiom_sound (P : Prop) (f : Form) (h : isAxiom f = true) (e : ℕ → ℕ) : sat P e f := by
  unfold isAxiom at h
  split at h
  · simp [sat]
  · simp [sat]
  · simp at h; subst h; simp [sat, termVal]
  · simp at h; subst h; simp [sat, termVal]; ring
  · simp at h; subst h; simp [sat, termVal]
  · simp at h; subst h; simp [sat, termVal]; ring
  · simp at h; subst h; simp [sat]
  · simp [sat, termVal]
  · simp at h; subst h; simp only [sat]; exact fun h => h.1
  · simp at h
    obtain ⟨rfl, rfl, hk⟩ := h
    simp only [sat]
    intro h
    exact ⟨0, hk, h 0 hk⟩
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [sat]
    exact fun a b => ⟨a, b⟩
  · simp at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [sat]
    exact fun a b c => a c (b c)
  · simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [sat, termVal]
    intro h
    by_contra hc
    exact h (fun x => absurd x hc) rfl
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [sat]
    intro h0 hs n
    induction n with
    | zero =>
      rw [sat_subst, ins_zero] at h0
      simpa [termVal] using h0
    | succ n ih =>
      have hv0 : termVal (shiftEnv e n) (.var 0) = n := by simp [termVal, shiftEnv]
      have hv1 : termVal (shiftEnv e n) (.succ (.var 0)) = n + 1 := by
        simp [termVal, shiftEnv]
      have := hs n (by rw [sat_subst, sat_lift, ins_lift, hv0]; exact ih)
      rw [sat_subst, sat_lift, ins_lift, hv1] at this
      exact this
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [sat, termVal]
  · rename_i φ ψ
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨t, _, _, rfl⟩ := h
    simp only [sat]
    intro h
    rw [sat_subst, ins_zero]
    exact h _
  · rename_i ψ φ
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨t, _, _, rfl⟩ := h
    simp only [sat]
    intro h
    rw [sat_subst, ins_zero] at h
    exact ⟨_, h⟩
  · simp at h
    obtain ⟨rfl, hc⟩ := h
    simp only [sat]
    intro h i
    refine (sat_congr P _ e (shiftEnv e i) ?_).1 h
    rw [hc]
    simp
  · simp at h
    subst h
    simp only [sat]
    exact fun a _ => a
  · simp at h

lemma entries_sound (P : Prop) (pr : List Form) : ∀ ctx : List Form,
    entriesOK ctx pr = true → (∀ g ∈ ctx, ∀ e, sat P e g) → ∀ f ∈ pr, ∀ e, sat P e f := by
  induction pr with
  | nil => intro ctx _ _ f hf; simp at hf
  | cons f fs ih =>
    intro ctx h hctx
    simp only [entriesOK, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hf : ∀ e, sat P e f := by
      rcases h1 with h1 | h1
      · exact axiom_sound P f h1
      · simp only [mpOK, List.any_eq_true, decide_eq_true_eq] at h1
        obtain ⟨g, hg, g', hg', rfl⟩ := h1
        intro e
        exact hctx _ hg' e (hctx g hg e)
    have hctx' : ∀ g ∈ ctx ++ [f], ∀ e, sat P e g := by
      intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hctx g hg
      · exact hf
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hf
    · exact ih _ h2 hctx' x hx

lemma check_sound (P : Prop) (pr : List Form) (φ : Form) (h : ProofCheck pr φ) (e : ℕ → ℕ) :
    sat P e φ := by
  unfold ProofCheck checkProof at h
  split at h
  · simp at h
  · rename_i f hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h2⟩ := h
    exact entries_sound P pr [] h2 (by simp) f (List.mem_of_getLast? hl) e

end OMA.P_mo_396712

open OMA.P_mo_396712 in
theorem OMA.solution : type_of% @OMA.S_mo_396712.main := by
  intro a ⟨pr, h⟩
  exfalso
  cases a with
  | PeqNP =>
    have := check_sound False pr _ h (fun _ => 0)
    simp [Answer.Sent, sentPEqNP, sentBody, sentMem, sentAns1, sentAns0, delta, sat] at this
  | PneNP =>
    have := check_sound True pr _ h (fun _ => 0)
    simp [Answer.Sent, sentPNeNP, sentPEqNP, sentBody, sentMem, sentAns1, sentAns0, delta, sat,
      termVal] at this
