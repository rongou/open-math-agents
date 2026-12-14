import OMAStatements.S_mo_419900

namespace OMA.P_mo_419900

open OMA.S_mo_419900

/-! ## Section 1: Order Theory and Arithmetic of Constructive CNF Ordinals -/

private theorem ordExp_lt_iff (a b : OrdExp) :
    OrdExp.lt a b = true ↔ a.hi < b.hi ∨ (a.hi = b.hi ∧ a.lo < b.lo) := by
  unfold OrdExp.lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

private theorem ordExp_lt_irrefl (a : OrdExp) : OrdExp.lt a a = false := by
  cases h : OrdExp.lt a a with
  | false => rfl
  | true =>
    rw [ordExp_lt_iff] at h
    rcases h with h1 | ⟨_, h2⟩
    · exact False.elim (Nat.lt_irrefl _ h1)
    · exact False.elim (Nat.lt_irrefl _ h2)

private theorem ordExp_lt_asym {a b : OrdExp} (h : OrdExp.lt a b = true) :
    OrdExp.lt b a = false := by
  cases h2 : OrdExp.lt b a with
  | false => rfl
  | true =>
    rw [ordExp_lt_iff] at h h2
    rcases h with h1 | ⟨e1, h1⟩ <;> rcases h2 with h3 | ⟨e2, h3⟩
    · exact False.elim (Nat.lt_asymm h1 h3)
    · exact False.elim (Nat.ne_of_lt h1 e2.symm)
    · exact False.elim (Nat.ne_of_lt h3 e1.symm)
    · exact False.elim (Nat.lt_asymm h1 h3)

private theorem ordExp_lt_trans {a b c : OrdExp}
    (h1 : OrdExp.lt a b = true) (h2 : OrdExp.lt b c = true) :
    OrdExp.lt a c = true := by
  rw [ordExp_lt_iff] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · rw [← e2]; exact Or.inl h1
  · rw [e1]; exact Or.inl h2
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans h1 h2⟩

private theorem ordExp_trichotomy (a b : OrdExp) :
    OrdExp.lt a b = true ∨ a = b ∨ OrdExp.lt b a = true := by
  cases a with | mk ah al =>
  cases b with | mk bh bl =>
  rcases Nat.lt_trichotomy ah bh with h1 | h1 | h1
  · exact Or.inl ((ordExp_lt_iff _ _).2 (Or.inl h1))
  · subst h1
    rcases Nat.lt_trichotomy al bl with h2 | h2 | h2
    · exact Or.inl ((ordExp_lt_iff _ _).2 (Or.inr ⟨rfl, h2⟩))
    · subst h2; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((ordExp_lt_iff _ _).2 (Or.inr ⟨rfl, h2⟩)))
  · exact Or.inr (Or.inr ((ordExp_lt_iff _ _).2 (Or.inl h1)))

private theorem ordExp_not_lt_iff (a b : OrdExp) :
    OrdExp.lt a b = false ↔ a = b ∨ OrdExp.lt b a = true := by
  constructor
  · intro h
    rcases ordExp_trichotomy a b with h1 | h1 | h1
    · rw [h1] at h; cases h
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | h)
    · exact ordExp_lt_irrefl a
    · exact ordExp_lt_asym h

private theorem ord_ext {a b : Ord} (h : a.terms = b.terms) : a = b := by
  cases a; cases b; cases h; rfl

private theorem termsLt_irrefl : ∀ l, termsLt l l = false
  | [] => rfl
  | t :: r => by
    unfold termsLt
    rw [ordExp_lt_irrefl]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
    exact termsLt_irrefl r

private theorem termsLt_asym : ∀ l₁ l₂, termsLt l₁ l₂ = true → termsLt l₂ l₁ = false
  | [], [], h => by cases h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by cases h
  | t₁ :: r₁, t₂ :: r₂, h => by
    unfold termsLt at h ⊢
    cases he1 : OrdExp.lt t₁.exp t₂.exp
    · rw [he1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases he2 : OrdExp.lt t₂.exp t₁.exp
      · rw [he2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : t₁.coeff < t₂.coeff
        · simp only [hc1, ↓reduceIte, Nat.not_lt.2 (Nat.le_of_lt hc1)]
        · simp only [hc1, ↓reduceIte] at h
          by_cases hc2 : t₂.coeff < t₁.coeff
          · simp only [hc2, ↓reduceIte] at h; cases h
          · simp only [hc2, ↓reduceIte] at h ⊢
            simp only [hc1, ↓reduceIte]
            exact termsLt_asym r₁ r₂ h
      · rw [he2] at h; simp only [↓reduceIte] at h; cases h
    · rw [ordExp_lt_asym he1]
      simp only [Bool.false_eq_true, ↓reduceIte]

private theorem termsLt_trans : ∀ l₁ l₂ l₃,
    termsLt l₁ l₂ = true → termsLt l₂ l₃ = true → termsLt l₁ l₃ = true
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | t₁ :: r₁, t₂ :: r₂, t₃ :: r₃, h1, h2 => by
    unfold termsLt at h1 h2 ⊢
    rcases ordExp_trichotomy t₁.exp t₂.exp with he12 | he12 | he12
    · rcases ordExp_trichotomy t₂.exp t₃.exp with he23 | he23 | he23
      · rw [ordExp_lt_trans he12 he23]; rfl
      · rw [← he23, he12]; rfl
      · rw [ordExp_lt_asym he23, he23] at h2; simp at h2
    · rw [he12, ordExp_lt_irrefl] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rcases ordExp_trichotomy t₂.exp t₃.exp with he23 | he23 | he23
      · rw [he12, he23]; rfl
      · rw [he23, ordExp_lt_irrefl] at h2
        rw [he12, he23, ordExp_lt_irrefl]
        simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        rcases Nat.lt_trichotomy t₁.coeff t₂.coeff with hc12 | hc12 | hc12
        · rcases Nat.lt_trichotomy t₂.coeff t₃.coeff with hc23 | hc23 | hc23
          · simp [Nat.lt_trans hc12 hc23]
          · rw [← hc23]; simp [hc12]
          · simp [Nat.not_lt.2 (Nat.le_of_lt hc23), hc23] at h2
        · rw [hc12] at h1 ⊢
          simp only [Nat.lt_irrefl, ↓reduceIte] at h1
          rcases Nat.lt_trichotomy t₂.coeff t₃.coeff with hc23 | hc23 | hc23
          · simp [hc23]
          · rw [hc23] at h2 ⊢
            simp only [Nat.lt_irrefl, ↓reduceIte] at h2 ⊢
            exact termsLt_trans r₁ r₂ r₃ h1 h2
          · simp [Nat.not_lt.2 (Nat.le_of_lt hc23), hc23] at h2
        · simp [Nat.not_lt.2 (Nat.le_of_lt hc12), hc12] at h1
      · rw [ordExp_lt_asym he23, he23] at h2; simp at h2
    · rw [ordExp_lt_asym he12, he12] at h1; simp at h1

private theorem termsLt_trichotomy : ∀ l₁ l₂,
    termsLt l₁ l₂ = true ∨ l₁ = l₂ ∨ termsLt l₂ l₁ = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | t₁ :: r₁, t₂ :: r₂ => by
    unfold termsLt
    rcases ordExp_trichotomy t₁.exp t₂.exp with he | he | he
    · exact Or.inl (by rw [he]; rfl)
    · rw [he, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases Nat.lt_trichotomy t₁.coeff t₂.coeff with hc | hc | hc
      · exact Or.inl (by simp [hc])
      · rw [hc]; simp only [Nat.lt_irrefl, ↓reduceIte]
        have ht : t₁ = t₂ := by
          cases t₁; cases t₂; simp only at he hc; subst he; subst hc; rfl
        rcases termsLt_trichotomy r₁ r₂ with hr | hr | hr
        · exact Or.inl hr
        · exact Or.inr (Or.inl (by rw [ht, hr]))
        · exact Or.inr (Or.inr hr)
      · exact Or.inr (Or.inr (by simp [hc]))
    · exact Or.inr (Or.inr (by rw [he]; rfl))

private theorem ord_lt_irrefl (a : Ord) : ¬ a.lt a := by
  unfold Ord.lt; rw [termsLt_irrefl]; intro h; cases h

private theorem ord_lt_asym {a b : Ord} (h : a.lt b) : ¬ b.lt a := by
  unfold Ord.lt at h ⊢; rw [termsLt_asym _ _ h]; intro h2; cases h2

private theorem ord_lt_trans {a b c : Ord} (h1 : a.lt b) (h2 : b.lt c) : a.lt c :=
  termsLt_trans _ _ _ h1 h2

private theorem ord_trichotomy (a b : Ord) : a.lt b ∨ a = b ∨ b.lt a := by
  rcases termsLt_trichotomy a.terms b.terms with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (ord_ext h))
  · exact Or.inr (Or.inr h)

private theorem ord_le_refl (a : Ord) : Ord.le a a := Or.inr rfl

private theorem ord_le_trans {a b c : Ord} (h1 : Ord.le a b) (h2 : Ord.le b c) : Ord.le a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (ord_lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

private theorem ord_lt_of_lt_of_le {a b c : Ord} (h1 : a.lt b) (h2 : Ord.le b c) : a.lt c := by
  rcases h2 with h2 | rfl
  · exact ord_lt_trans h1 h2
  · exact h1

private theorem ord_lt_of_le_of_lt {a b c : Ord} (h1 : Ord.le a b) (h2 : b.lt c) : a.lt c := by
  rcases h1 with h1 | rfl
  · exact ord_lt_trans h1 h2
  · exact h2

private theorem ord_le_antisymm {a b : Ord} (h1 : Ord.le a b) (h2 : Ord.le b a) : a = b := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact False.elim (ord_lt_asym h1 h2)
    · exact h2.symm
  · exact h1

private theorem ord_zero_lt_iff (a : Ord) : Ord.zero.lt a ↔ a.terms ≠ [] := by
  unfold Ord.lt Ord.zero
  cases a.terms with
  | nil => simp [termsLt]
  | cons _ _ => simp [termsLt]

private theorem ord_not_lt_zero (a : Ord) : ¬ a.lt Ord.zero := by
  unfold Ord.lt Ord.zero
  cases a.terms with
  | nil => simp [termsLt]
  | cons _ _ => simp [termsLt]

private def ordMax (a b : Ord) : Ord :=
  if termsLt a.terms b.terms then b else a

private theorem ord_le_max_left (a b : Ord) : Ord.le a (ordMax a b) := by
  unfold ordMax
  cases h : termsLt a.terms b.terms
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr rfl
  · simp only [↓reduceIte]; exact Or.inl h

private theorem ord_le_max_right (a b : Ord) : Ord.le b (ordMax a b) := by
  unfold ordMax
  cases h : termsLt a.terms b.terms
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases ord_trichotomy a b with h1 | h1 | h1
    · unfold Ord.lt at h1; rw [h1] at h; cases h
    · exact Or.inr h1.symm
    · exact Or.inl h1
  · simp only [↓reduceIte]; exact Or.inr rfl

private theorem ord_max_lt {a b c : Ord} (ha : a.lt c) (hb : b.lt c) : (ordMax a b).lt c := by
  unfold ordMax
  cases termsLt a.terms b.terms <;> simpa

private theorem isCNF_tail {t : OrdTerm} {r : List OrdTerm} (h : IsCNF (t :: r)) : IsCNF r := by
  cases r with
  | nil => trivial
  | cons t₂ r₂ => exact h.2.2

private theorem isCNF_head_pos {t : OrdTerm} {r : List OrdTerm} (h : IsCNF (t :: r)) : 0 < t.coeff := by
  cases r with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem isCNF_head_gt_mem : ∀ {t : OrdTerm} {r : List OrdTerm},
    IsCNF (t :: r) → ∀ s ∈ r, OrdExp.lt s.exp t.exp = true
  | _, [], _, _, hs => by cases hs
  | t₁, t₂ :: rest, ⟨_, hlt, hr⟩, s, hs => by
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hlt
    · exact ordExp_lt_trans (isCNF_head_gt_mem hr s hs) hlt

private theorem isCNF_all_pos : ∀ {l : List OrdTerm}, IsCNF l → ∀ t ∈ l, 0 < t.coeff
  | [], _, _, h => by cases h
  | t :: r, h, s, hs => by
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact isCNF_head_pos h
    · exact isCNF_all_pos (isCNF_tail h) s hs

private theorem isCNF_append {l₁ l₂ : List OrdTerm}
    (h1 : IsCNF l₁) (h2 : IsCNF l₂)
    (hsep : ∀ t₁ ∈ l₁, ∀ t₂ ∈ l₂, OrdExp.lt t₂.exp t₁.exp = true) :
    IsCNF (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h2
  | cons a r ih =>
    cases r with
    | nil =>
      cases l₂ with
      | nil => exact h1
      | cons b r₂ =>
        exact ⟨h1, hsep a (List.mem_cons_self ..) b (List.mem_cons_self ..), h2⟩
    | cons a₂ r' =>
      refine ⟨h1.1, h1.2.1, ih h1.2.2 ?_⟩
      intro t₁ ht₁ t₂ ht₂
      exact hsep t₁ (List.mem_cons_of_mem a ht₁) t₂ ht₂

/-- Helper: build a witness `ξ` with `δ < ξ < η` and `DividesOmegaPow n ξ`
    whenever `δ < η` and `DividesOmegaPow (n + 1) η`. -/
private theorem exists_between_divides_aux (n : Nat) :
    ∀ (l₁ l₂ : List OrdTerm), IsCNF l₁ → IsCNF l₂ →
      termsLt l₁ l₂ = true →
      (∀ t ∈ l₂, OrdExp.lt t.exp ⟨0, n + 1⟩ = false) →
      ∃ l₃, IsCNF l₃ ∧ termsLt l₁ l₃ = true ∧ termsLt l₃ l₂ = true ∧
        l₃ ≠ [] ∧ (∀ t ∈ l₃, OrdExp.lt t.exp ⟨0, n⟩ = false)
  | [], [], _, _, hlt, _ => by cases hlt
  | [], t₂ :: r₂, _, _, _, hdiv => by
    refine ⟨[⟨⟨0, n⟩, 1⟩], Nat.zero_lt_one, rfl, ?_, by simp, ?_⟩
    · unfold termsLt
      have hne : OrdExp.lt ⟨0, n⟩ t₂.exp = true := by
        have h1 := hdiv t₂ (List.mem_cons_self ..)
        rw [ordExp_not_lt_iff] at h1
        have h0 : OrdExp.lt ⟨0, n⟩ ⟨0, n + 1⟩ = true :=
          (ordExp_lt_iff _ _).2 (Or.inr ⟨rfl, Nat.lt_succ_self n⟩)
        rcases h1 with h1 | h1
        · rw [h1]; exact h0
        · exact ordExp_lt_trans h0 h1
      rw [hne]; rfl
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact ordExp_lt_irrefl _
  | _ :: _, [], _, _, hlt, _ => by cases hlt
  | t₁ :: r₁, t₂ :: r₂, hv1, hv2, hlt, hdiv => by
    have ht2_ge : OrdExp.lt t₂.exp ⟨0, n + 1⟩ = false := hdiv t₂ (List.mem_cons_self ..)
    have h0n_lt_t2 : OrdExp.lt ⟨0, n⟩ t₂.exp = true := by
      have h0 : OrdExp.lt ⟨0, n⟩ ⟨0, n + 1⟩ = true :=
        (ordExp_lt_iff _ _).2 (Or.inr ⟨rfl, Nat.lt_succ_self n⟩)
      rw [ordExp_not_lt_iff] at ht2_ge
      rcases ht2_ge with ht2_ge | ht2_ge
      · rw [ht2_ge]; exact h0
      · exact ordExp_lt_trans h0 ht2_ge
    unfold termsLt at hlt
    rcases ordExp_trichotomy t₁.exp t₂.exp with he | he | he
    · -- t₁.exp < t₂.exp
      cases hcmp : OrdExp.lt t₁.exp ⟨0, n⟩
      · -- t₁.exp ≥ (0, n): take [⟨t₁.exp, t₁.coeff + 1⟩]
        refine ⟨[⟨t₁.exp, t₁.coeff + 1⟩], Nat.succ_pos _, ?_, ?_, by simp, ?_⟩
        · unfold termsLt
          rw [ordExp_lt_irrefl]; simp
        · unfold termsLt; rw [he]; rfl
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hcmp
      · -- t₁.exp < (0, n): take [⟨⟨0, n⟩, 1⟩]
        refine ⟨[⟨⟨0, n⟩, 1⟩], Nat.zero_lt_one, ?_, ?_, by simp, ?_⟩
        · unfold termsLt; rw [hcmp]; rfl
        · unfold termsLt; rw [h0n_lt_t2]; rfl
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht
          exact ordExp_lt_irrefl _
    · -- t₁.exp = t₂.exp
      rw [he, ordExp_lt_irrefl] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hlt
      rcases Nat.lt_trichotomy t₁.coeff t₂.coeff with hc | hc | hc
      · -- t₁.coeff < t₂.coeff
        by_cases hc2 : t₁.coeff + 1 < t₂.coeff
        · refine ⟨[⟨t₂.exp, t₁.coeff + 1⟩], Nat.succ_pos _, ?_, ?_, by simp, ?_⟩
          · unfold termsLt; rw [he, ordExp_lt_irrefl]; simp
          · unfold termsLt; rw [ordExp_lt_irrefl]; simp [hc2]
          · intro t ht; simp only [List.mem_singleton] at ht; subst ht
            exact ordExp_lt_asym h0n_lt_t2
        · -- t₁.coeff + 1 = t₂.coeff; inspect r₁
          cases r₁ with
          | nil =>
            refine ⟨[⟨t₂.exp, t₁.coeff⟩, ⟨⟨0, n⟩, 1⟩],
              ⟨hv1, h0n_lt_t2, Nat.zero_lt_one⟩, ?_, ?_, by simp, ?_⟩
            · unfold termsLt; rw [he, ordExp_lt_irrefl]; simp [termsLt]
            · unfold termsLt; rw [ordExp_lt_irrefl]; simp [hc]
            · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl
              · exact ordExp_lt_asym h0n_lt_t2
              · exact ordExp_lt_irrefl _
          | cons s₁ sr₁ =>
            have hs1_lt_t2 : OrdExp.lt s₁.exp t₂.exp = true := by
              rw [← he]; exact hv1.2.1
            cases hscmp : OrdExp.lt s₁.exp ⟨0, n⟩
            · refine ⟨[⟨t₂.exp, t₁.coeff⟩, ⟨s₁.exp, s₁.coeff + 1⟩],
                ⟨hv1.1, hs1_lt_t2, Nat.succ_pos _⟩, ?_, ?_, by simp, ?_⟩
              · unfold termsLt; rw [he, ordExp_lt_irrefl]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
                unfold termsLt; rw [ordExp_lt_irrefl]; simp
              · unfold termsLt; rw [ordExp_lt_irrefl]; simp [hc]
              · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl
                · exact ordExp_lt_asym h0n_lt_t2
                · exact hscmp
            · refine ⟨[⟨t₂.exp, t₁.coeff⟩, ⟨⟨0, n⟩, 1⟩],
                ⟨hv1.1, h0n_lt_t2, Nat.zero_lt_one⟩, ?_, ?_, by simp, ?_⟩
              · unfold termsLt; rw [he, ordExp_lt_irrefl]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
                unfold termsLt; rw [hscmp]; rfl
              · unfold termsLt; rw [ordExp_lt_irrefl]; simp [hc]
              · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl
                · exact ordExp_lt_asym h0n_lt_t2
                · exact ordExp_lt_irrefl _
      · -- t₁.coeff = t₂.coeff: recurse on r₁, r₂
        rw [hc] at hlt; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt
        have ⟨r₃, hvr3, hlt13, hlt32, hr3ne, hr3div⟩ :=
          exists_between_divides_aux n r₁ r₂ (isCNF_tail hv1) (isCNF_tail hv2) hlt
            (fun t ht => hdiv t (List.mem_cons_of_mem t₂ ht))
        have hhead_gt : ∀ t ∈ r₃, OrdExp.lt t.exp t₂.exp = true := by
          cases r₃ with
          | nil => exact False.elim (hr3ne rfl)
          | cons s₃ sr₃ =>
            have hs3_lt : OrdExp.lt s₃.exp t₂.exp = true := by
              cases r₂ with
              | nil => cases hlt32
              | cons u₂ ur₂ =>
                have hu2_lt : OrdExp.lt u₂.exp t₂.exp = true := hv2.2.1
                unfold termsLt at hlt32
                rcases ordExp_trichotomy s₃.exp u₂.exp with hsu | hsu | hsu
                · exact ordExp_lt_trans hsu hu2_lt
                · rw [hsu]; exact hu2_lt
                · rw [ordExp_lt_asym hsu, hsu] at hlt32; simp at hlt32
            intro t ht
            simp only [List.mem_cons] at ht
            rcases ht with rfl | ht
            · exact hs3_lt
            · exact ordExp_lt_trans (isCNF_head_gt_mem hvr3 t ht) hs3_lt
        have hvr3' : IsCNF (t₂ :: r₃) := by
          cases r₃ with
          | nil => exact False.elim (hr3ne rfl)
          | cons s₃ sr₃ =>
            exact ⟨isCNF_head_pos hv2, hhead_gt s₃ (List.mem_cons_self ..), hvr3⟩
        refine ⟨t₂ :: r₃, hvr3', ?_, ?_, by simp, ?_⟩
        · unfold termsLt; rw [he, hc, ordExp_lt_irrefl]; simp [hlt13]
        · unfold termsLt; rw [ordExp_lt_irrefl]; simp [hlt32]
        · intro t ht; simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact ordExp_lt_asym h0n_lt_t2
          · exact hr3div t ht
      · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt
    · rw [ordExp_lt_asym he, he] at hlt; simp at hlt

/-- Helper: drop or decrement the last term when it has exponent `< (0, n + 1)`. -/
private def dropLowTerms (n : Nat) : List OrdTerm → List OrdTerm
  | [] => []
  | t :: r =>
      if OrdExp.lt t.exp ⟨0, n⟩ then []
      else t :: dropLowTerms n r

private theorem dropLowTerms_valid (n : Nat) : ∀ l, IsCNF l → IsCNF (dropLowTerms n l)
  | [], _ => trivial
  | [t], h => by
    unfold dropLowTerms
    cases OrdExp.lt t.exp ⟨0, n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
    · trivial
  | t₁ :: t₂ :: r, ⟨hc, hlt, hr⟩ => by
    unfold dropLowTerms
    cases h1 : OrdExp.lt t₁.exp ⟨0, n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := dropLowTerms_valid n (t₂ :: r) hr
      unfold dropLowTerms at ih ⊢
      cases h2 : OrdExp.lt t₂.exp ⟨0, n⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ⟨hc, hlt, ih⟩
      · simp only [↓reduceIte]; exact hc
    · simp only [↓reduceIte]; trivial

private def decLast (e : OrdExp) : List OrdTerm → List OrdTerm
  | [] => []
  | [t] => if t.exp == e then (if t.coeff > 1 then [⟨t.exp, t.coeff - 1⟩] else []) else [t]
  | t :: r => t :: decLast e r

private theorem decLast_valid (e : OrdExp) : ∀ l, IsCNF l → IsCNF (decLast e l)
  | [], _ => trivial
  | [t], h => by
    unfold decLast
    by_cases he : (t.exp == e) = true
    · simp only [he, ↓reduceIte]
      by_cases hc : t.coeff > 1
      · simp only [hc, ↓reduceIte]; exact Nat.sub_pos_of_lt hc
      · simp only [hc, ↓reduceIte]; trivial
    · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact h
  | t₁ :: t₂ :: r, ⟨hc, hlt, hr⟩ => by
    unfold decLast
    have ih := decLast_valid e (t₂ :: r) hr
    cases h : decLast e (t₂ :: r) with
    | nil => exact hc
    | cons u ur =>
      rw [h] at ih
      refine ⟨hc, ?_, ih⟩
      -- show u.exp = t₂.exp
      cases r with
      | nil =>
        unfold decLast at h
        by_cases he : (t₂.exp == e) = true
        · simp only [he, ↓reduceIte] at h
          by_cases hgt : t₂.coeff > 1
          · simp only [hgt, ↓reduceIte, List.cons.injEq] at h
            rcases h with ⟨rfl, _⟩; exact hlt
          · simp only [hgt, ↓reduceIte] at h; cases h
        · simp only [he, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
          rcases h with ⟨rfl, _⟩; exact hlt
      | cons t₃ r' =>
        unfold decLast at h
        cases h; exact hlt

private theorem cofinal_dividesOmegaPow_iff (n : Nat) (η : Ord) :
    (Ord.zero.lt η ∧ CofinalBelow η (DividesOmegaPow n)) ↔ DividesOmegaPow (n + 1) η := by
  constructor
  · rintro ⟨hpos, hcof⟩
    have hne : η.terms ≠ [] := (ord_zero_lt_iff η).1 hpos
    refine ⟨hne, ?_⟩
    -- Prove by contradiction if any term has exp < (0, n+1)
    intro t ht
    cases hlt_t : OrdExp.lt t.exp ⟨0, n + 1⟩ with
    | false => rfl
    | true =>
      exfalso
      -- Case 1: some term has exp < (0, n)
      have hlow_dec : (∃ s ∈ η.terms, OrdExp.lt s.exp ⟨0, n⟩ = true) ∨
          ¬ (∃ s ∈ η.terms, OrdExp.lt s.exp ⟨0, n⟩ = true) := by
        have aux : ∀ l : List OrdTerm, (∃ s ∈ l, OrdExp.lt s.exp ⟨0, n⟩ = true) ∨
            ¬ (∃ s ∈ l, OrdExp.lt s.exp ⟨0, n⟩ = true) := by
          intro l
          induction l with
          | nil => exact Or.inr (fun ⟨_, h, _⟩ => by cases h)
          | cons a r ih =>
            cases ha : OrdExp.lt a.exp ⟨0, n⟩
            · rcases ih with ⟨s, hs, hlt⟩ | hno
              · exact Or.inl ⟨s, List.mem_cons_of_mem a hs, hlt⟩
              · refine Or.inr (fun ⟨s, hs, hlt⟩ => ?_)
                simp only [List.mem_cons] at hs
                rcases hs with rfl | hs
                · rw [hlt] at ha; cases ha
                · exact hno ⟨s, hs, hlt⟩
            · exact Or.inl ⟨a, List.mem_cons_self .., ha⟩
        exact aux η.terms
      rcases hlow_dec with hlow | hlow
      · let δ : Ord := ⟨dropLowTerms n η.terms, dropLowTerms_valid n η.terms η.valid⟩
        have hδ_lt : δ.lt η := by
          unfold Ord.lt
          have aux : ∀ l, (∃ s ∈ l, OrdExp.lt s.exp ⟨0, n⟩ = true) →
              termsLt (dropLowTerms n l) l = true := by
            intro l hl
            induction l with
            | nil => rcases hl with ⟨_, h, _⟩; cases h
            | cons a r ih =>
              unfold dropLowTerms
              cases ha : OrdExp.lt a.exp ⟨0, n⟩
              · simp only [Bool.false_eq_true, ↓reduceIte]
                unfold termsLt; rw [ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
                apply ih
                rcases hl with ⟨s, hs, hlt_s⟩
                simp only [List.mem_cons] at hs
                rcases hs with rfl | hs
                · rw [hlt_s] at ha; cases ha
                · exact ⟨s, hs, hlt_s⟩
              · rfl
          exact aux η.terms hlow
        rcases hcof δ hδ_lt with ⟨ξ, hδξ, hξη, ⟨hξne, hξdiv⟩⟩
        -- Impossible: dropLowTerms n η.terms < ξ.terms < η.terms while all terms of ξ have exp ≥ (0, n)
        have imp : ∀ l₁ l₂,
            (∀ s ∈ l₁, OrdExp.lt s.exp ⟨0, n⟩ = false) →
            termsLt (dropLowTerms n l₂) l₁ = true →
            termsLt l₁ l₂ = true → False := by
          intro l₁ l₂
          induction l₂ generalizing l₁ with
          | nil => intro _ _ h2; cases l₁ <;> cases h2
          | cons a r ih =>
            intro h1 hlt1 hlt2
            unfold dropLowTerms at hlt1
            cases ha : OrdExp.lt a.exp ⟨0, n⟩
            · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hlt1
              cases l₁ with
              | nil => cases hlt1
              | cons b r₁ =>
                unfold termsLt at hlt1 hlt2
                rcases ordExp_trichotomy a.exp b.exp with hab | hab | hab
                · rw [ordExp_lt_asym hab, hab] at hlt2; simp at hlt2
                · rw [hab, ordExp_lt_irrefl] at hlt1 hlt2
                  simp only [Bool.false_eq_true, ↓reduceIte] at hlt1 hlt2
                  rcases Nat.lt_trichotomy a.coeff b.coeff with hc | hc | hc
                  · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt2
                  · rw [hc] at hlt1 hlt2; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt1 hlt2
                    exact ih r₁ (fun s hs => h1 s (List.mem_cons_of_mem b hs)) hlt1 hlt2
                  · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt1
                · rw [ordExp_lt_asym hab, hab] at hlt1; simp at hlt1
            · simp only [ha, ↓reduceIte] at hlt1
              cases l₁ with
              | nil => cases hlt1
              | cons b r₁ =>
                have hb := h1 b (List.mem_cons_self ..)
                have hab : OrdExp.lt a.exp b.exp = true := by
                  rw [ordExp_not_lt_iff] at hb
                  rcases hb with hb | hb
                  · rw [hb]; exact ha
                  · exact ordExp_lt_trans ha hb
                unfold termsLt at hlt2
                rw [ordExp_lt_asym hab, hab] at hlt2; simp at hlt2
        exact imp ξ.terms η.terms hξdiv hδξ hξη
      · -- Case 2: all terms of η have exp ≥ (0, n), and t has exp < (0, n+1), so t.exp = (0, n)
        -- Since exponents are strictly decreasing, t must be the last term of η!
        have ht_ge : OrdExp.lt t.exp ⟨0, n⟩ = false := by
          cases h : OrdExp.lt t.exp ⟨0, n⟩ with
          | false => rfl
          | true => exact False.elim (hlow ⟨t, ht, h⟩)
        have ht_eq : t.exp = ⟨0, n⟩ := by
          rw [ordExp_lt_iff] at hlt_t
          rw [ordExp_not_lt_iff] at ht_ge
          rcases ht_ge with h | h
          · exact h
          · rw [ordExp_lt_iff] at h
            rcases t with ⟨⟨hi, lo⟩, tc⟩
            simp only at hlt_t h ⊢
            rcases hlt_t with h1 | ⟨h1, h2⟩
            · exact False.elim (Nat.not_lt_zero _ h1)
            · subst h1
              rcases h with h3 | ⟨_, h4⟩
              · exact False.elim (Nat.not_lt_zero _ h3)
              · exact False.elim (Nat.not_lt.2 (Nat.le_of_lt_succ h2) h4)
        let δ : Ord := ⟨decLast ⟨0, n⟩ η.terms, decLast_valid ⟨0, n⟩ η.terms η.valid⟩
        have hδ_lt : δ.lt η := by
          unfold Ord.lt
          have aux : ∀ l, IsCNF l → (∃ s ∈ l, s.exp = ⟨0, n⟩) →
              (∀ s ∈ l, OrdExp.lt s.exp ⟨0, n⟩ = false) →
              termsLt (decLast ⟨0, n⟩ l) l = true := by
            intro l hl hex hge
            induction l with
            | nil => rcases hex with ⟨_, h, _⟩; cases h
            | cons a r ih =>
              cases r with
              | nil =>
                rcases hex with ⟨s, hs, hse⟩
                simp only [List.mem_singleton] at hs; subst hs
                unfold decLast
                simp only [hse, beq_self_eq_true, ↓reduceIte]
                by_cases hc : s.coeff > 1
                · simp only [hc, ↓reduceIte]; unfold termsLt
                  rw [hse, ordExp_lt_irrefl]; simp [Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hc) Nat.zero_lt_one]
                · simp only [hc, ↓reduceIte]; rfl
              | cons b r' =>
                unfold decLast
                unfold termsLt; rw [ordExp_lt_irrefl]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
                apply ih hl.2.2 _ (fun s hs => hge s (List.mem_cons_of_mem a hs))
                rcases hex with ⟨s, hs, hse⟩
                simp only [List.mem_cons] at hs
                rcases hs with hEq | hs
                · subst hEq
                  have hb_lt := hl.2.1
                  rw [hse] at hb_lt
                  have hb_ge := hge b (List.mem_cons_of_mem s (List.mem_cons_self ..))
                  rw [hb_lt] at hb_ge; cases hb_ge
                · exact ⟨s, List.mem_cons.2 hs, hse⟩
          exact aux η.terms η.valid ⟨t, ht, ht_eq⟩ (fun s hs => by
            cases h : OrdExp.lt s.exp ⟨0, n⟩ with
            | false => rfl
            | true => exact False.elim (hlow ⟨s, hs, h⟩))
        rcases hcof δ hδ_lt with ⟨ξ, hδξ, hξη, ⟨_, hξdiv⟩⟩
        -- Impossible: decLast ⟨0,n⟩ η.terms < ξ.terms < η.terms while all terms of ξ have exp ≥ (0, n)
        have imp : ∀ l₁ l₂, IsCNF l₁ → IsCNF l₂ →
            (∀ s ∈ l₁, OrdExp.lt s.exp ⟨0, n⟩ = false) →
            (∀ s ∈ l₂, OrdExp.lt s.exp ⟨0, n⟩ = false) →
            termsLt (decLast ⟨0, n⟩ l₂) l₁ = true →
            termsLt l₁ l₂ = true → False := by
          intro l₁ l₂
          induction l₂ generalizing l₁ with
          | nil => intro _ _ _ _ _ h2; cases l₁ <;> cases h2
          | cons a r ih =>
            intro hv1 hv2 h1 h2 hlt1 hlt2
            cases r with
            | nil =>
              unfold decLast at hlt1
              by_cases hae : (a.exp == ⟨0, n⟩) = true
              · simp only [hae, ↓reduceIte] at hlt1
                have ha_eq : a.exp = ⟨0, n⟩ := beq_iff_eq.1 hae
                cases l₁ with
                | nil =>
                  by_cases hc : a.coeff > 1
                  · simp only [hc, ↓reduceIte] at hlt1; cases hlt1
                  · simp only [hc, ↓reduceIte] at hlt1; cases hlt1
                | cons b r₁ =>
                  have hb_ge := h1 b (List.mem_cons_self ..)
                  unfold termsLt at hlt2
                  rcases ordExp_trichotomy b.exp a.exp with hba | hba | hba
                  · rw [ha_eq] at hba; rw [hba] at hb_ge; cases hb_ge
                  · rw [hba, ordExp_lt_irrefl] at hlt2
                    simp only [Bool.false_eq_true, ↓reduceIte] at hlt2
                    by_cases hbc : b.coeff < a.coeff
                    · by_cases hc : a.coeff > 1
                      · simp only [hc, ↓reduceIte] at hlt1
                        unfold termsLt at hlt1
                        rw [hba, ordExp_lt_irrefl] at hlt1
                        simp only [Bool.false_eq_true, ↓reduceIte] at hlt1
                        have hle : b.coeff ≤ a.coeff - 1 := Nat.le_sub_one_of_lt hbc
                        have hnot : ¬ (a.coeff - 1 < b.coeff) := Nat.not_lt.2 hle
                        simp only [hnot, ↓reduceIte] at hlt1
                        by_cases hltb : b.coeff < a.coeff - 1
                        · simp only [hltb, ↓reduceIte] at hlt1; cases hlt1
                        · simp only [hltb, ↓reduceIte] at hlt1
                          cases r₁ with
                          | nil => cases hlt1
                          | cons c r₁' =>
                            have hc_lt : OrdExp.lt c.exp ⟨0, n⟩ = true := by
                              rw [← ha_eq, ← hba]; exact hv1.2.1
                            have hc_ge := h1 c (List.mem_cons_of_mem b (List.mem_cons_self ..))
                            rw [hc_lt] at hc_ge; cases hc_ge
                      · have ha1 : a.coeff = 1 := Nat.le_antisymm (Nat.not_lt.1 hc) hv2
                        rw [ha1] at hbc
                        have hbpos := isCNF_head_pos hv1
                        exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hbpos (Nat.le_of_lt_succ hbc))
                    · simp only [hbc, ↓reduceIte] at hlt2
                      by_cases habc : a.coeff < b.coeff
                      · simp only [habc, ↓reduceIte] at hlt2; cases hlt2
                      · simp only [habc, ↓reduceIte] at hlt2; cases r₁ <;> cases hlt2
                  · rw [ordExp_lt_asym hba, hba] at hlt2; simp at hlt2
              · simp only [hae, Bool.false_eq_true, ↓reduceIte] at hlt1
                exact False.elim (by
                  have := termsLt_trans _ _ _ hlt1 hlt2
                  rw [termsLt_irrefl] at this; cases this)
            | cons b r' =>
              unfold decLast at hlt1
              cases l₁ with
              | nil => cases hlt1
              | cons c r₁ =>
                unfold termsLt at hlt1 hlt2
                rcases ordExp_trichotomy a.exp c.exp with hac | hac | hac
                · rw [ordExp_lt_asym hac, hac] at hlt2; simp at hlt2
                · rw [hac, ordExp_lt_irrefl] at hlt1 hlt2
                  simp only [Bool.false_eq_true, ↓reduceIte] at hlt1 hlt2
                  rcases Nat.lt_trichotomy a.coeff c.coeff with hcc | hcc | hcc
                  · simp [Nat.not_lt.2 (Nat.le_of_lt hcc), hcc] at hlt2
                  · rw [hcc] at hlt1 hlt2; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt1 hlt2
                    exact ih r₁ (isCNF_tail hv1) hv2.2.2
                      (fun s hs => h1 s (List.mem_cons_of_mem c hs))
                      (fun s hs => h2 s (List.mem_cons_of_mem a hs))
                      hlt1 hlt2
                  · simp [Nat.not_lt.2 (Nat.le_of_lt hcc), hcc] at hlt1
                · rw [ordExp_lt_asym hac, hac] at hlt1; simp at hlt1
        exact imp ξ.terms η.terms ξ.valid η.valid hξdiv
          (fun s hs => by
            cases h : OrdExp.lt s.exp ⟨0, n⟩ with
            | false => rfl
            | true => exact False.elim (hlow ⟨s, hs, h⟩))
          hδξ hξη
  · rintro ⟨hne, hdiv⟩
    refine ⟨(ord_zero_lt_iff η).2 hne, ?_⟩
    intro δ hδ
    rcases exists_between_divides_aux n δ.terms η.terms δ.valid η.valid hδ hdiv with
      ⟨l₃, hvl₃, hlt13, hlt32, hl₃ne, hl₃div⟩
    exact ⟨⟨l₃, hvl₃⟩, hlt13, hlt32, hl₃ne, hl₃div⟩

private theorem dividesOmegaPow_zero_iff (θ : Ord) :
    DividesOmegaPow 0 θ ↔ Ord.zero.lt θ := by
  unfold DividesOmegaPow
  rw [ord_zero_lt_iff]
  constructor
  · exact And.left
  · intro hne
    refine ⟨hne, fun t _ => ?_⟩
    cases h : OrdExp.lt t.exp ⟨0, 0⟩ with
    | false => rfl
    | true =>
      rw [ordExp_lt_iff] at h
      rcases h with h1 | ⟨_, h2⟩
      · exact False.elim (Nat.not_lt_zero _ h1)
      · exact False.elim (Nat.not_lt_zero _ h2)

private theorem limitOrd_iff_dividesOmegaPow_one (α : Ord) :
    LimitOrd α ↔ DividesOmegaPow 1 α := by
  rw [← cofinal_dividesOmegaPow_iff 0 α]
  unfold LimitOrd CofinalBelow
  constructor
  · rintro ⟨hpos, hlim⟩
    refine ⟨hpos, fun γ hγ => ?_⟩
    rcases hlim γ hγ with ⟨β, hγβ, hβα⟩
    refine ⟨β, hγβ, hβα, (dividesOmegaPow_zero_iff β).2 ?_⟩
    rcases ord_trichotomy Ord.zero γ with h0γ | h0γ | h0γ
    · exact ord_lt_trans h0γ hγβ
    · rw [← h0γ] at hγβ; exact hγβ
    · exact False.elim (ord_not_lt_zero γ h0γ)
  · rintro ⟨hpos, hcof⟩
    refine ⟨hpos, fun γ hγ => ?_⟩
    rcases hcof γ hγ with ⟨β, hγβ, hβα, _⟩
    exact ⟨β, hγβ, hβα⟩

private theorem dividesOmegaPow_mono {m n : Nat} (hmn : m ≤ n) {θ : Ord}
    (h : DividesOmegaPow n θ) : DividesOmegaPow m θ := by
  refine ⟨h.1, fun t ht => ?_⟩
  have h1 := h.2 t ht
  cases h2 : OrdExp.lt t.exp ⟨0, m⟩ with
  | false => rfl
  | true =>
    exfalso
    have hle : OrdExp.lt t.exp ⟨0, n⟩ = true := by
      rw [ordExp_lt_iff] at h2 ⊢
      rcases h2 with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · exact Or.inr ⟨h3, Nat.lt_of_lt_of_le h4 hmn⟩
    rw [hle] at h1; cases h1



/-! ## Section 2: Lévy Hierarchy, Δ₀-Absoluteness, Π₁/Π₂-Reflection, and Stationarity -/

private theorem paramsIn_mono {U : Type} {P Q : U → Prop} {k : Nat} {env : Nat → U}
    (hPQ : ∀ x, P x → Q x) (h : ParamsIn P k env) : ParamsIn Q k env :=
  fun i hi => hPQ _ (h i hi)

private theorem paramsIn_of_le {U : Type} {P : U → Prop} {m n : Nat} {env : Nat → U}
    (hmn : m ≤ n) (h : ParamsIn P n env) : ParamsIn P m env :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hmn)

private theorem paramsIn_consEnv {U : Type} {P : U → Prop} {k : Nat} {a : U} {env : Nat → U}
    (ha : P a) (henv : ParamsIn P (k - 1) env) : ParamsIn P k (consEnv a env) := by
  intro i hi
  cases i with
  | zero => exact ha
  | succ j => exact henv j (Nat.lt_sub_of_add_lt hi)

private theorem satD0_abs (H : CumHierarchy) {β α : Ord} (hβα : Ord.le β α) :
    ∀ (φ : Delta0) (env : Nat → H.U),
      ParamsIn (H.dom β) φ.fvBound env →
      (satD0 H β φ env ↔ satD0 H α φ env)
  | .eq _ _, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .not φ, env, h => not_congr (satD0_abs H hβα φ env h)
  | .and φ ψ, env, h =>
      and_congr
        (satD0_abs H hβα φ env (paramsIn_of_le (Nat.le_max_left ..) h))
        (satD0_abs H hβα ψ env (paramsIn_of_le (Nat.le_max_right ..) h))
  | .bEx b body, env, h => by
      unfold satD0
      constructor
      · rintro ⟨x, hxmem, hsat⟩
        have hb : H.dom β (env b) := h b (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_max_left ..))
        have hx : H.dom β x := H.trans hb hxmem
        have hbody : ParamsIn (H.dom β) body.fvBound (consEnv x env) :=
          paramsIn_consEnv hx (paramsIn_of_le (Nat.le_max_right ..) h)
        exact ⟨x, hxmem, (satD0_abs H hβα body (consEnv x env) hbody).1 hsat⟩
      · rintro ⟨x, hxmem, hsat⟩
        have hb : H.dom β (env b) := h b (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_max_left ..))
        have hx : H.dom β x := H.trans hb hxmem
        have hbody : ParamsIn (H.dom β) body.fvBound (consEnv x env) :=
          paramsIn_consEnv hx (paramsIn_of_le (Nat.le_max_right ..) h)
        exact ⟨x, hxmem, (satD0_abs H hβα body (consEnv x env) hbody).2 hsat⟩

private theorem satAllBlock_downward (H : CumHierarchy) {β α : Ord} (hβα : Ord.le β α)
    (φ : Delta0) : ∀ (k : Nat) (env : Nat → H.U),
      ParamsIn (H.dom β) (φ.fvBound - k) env →
      satAllBlock (H.dom α) k (satD0 H α φ) env →
      satAllBlock (H.dom β) k (satD0 H β φ) env
  | 0, env, hp, hsat => (satD0_abs H hβα φ env hp).2 hsat
  | k + 1, env, hp, hsat => by
      intro x hxβ
      have hxα : H.dom α x := H.mono hβα hxβ
      have hp' : ParamsIn (H.dom β) (φ.fvBound - k) (consEnv x env) := by
        apply paramsIn_consEnv hxβ
        simpa [Nat.sub_sub] using hp
      exact satAllBlock_downward H hβα φ k (consEnv x env) hp' (hsat x hxα)

private theorem satP1_downward (H : CumHierarchy) {β α : Ord} (hβα : Ord.le β α)
    (φ : Pi1) (env : Nat → H.U) (hp : ParamsIn (H.dom β) φ.fvBound env)
    (hsat : satP1 H α φ env) : satP1 H β φ env :=
  satAllBlock_downward H hβα φ.matrix φ.allCount env hp hsat

private theorem params_bounded_below (H : CumHierarchy) {α : Ord} (hlim : LimitOrd α) :
    ∀ (k : Nat) (env : Nat → H.U),
      ParamsIn (H.dom α) k env →
      ∃ γ : Ord, γ.lt α ∧ ParamsIn (H.dom γ) k env
  | 0, _, _ => ⟨Ord.zero, hlim.1, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | k + 1, env, hp => by
      have ⟨γ₁, hγ₁, hp₁⟩ := params_bounded_below H hlim k env
        (paramsIn_of_le (Nat.le_succ k) hp)
      have ⟨γ₂, hγ₂, hk⟩ := H.cumul hlim (hp k (Nat.lt_succ_self k))
      refine ⟨ordMax γ₁ γ₂, ord_max_lt hγ₁ hγ₂, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hilt | rfl
      · exact H.mono (ord_le_max_left γ₁ γ₂) (hp₁ i hilt)
      · exact H.mono (ord_le_max_right γ₁ γ₂) hk

private theorem pi1Reflecting_iff_derived_of_pos (H : CumHierarchy) {α : Ord}
    (hpos : Ord.zero.lt α) (X : Ord → Prop) :
    Pi1Reflecting H α X ↔ DerivedSet X α := by
  constructor
  · intro href
    have hcof : CofinalBelow α X := by
      intro γ hγα
      rcases H.strict_growth hγα with ⟨p, hpα, hnpγ⟩
      let φ : Pi1 := ⟨0, .eq 0 0⟩
      have hp : ParamsIn (H.dom α) φ.fvBound (fun _ => p) := fun _ _ => hpα
      have hsat : satP1 H α φ (fun _ => p) := rfl
      rcases href φ (fun _ => p) hp hsat with ⟨β, hβα, hXβ, hpβ, _⟩
      have hpβ0 : H.dom β p := hpβ 0 Nat.zero_lt_one
      have hγβ : γ.lt β := by
        rcases ord_trichotomy γ β with h1 | h1 | h1
        · exact h1
        · subst h1; exact False.elim (hnpγ hpβ0)
        · exact False.elim (hnpγ (H.mono (Or.inl h1) hpβ0))
      exact ⟨β, hγβ, hβα, hXβ⟩
    refine ⟨⟨hpos, fun γ hγ => ?_⟩, hcof⟩
    rcases hcof γ hγ with ⟨β, hγβ, hβα, _⟩
    exact ⟨β, hγβ, hβα⟩
  · rintro ⟨hlim, hcof⟩ φ env hp hsat
    have ⟨γ, hγα, hpγ⟩ := params_bounded_below H hlim φ.fvBound env hp
    rcases hcof γ hγα with ⟨β, hγβ, hβα, hXβ⟩
    have hpβ : ParamsIn (H.dom β) φ.fvBound env :=
      paramsIn_mono (fun _ hx => H.mono (Or.inl hγβ) hx) hpγ
    exact ⟨β, hβα, hXβ, hpβ, satP1_downward H (Or.inl hβα) φ env hpβ hsat⟩

private theorem iterPi1Reflecting_iff_iterDerived_of_pos (H : CumHierarchy) (X : Ord → Prop) :
    ∀ (n : Nat) (α : Ord), Ord.zero.lt α → 0 < n →
      (IterPi1Reflecting H n α X ↔ IterDerived n X α)
  | 0, _, _, hn => False.elim (Nat.lt_irrefl 0 hn)
  | 1, α, hpos, _ => pi1Reflecting_iff_derived_of_pos H hpos X
  | n + 2, α, hpos, _ => by
      have ih := iterPi1Reflecting_iff_iterDerived_of_pos H X (n + 1)
      calc IterPi1Reflecting H (n + 2) α X
          ↔ Pi1Reflecting H α (fun σ => IterPi1Reflecting H (n + 1) σ X) := Iff.rfl
        _ ↔ DerivedSet (fun σ => IterPi1Reflecting H (n + 1) σ X) α :=
            pi1Reflecting_iff_derived_of_pos H hpos _
        _ ↔ DerivedSet (IterDerived (n + 1) X) α := by
            unfold DerivedSet CofinalBelow
            constructor
            · rintro ⟨hlim, hcof⟩
              refine ⟨hlim, fun γ hγ => ?_⟩
              rcases hcof γ hγ with ⟨β, hγβ, hβα, hβ⟩
              have hβpos : Ord.zero.lt β := by
                rcases ord_trichotomy Ord.zero γ with h | h | h
                · exact ord_lt_trans h hγβ
                · rw [← h] at hγβ; exact hγβ
                · exact False.elim (ord_not_lt_zero γ h)
              exact ⟨β, hγβ, hβα, (ih β hβpos (Nat.succ_pos n)).1 hβ⟩
            · rintro ⟨hlim, hcof⟩
              refine ⟨hlim, fun γ hγ => ?_⟩
              rcases hcof γ hγ with ⟨β, hγβ, hβα, hβ⟩
              have hβpos : Ord.zero.lt β := by
                rcases ord_trichotomy Ord.zero γ with h | h | h
                · exact ord_lt_trans h hγβ
                · rw [← h] at hγβ; exact hγβ
                · exact False.elim (ord_not_lt_zero γ h)
              exact ⟨β, hγβ, hβα, (ih β hβpos (Nat.succ_pos n)).2 hβ⟩

/-- Part 1 of main: Richter-Aczel equivalence for iterated Π₁-reflection. -/
private theorem part1_richter_aczel (H : CumHierarchy) (α : Ord) (X : Ord → Prop) (n : Nat)
    (hlim : LimitOrd α) (hn : 0 < n) :
    IterPi1Reflecting H n α X ↔ IterDerived n X α :=
  iterPi1Reflecting_iff_iterDerived_of_pos H X n α hlim.1 hn

private theorem satAllBlock_sigma1_downward (H : CumHierarchy) {β α : Ord}
    (helem : Sigma1Elem H β α) (m : Nat) (φ : Delta0) :
    ∀ (k : Nat) (env : Nat → H.U),
      ParamsIn (H.dom β) (φ.fvBound - (k + m)) env →
      satAllBlock (H.dom α) k (satExBlock (H.dom α) m (satD0 H α φ)) env →
      satAllBlock (H.dom β) k (satExBlock (H.dom β) m (satD0 H β φ)) env
  | 0, env, hp, hsat => by
      have hp' : ParamsIn (H.dom β) (Sigma1.fvBound ⟨m, φ⟩) env := by
        simpa [Sigma1.fvBound] using hp
      exact (helem.2 ⟨m, φ⟩ env hp').2 hsat
  | k + 1, env, hp, hsat => by
      intro x hxβ
      have hxα : H.dom α x := H.mono (Or.inl helem.1) hxβ
      have hp' : ParamsIn (H.dom β) (φ.fvBound - (k + m)) (consEnv x env) := by
        apply paramsIn_consEnv hxβ
        have : φ.fvBound - (k + m) - 1 = φ.fvBound - (k + 1 + m) := by
          rw [Nat.sub_sub]; congr 1; omega
        rw [this]; exact hp
      exact satAllBlock_sigma1_downward H helem m φ k (consEnv x env) hp' (hsat x hxα)

/-- Part 2 of main: cofinality of Σ₁-elementary substages implies Π₂-reflection. -/
private theorem part2_pi2_from_sigma1_cofinal (H : CumHierarchy) (α : Ord)
    (hlim : LimitOrd α) (hcof : CofinalBelow α (Sigma1Sub H α)) :
    Pi2Reflecting H α (Sigma1Sub H α) := by
  intro φ env hp hsat
  have ⟨γ, hγα, hpγ⟩ := params_bounded_below H hlim φ.fvBound env hp
  rcases hcof γ hγα with ⟨β, hγβ, hβα, hβelem⟩
  have hpβ : ParamsIn (H.dom β) φ.fvBound env :=
    paramsIn_mono (fun _ hx => H.mono (Or.inl hγβ) hx) hpγ
  exact ⟨β, hβα, hβelem, hpβ,
    satAllBlock_sigma1_downward H hβelem φ.exCount φ.matrix φ.allCount env hpβ hsat⟩

/-- Part 3 of main: stationarity under cofinality > ω implies n-fold Π₁-reflection for all n ≥ 1. -/
private theorem part3_stationary_iterPi1 (H : CumHierarchy) (α : Ord) (X : Ord → Prop)
    (hlim : LimitOrd α)
    (hcf : ∀ Y, CofinalBelow α Y → CofinalBelow α (DerivedSet Y))
    (hstat : StationaryBelow α X) :
    ∀ n, 0 < n → IterPi1Reflecting H n α X := by
  have hcof0 : CofinalBelow α X := by
    intro γ hγα
    let C : Ord → Prop := fun β => γ.lt β
    have hC : IsClubBelow α C := by
      refine ⟨fun δ hδα => ?_, fun β _ hβlim hβcof => ?_⟩
      · rcases hlim.2 (ordMax γ δ) (ord_max_lt hγα hδα) with ⟨β, hmβ, hβα⟩
        exact ⟨β, ord_lt_of_le_of_lt (ord_le_max_right γ δ) hmβ, hβα,
          ord_lt_of_le_of_lt (ord_le_max_left γ δ) hmβ⟩
      · rcases hβcof Ord.zero hβlim.1 with ⟨ξ, _, hξβ, hγξ⟩
        exact ord_lt_trans hγξ hξβ
    rcases hstat C hC with ⟨β, hβα, hγβ, hXβ⟩
    exact ⟨β, hγβ, hβα, hXβ⟩
  have hcof_all : ∀ k, CofinalBelow α (IterDerived k X) := by
    intro k
    induction k with
    | zero => exact hcof0
    | succ k ih => exact hcf (IterDerived k X) ih
  intro n hn
  rw [part1_richter_aczel H α X n hlim hn]
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact ⟨hlim, hcof_all k⟩

/-! ## Section 3: Exact Topographical Characterization for Normal Enumerations -/

private theorem normalEnum_lt_iff (e : NormalEnum) {a b : Ord} :
    (e.fn a).lt (e.fn b) ↔ a.lt b := by
  constructor
  · intro h
    rcases ord_trichotomy a b with h1 | h1 | h1
    · exact h1
    · subst h1; exact False.elim (ord_lt_irrefl _ h)
    · exact False.elim (ord_lt_asym h (e.strictMono h1))
  · exact e.strictMono

private theorem normalEnum_inj (e : NormalEnum) {a b : Ord} (h : e.fn a = e.fn b) : a = b := by
  rcases ord_trichotomy a b with h1 | h1 | h1
  · exact False.elim (ord_lt_irrefl _ (h ▸ e.strictMono h1))
  · exact h1
  · exact False.elim (ord_lt_irrefl _ (h ▸ e.strictMono h1))

private theorem normalEnum_pos_of_pos (e : NormalEnum) {θ : Ord} (hθ : Ord.zero.lt θ) :
    Ord.zero.lt (e.fn θ) := by
  have h1 : (e.fn Ord.zero).lt (e.fn θ) := e.strictMono hθ
  rcases ord_trichotomy Ord.zero (e.fn Ord.zero) with h0 | h0 | h0
  · exact ord_lt_trans h0 h1
  · rw [← h0] at h1; exact h1
  · exact False.elim (ord_not_lt_zero _ h0)

private theorem iterDerived_normalEnum_iff (e : NormalEnum) (θ : Ord) (hθ : Ord.zero.lt θ) :
    let X : Ord → Prop := fun β => ∃ ξ : Ord, Ord.zero.lt ξ ∧ ξ.lt θ ∧ β = e.fn ξ
    ∀ (n : Nat) (β : Ord), 0 < n → Ord.le β (e.fn θ) →
      (IterDerived n X β ↔ ∃ η : Ord, Ord.le η θ ∧ DividesOmegaPow n η ∧ β = e.fn η) := by
  intro X n
  induction n with
  | zero => intro _ hn; exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k ih =>
    cases k with
    | zero =>
      intro β _ hβle
      constructor
      · rintro ⟨hβlim, hβcof⟩
        have hηex : ∃ η : Ord, Ord.zero.lt η ∧ Ord.le η θ ∧ β = e.fn η := by
          rcases hβle with hβlt | rfl
          · rcases e.closed hβlt hβlim hβcof with ⟨η, hηpos, hηlt, rfl⟩
            exact ⟨η, hηpos, Or.inl hηlt, rfl⟩
          · exact ⟨θ, hθ, Or.inr rfl, rfl⟩
        rcases hηex with ⟨η, hηpos, hηle, rfl⟩
        refine ⟨η, hηle, (limitOrd_iff_dividesOmegaPow_one η).1 ⟨hηpos, fun γ hγη => ?_⟩, rfl⟩
        rcases hβcof (e.fn γ) (e.strictMono hγη) with ⟨_, hlt1, hlt2, ⟨ξ, _, _, rfl⟩⟩
        exact ⟨ξ, (normalEnum_lt_iff e).1 hlt1, (normalEnum_lt_iff e).1 hlt2⟩
      · rintro ⟨η, hηle, hηdiv, rfl⟩
        have hηlim : LimitOrd η := (limitOrd_iff_dividesOmegaPow_one η).2 hηdiv
        have hcof : CofinalBelow (e.fn η) X := by
          intro γ hγ
          rcases e.continuous hηlim γ hγ with ⟨ξ, hξη, hγξ⟩
          rcases hηlim.2 ξ hξη with ⟨ξ', hξξ', hξ'η⟩
          have hξ'pos : Ord.zero.lt ξ' := by
            rcases ord_trichotomy Ord.zero ξ with h0 | h0 | h0
            · exact ord_lt_trans h0 hξξ'
            · rw [← h0] at hξξ'; exact hξξ'
            · exact False.elim (ord_not_lt_zero _ h0)
          exact ⟨e.fn ξ', ord_lt_trans hγξ (e.strictMono hξξ'), e.strictMono hξ'η,
            ⟨ξ', hξ'pos, ord_lt_of_lt_of_le hξ'η hηle, rfl⟩⟩
        refine ⟨⟨normalEnum_pos_of_pos e hηlim.1, fun γ hγ => ?_⟩, hcof⟩
        rcases hcof γ hγ with ⟨x, hγx, hxη, _⟩
        exact ⟨x, hγx, hxη⟩
    | succ m =>
      intro β _ hβle
      have ih_m := ih
      constructor
      · rintro ⟨hβlim, hβcof⟩
        have hβcofX : CofinalBelow β X := by
          intro γ hγ
          rcases hβcof γ hγ with ⟨δ, hγδ, hδβ, hδder⟩
          have hδle : Ord.le δ (e.fn θ) := Or.inl (ord_lt_of_lt_of_le hδβ hβle)
          rcases (ih_m δ (Nat.succ_pos m) hδle).1 hδder with ⟨ξ, _, hξdiv, rfl⟩
          have hξlt : ξ.lt θ := (normalEnum_lt_iff e).1 (ord_lt_of_lt_of_le hδβ hβle)
          exact ⟨e.fn ξ, hγδ, hδβ, ⟨ξ, (ord_zero_lt_iff ξ).2 hξdiv.1, hξlt, rfl⟩⟩
        have hηex : ∃ η : Ord, Ord.zero.lt η ∧ Ord.le η θ ∧ β = e.fn η := by
          rcases hβle with hβlt | rfl
          · rcases e.closed hβlt hβlim hβcofX with ⟨η, hηpos, hηlt, rfl⟩
            exact ⟨η, hηpos, Or.inl hηlt, rfl⟩
          · exact ⟨θ, hθ, Or.inr rfl, rfl⟩
        rcases hηex with ⟨η, hηpos, hηle, rfl⟩
        refine ⟨η, hηle, (cofinal_dividesOmegaPow_iff (m + 1) η).1 ⟨hηpos, fun δ hδη => ?_⟩, rfl⟩
        rcases hβcof (e.fn δ) (e.strictMono hδη) with ⟨x, hδx, hxη, hxder⟩
        have hxle : Ord.le x (e.fn θ) := Or.inl (ord_lt_of_lt_of_le hxη (by
          rcases hηle with h1 | rfl
          · exact Or.inl (e.strictMono h1)
          · exact Or.inr rfl))
        rcases (ih_m x (Nat.succ_pos m) hxle).1 hxder with ⟨ξ, _, hξdiv, rfl⟩
        exact ⟨ξ, (normalEnum_lt_iff e).1 hδx, (normalEnum_lt_iff e).1 hxη, hξdiv⟩
      · rintro ⟨η, hηle, hηdiv, rfl⟩
        have hηpos : Ord.zero.lt η := (ord_zero_lt_iff η).2 hηdiv.1
        have hηlim : LimitOrd η := (limitOrd_iff_dividesOmegaPow_one η).2
          (dividesOmegaPow_mono (Nat.succ_le_succ (Nat.zero_le (m + 1))) hηdiv)
        have hηcof : CofinalBelow η (DividesOmegaPow (m + 1)) :=
          ((cofinal_dividesOmegaPow_iff (m + 1) η).2 hηdiv).2
        have hcof : CofinalBelow (e.fn η) (IterDerived (m + 1) X) := by
          intro γ hγ
          rcases e.continuous hηlim γ hγ with ⟨δ, hδη, hγδ⟩
          rcases hηcof δ hδη with ⟨ξ, hδξ, hξη, hξdiv⟩
          have hξle : Ord.le ξ θ := Or.inl (ord_lt_of_lt_of_le hξη hηle)
          have hξle_e : Ord.le (e.fn ξ) (e.fn θ) :=
            Or.inl (e.strictMono (ord_lt_of_lt_of_le hξη hηle))
          exact ⟨e.fn ξ, ord_lt_trans hγδ (e.strictMono hδξ), e.strictMono hξη,
            (ih_m (e.fn ξ) (Nat.succ_pos m) hξle_e).2 ⟨ξ, hξle, hξdiv, rfl⟩⟩
        refine ⟨⟨normalEnum_pos_of_pos e hηpos, fun γ hγ => ?_⟩, hcof⟩
        rcases hcof γ hγ with ⟨x, hγx, hxη, _⟩
        exact ⟨x, hγx, hxη⟩

/-- Part 4 of main: exact topographical characterization for normal enumerations. -/
private theorem part4_topographical (H : CumHierarchy) (e : NormalEnum) (θ : Ord) (n : Nat)
    (hθ : Ord.zero.lt θ) (hn : 0 < n) :
    let X : Ord → Prop := fun β => ∃ ξ : Ord, Ord.zero.lt ξ ∧ ξ.lt θ ∧ β = e.fn ξ
    (IterPi1Reflecting H n (e.fn θ) X ↔ DividesOmegaPow n θ) ∧
    ((IterPi1Reflecting H n (e.fn θ) X ∧ ¬ IterPi1Reflecting H (n + 1) (e.fn θ) X) ↔
      (DividesOmegaPow n θ ∧ ¬ DividesOmegaPow (n + 1) θ)) := by
  intro X
  have heq : ∀ k, 0 < k → (IterPi1Reflecting H k (e.fn θ) X ↔ DividesOmegaPow k θ) := by
    intro k hk
    rw [iterPi1Reflecting_iff_iterDerived_of_pos H X k (e.fn θ) (normalEnum_pos_of_pos e hθ) hk]
    rw [iterDerived_normalEnum_iff e θ hθ k (e.fn θ) hk (ord_le_refl _)]
    constructor
    · rintro ⟨η, _, hηdiv, hEq⟩
      have hθe : θ = η := normalEnum_inj e hEq
      rw [hθe]; exact hηdiv
    · intro hdiv
      exact ⟨θ, ord_le_refl θ, hdiv, rfl⟩
  have h1 := heq n hn
  have h2 := heq (n + 1) (Nat.succ_pos n)
  exact ⟨h1, and_congr h1 (not_congr h2)⟩


/-! ## Section 4A: Ordinal Addition, Left-Subtraction, Modulo ω^d, and d-Equivalence -/

private def termsAdd : List OrdTerm → List OrdTerm → List OrdTerm
  | [], l => l
  | t :: r, [] => t :: r
  | t₁ :: r₁, t₂ :: r₂ =>
      if OrdExp.lt t₁.exp t₂.exp then t₂ :: r₂
      else if OrdExp.lt t₂.exp t₁.exp then t₁ :: termsAdd r₁ (t₂ :: r₂)
      else ⟨t₁.exp, t₁.coeff + t₂.coeff⟩ :: r₂

private theorem termsAdd_nil_right : ∀ l, termsAdd l [] = l
  | [] => rfl
  | _ :: _ => rfl

private theorem termsAdd_head_lt {e : OrdExp} : ∀ {l₁ l₂ : List OrdTerm},
    (∀ t ∈ l₁, OrdExp.lt t.exp e = true) →
    (∀ t ∈ l₂, OrdExp.lt t.exp e = true) →
    ∀ t ∈ termsAdd l₁ l₂, OrdExp.lt t.exp e = true
  | l₁, [], h1, _, t, ht => h1 t (termsAdd_nil_right l₁ ▸ ht)
  | [], t₂ :: r₂, _, h2, t, ht => h2 t ht
  | t₁ :: r₁, t₂ :: r₂, h1, h2, t, ht => by
    unfold termsAdd at ht
    cases hlt1 : OrdExp.lt t₁.exp t₂.exp
    · rw [hlt1] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
      cases hlt2 : OrdExp.lt t₂.exp t₁.exp
      · rw [hlt2] at ht; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact h1 t₁ (List.mem_cons_self ..)
        · exact h2 t (List.mem_cons_of_mem t₂ ht)
      · rw [hlt2] at ht; simp only [↓reduceIte, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact h1 _ (List.mem_cons_self ..)
        · exact termsAdd_head_lt (fun s hs => h1 s (List.mem_cons_of_mem _ hs)) h2 t ht
    · rw [hlt1] at ht; simp only [↓reduceIte] at ht
      exact h2 t ht

private theorem termsAdd_valid : ∀ l₁ l₂, IsCNF l₁ → IsCNF l₂ → IsCNF (termsAdd l₁ l₂)
  | l₁, [], h1, _ => by rw [termsAdd_nil_right]; exact h1
  | [], t₂ :: r₂, _, h2 => h2
  | t₁ :: r₁, t₂ :: r₂, h1, h2 => by
    unfold termsAdd
    cases hlt1 : OrdExp.lt t₁.exp t₂.exp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hlt2 : OrdExp.lt t₂.exp t₁.exp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : t₁.exp = t₂.exp := by
          rcases ordExp_trichotomy t₁.exp t₂.exp with h | h | h
          · rw [h] at hlt1; cases hlt1
          · exact h
          · rw [h] at hlt2; cases hlt2
        cases r₂ with
        | nil => exact Nat.add_pos_left (isCNF_head_pos h1) t₂.coeff
        | cons u₂ ur₂ =>
          exact ⟨Nat.add_pos_left (isCNF_head_pos h1) t₂.coeff, heq ▸ h2.2.1, h2.2.2⟩
      · simp only [↓reduceIte]
        have ih := termsAdd_valid r₁ (t₂ :: r₂) (isCNF_tail h1) h2
        cases hres : termsAdd r₁ (t₂ :: r₂) with
        | nil => exact isCNF_head_pos h1
        | cons u ur =>
          rw [hres] at ih
          refine ⟨isCNF_head_pos h1, ?_, ih⟩
          have hu_mem : u ∈ termsAdd r₁ (t₂ :: r₂) := hres ▸ List.mem_cons_self ..
          exact termsAdd_head_lt (isCNF_head_gt_mem h1)
            (fun s hs => by
              simp only [List.mem_cons] at hs
              rcases hs with rfl | hs
              · exact hlt2
              · exact ordExp_lt_trans (isCNF_head_gt_mem h2 s hs) hlt2)
            u hu_mem
    · simp only [↓reduceIte]; exact h2

private def ordAdd (a b : Ord) : Ord :=
  ⟨termsAdd a.terms b.terms, termsAdd_valid a.terms b.terms a.valid b.valid⟩

private theorem ordAdd_zero (a : Ord) : ordAdd a Ord.zero = a := by
  apply ord_ext; exact termsAdd_nil_right a.terms

private theorem zero_ordAdd (a : Ord) : ordAdd Ord.zero a = a := by
  apply ord_ext; rfl

private theorem termsAdd_assoc : ∀ l₁ l₂ l₃,
    termsAdd (termsAdd l₁ l₂) l₃ = termsAdd l₁ (termsAdd l₂ l₃)
  | l₁, l₂, [] => by rw [termsAdd_nil_right, termsAdd_nil_right]
  | l₁, [], t₃ :: r₃ => by rw [termsAdd_nil_right]; rfl
  | [], t₂ :: r₂, t₃ :: r₃ => rfl
  | t₁ :: r₁, t₂ :: r₂, t₃ :: r₃ => by
    simp only [termsAdd]
    rcases ordExp_trichotomy t₁.exp t₂.exp with h12 | h12 | h12
    · simp only [h12, ↓reduceIte]
      rcases ordExp_trichotomy t₂.exp t₃.exp with h23 | h23 | h23
      · simp only [termsAdd, h23, ordExp_lt_trans h12 h23, ↓reduceIte]
      · simp only [termsAdd, h23, ordExp_lt_irrefl, Bool.false_eq_true, ↓reduceIte]
        rw [← h23]; simp only [h12, ↓reduceIte]
      · simp only [termsAdd, ordExp_lt_asym h23, h23, Bool.false_eq_true, ↓reduceIte, h12]
    · simp only [h12, ordExp_lt_irrefl, Bool.false_eq_true, ↓reduceIte]
      rcases ordExp_trichotomy t₂.exp t₃.exp with h23 | h23 | h23
      · simp only [termsAdd, h12, h23, ↓reduceIte]
      · simp only [termsAdd, h12, h23, ordExp_lt_irrefl, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
      · simp only [termsAdd, h12, ordExp_lt_asym h23, h23, ordExp_lt_irrefl, Bool.false_eq_true, ↓reduceIte]
    · simp only [ordExp_lt_asym h12, h12, Bool.false_eq_true, ↓reduceIte]
      rcases ordExp_trichotomy t₂.exp t₃.exp with h23 | h23 | h23
      · simp only [h23, ↓reduceIte]
        rcases ordExp_trichotomy t₁.exp t₃.exp with h13 | h13 | h13
        · simp only [termsAdd, h13, ↓reduceIte]
        · simp only [termsAdd, h13, ordExp_lt_irrefl, Bool.false_eq_true, ↓reduceIte]
        · simp only [termsAdd, ordExp_lt_asym h13, h13, Bool.false_eq_true, ↓reduceIte]
          congr 1
          have ih := termsAdd_assoc r₁ (t₂ :: r₂) (t₃ :: r₃)
          simpa [termsAdd, h23] using ih
      · simp only [h23, ordExp_lt_irrefl, Bool.false_eq_true, ↓reduceIte]
        have h12' : OrdExp.lt t₃.exp t₁.exp = true := h23 ▸ h12
        simp only [termsAdd, ordExp_lt_asym h12', h12', Bool.false_eq_true, ↓reduceIte]
        congr 1
        have ih := termsAdd_assoc r₁ (t₂ :: r₂) (t₃ :: r₃)
        simpa [termsAdd, h23, ordExp_lt_irrefl] using ih
      · simp only [ordExp_lt_asym h23, h23, Bool.false_eq_true, ↓reduceIte]
        have h31 : OrdExp.lt t₃.exp t₁.exp = true := ordExp_lt_trans h23 h12
        simp only [termsAdd, ordExp_lt_asym h31, h31, ordExp_lt_asym h12, h12, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have ih := termsAdd_assoc r₁ (t₂ :: r₂) (t₃ :: r₃)
        simpa [termsAdd, ordExp_lt_asym h23, h23] using ih

private theorem ordAdd_assoc (a b c : Ord) : ordAdd (ordAdd a b) c = ordAdd a (ordAdd b c) :=
  ord_ext (termsAdd_assoc a.terms b.terms c.terms)

private theorem termsAdd_lt_add_left : ∀ l₁ l₂ l₃,
    IsCNF l₁ → IsCNF l₂ → IsCNF l₃ →
    termsLt l₂ l₃ = true → termsLt (termsAdd l₁ l₂) (termsAdd l₁ l₃) = true
  | [], l₂, l₃, _, _, _, hlt => by
    cases l₂ <;> cases l₃ <;> simpa [termsAdd] using hlt
  | t₁ :: r₁, [], t₃ :: r₃, h1, _, h3, _ => by
    unfold termsAdd
    rcases ordExp_trichotomy t₁.exp t₃.exp with he | he | he
    · rw [he]; simp only [↓reduceIte]; unfold termsLt; rw [he]; rfl
    · rw [he, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold termsLt; rw [he, ordExp_lt_irrefl]
      simp [Nat.lt_add_of_pos_right (isCNF_head_pos h3)]
    · rw [ordExp_lt_asym he, he]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold termsLt; rw [ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
      have ih := termsAdd_lt_add_left r₁ [] (t₃ :: r₃) (isCNF_tail h1) trivial h3 rfl
      rwa [termsAdd_nil_right] at ih
  | _ :: _, _ :: _, [], _, _, _, hlt => by cases hlt
  | _ :: _, [], [], _, _, _, hlt => by cases hlt
  | t₁ :: r₁, t₂ :: r₂, t₃ :: r₃, h1, h2, h3, hlt => by
    unfold termsAdd
    unfold termsLt at hlt
    rcases ordExp_trichotomy t₂.exp t₃.exp with h23 | h23 | h23
    · -- t₂.exp < t₃.exp
      rcases ordExp_trichotomy t₁.exp t₃.exp with h13 | h13 | h13
      · rw [h13]; simp only [↓reduceIte]
        rcases ordExp_trichotomy t₁.exp t₂.exp with h12 | h12 | h12
        · rw [h12]; simp only [↓reduceIte]; unfold termsLt; rw [h23]; rfl
        · rw [h12, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold termsLt; rw [h23]; rfl
        · rw [ordExp_lt_asym h12, h12]; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold termsLt; rw [h13]; rfl
      · rw [h13, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ordExp_lt_asym h23, h23]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold termsLt; rw [h13, ordExp_lt_irrefl]
        simp [Nat.lt_add_of_pos_right (isCNF_head_pos h3)]
      · rw [ordExp_lt_asym h13, h13]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h21 : OrdExp.lt t₂.exp t₁.exp = true := ordExp_lt_trans h23 h13
        rw [ordExp_lt_asym h21, h21]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold termsLt; rw [ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
        exact termsAdd_lt_add_left r₁ (t₂ :: r₂) (t₃ :: r₃) (isCNF_tail h1) h2 h3
          (by unfold termsLt; rw [h23]; rfl)
    · -- t₂.exp = t₃.exp
      rw [h23, ordExp_lt_irrefl] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hlt
      rcases ordExp_trichotomy t₁.exp t₃.exp with h13 | h13 | h13
      · rw [h23, h13]; simp only [↓reduceIte]
        unfold termsLt; rw [h23, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hlt
      · rw [h23, h13, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold termsLt; rw [ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
        rcases Nat.lt_trichotomy t₂.coeff t₃.coeff with hc | hc | hc
        · simp [Nat.add_lt_add_left hc]
        · rw [hc] at hlt ⊢; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt ⊢; exact hlt
        · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt
      · rw [h23, ordExp_lt_asym h13, h13]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold termsLt; rw [ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
        exact termsAdd_lt_add_left r₁ (t₂ :: r₂) (t₃ :: r₃) (isCNF_tail h1) h2 h3
          (by unfold termsLt; rw [h23, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hlt)
    · rw [ordExp_lt_asym h23, h23] at hlt; simp at hlt

private theorem ordAdd_lt_add_left (a : Ord) {b c : Ord} (h : b.lt c) :
    (ordAdd a b).lt (ordAdd a c) :=
  termsAdd_lt_add_left a.terms b.terms c.terms a.valid b.valid c.valid h

private theorem ordAdd_le_left (a b : Ord) : Ord.le a (ordAdd a b) := by
  rcases ord_trichotomy Ord.zero b with h | h | h
  · have h1 := ordAdd_lt_add_left a h; rw [ordAdd_zero] at h1; exact Or.inl h1
  · rw [← h, ordAdd_zero]; exact Or.inr rfl
  · exact False.elim (ord_not_lt_zero b h)

private theorem ordAdd_cancel_left (a : Ord) {b c : Ord} (h : ordAdd a b = ordAdd a c) : b = c := by
  rcases ord_trichotomy b c with h1 | h1 | h1
  · exact False.elim (ord_lt_irrefl _ (h ▸ ordAdd_lt_add_left a h1))
  · exact h1
  · exact False.elim (ord_lt_irrefl _ (h ▸ ordAdd_lt_add_left a h1))

private def termsSub : List OrdTerm → List OrdTerm → List OrdTerm
  | [], l₂ => l₂
  | _ :: _, [] => []
  | t₁ :: r₁, t₂ :: r₂ =>
      if OrdExp.lt t₁.exp t₂.exp then t₂ :: r₂
      else if OrdExp.lt t₂.exp t₁.exp then []
      else if t₁.coeff < t₂.coeff then ⟨t₂.exp, t₂.coeff - t₁.coeff⟩ :: r₂
      else if t₁.coeff == t₂.coeff then termsSub r₁ r₂
      else []

private theorem termsSub_valid : ∀ l₁ l₂, IsCNF l₁ → IsCNF l₂ → IsCNF (termsSub l₁ l₂)
  | [], l₂, _, h2 => h2
  | _ :: _, [], _, _ => trivial
  | t₁ :: r₁, t₂ :: r₂, h1, h2 => by
    unfold termsSub
    cases OrdExp.lt t₁.exp t₂.exp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases OrdExp.lt t₂.exp t₁.exp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hc : t₁.coeff < t₂.coeff
        · simp only [hc, ↓reduceIte]
          cases r₂ with
          | nil => exact Nat.sub_pos_of_lt hc
          | cons u ur => exact ⟨Nat.sub_pos_of_lt hc, h2.2.1, h2.2.2⟩
        · simp only [hc, ↓reduceIte]
          by_cases heq : (t₁.coeff == t₂.coeff) = true
          · simp only [heq, ↓reduceIte]
            exact termsSub_valid r₁ r₂ (isCNF_tail h1) (isCNF_tail h2)
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]; trivial
      · simp only [↓reduceIte]; trivial
    · simp only [↓reduceIte]; exact h2

private theorem termsSub_head_lt {e : OrdExp} : ∀ l₁ l₂,
    (∀ t ∈ l₂, OrdExp.lt t.exp e = true) →
    ∀ t ∈ termsSub l₁ l₂, OrdExp.lt t.exp e = true
  | [], l₂, h2, t, ht => h2 t ht
  | _ :: _, [], _, _, ht => by cases ht
  | t₁ :: r₁, t₂ :: r₂, h2, t, ht => by
    unfold termsSub at ht
    cases h1 : OrdExp.lt t₁.exp t₂.exp
    · rw [h1] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
      cases h2' : OrdExp.lt t₂.exp t₁.exp
      · rw [h2'] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
        by_cases hc : t₁.coeff < t₂.coeff
        · simp only [hc, ↓reduceIte, List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact h2 t₂ (List.mem_cons_self ..)
          · exact h2 t (List.mem_cons_of_mem t₂ ht)
        · simp only [hc, ↓reduceIte] at ht
          by_cases heq : (t₁.coeff == t₂.coeff) = true
          · simp only [heq, ↓reduceIte] at ht
            exact termsSub_head_lt r₁ r₂ (fun s hs => h2 s (List.mem_cons_of_mem t₂ hs)) t ht
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at ht; cases ht
      · rw [h2'] at ht; simp only [↓reduceIte] at ht; cases ht
    · rw [h1] at ht; simp only [↓reduceIte] at ht; exact h2 t ht

private theorem termsAdd_termsSub : ∀ l₁ l₂, IsCNF l₁ → IsCNF l₂ →
    (termsLt l₁ l₂ = true ∨ l₁ = l₂) →
    termsAdd l₁ (termsSub l₁ l₂) = l₂
  | [], l₂, _, _, _ => by cases l₂ <;> rfl
  | t₁ :: r₁, [], _, _, h => by
    rcases h with h | h <;> cases h
  | t₁ :: r₁, t₂ :: r₂, h1, h2, h => by
    unfold termsSub
    rcases ordExp_trichotomy t₁.exp t₂.exp with he | he | he
    · rw [he]; simp only [↓reduceIte]; unfold termsAdd; rw [he]; rfl
    · rw [he, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases Nat.lt_trichotomy t₁.coeff t₂.coeff with hc | hc | hc
      · simp only [hc, ↓reduceIte]; unfold termsAdd; rw [he, ordExp_lt_irrefl]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel' (Nat.le_of_lt hc)]
      · simp only [Nat.lt_irrefl, ↓reduceIte, hc, beq_self_eq_true]
        have hrec : termsLt r₁ r₂ = true ∨ r₁ = r₂ := by
          rcases h with h | h
          · unfold termsLt at h; rw [he, ordExp_lt_irrefl, hc] at h
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at h
            exact Or.inl h
          · cases h; exact Or.inr rfl
        have ht : t₁ = t₂ := by
          cases t₁; cases t₂; simp only at he hc; subst he; subst hc; rfl
        have ih := termsAdd_termsSub r₁ r₂ (isCNF_tail h1) (isCNF_tail h2) hrec
        cases hsub : termsSub r₁ r₂ with
        | nil =>
          rw [hsub] at ih
          rw [termsAdd_nil_right] at ih; rw [ht, ih]; exact termsAdd_nil_right _
        | cons u ur =>
          have hu_lt : OrdExp.lt u.exp t₁.exp = true := by
            have hu_mem : u ∈ termsSub r₁ r₂ := hsub ▸ List.mem_cons_self ..
            exact termsSub_head_lt r₁ r₂ (fun s hs => he ▸ isCNF_head_gt_mem h2 s hs) u hu_mem
          unfold termsAdd
          rw [ordExp_lt_asym hu_lt, hu_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hsub, ih, ht]
      · exfalso
        rcases h with h | h
        · unfold termsLt at h; rw [he, ordExp_lt_irrefl] at h
          simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at h
        · cases h; exact Nat.lt_irrefl _ hc
    · exfalso
      rcases h with h | h
      · unfold termsLt at h; rw [ordExp_lt_asym he, he] at h; simp at h
      · cases h; rw [ordExp_lt_irrefl] at he; cases he

private def ordSub (b a : Ord) : Ord :=
  ⟨termsSub a.terms b.terms, termsSub_valid a.terms b.terms a.valid b.valid⟩

private theorem ordAdd_sub {a b : Ord} (h : Ord.le a b) : ordAdd a (ordSub b a) = b := by
  apply ord_ext
  exact termsAdd_termsSub a.terms b.terms a.valid b.valid
    (h.imp id (fun heq => congrArg Ord.terms heq))

private theorem ordSub_pos {a b : Ord} (h : a.lt b) : Ord.zero.lt (ordSub b a) := by
  rcases ord_trichotomy Ord.zero (ordSub b a) with h1 | h1 | h1
  · exact h1
  · exfalso
    have h2 := ordAdd_sub (Or.inl h)
    rw [← h1, ordAdd_zero] at h2
    subst h2; exact ord_lt_irrefl a h
  · exact False.elim (ord_not_lt_zero _ h1)

private theorem ordSub_add_cancel (a b : Ord) : ordSub (ordAdd a b) a = b :=
  ordAdd_cancel_left a ((ordAdd_sub (ordAdd_le_left a b)).trans rfl)

private def termsModPow (d : Nat) : List OrdTerm → List OrdTerm
  | [] => []
  | t :: r => if OrdExp.lt t.exp ⟨0, d⟩ then t :: r else termsModPow d r

private theorem termsModPow_valid (d : Nat) : ∀ l, IsCNF l → IsCNF (termsModPow d l)
  | [], _ => trivial
  | t :: r, h => by
    unfold termsModPow
    cases OrdExp.lt t.exp ⟨0, d⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact termsModPow_valid d r (isCNF_tail h)
    · simp only [↓reduceIte]; exact h

private def ordModPow (d : Nat) (a : Ord) : Ord :=
  ⟨termsModPow d a.terms, termsModPow_valid d a.terms a.valid⟩

private theorem lt_omegaPow_iff (d : Nat) (a : Ord) :
    a.lt (Ord.omegaPow d) ↔ ∀ t ∈ a.terms, OrdExp.lt t.exp ⟨0, d⟩ = true := by
  unfold Ord.lt Ord.omegaPow
  cases h : a.terms with
  | nil => simp [termsLt]
  | cons t r =>
    have hv : IsCNF (t :: r) := h ▸ a.valid
    unfold termsLt
    constructor
    · intro hlt s hs
      have ht_lt : OrdExp.lt t.exp ⟨0, d⟩ = true := by
        cases hcmp : OrdExp.lt t.exp ⟨0, d⟩ with
        | true => rfl
        | false =>
          rw [hcmp] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hlt
          cases hcmp2 : OrdExp.lt ⟨0, d⟩ t.exp with
          | true => rw [hcmp2] at hlt; simp at hlt
          | false =>
            rw [hcmp2] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hlt
            have hpos := isCNF_head_pos hv
            have hnlt : ¬ (t.coeff < 1) := Nat.not_lt.2 hpos
            simp only [hnlt, ↓reduceIte] at hlt
            by_cases hgt : 1 < t.coeff
            · simp only [hgt, ↓reduceIte] at hlt; cases hlt
            · simp only [hgt, ↓reduceIte] at hlt; cases r <;> cases hlt
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ht_lt
      · exact ordExp_lt_trans (isCNF_head_gt_mem hv s hs) ht_lt
    · intro hall
      rw [hall t (List.mem_cons_self ..)]; rfl

private theorem termsModPow_all_lt (d : Nat) : ∀ l, IsCNF l →
    ∀ t ∈ termsModPow d l, OrdExp.lt t.exp ⟨0, d⟩ = true
  | [], _, _, h => by cases h
  | a :: r, hv, t, ht => by
    unfold termsModPow at ht
    cases ha : OrdExp.lt a.exp ⟨0, d⟩
    · rw [ha] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
      exact termsModPow_all_lt d r (isCNF_tail hv) t ht
    · rw [ha] at ht; simp only [↓reduceIte, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ha
      · exact ordExp_lt_trans (isCNF_head_gt_mem hv t ht) ha

private theorem ordModPow_lt (d : Nat) (a : Ord) : (ordModPow d a).lt (Ord.omegaPow d) :=
  (lt_omegaPow_iff d _).2 (termsModPow_all_lt d a.terms a.valid)

private theorem ordModPow_of_lt {d : Nat} {a : Ord} (h : a.lt (Ord.omegaPow d)) :
    ordModPow d a = a := by
  apply ord_ext
  have hall := (lt_omegaPow_iff d a).1 h
  cases ha : a.terms with
  | nil => simp [ordModPow, ha, termsModPow]
  | cons t r =>
    simp only [ordModPow, ha, termsModPow]
    rw [hall t (ha ▸ List.mem_cons_self ..)]; rfl

private theorem termsModPow_add_of_ge (d : Nat) : ∀ l₁ l₂, IsCNF l₁ → IsCNF l₂ →
    (∃ t ∈ l₂, OrdExp.lt t.exp ⟨0, d⟩ = false) →
    termsModPow d (termsAdd l₁ l₂) = termsModPow d l₂
  | [], l₂, _, _, _ => by cases l₂ <;> rfl
  | _, [], _, _, ⟨_, h, _⟩ => by cases h
  | t₁ :: r₁, t₂ :: r₂, h1, h2, hge2 => by
    have ht2_ge : OrdExp.lt t₂.exp ⟨0, d⟩ = false := by
      rcases hge2 with ⟨s, hs, hge⟩
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact hge
      · cases hc : OrdExp.lt t₂.exp ⟨0, d⟩ with
        | false => rfl
        | true =>
          have := ordExp_lt_trans (isCNF_head_gt_mem h2 s hs) hc
          rw [this] at hge; cases hge
    unfold termsAdd
    rcases ordExp_trichotomy t₁.exp t₂.exp with he | he | he
    · rw [he]; rfl
    · rw [he, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold termsModPow; rw [ht2_ge]; rfl
    · rw [ordExp_lt_asym he, he]; simp only [Bool.false_eq_true, ↓reduceIte]
      have ht1_ge : OrdExp.lt t₁.exp ⟨0, d⟩ = false := by
        cases hc : OrdExp.lt t₁.exp ⟨0, d⟩ with
        | false => rfl
        | true =>
          have := ordExp_lt_trans he hc
          rw [this] at ht2_ge; cases ht2_ge
      unfold termsModPow; rw [ht1_ge]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact termsModPow_add_of_ge d r₁ (t₂ :: r₂) (isCNF_tail h1) h2 hge2

private theorem termsModPow_add_of_lt (d : Nat) : ∀ l₁ l₂, IsCNF l₁ → IsCNF l₂ →
    (∀ t ∈ l₂, OrdExp.lt t.exp ⟨0, d⟩ = true) →
    termsModPow d (termsAdd l₁ l₂) = termsAdd (termsModPow d l₁) l₂
  | [], l₂, _, h2, hlt2 => by
    cases l₂ with
    | nil => rfl
    | cons t₂ r₂ =>
      unfold termsAdd termsModPow
      rw [hlt2 t₂ (List.mem_cons_self ..)]; rfl
  | l₁, [], _, _, _ => by rw [termsAdd_nil_right, termsAdd_nil_right]
  | t₁ :: r₁, t₂ :: r₂, h1, h2, hlt2 => by
    unfold termsModPow
    cases ht1 : OrdExp.lt t₁.exp ⟨0, d⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ht2_lt_t1 : OrdExp.lt t₂.exp t₁.exp = true := by
        have h2d := hlt2 t₂ (List.mem_cons_self ..)
        rw [ordExp_not_lt_iff] at ht1
        rcases ht1 with h | h
        · rw [h]; exact h2d
        · exact ordExp_lt_trans h2d h
      simp only [termsAdd, ordExp_lt_asym ht2_lt_t1, ht2_lt_t1, Bool.false_eq_true, ↓reduceIte]
      simp only [ht1, Bool.false_eq_true, ↓reduceIte]
      exact termsModPow_add_of_lt d r₁ (t₂ :: r₂) (isCNF_tail h1) h2 hlt2
    · simp only [↓reduceIte]
      have hall : ∀ t ∈ termsAdd (t₁ :: r₁) (t₂ :: r₂), OrdExp.lt t.exp ⟨0, d⟩ = true :=
        termsAdd_head_lt (fun s hs => by
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact ht1
          · exact ordExp_lt_trans (isCNF_head_gt_mem h1 s hs) ht1) hlt2
      cases hres : termsAdd (t₁ :: r₁) (t₂ :: r₂) with
      | nil => rfl
      | cons u ur =>
        simp only [hall u (hres ▸ List.mem_cons_self ..), ↓reduceIte]

private theorem ordAdd_lt_omegaPow {d : Nat} {a b : Ord}
    (ha : a.lt (Ord.omegaPow d)) (hb : b.lt (Ord.omegaPow d)) :
    (ordAdd a b).lt (Ord.omegaPow d) :=
  (lt_omegaPow_iff d _).2 (termsAdd_head_lt ((lt_omegaPow_iff d a).1 ha) ((lt_omegaPow_iff d b).1 hb))

private theorem ordAdd_absorb_of_lt_ge {d : Nat} {a b : Ord}
    (ha : a.lt (Ord.omegaPow d)) (hb : ¬ b.lt (Ord.omegaPow d)) :
    ordAdd a b = b := by
  apply ord_ext
  have ha' := (lt_omegaPow_iff d a).1 ha
  cases hb_t : b.terms with
  | nil =>
    exfalso; apply hb; rw [lt_omegaPow_iff, hb_t]; intro _ h; cases h
  | cons tb rb =>
    have htb_ge : OrdExp.lt tb.exp ⟨0, d⟩ = false := by
      cases hc : OrdExp.lt tb.exp ⟨0, d⟩ with
      | false => rfl
      | true =>
        exfalso; apply hb; rw [lt_omegaPow_iff, hb_t]
        intro s hs; simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hc
        · exact ordExp_lt_trans (isCNF_head_gt_mem (hb_t ▸ b.valid) s hs) hc
    cases ha_t : a.terms with
    | nil => simp [ordAdd, ha_t, hb_t, termsAdd]
    | cons ta ra =>
      unfold ordAdd; simp only [ha_t, hb_t, termsAdd]
      have hta_lt : OrdExp.lt ta.exp tb.exp = true := by
        have h1 := ha' ta (ha_t ▸ List.mem_cons_self ..)
        rw [ordExp_not_lt_iff] at htb_ge
        rcases htb_ge with h | h
        · rw [h]; exact h1
        · exact ordExp_lt_trans h1 h
      rw [hta_lt]; rfl

private theorem ordAdd_ge_omegaPow_left {d : Nat} {a : Ord} (ha : ¬ a.lt (Ord.omegaPow d)) (b : Ord) :
    ¬ (ordAdd a b).lt (Ord.omegaPow d) := by
  intro hlt
  exact ha (ord_lt_of_le_of_lt (ordAdd_le_left a b) hlt)

private theorem ordAdd_ge_omegaPow_right {d : Nat} (a : Ord) {b : Ord} (hb : ¬ b.lt (Ord.omegaPow d)) :
    ¬ (ordAdd a b).lt (Ord.omegaPow d) := by
  intro hlt
  have hall := (lt_omegaPow_iff d _).1 hlt
  have hge : ∃ t ∈ b.terms, OrdExp.lt t.exp ⟨0, d⟩ = false := by
    cases hb_t : b.terms with
    | nil => exfalso; apply hb; rw [lt_omegaPow_iff, hb_t]; intro _ h; cases h
    | cons tb rb =>
      refine ⟨tb, List.mem_cons_self .., ?_⟩
      cases hc : OrdExp.lt tb.exp ⟨0, d⟩ with
      | false => rfl
      | true =>
        exfalso; apply hb; rw [lt_omegaPow_iff, hb_t]
        intro s hs; simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hc
        · exact ordExp_lt_trans (isCNF_head_gt_mem (hb_t ▸ b.valid) s hs) hc
  have hmod := termsModPow_add_of_ge d a.terms b.terms a.valid b.valid hge
  have hmod_l : termsModPow d (ordAdd a b).terms = (ordAdd a b).terms :=
    congrArg Ord.terms (ordModPow_of_lt hlt)
  have hsub : termsModPow d b.terms = (ordAdd a b).terms := hmod.symm.trans hmod_l
  -- Actually simpler: b ≤ a + b! Let's prove b ≤ a + b directly?
  -- Wait: in termsModPow_all_lt, every term of termsModPow d b.terms has exp < (0, d),
  -- wait that just says a + b has exp < (0, d). Let's check directly from hge!
  rcases hge with ⟨tb, htb, htb_ge⟩
  -- Head of b has exp ≥ (0, d), so head of a + b has exp ≥ head of b ≥ (0, d)!
  have aux : ∀ l₁ l₂, (∃ t ∈ l₂, OrdExp.lt t.exp ⟨0, d⟩ = false) →
      ∃ t ∈ termsAdd l₁ l₂, OrdExp.lt t.exp ⟨0, d⟩ = false := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ h; exact h
    | cons t₁ r₁ ih =>
      intro l₂ h
      cases l₂ with
      | nil => rcases h with ⟨_, hm, _⟩; cases hm
      | cons t₂ r₂ =>
        unfold termsAdd
        rcases ordExp_trichotomy t₁.exp t₂.exp with he | he | he
        · rw [he]; simp only [↓reduceIte]; exact h
        · rw [he, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
          rcases h with ⟨s, hs, hsge⟩
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact ⟨⟨s.exp, t₁.coeff + s.coeff⟩, List.mem_cons_self .., hsge⟩
          · exact ⟨s, List.mem_cons_of_mem _ hs, hsge⟩
        · rw [ordExp_lt_asym he, he]; simp only [Bool.false_eq_true, ↓reduceIte]
          rcases ih (t₂ :: r₂) h with ⟨s, hs, hsge⟩
          exact ⟨s, List.mem_cons_of_mem _ hs, hsge⟩
  rcases aux a.terms b.terms ⟨tb, htb, htb_ge⟩ with ⟨s, hs, hsge⟩
  have := hall s hs
  rw [this] at hsge; cases hsge

private theorem ordModPow_ordModPow_of_le {d₁ d₂ : Nat} (h : d₁ ≤ d₂) (a : Ord) :
    ordModPow d₁ (ordModPow d₂ a) = ordModPow d₁ a := by
  apply ord_ext
  have aux : ∀ l, termsModPow d₁ (termsModPow d₂ l) = termsModPow d₁ l := by
    intro l
    induction l with
    | nil => rfl
    | cons t r ih =>
      cases h2 : OrdExp.lt t.exp ⟨0, d₂⟩
      · have h1 : OrdExp.lt t.exp ⟨0, d₁⟩ = false := by
          cases hc : OrdExp.lt t.exp ⟨0, d₁⟩ with
          | false => rfl
          | true =>
            have : OrdExp.lt t.exp ⟨0, d₂⟩ = true := by
              rw [ordExp_lt_iff] at hc ⊢
              rcases hc with c1 | ⟨c1, c2⟩
              · exact Or.inl c1
              · exact Or.inr ⟨c1, Nat.lt_of_lt_of_le c2 h⟩
            rw [this] at h2; cases h2
        simp only [termsModPow, h2, h1, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [termsModPow, h2, ↓reduceIte]
  exact aux a.terms

private theorem omegaPow_lt_omegaPow {m n : Nat} (h : m < n) :
    (Ord.omegaPow m).lt (Ord.omegaPow n) := by
  unfold Ord.lt Ord.omegaPow termsLt
  have h1 : OrdExp.lt ⟨0, m⟩ ⟨0, n⟩ = true := (ordExp_lt_iff _ _).2 (Or.inr ⟨rfl, h⟩)
  rw [h1]; rfl

private theorem ord_ge_omegaPow_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) {a : Ord}
    (ha : ¬ a.lt (Ord.omegaPow d₂)) : ¬ a.lt (Ord.omegaPow d₁) := by
  intro hlt
  rcases Nat.eq_or_lt_of_le h with rfl | hlt'
  · exact ha hlt
  · exact ha (ord_lt_trans hlt (omegaPow_lt_omegaPow hlt'))

private theorem ord_lt_omegaPow_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) {a : Ord}
    (ha : a.lt (Ord.omegaPow d₁)) : a.lt (Ord.omegaPow d₂) := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt'
  · exact ha
  · exact ord_lt_trans ha (omegaPow_lt_omegaPow hlt')

private def ordEquiv (d : Nat) (a b : Ord) : Prop :=
  (a.lt (Ord.omegaPow d) ∧ b = a) ∨
  (¬ a.lt (Ord.omegaPow d) ∧ ¬ b.lt (Ord.omegaPow d) ∧ ordModPow d a = ordModPow d b)

private theorem ordEquiv_refl (d : Nat) (a : Ord) : ordEquiv d a a := by
  cases h : termsLt a.terms (Ord.omegaPow d).terms
  · have hn : ¬ a.lt (Ord.omegaPow d) := fun hl => by unfold Ord.lt at hl; rw [hl] at h; cases h
    exact Or.inr ⟨hn, hn, rfl⟩
  · exact Or.inl ⟨h, rfl⟩

private theorem ordEquiv_symm {d : Nat} {a b : Ord} (h : ordEquiv d a b) : ordEquiv d b a := by
  rcases h with ⟨ha, rfl⟩ | ⟨ha, hb, hmod⟩
  · exact Or.inl ⟨ha, rfl⟩
  · exact Or.inr ⟨hb, ha, hmod.symm⟩

private theorem ordEquiv_trans {d : Nat} {a b c : Ord}
    (h1 : ordEquiv d a b) (h2 : ordEquiv d b c) : ordEquiv d a c := by
  rcases h1 with ⟨ha, rfl⟩ | ⟨ha, hb, hm1⟩
  · exact h2
  · rcases h2 with ⟨hb', rfl⟩ | ⟨_, hc, hm2⟩
    · exact False.elim (hb hb')
    · exact Or.inr ⟨ha, hc, hm1.trans hm2⟩

private theorem ordEquiv_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) {a b : Ord}
    (heq : ordEquiv d₂ a b) : ordEquiv d₁ a b := by
  rcases heq with ⟨_, rfl⟩ | ⟨ha, hb, hmod⟩
  · exact ordEquiv_refl d₁ _
  · refine Or.inr ⟨ord_ge_omegaPow_mono h ha, ord_ge_omegaPow_mono h hb, ?_⟩
    rw [← ordModPow_ordModPow_of_le h a, ← ordModPow_ordModPow_of_le h b, hmod]

private theorem ordEquiv_add {d : Nat} {u₁ v₁ u₂ v₂ : Ord}
    (h1 : ordEquiv d u₁ v₁) (h2 : ordEquiv d u₂ v₂) :
    ordEquiv d (ordAdd u₁ u₂) (ordAdd v₁ v₂) := by
  rcases h2 with ⟨hu2, rfl⟩ | ⟨hu2, hv2, hmod2⟩
  · rcases h1 with ⟨_, rfl⟩ | ⟨hu1, hv1, hmod1⟩
    · exact ordEquiv_refl d _
    · refine Or.inr ⟨ordAdd_ge_omegaPow_left hu1 v₂, ordAdd_ge_omegaPow_left hv1 v₂, ?_⟩
      apply ord_ext
      have hu2' := (lt_omegaPow_iff d v₂).1 hu2
      rw [ordModPow, ordModPow]
      simp only [ordAdd]
      rw [termsModPow_add_of_lt d u₁.terms v₂.terms u₁.valid v₂.valid hu2',
          termsModPow_add_of_lt d v₁.terms v₂.terms v₁.valid v₂.valid hu2']
      have hm : termsModPow d u₁.terms = termsModPow d v₁.terms := congrArg Ord.terms hmod1
      rw [hm]
  · refine Or.inr ⟨ordAdd_ge_omegaPow_right u₁ hu2, ordAdd_ge_omegaPow_right v₁ hv2, ?_⟩
    apply ord_ext
    have hge_of : ∀ x : Ord, ¬ x.lt (Ord.omegaPow d) →
        ∃ t ∈ x.terms, OrdExp.lt t.exp ⟨0, d⟩ = false := by
      intro x hx
      cases hxt : x.terms with
      | nil => exfalso; apply hx; rw [lt_omegaPow_iff, hxt]; intro _ hm; cases hm
      | cons tx rx =>
        refine ⟨tx, List.mem_cons_self .., ?_⟩
        cases hc : OrdExp.lt tx.exp ⟨0, d⟩ with
        | false => rfl
        | true =>
          exfalso; apply hx; rw [lt_omegaPow_iff, hxt]
          intro s hs; simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact hc
          · exact ordExp_lt_trans (isCNF_head_gt_mem (hxt ▸ x.valid) s hs) hc
    rw [ordModPow, ordModPow]
    simp only [ordAdd]
    rw [termsModPow_add_of_ge d u₁.terms u₂.terms u₁.valid u₂.valid (hge_of u₂ hu2),
        termsModPow_add_of_ge d v₁.terms v₂.terms v₁.valid v₂.valid (hge_of v₂ hv2)]
    exact congrArg Ord.terms hmod2

private theorem ordAdd_dropLow_modPow (d : Nat) (a : Ord) :
    ordAdd ⟨dropLowTerms d a.terms, dropLowTerms_valid d a.terms a.valid⟩ (ordModPow d a) = a := by
  apply ord_ext
  have aux : ∀ l, IsCNF l → termsAdd (dropLowTerms d l) (termsModPow d l) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons t r ih =>
      intro hv
      unfold dropLowTerms termsModPow
      cases ht : OrdExp.lt t.exp ⟨0, d⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr := ih (isCNF_tail hv)
        cases hm : termsModPow d r with
        | nil =>
          rw [hm, termsAdd_nil_right] at hr
          rw [hr, termsAdd_nil_right]
        | cons u ur =>
          have hu_lt : OrdExp.lt u.exp t.exp = true := by
            have hu_d := termsModPow_all_lt d r (isCNF_tail hv) u (hm ▸ List.mem_cons_self ..)
            rw [ordExp_not_lt_iff] at ht
            rcases ht with h | h
            · rw [h]; exact hu_d
            · exact ordExp_lt_trans hu_d h
          unfold termsAdd
          rw [ordExp_lt_asym hu_lt, hu_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hm, hr]
      · simp only [↓reduceIte]; rfl
  exact aux a.terms a.valid

private theorem ordEquiv_split {d : Nat} {u v u₁ u₂ : Ord}
    (heq : ordEquiv (d + 1) u v) (hu : u = ordAdd u₁ u₂)
    (hu1 : Ord.zero.lt u₁) (hu2 : Ord.zero.lt u₂) :
    ∃ v₁ v₂ : Ord, Ord.zero.lt v₁ ∧ Ord.zero.lt v₂ ∧ v = ordAdd v₁ v₂ ∧
      ordEquiv d u₁ v₁ ∧ ordEquiv d u₂ v₂ := by
  rcases heq with ⟨_, rfl⟩ | ⟨hu_ge, hv_ge, hmod_uv⟩
  · exact ⟨u₁, u₂, hu1, hu2, hu, ordEquiv_refl d u₁, ordEquiv_refl d u₂⟩
  · have hmod_d_uv : ordModPow d u = ordModPow d v := by
      rw [← ordModPow_ordModPow_of_le (Nat.le_succ d) u,
          ← ordModPow_ordModPow_of_le (Nat.le_succ d) v, hmod_uv]
    have h1_dec : u₁.lt (Ord.omegaPow d) ∨ ¬ u₁.lt (Ord.omegaPow d) := by
      cases hc : termsLt u₁.terms (Ord.omegaPow d).terms
      · exact Or.inr (fun hl => by unfold Ord.lt at hl; rw [hl] at hc; cases hc)
      · exact Or.inl hc
    rcases h1_dec with h1 | h1
    · -- Subcase B1: u₁ < ω^d, so u₂ ≥ ω^(d+1)
      have hu2_ge1 : ¬ u₂.lt (Ord.omegaPow (d + 1)) := by
        intro hlt
        exact hu_ge (hu ▸ ordAdd_lt_omegaPow (ord_lt_omegaPow_mono (Nat.le_succ d) h1) hlt)
      have hu2_ge : ¬ u₂.lt (Ord.omegaPow d) := ord_ge_omegaPow_mono (Nat.le_succ d) hu2_ge1
      have hv_pos : Ord.zero.lt v := by
        rcases ord_trichotomy Ord.zero v with h | h | h
        · exact h
        · exfalso; apply hv_ge; rw [← h]; exact (lt_omegaPow_iff _ _).2 (fun _ hm => by cases hm)
        · exact False.elim (ord_not_lt_zero v h)
      refine ⟨u₁, v, hu1, hv_pos, ?_, ordEquiv_refl d u₁, ?_⟩
      · exact (ordAdd_absorb_of_lt_ge (ord_lt_omegaPow_mono (Nat.le_succ d) h1) hv_ge).symm
      · refine Or.inr ⟨hu2_ge, ord_ge_omegaPow_mono (Nat.le_succ d) hv_ge, ?_⟩
        have habs : ordAdd u₁ u₂ = u₂ := ordAdd_absorb_of_lt_ge h1 hu2_ge
        rw [← habs, ← hu, hmod_d_uv]
    · -- u₁ ≥ ω^d
      have h2_dec : u₂.lt (Ord.omegaPow d) ∨ ¬ u₂.lt (Ord.omegaPow d) := by
        cases hc : termsLt u₂.terms (Ord.omegaPow d).terms
        · exact Or.inr (fun hl => by unfold Ord.lt at hl; rw [hl] at hc; cases hc)
        · exact Or.inl hc
      rcases h2_dec with h2 | h2
      · -- Subcase B2: u₁ ≥ ω^d, u₂ < ω^d
        let v_hi : Ord := ⟨dropLowTerms (d + 1) v.terms, dropLowTerms_valid (d + 1) v.terms v.valid⟩
        have hv_decomp : ordAdd v_hi (ordModPow (d + 1) v) = v := ordAdd_dropLow_modPow (d + 1) v
        have hv_hi_ge : ¬ v_hi.lt (Ord.omegaPow (d + 1)) := by
          intro hlt
          exact hv_ge (hv_decomp ▸ ordAdd_lt_omegaPow hlt (ordModPow_lt (d + 1) v))
        have hv_hi_pos : Ord.zero.lt v_hi := by
          rcases ord_trichotomy Ord.zero v_hi with h | h | h
          · exact h
          · exfalso; apply hv_hi_ge; rw [← h]; exact (lt_omegaPow_iff _ _).2 (fun _ hm => by cases hm)
          · exact False.elim (ord_not_lt_zero _ h)
        let v₁ := ordAdd v_hi (ordModPow (d + 1) u₁)
        have hv1_pos : Ord.zero.lt v₁ := ord_lt_of_lt_of_le hv_hi_pos (ordAdd_le_left v_hi _)
        have hmod_u : ordModPow (d + 1) u = ordAdd (ordModPow (d + 1) u₁) u₂ := by
          apply ord_ext
          have hu2' := (lt_omegaPow_iff (d + 1) u₂).1 (ord_lt_omegaPow_mono (Nat.le_succ d) h2)
          rw [hu]; exact termsModPow_add_of_lt (d + 1) u₁.terms u₂.terms u₁.valid u₂.valid hu2'
        refine ⟨v₁, u₂, hv1_pos, hu2, ?_, ?_, ordEquiv_refl d u₂⟩
        · show v = ordAdd (ordAdd v_hi (ordModPow (d + 1) u₁)) u₂
          rw [ordAdd_assoc, ← hmod_u, hmod_uv, hv_decomp]
        · refine Or.inr ⟨h1, ord_ge_omegaPow_mono (Nat.le_succ d) (ordAdd_ge_omegaPow_left hv_hi_ge _), ?_⟩
          have hmod_v1 : ordModPow d v₁ = ordModPow d (ordModPow (d + 1) u₁) := by
            have hv_hi_all_ge : ∀ t ∈ v_hi.terms, OrdExp.lt t.exp ⟨0, d + 1⟩ = false := by
              have aux : ∀ l, ∀ t ∈ dropLowTerms (d + 1) l, OrdExp.lt t.exp ⟨0, d + 1⟩ = false := by
                intro l
                induction l with
                | nil => intro _ hm; cases hm
                | cons a r ih =>
                  intro t ht; unfold dropLowTerms at ht
                  cases ha : OrdExp.lt a.exp ⟨0, d + 1⟩
                  · rw [ha] at ht; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ht
                    rcases ht with rfl | ht
                    · exact ha
                    · exact ih t ht
                  · rw [ha] at ht; simp only [↓reduceIte] at ht; cases ht
              exact aux v.terms
            have hv1_mod1 : ordModPow (d + 1) v₁ = ordModPow (d + 1) u₁ := by
              apply ord_ext
              have hlt_u1 := (lt_omegaPow_iff (d + 1) _).1 (ordModPow_lt (d + 1) u₁)
              rw [ordModPow]; simp only [v₁, ordAdd]
              rw [termsModPow_add_of_lt (d + 1) v_hi.terms (ordModPow (d + 1) u₁).terms
                    v_hi.valid (ordModPow (d + 1) u₁).valid hlt_u1]
              have hdrop_mod : termsModPow (d + 1) v_hi.terms = [] := by
                have aux2 : ∀ l, (∀ t ∈ l, OrdExp.lt t.exp ⟨0, d + 1⟩ = false) →
                    termsModPow (d + 1) l = [] := by
                  intro l hl
                  induction l with
                  | nil => rfl
                  | cons a r ih =>
                    unfold termsModPow; rw [hl a (List.mem_cons_self ..)]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ih (fun s hs => hl s (List.mem_cons_of_mem a hs))
                exact aux2 v_hi.terms hv_hi_all_ge
              rw [hdrop_mod]; cases (ordModPow (d + 1) u₁).terms <;> rfl
            rw [← ordModPow_ordModPow_of_le (Nat.le_succ d) v₁, hv1_mod1]
          rw [hmod_v1, ordModPow_ordModPow_of_le (Nat.le_succ d) u₁]
      · -- Subcase B3: u₁ ≥ ω^d and u₂ ≥ ω^d
        let v₁ := ordAdd (Ord.omegaPow d) (ordModPow d u₁)
        have hv1_pos : Ord.zero.lt v₁ :=
          ord_lt_of_lt_of_le ((ord_zero_lt_iff _).2 (by simp [Ord.omegaPow])) (ordAdd_le_left _ _)
        have hv_pos : Ord.zero.lt v := by
          rcases ord_trichotomy Ord.zero v with h | h | h
          · exact h
          · exfalso; apply hv_ge; rw [← h]; exact (lt_omegaPow_iff _ _).2 (fun _ hm => by cases hm)
          · exact False.elim (ord_not_lt_zero v h)
        have hv1_lt1 : v₁.lt (Ord.omegaPow (d + 1)) :=
          ordAdd_lt_omegaPow (omegaPow_lt_omegaPow (Nat.lt_succ_self d))
            (ord_lt_omegaPow_mono (Nat.le_succ d) (ordModPow_lt d u₁))
        have hv1_ge : ¬ v₁.lt (Ord.omegaPow d) :=
          ordAdd_ge_omegaPow_left (ord_lt_irrefl _) _
        have hmod_v1 : ordModPow d v₁ = ordModPow d u₁ := by
          apply ord_ext
          have hlt_u1 := (lt_omegaPow_iff d _).1 (ordModPow_lt d u₁)
          rw [ordModPow]; simp only [v₁, ordAdd]
          rw [termsModPow_add_of_lt d (Ord.omegaPow d).terms (ordModPow d u₁).terms
                (Ord.omegaPow d).valid (ordModPow d u₁).valid hlt_u1]
          have h0 : termsModPow d (Ord.omegaPow d).terms = [] := by
            unfold Ord.omegaPow termsModPow; rw [ordExp_lt_irrefl]; rfl
          rw [h0]; cases (ordModPow d u₁).terms <;> rfl
        have hmod_u2 : ordModPow d u = ordModPow d u₂ := by
          apply ord_ext
          have hge2 : ∃ t ∈ u₂.terms, OrdExp.lt t.exp ⟨0, d⟩ = false := by
            cases hu2t : u₂.terms with
            | nil => exfalso; apply h2; rw [lt_omegaPow_iff, hu2t]; intro _ hm; cases hm
            | cons t2 r2 =>
              refine ⟨t2, List.mem_cons_self .., ?_⟩
              cases hc : OrdExp.lt t2.exp ⟨0, d⟩ with
              | false => rfl
              | true =>
                exfalso; apply h2; rw [lt_omegaPow_iff, hu2t]
                intro s hs; simp only [List.mem_cons] at hs
                rcases hs with rfl | hs
                · exact hc
                · exact ordExp_lt_trans (isCNF_head_gt_mem (hu2t ▸ u₂.valid) s hs) hc
          rw [hu]; exact termsModPow_add_of_ge d u₁.terms u₂.terms u₁.valid u₂.valid hge2
        refine ⟨v₁, v, hv1_pos, hv_pos, (ordAdd_absorb_of_lt_ge hv1_lt1 hv_ge).symm,
          Or.inr ⟨h1, hv1_ge, hmod_v1.symm⟩,
          Or.inr ⟨h2, ord_ge_omegaPow_mono (Nat.le_succ d) hv_ge, hmod_u2.symm.trans hmod_d_uv⟩⟩


/-! ## Section 4B: Canonical Ordinal Hierarchy, Ehrenfeucht-Fraïssé, and Witness Construction -/

private def ordHierarchy : CumHierarchy where
  U := Ord
  mem x y := x.lt y
  dom α x := x.lt α
  mono hβα hx := ord_lt_of_lt_of_le hx hβα
  trans hx hmem := ord_lt_trans hmem hx
  cumul hlim hx := let ⟨β, h1, h2⟩ := hlim.2 _ hx; ⟨β, h2, h1⟩
  strict_growth hγα := ⟨_, hγα, ord_lt_irrefl _⟩

private theorem shiftTerms_lt_iff : ∀ l₁ l₂,
    termsLt (shiftTerms l₁) (shiftTerms l₂) = termsLt l₁ l₂
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | t₁ :: r₁, t₂ :: r₂ => by
    unfold shiftTerms termsLt
    have he1 : OrdExp.lt ⟨t₁.exp.hi + 1, t₁.exp.lo⟩ ⟨t₂.exp.hi + 1, t₂.exp.lo⟩ =
        OrdExp.lt t₁.exp t₂.exp := by
      cases h : OrdExp.lt t₁.exp t₂.exp
      · cases h' : OrdExp.lt ⟨t₁.exp.hi + 1, t₁.exp.lo⟩ ⟨t₂.exp.hi + 1, t₂.exp.lo⟩
        · rfl
        · exfalso
          rw [ordExp_lt_iff] at h'
          have h1 : OrdExp.lt t₁.exp t₂.exp = true := by
            rw [ordExp_lt_iff]
            rcases h' with c | ⟨c1, c2⟩
            · exact Or.inl (Nat.lt_of_add_lt_add_right c)
            · exact Or.inr ⟨Nat.add_right_cancel c1, c2⟩
          rw [h1] at h; cases h
      · rw [ordExp_lt_iff] at h ⊢
        rcases h with c | ⟨c1, c2⟩
        · exact Or.inl (Nat.add_lt_add_right c 1)
        · exact Or.inr ⟨congrArg (· + 1) c1, c2⟩
    have he2 : OrdExp.lt ⟨t₂.exp.hi + 1, t₂.exp.lo⟩ ⟨t₁.exp.hi + 1, t₁.exp.lo⟩ =
        OrdExp.lt t₂.exp t₁.exp := by
      cases h : OrdExp.lt t₂.exp t₁.exp
      · cases h' : OrdExp.lt ⟨t₂.exp.hi + 1, t₂.exp.lo⟩ ⟨t₁.exp.hi + 1, t₁.exp.lo⟩
        · rfl
        · exfalso
          rw [ordExp_lt_iff] at h'
          have h1 : OrdExp.lt t₂.exp t₁.exp = true := by
            rw [ordExp_lt_iff]
            rcases h' with c | ⟨c1, c2⟩
            · exact Or.inl (Nat.lt_of_add_lt_add_right c)
            · exact Or.inr ⟨Nat.add_right_cancel c1, c2⟩
          rw [h1] at h; cases h
      · rw [ordExp_lt_iff] at h ⊢
        rcases h with c | ⟨c1, c2⟩
        · exact Or.inl (Nat.add_lt_add_right c 1)
        · exact Or.inr ⟨congrArg (· + 1) c1, c2⟩
    simp only [he1, he2]
    cases OrdExp.lt t₁.exp t₂.exp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases OrdExp.lt t₂.exp t₁.exp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : t₁.coeff < t₂.coeff
        · simp only [hc1, ↓reduceIte]
        · simp only [hc1, ↓reduceIte]
          by_cases hc2 : t₂.coeff < t₁.coeff
          · simp only [hc2, ↓reduceIte]
          · simp only [hc2, ↓reduceIte]
            exact shiftTerms_lt_iff r₁ r₂
      · simp only [↓reduceIte]
    · simp only [↓reduceIte]

private theorem mulOmegaOmega_strictMono {a b : Ord} (h : a.lt b) :
    (Ord.mulOmegaOmega a).lt (Ord.mulOmegaOmega b) := by
  unfold Ord.lt Ord.mulOmegaOmega
  rw [shiftTerms_lt_iff]; exact h

private def unshiftTerms : List OrdTerm → List OrdTerm
  | [] => []
  | t :: r => ⟨⟨t.exp.hi - 1, t.exp.lo⟩, t.coeff⟩ :: unshiftTerms r

private theorem unshiftTerms_valid : ∀ l, IsCNF l → (∀ t ∈ l, 0 < t.exp.hi) →
    IsCNF (unshiftTerms l)
  | [], _, _ => trivial
  | [_], h, _ => h
  | t₁ :: t₂ :: r, ⟨hc, hlt, hr⟩, hhi => by
    refine ⟨hc, ?_, unshiftTerms_valid (t₂ :: r) hr (fun s hs => hhi s (List.mem_cons_of_mem t₁ hs))⟩
    have h1 := hhi t₁ (List.mem_cons_self ..)
    have h2 := hhi t₂ (List.mem_cons_of_mem t₁ (List.mem_cons_self ..))
    rw [ordExp_lt_iff] at hlt ⊢
    simp only at *
    rcases hlt with c | ⟨c1, c2⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, c2⟩

private theorem shift_unshift : ∀ l, (∀ t ∈ l, 0 < t.exp.hi) →
    shiftTerms (unshiftTerms l) = l
  | [], _ => rfl
  | t :: r, hhi => by
    have ht := hhi t (List.mem_cons_self ..)
    unfold unshiftTerms shiftTerms
    have h1 : (⟨⟨t.exp.hi - 1 + 1, t.exp.lo⟩, t.coeff⟩ : OrdTerm) = t := by
      cases t with | mk e c =>
      cases e with | mk hi lo =>
      simp only at ht ⊢
      have : hi - 1 + 1 = hi := by omega
      rw [this]
    rw [h1, shift_unshift r (fun s hs => hhi s (List.mem_cons_of_mem t hs))]

private def hiPrefix : List OrdTerm → List OrdTerm
  | [] => []
  | t :: r => if t.exp.hi == 0 then [] else t :: hiPrefix r

private theorem hiPrefix_valid : ∀ l, IsCNF l → IsCNF (hiPrefix l)
  | [], _ => trivial
  | [t], h => by
    unfold hiPrefix
    cases h0 : (t.exp.hi == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
    · simp only [↓reduceIte]; trivial
  | t₁ :: t₂ :: r, ⟨hc, hlt, hr⟩ => by
    unfold hiPrefix
    cases h1 : (t₁.exp.hi == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := hiPrefix_valid (t₂ :: r) hr
      unfold hiPrefix at ih ⊢
      cases h2 : (t₂.exp.hi == 0)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ⟨hc, hlt, ih⟩
      · simp only [↓reduceIte]; exact hc
    · simp only [↓reduceIte]; trivial

private theorem hiPrefix_all_pos : ∀ l, ∀ t ∈ hiPrefix l, 0 < t.exp.hi
  | [], _, h => by cases h
  | a :: r, t, ht => by
    unfold hiPrefix at ht
    cases ha : (a.exp.hi == 0)
    · rw [ha] at ht; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ht
      rcases ht with rfl | ht
      · have hne : t.exp.hi ≠ 0 := by intro h0; rw [h0] at ha; cases ha
        exact Nat.pos_of_ne_zero hne
      · exact hiPrefix_all_pos r t ht
    · rw [ha] at ht; simp only [↓reduceIte] at ht; cases ht

private theorem shiftTerms_all_pos : ∀ l, ∀ t ∈ shiftTerms l, 0 < t.exp.hi
  | [], _, h => by cases h
  | a :: r, t, ht => by
    unfold shiftTerms at ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Nat.succ_pos _
    · exact shiftTerms_all_pos r t ht

private theorem termsLt_hiPrefix_imp : ∀ l₁ l₂,
    (∀ t ∈ l₁, 0 < t.exp.hi) →
    termsLt (hiPrefix l₂) l₁ = true →
    termsLt l₁ l₂ = true → False
  | _, [], _, _, h2 => by cases ‹List OrdTerm› <;> cases h2
  | l₁, a :: r, h1, hlt1, hlt2 => by
    unfold hiPrefix at hlt1
    cases ha : (a.exp.hi == 0)
    · rw [ha] at hlt1; simp only [Bool.false_eq_true, ↓reduceIte] at hlt1
      cases l₁ with
      | nil => cases hlt1
      | cons b r₁ =>
        unfold termsLt at hlt1 hlt2
        rcases ordExp_trichotomy a.exp b.exp with hab | hab | hab
        · rw [ordExp_lt_asym hab, hab] at hlt2; simp at hlt2
        · rw [hab, ordExp_lt_irrefl] at hlt1 hlt2
          simp only [Bool.false_eq_true, ↓reduceIte] at hlt1 hlt2
          rcases Nat.lt_trichotomy a.coeff b.coeff with hc | hc | hc
          · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt2
          · rw [hc] at hlt1 hlt2; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt1 hlt2
            exact termsLt_hiPrefix_imp r₁ r (fun s hs => h1 s (List.mem_cons_of_mem b hs)) hlt1 hlt2
          · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt1
        · rw [ordExp_lt_asym hab, hab] at hlt1; simp at hlt1
    · rw [ha] at hlt1; simp only [↓reduceIte] at hlt1
      cases l₁ with
      | nil => cases hlt1
      | cons b r₁ =>
        have ha0 : a.exp.hi = 0 := beq_iff_eq.1 ha
        have hb0 : 0 < b.exp.hi := h1 b (List.mem_cons_self ..)
        have hab : OrdExp.lt a.exp b.exp = true := (ordExp_lt_iff _ _).2 (Or.inl (ha0 ▸ hb0))
        unfold termsLt at hlt2
        rw [ordExp_lt_asym hab, hab] at hlt2; simp at hlt2

private theorem hiPrefix_lt_of_has_zero : ∀ l, (∃ t ∈ l, t.exp.hi = 0) →
    termsLt (hiPrefix l) l = true
  | [], ⟨_, h, _⟩ => by cases h
  | a :: r, hex => by
    unfold hiPrefix
    cases ha : (a.exp.hi == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold termsLt; rw [ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
      apply hiPrefix_lt_of_has_zero r
      rcases hex with ⟨s, hs, hs0⟩
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · rw [hs0] at ha; cases ha
      · exact ⟨s, hs, hs0⟩
    · simp only [↓reduceIte]; rfl

private theorem hiPrefix_le : ∀ l, termsLt (hiPrefix l) l = true ∨ hiPrefix l = l
  | [] => Or.inr rfl
  | a :: r => by
    unfold hiPrefix
    cases ha : (a.exp.hi == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hiPrefix_le r with h | h
      · exact Or.inl (by unfold termsLt; rw [ordExp_lt_irrefl]; simp [h])
      · exact Or.inr (congrArg (a :: ·) h)
    · simp only [↓reduceIte]; exact Or.inl rfl

private theorem hiPrefix_lt_of_lt_shift {γ θ : Ord} (h : γ.lt (Ord.mulOmegaOmega θ)) :
    (⟨hiPrefix γ.terms, hiPrefix_valid γ.terms γ.valid⟩ : Ord).lt (Ord.mulOmegaOmega θ) := by
  rcases hiPrefix_le γ.terms with h1 | h1
  · exact ord_lt_trans h1 h
  · show termsLt (hiPrefix γ.terms) (Ord.mulOmegaOmega θ).terms = true
    rw [h1]; exact h

private theorem ordAdd_lt_mulOmegaOmega {a b θ : Ord} {d : Nat}
    (ha : a.lt (Ord.mulOmegaOmega θ)) (hb : b.lt (Ord.omegaPow d)) :
    (ordAdd a b).lt (Ord.mulOmegaOmega θ) := by
  have hb_hi0 : ∀ t ∈ b.terms, t.exp.hi = 0 := by
    intro t ht
    have hlt := (lt_omegaPow_iff d b).1 hb t ht
    rw [ordExp_lt_iff] at hlt
    rcases hlt with c | ⟨c1, _⟩
    · exact False.elim (Nat.not_lt_zero _ c)
    · exact c1
  have aux : ∀ l₁ l₂ l₃,
      (∀ t ∈ l₂, t.exp.hi = 0) →
      (∀ t ∈ l₃, 0 < t.exp.hi) →
      termsLt l₁ l₃ = true →
      termsLt (termsAdd l₁ l₂) l₃ = true := by
    intro l₁ l₂ l₃ h2 h3
    induction l₁ generalizing l₃ with
    | nil =>
      intro hlt
      cases l₃ with
      | nil => cases hlt
      | cons t₃ r₃ =>
        cases l₂ with
        | nil => rfl
        | cons t₂ r₂ =>
          unfold termsAdd termsLt
          have ht2 : t₂.exp.hi = 0 := h2 t₂ (List.mem_cons_self ..)
          have ht3 : 0 < t₃.exp.hi := h3 t₃ (List.mem_cons_self ..)
          have hlt23 : OrdExp.lt t₂.exp t₃.exp = true := (ordExp_lt_iff _ _).2 (Or.inl (ht2 ▸ ht3))
          rw [hlt23]; rfl
    | cons t₁ r₁ ih =>
      intro hlt
      cases l₃ with
      | nil => cases hlt
      | cons t₃ r₃ =>
        cases l₂ with
        | nil => rw [termsAdd_nil_right]; exact hlt
        | cons t₂ r₂ =>
          have ht2 : t₂.exp.hi = 0 := h2 t₂ (List.mem_cons_self ..)
          have ht3 : 0 < t₃.exp.hi := h3 t₃ (List.mem_cons_self ..)
          have hlt23 : OrdExp.lt t₂.exp t₃.exp = true := (ordExp_lt_iff _ _).2 (Or.inl (ht2 ▸ ht3))
          unfold termsAdd
          rcases ordExp_trichotomy t₁.exp t₂.exp with h12 | h12 | h12
          · rw [h12]; simp only [↓reduceIte]; unfold termsLt; rw [hlt23]; rfl
          · rw [h12, ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte]
            unfold termsLt; rw [hlt23]; rfl
          · rw [ordExp_lt_asym h12, h12]; simp only [Bool.false_eq_true, ↓reduceIte]
            unfold termsLt at hlt ⊢
            rcases ordExp_trichotomy t₁.exp t₃.exp with h13 | h13 | h13
            · rw [h13]; rfl
            · rw [h13, ordExp_lt_irrefl] at hlt ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
              rcases Nat.lt_trichotomy t₁.coeff t₃.coeff with hc | hc | hc
              · simp [hc]
              · rw [hc] at hlt ⊢; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt ⊢
                exact ih r₃ (fun s hs => h3 s (List.mem_cons_of_mem t₃ hs)) hlt
              · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt
            · rw [ordExp_lt_asym h13, h13] at hlt; simp at hlt
  exact aux a.terms b.terms (Ord.mulOmegaOmega θ).terms hb_hi0
    (shiftTerms_all_pos θ.terms) ha

private def mulOmegaOmegaEnum : NormalEnum where
  fn := Ord.mulOmegaOmega
  strictMono := mulOmegaOmega_strictMono
  continuous := by
    intro θ hθlim γ hγ
    let p : Ord := ⟨hiPrefix γ.terms, hiPrefix_valid γ.terms γ.valid⟩
    have hp_all := hiPrefix_all_pos γ.terms
    let ξ₀ : Ord := ⟨unshiftTerms p.terms, unshiftTerms_valid p.terms p.valid hp_all⟩
    have hp_eq : Ord.mulOmegaOmega ξ₀ = p := ord_ext (shift_unshift p.terms hp_all)
    have hξ₀_lt : ξ₀.lt θ := by
      have hp_lt : (Ord.mulOmegaOmega ξ₀).lt (Ord.mulOmegaOmega θ) :=
        hp_eq.symm ▸ hiPrefix_lt_of_lt_shift hγ
      unfold Ord.lt Ord.mulOmegaOmega at hp_lt
      rwa [shiftTerms_lt_iff] at hp_lt
    rcases hθlim.2 ξ₀ hξ₀_lt with ⟨ξ, hξ₀ξ, hξθ⟩
    refine ⟨ξ, hξθ, ?_⟩
    have hlt_p_ξ : p.lt (Ord.mulOmegaOmega ξ) := hp_eq ▸ mulOmegaOmega_strictMono hξ₀ξ
    -- γ < mulOmegaOmega ξ because p = hiPrefix γ < mulOmegaOmega ξ and γ's remaining terms have hi = 0
    have hγ_lt : γ.lt (Ord.mulOmegaOmega ξ) := by
      rcases ord_trichotomy γ (Ord.mulOmegaOmega ξ) with h | h | h
      · exact h
      · exfalso
        have hnot : ¬ (Ord.mulOmegaOmega ξ).lt (Ord.mulOmegaOmega ξ) := ord_lt_irrefl _
        -- Wait: if γ = mulOmegaOmega ξ, then hiPrefix γ = γ, contradicting p < mulOmegaOmega ξ
        have hall : ∀ t ∈ γ.terms, 0 < t.exp.hi := h ▸ shiftTerms_all_pos ξ.terms
        have hpeq : hiPrefix γ.terms = γ.terms := by
          have aux : ∀ l, (∀ t ∈ l, 0 < t.exp.hi) → hiPrefix l = l := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a r ih =>
              unfold hiPrefix
              have ha : a.exp.hi ≠ 0 := Nat.ne_of_gt (hl a (List.mem_cons_self ..))
              have hb : (a.exp.hi == 0) = false := by
                cases h0 : (a.exp.hi == 0) with
                | false => rfl
                | true => exact False.elim (ha (beq_iff_eq.1 h0))
              rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact congrArg (a :: ·) (ih (fun s hs => hl s (List.mem_cons_of_mem a hs)))
          exact aux γ.terms hall
        have hp_eq_γ : p = γ := ord_ext hpeq
        rw [hp_eq_γ, h] at hlt_p_ξ
        exact ord_lt_irrefl _ hlt_p_ξ
      · exfalso
        exact termsLt_hiPrefix_imp (Ord.mulOmegaOmega ξ).terms γ.terms
          (shiftTerms_all_pos ξ.terms) hlt_p_ξ h
    exact hγ_lt
  closed := by
    intro β θ hβθ hβlim hβcof
    have hall : ∀ t ∈ β.terms, 0 < t.exp.hi := by
      intro t ht
      by_cases h0 : t.exp.hi = 0
      · exfalso
        let p : Ord := ⟨hiPrefix β.terms, hiPrefix_valid β.terms β.valid⟩
        have hp_lt : p.lt β := hiPrefix_lt_of_has_zero β.terms ⟨t, ht, h0⟩
        rcases hβcof p hp_lt with ⟨x, hpx, hxβ, ⟨ξ, _, _, rfl⟩⟩
        exact termsLt_hiPrefix_imp (Ord.mulOmegaOmega ξ).terms β.terms
          (shiftTerms_all_pos ξ.terms) hpx hxβ
      · exact Nat.pos_of_ne_zero h0
    let η : Ord := ⟨unshiftTerms β.terms, unshiftTerms_valid β.terms β.valid hall⟩
    have hηeq : Ord.mulOmegaOmega η = β := ord_ext (shift_unshift β.terms hall)
    have hηpos : Ord.zero.lt η := by
      have h1 : (Ord.mulOmegaOmega Ord.zero).lt (Ord.mulOmegaOmega η) := hηeq.symm ▸ hβlim.1
      unfold Ord.lt Ord.mulOmegaOmega at h1
      rwa [shiftTerms_lt_iff] at h1
    have hηlt : η.lt θ := by
      have h1 : (Ord.mulOmegaOmega η).lt (Ord.mulOmegaOmega θ) := hηeq.symm ▸ hβθ
      unfold Ord.lt Ord.mulOmegaOmega at h1
      rwa [shiftTerms_lt_iff] at h1
    exact ⟨η, hηpos, hηlt, hηeq.symm⟩

/-! ### Ehrenfeucht-Fraïssé Back-and-Forth on `ordHierarchy` -/

private def d0Depth : Delta0 → Nat
  | .eq _ _ => 0
  | .mem _ _ => 0
  | .not φ => d0Depth φ
  | .and φ ψ => max (d0Depth φ) (d0Depth ψ)
  | .bEx _ body => d0Depth body + 1

private def EnvEquiv (d k : Nat) (env₁ env₂ : Nat → Ord) : Prop :=
  (∀ i, i < k → ∀ j, j < k → (env₁ i = env₁ j ↔ env₂ i = env₂ j)) ∧
  (∀ i, i < k → ∀ j, j < k → ((env₁ i).lt (env₁ j) ↔ (env₂ i).lt (env₂ j))) ∧
  (∀ i, i < k → ordEquiv d (env₁ i) (env₂ i)) ∧
  (∀ i, i < k → ∀ j, j < k → (env₁ i).lt (env₁ j) →
    ordEquiv d (ordSub (env₁ j) (env₁ i)) (ordSub (env₂ j) (env₂ i)))

private theorem envEquiv_refl (d k : Nat) (env : Nat → Ord) : EnvEquiv d k env env :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
   fun _ _ => ordEquiv_refl d _, fun _ _ _ _ _ => ordEquiv_refl d _⟩

private theorem envEquiv_symm {d k : Nat} {env₁ env₂ : Nat → Ord}
    (h : EnvEquiv d k env₁ env₂) : EnvEquiv d k env₂ env₁ :=
  ⟨fun i hi j hj => (h.1 i hi j hj).symm,
   fun i hi j hj => (h.2.1 i hi j hj).symm,
   fun i hi => ordEquiv_symm (h.2.2.1 i hi),
   fun i hi j hj hlt => ordEquiv_symm (h.2.2.2 i hi j hj ((h.2.1 i hi j hj).2 hlt))⟩

private theorem envEquiv_mono {d₁ d₂ k : Nat} (hd : d₁ ≤ d₂) {env₁ env₂ : Nat → Ord}
    (h : EnvEquiv d₂ k env₁ env₂) : EnvEquiv d₁ k env₁ env₂ :=
  ⟨h.1, h.2.1,
   fun i hi => ordEquiv_mono hd (h.2.2.1 i hi),
   fun i hi j hj hlt => ordEquiv_mono hd (h.2.2.2 i hi j hj hlt)⟩

private theorem envEquiv_of_le_k {d k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {env₁ env₂ : Nat → Ord}
    (h : EnvEquiv d k₂ env₁ env₂) : EnvEquiv d k₁ env₁ env₂ :=
  ⟨fun i hi j hj => h.1 i (Nat.lt_of_lt_of_le hi hk) j (Nat.lt_of_lt_of_le hj hk),
   fun i hi j hj => h.2.1 i (Nat.lt_of_lt_of_le hi hk) j (Nat.lt_of_lt_of_le hj hk),
   fun i hi => h.2.2.1 i (Nat.lt_of_lt_of_le hi hk),
   fun i hi j hj hlt => h.2.2.2 i (Nat.lt_of_lt_of_le hi hk) j (Nat.lt_of_lt_of_le hj hk) hlt⟩

/-- Constructive search for the tightest lower and upper neighbors of `x` among
    `{env i | i < k}`, or an exact match. -/
private theorem find_neighbors (env : Nat → Ord) (x : Ord) :
    ∀ k : Nat,
      (∃ i, i < k ∧ env i = x) ∨
      ((∀ i, i < k → env i ≠ x) ∧
       ((∀ i, i < k → x.lt (env i)) ∨
        (∃ lo, lo < k ∧ (env lo).lt x ∧ ∀ i, i < k → (env i).lt x → Ord.le (env i) (env lo))) ∧
       ((∀ i, i < k → (env i).lt x) ∨
        (∃ hi, hi < k ∧ x.lt (env hi) ∧ ∀ i, i < k → x.lt (env i) → Ord.le (env hi) (env i))))
  | 0 => Or.inr ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),
                 Or.inl (fun _ h => False.elim (Nat.not_lt_zero _ h)),
                 Or.inl (fun _ h => False.elim (Nat.not_lt_zero _ h))⟩
  | k + 1 => by
    rcases find_neighbors env x k with ⟨i, hi, heq⟩ | ⟨hne, hlo, hhi⟩
    · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, heq⟩
    · rcases ord_trichotomy (env k) x with hlt | heq | hgt
      · -- env k < x
        refine Or.inr ⟨fun i hi => ?_, ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
          · exact hne i hi'
          · exact fun h => ord_lt_irrefl x (h ▸ hlt)
        · rcases hlo with hall | ⟨lo, hlo_lt, hlo_x, hlo_max⟩
          · refine Or.inr ⟨k, Nat.lt_succ_self k, hlt, fun i hi hix => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
            · exact False.elim (ord_lt_asym hix (hall i hi'))
            · exact ord_le_refl _
          · rcases ord_trichotomy (env lo) (env k) with hlk | hlk | hlk
            · refine Or.inr ⟨k, Nat.lt_succ_self k, hlt, fun i hi hix => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
              · exact ord_le_trans (hlo_max i hi' hix) (Or.inl hlk)
              · exact ord_le_refl _
            · refine Or.inr ⟨lo, Nat.lt_succ_of_lt hlo_lt, hlo_x, fun i hi hix => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
              · exact hlo_max i hi' hix
              · exact Or.inr hlk.symm
            · refine Or.inr ⟨lo, Nat.lt_succ_of_lt hlo_lt, hlo_x, fun i hi hix => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
              · exact hlo_max i hi' hix
              · exact Or.inl hlk
        · rcases hhi with hall | ⟨hi_idx, hhi_lt, hhi_x, hhi_min⟩
          · refine Or.inl (fun i hi => ?_)
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
            · exact hall i hi'
            · exact hlt
          · refine Or.inr ⟨hi_idx, Nat.lt_succ_of_lt hhi_lt, hhi_x, fun i hi hxi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
            · exact hhi_min i hi' hxi
            · exact False.elim (ord_lt_asym hlt hxi)
      · exact Or.inl ⟨k, Nat.lt_succ_self k, heq⟩
      · -- x < env k
        refine Or.inr ⟨fun i hi => ?_, ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
          · exact hne i hi'
          · exact fun h => ord_lt_irrefl x (h ▸ hgt)
        · rcases hlo with hall | ⟨lo, hlo_lt, hlo_x, hlo_max⟩
          · refine Or.inl (fun i hi => ?_)
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
            · exact hall i hi'
            · exact hgt
          · refine Or.inr ⟨lo, Nat.lt_succ_of_lt hlo_lt, hlo_x, fun i hi hix => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
            · exact hlo_max i hi' hix
            · exact False.elim (ord_lt_asym hix hgt)
        · rcases hhi with hall | ⟨hi_idx, hhi_lt, hhi_x, hhi_min⟩
          · refine Or.inr ⟨k, Nat.lt_succ_self k, hgt, fun i hi hxi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
            · exact False.elim (ord_lt_asym (hall i hi') hxi)
            · exact ord_le_refl _
          · rcases ord_trichotomy (env k) (env hi_idx) with hkh | hkh | hkh
            · refine Or.inr ⟨k, Nat.lt_succ_self k, hgt, fun i hi hxi => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
              · exact ord_le_trans (Or.inl hkh) (hhi_min i hi' hxi)
              · exact ord_le_refl _
            · refine Or.inr ⟨hi_idx, Nat.lt_succ_of_lt hhi_lt, hhi_x, fun i hi hxi => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
              · exact hhi_min i hi' hxi
              · exact Or.inr hkh.symm
            · refine Or.inr ⟨hi_idx, Nat.lt_succ_of_lt hhi_lt, hhi_x, fun i hi hxi => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
              · exact hhi_min i hi' hxi
              · exact Or.inl hkh

/-- Extending `EnvEquiv` by a single element `x` and `y` when all order/difference
    relations to existing indices `i < k` match. -/
private theorem envEquiv_cons {d k : Nat} {env₁ env₂ : Nat → Ord} {x y : Ord}
    (h : EnvEquiv d k env₁ env₂)
    (heq_xy : ordEquiv d x y)
    (heq_i : ∀ i, i < k → (x = env₁ i ↔ y = env₂ i))
    (hlt_i : ∀ i, i < k → (x.lt (env₁ i) ↔ y.lt (env₂ i)))
    (hgt_i : ∀ i, i < k → ((env₁ i).lt x ↔ (env₂ i).lt y))
    (hsub_hi : ∀ i, i < k → x.lt (env₁ i) →
      ordEquiv d (ordSub (env₁ i) x) (ordSub (env₂ i) y))
    (hsub_lo : ∀ i, i < k → (env₁ i).lt x →
      ordEquiv d (ordSub x (env₁ i)) (ordSub y (env₂ i))) :
    EnvEquiv d (k + 1) (consEnv x env₁) (consEnv y env₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    cases i with
    | zero =>
      cases j with
      | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | succ j' => exact heq_i j' (Nat.lt_of_succ_lt_succ hj)
    | succ i' =>
      cases j with
      | zero =>
        simp only [consEnv, eq_comm]
        exact heq_i i' (Nat.lt_of_succ_lt_succ hi)
      | succ j' => exact h.1 i' (Nat.lt_of_succ_lt_succ hi) j' (Nat.lt_of_succ_lt_succ hj)
  · intro i hi j hj
    cases i with
    | zero =>
      cases j with
      | zero => exact ⟨fun h1 => False.elim (ord_lt_irrefl x h1), fun h1 => False.elim (ord_lt_irrefl y h1)⟩
      | succ j' => exact hlt_i j' (Nat.lt_of_succ_lt_succ hj)
    | succ i' =>
      cases j with
      | zero => exact hgt_i i' (Nat.lt_of_succ_lt_succ hi)
      | succ j' => exact h.2.1 i' (Nat.lt_of_succ_lt_succ hi) j' (Nat.lt_of_succ_lt_succ hj)
  · intro i hi
    cases i with
    | zero => exact heq_xy
    | succ i' => exact h.2.2.1 i' (Nat.lt_of_succ_lt_succ hi)
  · intro i hi j hj hlt
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (ord_lt_irrefl x hlt)
      | succ j' => exact hsub_hi j' (Nat.lt_of_succ_lt_succ hj) hlt
    | succ i' =>
      cases j with
      | zero => exact hsub_lo i' (Nat.lt_of_succ_lt_succ hi) hlt
      | succ j' => exact h.2.2.2 i' (Nat.lt_of_succ_lt_succ hi) j' (Nat.lt_of_succ_lt_succ hj) hlt

private theorem ordSub_triangle {a b c : Ord} (hab : Ord.le a b) (hbc : Ord.le b c) :
    ordSub c a = ordAdd (ordSub b a) (ordSub c b) := by
  apply ordAdd_cancel_left a
  rw [ordAdd_sub (ord_le_trans hab hbc), ← ordAdd_assoc, ordAdd_sub hab, ordAdd_sub hbc]

/-- Back-and-forth step for bounded existential quantifiers `∃ x < env₁ b`. -/
private theorem envEquiv_bEx_step {d k : Nat} {env₁ env₂ : Nat → Ord}
    (h : EnvEquiv (d + 1) k env₁ env₂) {b : Nat} (hb : b < k)
    {x : Ord} (hxb : x.lt (env₁ b)) :
    ∃ y : Ord, y.lt (env₂ b) ∧ EnvEquiv d (k + 1) (consEnv x env₁) (consEnv y env₂) := by
  have hd : EnvEquiv d k env₁ env₂ := envEquiv_mono (Nat.le_succ d) h
  rcases find_neighbors env₁ x k with ⟨i₀, hi₀, heq₀⟩ | ⟨hne, hlo, hhi⟩
  · -- x = env₁ i₀: pick y = env₂ i₀
    refine ⟨env₂ i₀, (h.2.1 i₀ hi₀ b hb).1 (heq₀ ▸ hxb), ?_⟩
    subst heq₀
    exact envEquiv_cons hd (hd.2.2.1 i₀ hi₀)
      (fun i hi => hd.1 i₀ hi₀ i hi)
      (fun i hi => hd.2.1 i₀ hi₀ i hi)
      (fun i hi => hd.2.1 i hi i₀ hi₀)
      (fun i hi hlt => hd.2.2.2 i₀ hi₀ i hi hlt)
      (fun i hi hlt => hd.2.2.2 i hi i₀ hi₀ hlt)
  · -- x is strictly below env₁ b, so a tightest upper neighbor `hi` must exist!
    have ⟨hi_idx, hhi_lt, hhi_x, hhi_min⟩ :
        ∃ hi, hi < k ∧ x.lt (env₁ hi) ∧ ∀ i, i < k → x.lt (env₁ i) → Ord.le (env₁ hi) (env₁ i) := by
      rcases hhi with hall | hex
      · exact False.elim (ord_lt_asym (hall b hb) hxb)
      · exact hex
    rcases hlo with hall_gt | ⟨lo_idx, hlo_lt, hlo_x, hlo_max⟩
    · -- x < all env₁ i (including env₁ hi_idx)
      rcases ord_trichotomy Ord.zero x with hxpos | hx0 | hlt0
      · -- 0 < x < env₁ hi_idx: split env₁ hi_idx = x + (env₁ hi_idx - x)
        have hu : env₁ hi_idx = ordAdd x (ordSub (env₁ hi_idx) x) := (ordAdd_sub (Or.inl hhi_x)).symm
        rcases ordEquiv_split (h.2.2.1 hi_idx hhi_lt) hu hxpos (ordSub_pos hhi_x) with
          ⟨y, v₂, hypos, hv2pos, hvy, hy_eq, hv2_eq⟩
        have hy_lt_hi : y.lt (env₂ hi_idx) := by
          have h1 := ordAdd_lt_add_left y hv2pos
          rw [ordAdd_zero, ← hvy] at h1; exact h1
        have hv2_sub : v₂ = ordSub (env₂ hi_idx) y := by
          rw [hvy, ordSub_add_cancel]
        have hy_lt_all : ∀ i, i < k → y.lt (env₂ i) := by
          intro i hi
          have hle1 : Ord.le (env₁ hi_idx) (env₁ i) := hhi_min i hi (hall_gt i hi)
          have hle2 : Ord.le (env₂ hi_idx) (env₂ i) := by
            rcases hle1 with hlt1 | heq1
            · exact Or.inl ((h.2.1 hi_idx hhi_lt i hi).1 hlt1)
            · exact Or.inr ((h.1 hi_idx hhi_lt i hi).1 heq1)
          exact ord_lt_of_lt_of_le hy_lt_hi hle2
        refine ⟨y, hy_lt_all b hb, envEquiv_cons hd hy_eq ?_ ?_ ?_ ?_ ?_⟩
        · intro i hi
          exact ⟨fun he => False.elim (hne i hi he.symm),
                 fun he => False.elim (ord_lt_irrefl y (he ▸ hy_lt_all i hi))⟩
        · intro i hi
          exact ⟨fun _ => hy_lt_all i hi, fun _ => hall_gt i hi⟩
        · intro i hi
          exact ⟨fun h1 => False.elim (ord_lt_asym h1 (hall_gt i hi)),
                 fun h1 => False.elim (ord_lt_asym h1 (hy_lt_all i hi))⟩
        · intro i hi hxi
          have hle1 : Ord.le (env₁ hi_idx) (env₁ i) := hhi_min i hi hxi
          have hle2 : Ord.le (env₂ hi_idx) (env₂ i) := by
            rcases hle1 with hlt1 | heq1
            · exact Or.inl ((h.2.1 hi_idx hhi_lt i hi).1 hlt1)
            · exact Or.inr ((h.1 hi_idx hhi_lt i hi).1 heq1)
          rw [ordSub_triangle (Or.inl hhi_x) hle1, ordSub_triangle (Or.inl hy_lt_hi) hle2]
          apply ordEquiv_add (hv2_sub ▸ hv2_eq)
          rcases hle1 with hlt1 | heq1
          · exact hd.2.2.2 hi_idx hhi_lt i hi hlt1
          · have heq2 : env₂ hi_idx = env₂ i := (h.1 hi_idx hhi_lt i hi).1 heq1
            have hs1 : ordSub (env₁ i) (env₁ hi_idx) = Ord.zero := by
              rw [heq1]; exact ordAdd_cancel_left (env₁ i) (by rw [ordAdd_sub (ord_le_refl _), ordAdd_zero])
            have hs2 : ordSub (env₂ i) (env₂ hi_idx) = Ord.zero := by
              rw [heq2]; exact ordAdd_cancel_left (env₂ i) (by rw [ordAdd_sub (ord_le_refl _), ordAdd_zero])
            rw [hs1, hs2]; exact ordEquiv_refl d Ord.zero
        · intro i hi hix
          exact False.elim (ord_lt_asym hix (hall_gt i hi))
      · -- x = 0: pick y = 0
        subst hx0
        have hy_lt_all : ∀ i, i < k → Ord.zero.lt (env₂ i) := by
          intro i hi
          have h1 : Ord.zero.lt (env₁ i) := hall_gt i hi
          rcases ord_trichotomy Ord.zero (env₂ i) with h2 | h2 | h2
          · exact h2
          · exfalso
            rcases h.2.2.1 i hi with ⟨_, he⟩ | ⟨_, hge2, _⟩
            · rw [← h2] at he; rw [← he] at h1; exact ord_lt_irrefl _ h1
            · apply hge2; rw [← h2]; exact (lt_omegaPow_iff _ _).2 (fun _ hm => by cases hm)
          · exact False.elim (ord_not_lt_zero _ h2)
        refine ⟨Ord.zero, hy_lt_all b hb, envEquiv_cons hd (ordEquiv_refl d Ord.zero) ?_ ?_ ?_ ?_ ?_⟩
        · intro i hi
          exact ⟨fun he => False.elim (hne i hi he.symm),
                 fun he => False.elim (ord_lt_irrefl _ (he ▸ hy_lt_all i hi))⟩
        · intro i hi
          exact ⟨fun _ => hy_lt_all i hi, fun _ => hall_gt i hi⟩
        · intro i hi
          exact ⟨fun h1 => False.elim (ord_not_lt_zero _ h1),
                 fun h1 => False.elim (ord_not_lt_zero _ h1)⟩
        · intro i hi _
          have hs1 : ordSub (env₁ i) Ord.zero = env₁ i := ordAdd_cancel_left Ord.zero (by rw [ordAdd_sub (Or.inl (hall_gt i hi)), zero_ordAdd])
          have hs2 : ordSub (env₂ i) Ord.zero = env₂ i := ordAdd_cancel_left Ord.zero (by rw [ordAdd_sub (Or.inl (hy_lt_all i hi)), zero_ordAdd])
          rw [hs1, hs2]; exact hd.2.2.1 i hi
        · intro i _ h1; exact False.elim (ord_not_lt_zero _ h1)
      · exact False.elim (ord_not_lt_zero x hlt0)
    · -- env₁ lo_idx < x < env₁ hi_idx: split (env₁ hi_idx - env₁ lo_idx)
      have hlo_hi1 : (env₁ lo_idx).lt (env₁ hi_idx) := ord_lt_trans hlo_x hhi_x
      have hlo_hi2 : (env₂ lo_idx).lt (env₂ hi_idx) := (h.2.1 lo_idx hlo_lt hi_idx hhi_lt).1 hlo_hi1
      have htri : ordSub (env₁ hi_idx) (env₁ lo_idx) =
          ordAdd (ordSub x (env₁ lo_idx)) (ordSub (env₁ hi_idx) x) :=
        ordSub_triangle (Or.inl hlo_x) (Or.inl hhi_x)
      rcases ordEquiv_split (h.2.2.2 lo_idx hlo_lt hi_idx hhi_lt hlo_hi1) htri
          (ordSub_pos hlo_x) (ordSub_pos hhi_x) with
        ⟨v₁, v₂, hv1pos, hv2pos, hsub_eq, hv1_eq, hv2_eq⟩
      let y := ordAdd (env₂ lo_idx) v₁
      have hlo_y : (env₂ lo_idx).lt y := by
        have h1 := ordAdd_lt_add_left (env₂ lo_idx) hv1pos
        rwa [ordAdd_zero] at h1
      have hy_hi : y.lt (env₂ hi_idx) := by
        have h1 := ordAdd_lt_add_left y hv2pos
        rw [ordAdd_zero, ordAdd_assoc, ← hsub_eq, ordAdd_sub (Or.inl hlo_hi2)] at h1
        exact h1
      have hv1_sub : v₁ = ordSub y (env₂ lo_idx) := (ordSub_add_cancel (env₂ lo_idx) v₁).symm
      have hv2_sub : v₂ = ordSub (env₂ hi_idx) y := by
        apply ordAdd_cancel_left y
        rw [ordAdd_sub (Or.inl hy_hi), ordAdd_assoc, ← hsub_eq, ordAdd_sub (Or.inl hlo_hi2)]
      have hy_eq : ordEquiv d x y := by
        have hx_eq : x = ordAdd (env₁ lo_idx) (ordSub x (env₁ lo_idx)) := (ordAdd_sub (Or.inl hlo_x)).symm
        rw [hx_eq]
        exact ordEquiv_add (hd.2.2.1 lo_idx hlo_lt) hv1_eq
      have hord_i : ∀ i, i < k → (x.lt (env₁ i) ↔ y.lt (env₂ i)) := by
        intro i hi
        constructor
        · intro hxi
          have hle1 : Ord.le (env₁ hi_idx) (env₁ i) := hhi_min i hi hxi
          have hle2 : Ord.le (env₂ hi_idx) (env₂ i) := by
            rcases hle1 with hlt1 | heq1
            · exact Or.inl ((h.2.1 hi_idx hhi_lt i hi).1 hlt1)
            · exact Or.inr ((h.1 hi_idx hhi_lt i hi).1 heq1)
          exact ord_lt_of_lt_of_le hy_hi hle2
        · intro hyi
          rcases ord_trichotomy x (env₁ i) with h1 | h1 | h1
          · exact h1
          · exact False.elim (hne i hi h1.symm)
          · exfalso
            have hle1 : Ord.le (env₁ i) (env₁ lo_idx) := hlo_max i hi h1
            have hle2 : Ord.le (env₂ i) (env₂ lo_idx) := by
              rcases hle1 with hlt1 | heq1
              · exact Or.inl ((h.2.1 i hi lo_idx hlo_lt).1 hlt1)
              · exact Or.inr ((h.1 i hi lo_idx hlo_lt).1 heq1)
            exact ord_lt_asym hyi (ord_lt_of_le_of_lt hle2 hlo_y)
      have hgt_i : ∀ i, i < k → ((env₁ i).lt x ↔ (env₂ i).lt y) := by
        intro i hi
        constructor
        · intro hix
          have hle1 : Ord.le (env₁ i) (env₁ lo_idx) := hlo_max i hi hix
          have hle2 : Ord.le (env₂ i) (env₂ lo_idx) := by
            rcases hle1 with hlt1 | heq1
            · exact Or.inl ((h.2.1 i hi lo_idx hlo_lt).1 hlt1)
            · exact Or.inr ((h.1 i hi lo_idx hlo_lt).1 heq1)
          exact ord_lt_of_le_of_lt hle2 hlo_y
        · intro hiy
          rcases ord_trichotomy (env₁ i) x with h1 | h1 | h1
          · exact h1
          · exact False.elim (hne i hi h1)
          · exact False.elim (ord_lt_asym hiy ((hord_i i hi).1 h1))
      refine ⟨y, (hord_i b hb).1 hxb, envEquiv_cons hd hy_eq ?_ hord_i hgt_i ?_ ?_⟩
      · intro i hi
        constructor
        · intro he; exact False.elim (hne i hi he.symm)
        · intro he
          rcases ord_trichotomy (env₁ i) x with h1 | h1 | h1
          · exact False.elim (ord_lt_irrefl y (he ▸ (hgt_i i hi).1 h1))
          · exact h1.symm
          · exact False.elim (ord_lt_irrefl y (he ▸ (hord_i i hi).1 h1))
      · intro i hi hxi
        have hle1 : Ord.le (env₁ hi_idx) (env₁ i) := hhi_min i hi hxi
        have hle2 : Ord.le (env₂ hi_idx) (env₂ i) := by
          rcases hle1 with hlt1 | heq1
          · exact Or.inl ((h.2.1 hi_idx hhi_lt i hi).1 hlt1)
          · exact Or.inr ((h.1 hi_idx hhi_lt i hi).1 heq1)
        rw [ordSub_triangle (Or.inl hhi_x) hle1, ordSub_triangle (Or.inl hy_hi) hle2]
        apply ordEquiv_add (hv2_sub ▸ hv2_eq)
        rcases hle1 with hlt1 | heq1
        · exact hd.2.2.2 hi_idx hhi_lt i hi hlt1
        · have heq2 : env₂ hi_idx = env₂ i := (h.1 hi_idx hhi_lt i hi).1 heq1
          have hs1 : ordSub (env₁ i) (env₁ hi_idx) = Ord.zero := by
            rw [heq1]; exact ordAdd_cancel_left (env₁ i) (by rw [ordAdd_sub (ord_le_refl _), ordAdd_zero])
          have hs2 : ordSub (env₂ i) (env₂ hi_idx) = Ord.zero := by
            rw [heq2]; exact ordAdd_cancel_left (env₂ i) (by rw [ordAdd_sub (ord_le_refl _), ordAdd_zero])
          rw [hs1, hs2]; exact ordEquiv_refl d Ord.zero
      · intro i hi hix
        have hle1 : Ord.le (env₁ i) (env₁ lo_idx) := hlo_max i hi hix
        have hle2 : Ord.le (env₂ i) (env₂ lo_idx) := by
          rcases hle1 with hlt1 | heq1
          · exact Or.inl ((h.2.1 i hi lo_idx hlo_lt).1 hlt1)
          · exact Or.inr ((h.1 i hi lo_idx hlo_lt).1 heq1)
        rw [ordSub_triangle hle1 (Or.inl hlo_x), ordSub_triangle hle2 (Or.inl hlo_y)]
        refine ordEquiv_add ?_ (hv1_sub ▸ hv1_eq)
        rcases hle1 with hlt1 | heq1
        · exact hd.2.2.2 i hi lo_idx hlo_lt hlt1
        · have heq2 : env₂ i = env₂ lo_idx := (h.1 i hi lo_idx hlo_lt).1 heq1
          have hs1 : ordSub (env₁ lo_idx) (env₁ i) = Ord.zero := by
            rw [heq1]; exact ordAdd_cancel_left (env₁ lo_idx) (by rw [ordAdd_sub (ord_le_refl _), ordAdd_zero])
          have hs2 : ordSub (env₂ lo_idx) (env₂ i) = Ord.zero := by
            rw [heq2]; exact ordAdd_cancel_left (env₂ lo_idx) (by rw [ordAdd_sub (ord_le_refl _), ordAdd_zero])
          rw [hs1, hs2]; exact ordEquiv_refl d Ord.zero

/-- Ehrenfeucht-Fraïssé invariance for `Δ₀` formulas on `ordHierarchy`. -/
private theorem satD0_of_envEquiv (α : Ord) :
    ∀ (φ : Delta0) (k : Nat) (env₁ env₂ : Nat → Ord),
      φ.fvBound ≤ k →
      EnvEquiv (d0Depth φ) k env₁ env₂ →
      (satD0 ordHierarchy α φ env₁ ↔ satD0 ordHierarchy α φ env₂)
  | .eq i j, k, env₁, env₂, hk, heq =>
      heq.1 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left ..)) hk)
            j (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right ..)) hk)
  | .mem i j, k, env₁, env₂, hk, heq =>
      heq.2.1 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left ..)) hk)
              j (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right ..)) hk)
  | .not φ, k, env₁, env₂, hk, heq =>
      not_congr (satD0_of_envEquiv α φ k env₁ env₂ hk heq)
  | .and φ ψ, k, env₁, env₂, hk, heq =>
      and_congr
        (satD0_of_envEquiv α φ k env₁ env₂ (Nat.le_trans (Nat.le_max_left ..) hk)
          (envEquiv_mono (Nat.le_max_left ..) heq))
        (satD0_of_envEquiv α ψ k env₁ env₂ (Nat.le_trans (Nat.le_max_right ..) hk)
          (envEquiv_mono (Nat.le_max_right ..) heq))
  | .bEx b body, k, env₁, env₂, hk, heq => by
      have hb : b < k := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_max_left ..)) hk
      have hbody : body.fvBound ≤ k + 1 := by
        have h1 : body.fvBound - 1 ≤ k := Nat.le_trans (Nat.le_max_right ..) hk
        omega
      constructor
      · rintro ⟨x, hxb, hsat⟩
        rcases envEquiv_bEx_step heq hb hxb with ⟨y, hyb, heq'⟩
        exact ⟨y, hyb, (satD0_of_envEquiv α body (k + 1) (consEnv x env₁) (consEnv y env₂) hbody heq').1 hsat⟩
      · rintro ⟨y, hyb, hsat⟩
        rcases envEquiv_bEx_step (envEquiv_symm heq) hb hyb with ⟨x, hxb, heq'⟩
        exact ⟨x, hxb, (satD0_of_envEquiv α body (k + 1) (consEnv x env₁) (consEnv y env₂) hbody (envEquiv_symm heq')).2 hsat⟩

/-- Truncating a single existential witness `w` down into `Ord.mulOmegaOmega ξ`
    while preserving `EnvEquiv d (k + 1)`. -/
private theorem envEquiv_extend_witness {d k : Nat} {ξ : Ord} (hξpos : Ord.zero.lt ξ)
    {env₁ env₂ : Nat → Ord}
    (h : EnvEquiv (d + 1) k env₁ env₂)
    (hp₁ : ParamsIn (fun x => x.lt (Ord.mulOmegaOmega ξ)) k env₁)
    (w : Ord) :
    ∃ w' : Ord, w'.lt (Ord.mulOmegaOmega ξ) ∧
      EnvEquiv d (k + 1) (consEnv w' env₁) (consEnv w env₂) := by
  have hd : EnvEquiv d k env₁ env₂ := envEquiv_mono (Nat.le_succ d) h
  rcases find_neighbors env₂ w k with ⟨i₀, hi₀, heq₀⟩ | ⟨hne, hlo, hhi⟩
  · -- w = env₂ i₀: pick w' = env₁ i₀
    refine ⟨env₁ i₀, hp₁ i₀ hi₀, ?_⟩
    subst heq₀
    exact envEquiv_cons hd (hd.2.2.1 i₀ hi₀)
      (fun i hi => hd.1 i₀ hi₀ i hi)
      (fun i hi => hd.2.1 i₀ hi₀ i hi)
      (fun i hi => hd.2.1 i hi i₀ hi₀)
      (fun i hi hlt => hd.2.2.2 i₀ hi₀ i hi hlt)
      (fun i hi hlt => hd.2.2.2 i hi i₀ hi₀ hlt)
  · rcases hhi with hall_lt | ⟨hi_idx, hhi_lt, hhi_w, _⟩
    · -- w > all env₂ i: truncate the gap above max(env₂ i) (or above 0 if k = 0)
      rcases hlo with hall_gt | ⟨lo_idx, hlo_lt, hlo_w, hlo_max⟩
      · -- k = 0 (since every i < k has both env₂ i < w and w < env₂ i)
        let w' : Ord := if termsLt w.terms (Ord.omegaPow d).terms then w
          else ordAdd (Ord.omegaPow d) (ordModPow d w)
        have hw'_lt_pow : w'.lt (Ord.omegaPow (d + 1)) := by
          dsimp only [w']
          cases hcmp : termsLt w.terms (Ord.omegaPow d).terms
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ordAdd_lt_omegaPow (omegaPow_lt_omegaPow (Nat.lt_succ_self d))
              (ord_lt_omegaPow_mono (Nat.le_succ d) (ordModPow_lt d w))
          · simp only [↓reduceIte]; exact ord_lt_omegaPow_mono (Nat.le_succ d) hcmp
        have hw'_lt : w'.lt (Ord.mulOmegaOmega ξ) := by
          have h0 : Ord.zero.lt (Ord.mulOmegaOmega ξ) := mulOmegaOmega_strictMono hξpos
          have := ordAdd_lt_mulOmegaOmega h0 hw'_lt_pow
          rwa [zero_ordAdd] at this
        have hw'_eq : ordEquiv d w' w := by
          dsimp only [w']
          cases hcmp : termsLt w.terms (Ord.omegaPow d).terms
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hw_ge : ¬ w.lt (Ord.omegaPow d) := fun hl => by unfold Ord.lt at hl; rw [hl] at hcmp; cases hcmp
            have hw'_ge : ¬ (ordAdd (Ord.omegaPow d) (ordModPow d w)).lt (Ord.omegaPow d) :=
              ordAdd_ge_omegaPow_left (ord_lt_irrefl _) _
            refine Or.inr ⟨hw'_ge, hw_ge, ?_⟩
            apply ord_ext
            have hlt_w := (lt_omegaPow_iff d _).1 (ordModPow_lt d w)
            rw [ordModPow]; simp only [ordAdd]
            rw [termsModPow_add_of_lt d (Ord.omegaPow d).terms (ordModPow d w).terms
                  (Ord.omegaPow d).valid (ordModPow d w).valid hlt_w]
            have h0 : termsModPow d (Ord.omegaPow d).terms = [] := by
              unfold Ord.omegaPow termsModPow; rw [ordExp_lt_irrefl]; rfl
            rw [h0]; cases (ordModPow d w).terms <;> rfl
          · simp only [↓reduceIte]; exact ordEquiv_refl d w
        have hk0 : ∀ i, i < k → False := fun i hi => ord_lt_asym (hall_lt i hi) (hall_gt i hi)
        refine ⟨w', hw'_lt, envEquiv_cons hd hw'_eq
          (fun i hi => False.elim (hk0 i hi))
          (fun i hi => False.elim (hk0 i hi))
          (fun i hi => False.elim (hk0 i hi))
          (fun i hi => False.elim (hk0 i hi))
          (fun i hi => False.elim (hk0 i hi))⟩
      · -- lo_idx is the maximum of env₂ i (i < k), and env₂ lo_idx < w
        let Δ := ordSub w (env₂ lo_idx)
        have hΔpos : Ord.zero.lt Δ := ordSub_pos hlo_w
        let Δ' : Ord := if termsLt Δ.terms (Ord.omegaPow d).terms then Δ
          else ordAdd (Ord.omegaPow d) (ordModPow d Δ)
        have hΔ'pos : Ord.zero.lt Δ' := by
          dsimp only [Δ']
          cases termsLt Δ.terms (Ord.omegaPow d).terms
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ord_lt_of_lt_of_le ((ord_zero_lt_iff _).2 (by simp [Ord.omegaPow])) (ordAdd_le_left _ _)
          · simp only [↓reduceIte]; exact hΔpos
        have hΔ'_lt_pow : Δ'.lt (Ord.omegaPow (d + 1)) := by
          dsimp only [Δ']
          cases hcmp : termsLt Δ.terms (Ord.omegaPow d).terms
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ordAdd_lt_omegaPow (omegaPow_lt_omegaPow (Nat.lt_succ_self d))
              (ord_lt_omegaPow_mono (Nat.le_succ d) (ordModPow_lt d Δ))
          · simp only [↓reduceIte]; exact ord_lt_omegaPow_mono (Nat.le_succ d) hcmp
        have hΔ'_eq : ordEquiv d Δ' Δ := by
          dsimp only [Δ']
          cases hcmp : termsLt Δ.terms (Ord.omegaPow d).terms
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hge : ¬ Δ.lt (Ord.omegaPow d) := fun hl => by unfold Ord.lt at hl; rw [hl] at hcmp; cases hcmp
            have hge' : ¬ (ordAdd (Ord.omegaPow d) (ordModPow d Δ)).lt (Ord.omegaPow d) :=
              ordAdd_ge_omegaPow_left (ord_lt_irrefl _) _
            refine Or.inr ⟨hge', hge, ?_⟩
            apply ord_ext
            have hlt_d := (lt_omegaPow_iff d _).1 (ordModPow_lt d Δ)
            rw [ordModPow]; simp only [ordAdd]
            rw [termsModPow_add_of_lt d (Ord.omegaPow d).terms (ordModPow d Δ).terms
                  (Ord.omegaPow d).valid (ordModPow d Δ).valid hlt_d]
            have h0 : termsModPow d (Ord.omegaPow d).terms = [] := by
              unfold Ord.omegaPow termsModPow; rw [ordExp_lt_irrefl]; rfl
            rw [h0]; cases (ordModPow d Δ).terms <;> rfl
          · simp only [↓reduceIte]; exact ordEquiv_refl d Δ
        let w' := ordAdd (env₁ lo_idx) Δ'
        have hw'_lt : w'.lt (Ord.mulOmegaOmega ξ) :=
          ordAdd_lt_mulOmegaOmega (hp₁ lo_idx hlo_lt) hΔ'_lt_pow
        have hlo_w' : (env₁ lo_idx).lt w' := by
          have h1 := ordAdd_lt_add_left (env₁ lo_idx) hΔ'pos
          rwa [ordAdd_zero] at h1
        have hw'_gt_all : ∀ i, i < k → (env₁ i).lt w' := by
          intro i hi
          have hle2 : Ord.le (env₂ i) (env₂ lo_idx) := hlo_max i hi (hall_lt i hi)
          have hle1 : Ord.le (env₁ i) (env₁ lo_idx) := by
            rcases hle2 with hlt2 | heq2
            · exact Or.inl ((h.2.1 i hi lo_idx hlo_lt).2 hlt2)
            · exact Or.inr ((h.1 i hi lo_idx hlo_lt).2 heq2)
          exact ord_lt_of_le_of_lt hle1 hlo_w'
        have hw'_eq : ordEquiv d w' w := by
          have hw_decomp : w = ordAdd (env₂ lo_idx) Δ := (ordAdd_sub (Or.inl hlo_w)).symm
          rw [hw_decomp]; exact ordEquiv_add (hd.2.2.1 lo_idx hlo_lt) hΔ'_eq
        refine ⟨w', hw'_lt, envEquiv_cons hd hw'_eq ?_ ?_ ?_ ?_ ?_⟩
        · intro i hi
          exact ⟨fun he => False.elim (ord_lt_irrefl w' (he ▸ hw'_gt_all i hi)),
                 fun he => False.elim (hne i hi he.symm)⟩
        · intro i hi
          exact ⟨fun h1 => False.elim (ord_lt_asym h1 (hw'_gt_all i hi)),
                 fun h1 => False.elim (ord_lt_asym h1 (hall_lt i hi))⟩
        · intro i hi
          exact ⟨fun _ => hall_lt i hi, fun _ => hw'_gt_all i hi⟩
        · intro i hi h1; exact False.elim (ord_lt_asym h1 (hw'_gt_all i hi))
        · intro i hi _
          have hle2 : Ord.le (env₂ i) (env₂ lo_idx) := hlo_max i hi (hall_lt i hi)
          have hle1 : Ord.le (env₁ i) (env₁ lo_idx) := by
            rcases hle2 with hlt2 | heq2
            · exact Or.inl ((h.2.1 i hi lo_idx hlo_lt).2 hlt2)
            · exact Or.inr ((h.1 i hi lo_idx hlo_lt).2 heq2)
          rw [ordSub_triangle hle1 (Or.inl hlo_w'), ordSub_triangle hle2 (Or.inl hlo_w)]
          have hΔ'_sub : ordSub w' (env₁ lo_idx) = Δ' := ordSub_add_cancel (env₁ lo_idx) Δ'
          rw [hΔ'_sub]
          refine ordEquiv_add ?_ hΔ'_eq
          rcases hle1 with hlt1 | heq1
          · exact hd.2.2.2 i hi lo_idx hlo_lt hlt1
          · have heq2 : env₂ i = env₂ lo_idx := (h.1 i hi lo_idx hlo_lt).1 heq1
            have hs1 : ordSub (env₁ lo_idx) (env₁ i) = Ord.zero := by
              rw [heq1]; exact ordAdd_cancel_left (env₁ lo_idx) (by rw [ordAdd_sub (ord_le_refl _), ordAdd_zero])
            have hs2 : ordSub (env₂ lo_idx) (env₂ i) = Ord.zero := by
              rw [heq2]; exact ordAdd_cancel_left (env₂ lo_idx) (by rw [ordAdd_sub (ord_le_refl _), ordAdd_zero])
            rw [hs1, hs2]; exact ordEquiv_refl d Ord.zero
    · -- w < env₂ hi_idx: use envEquiv_bEx_step in reverse!
      rcases envEquiv_bEx_step (envEquiv_symm h) hhi_lt hhi_w with ⟨w', hw'_lt_hi, heq'⟩
      exact ⟨w', ord_lt_trans hw'_lt_hi (hp₁ hi_idx hhi_lt), envEquiv_symm heq'⟩

private theorem satExBlock_mulOmegaOmega_down {ξ θ : Ord} (hξpos : Ord.zero.lt ξ)
    (φ : Delta0) : ∀ (m r : Nat) (env₁ env₂ : Nat → Ord),
      φ.fvBound ≤ m + r →
      ParamsIn (fun x => x.lt (Ord.mulOmegaOmega ξ)) r env₁ →
      EnvEquiv (d0Depth φ + m) r env₁ env₂ →
      satExBlock (fun x => x.lt (Ord.mulOmegaOmega θ)) m (satD0 ordHierarchy (Ord.mulOmegaOmega θ) φ) env₂ →
      satExBlock (fun x => x.lt (Ord.mulOmegaOmega ξ)) m (satD0 ordHierarchy (Ord.mulOmegaOmega ξ) φ) env₁
  | 0, r, env₁, env₂, hfv, _, heq, hsat => by
      have h1 := (satD0_of_envEquiv (Ord.mulOmegaOmega θ) φ r env₁ env₂ (by simpa using hfv) heq).2 hsat
      -- satD0 on ordHierarchy doesn't depend on the stage α!
      have hindep : ∀ (ψ : Delta0) (e : Nat → Ord),
          satD0 ordHierarchy (Ord.mulOmegaOmega θ) ψ e ↔
          satD0 ordHierarchy (Ord.mulOmegaOmega ξ) ψ e := by
        intro ψ
        induction ψ with
        | eq _ _ => intro _; exact Iff.rfl
        | mem _ _ => intro _; exact Iff.rfl
        | not ψ ih => intro e; exact not_congr (ih e)
        | and ψ₁ ψ₂ ih1 ih2 => intro e; exact and_congr (ih1 e) (ih2 e)
        | bEx b body ih =>
          intro e
          exact exists_congr (fun x => and_congr Iff.rfl (ih (consEnv x e)))
      exact (hindep φ env₁).1 h1
  | m + 1, r, env₁, env₂, hfv, hp₁, heq, ⟨w, _, hsat⟩ => by
      have heq_step : EnvEquiv ((d0Depth φ + m) + 1) r env₁ env₂ := by
        simpa [Nat.add_assoc] using heq
      rcases envEquiv_extend_witness hξpos heq_step hp₁ w with ⟨w', hw'lt, heq'⟩
      have hp₁' : ParamsIn (fun x => x.lt (Ord.mulOmegaOmega ξ)) (r + 1) (consEnv w' env₁) :=
        paramsIn_consEnv hw'lt (by simpa using hp₁)
      have hfv' : φ.fvBound ≤ m + (r + 1) := by omega
      exact ⟨w', hw'lt, satExBlock_mulOmegaOmega_down hξpos φ m (r + 1)
        (consEnv w' env₁) (consEnv w env₂) hfv' hp₁' heq' hsat⟩


private theorem satExBlock_upward (H : CumHierarchy) {β α : Ord} (hβα : Ord.le β α)
    (φ : Delta0) : ∀ (m : Nat) (env : Nat → H.U),
      ParamsIn (H.dom β) (φ.fvBound - m) env →
      satExBlock (H.dom β) m (satD0 H β φ) env →
      satExBlock (H.dom α) m (satD0 H α φ) env
  | 0, env, hp, hsat => (satD0_abs H hβα φ env hp).1 hsat
  | m + 1, env, hp, ⟨w, hwβ, hsat⟩ => by
      have hp' : ParamsIn (H.dom β) (φ.fvBound - m) (consEnv w env) := by
        apply paramsIn_consEnv hwβ
        simpa [Nat.sub_sub] using hp
      exact ⟨w, H.mono hβα hwβ, satExBlock_upward H hβα φ m (consEnv w env) hp' hsat⟩

private theorem mulOmegaOmega_sigma1Elem {ξ θ : Ord} (hξpos : Ord.zero.lt ξ) (hξθ : ξ.lt θ) :
    Sigma1Elem ordHierarchy (Ord.mulOmegaOmega ξ) (Ord.mulOmegaOmega θ) := by
  refine ⟨mulOmegaOmega_strictMono hξθ, fun φ env hp => ⟨?_, ?_⟩⟩
  · exact satExBlock_upward ordHierarchy (Or.inl (mulOmegaOmega_strictMono hξθ))
      φ.matrix φ.exCount env hp
  · intro hsat
    have hfv : φ.matrix.fvBound ≤ φ.exCount + φ.fvBound := by
      unfold Sigma1.fvBound; omega
    exact satExBlock_mulOmegaOmega_down hξpos φ.matrix φ.exCount φ.fvBound env env
      hfv hp (envEquiv_refl _ _ env) hsat

/-! ### Converse: Constructive `Δ₀` Formula Characterizing `DividesOmegaPow m` -/

private def allGeExp (e : OrdExp) : List OrdTerm → Bool
  | [] => true
  | t :: r => !OrdExp.lt t.exp e && allGeExp e r

private theorem allGeExp_iff (e : OrdExp) : ∀ l,
    allGeExp e l = true ↔ ∀ t ∈ l, OrdExp.lt t.exp e = false
  | [] => by simp [allGeExp]
  | t :: r => by
      simp only [allGeExp, Bool.and_eq_true, Bool.not_eq_true', List.mem_cons]
      rw [allGeExp_iff e r]
      constructor
      · rintro ⟨h1, h2⟩ s (rfl | hs)
        · exact h1
        · exact h2 s hs
      · intro h
        exact ⟨h t (Or.inl rfl), fun s hs => h s (Or.inr hs)⟩

private theorem dividesOmegaPow_dec (n : Nat) (θ : Ord) :
    DividesOmegaPow n θ ∨ ¬ DividesOmegaPow n θ := by
  cases ht : θ.terms with
  | nil => exact Or.inr (fun h => h.1 ht)
  | cons a r =>
    cases ha : allGeExp ⟨0, n⟩ (a :: r) with
    | true =>
      exact Or.inl ⟨by rw [ht]; simp, by rw [ht]; exact (allGeExp_iff ⟨0, n⟩ _).1 ha⟩
    | false =>
      refine Or.inr (fun h => ?_)
      have h1 : allGeExp ⟨0, n⟩ (a :: r) = true := (allGeExp_iff ⟨0, n⟩ _).2 (ht ▸ h.2)
      rw [h1] at ha; cases ha

private theorem not_dividesOmegaPow_exists_gap (n : Nat) {η : Ord}
    (hpos : Ord.zero.lt η) (hndiv : ¬ DividesOmegaPow (n + 1) η) :
    ∃ δ : Ord, δ.lt η ∧ ∀ w : Ord, δ.lt w → w.lt η → ¬ DividesOmegaPow n w := by
  -- Either some term has exp < (0, n), or all terms have exp ≥ (0, n) and some has exp = (0, n)
  cases hlow : allGeExp ⟨0, n⟩ η.terms with
  | false =>
    let δ : Ord := ⟨dropLowTerms n η.terms, dropLowTerms_valid n η.terms η.valid⟩
    have hex_low : ∃ s ∈ η.terms, OrdExp.lt s.exp ⟨0, n⟩ = true := by
      have aux : ∀ l, allGeExp ⟨0, n⟩ l = false → ∃ s ∈ l, OrdExp.lt s.exp ⟨0, n⟩ = true := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons a r ih =>
          intro h; unfold allGeExp at h
          cases ha : OrdExp.lt a.exp ⟨0, n⟩
          · rw [ha] at h; simp only [Bool.not_false, Bool.true_and] at h
            rcases ih h with ⟨s, hs, hlt⟩
            exact ⟨s, List.mem_cons_of_mem a hs, hlt⟩
          · exact ⟨a, List.mem_cons_self .., ha⟩
      exact aux η.terms hlow
    have hδ_lt : δ.lt η := by
      unfold Ord.lt
      have aux : ∀ l, (∃ s ∈ l, OrdExp.lt s.exp ⟨0, n⟩ = true) →
          termsLt (dropLowTerms n l) l = true := by
        intro l hl
        induction l with
        | nil => rcases hl with ⟨_, h, _⟩; cases h
        | cons a r ih =>
          unfold dropLowTerms
          cases ha : OrdExp.lt a.exp ⟨0, n⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            unfold termsLt; rw [ordExp_lt_irrefl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
            apply ih
            rcases hl with ⟨s, hs, hlt_s⟩
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · rw [hlt_s] at ha; cases ha
            · exact ⟨s, hs, hlt_s⟩
          · simp only [↓reduceIte]; rfl
      exact aux η.terms hex_low
    refine ⟨δ, hδ_lt, fun w hδw hwη hwdiv => ?_⟩
    have imp : ∀ l₁ l₂,
        (∀ s ∈ l₁, OrdExp.lt s.exp ⟨0, n⟩ = false) →
        termsLt (dropLowTerms n l₂) l₁ = true →
        termsLt l₁ l₂ = true → False := by
      intro l₁ l₂
      induction l₂ generalizing l₁ with
      | nil => intro _ _ h2; cases l₁ <;> cases h2
      | cons a r ih =>
        intro h1 hlt1 hlt2
        unfold dropLowTerms at hlt1
        cases ha : OrdExp.lt a.exp ⟨0, n⟩
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hlt1
          cases l₁ with
          | nil => cases hlt1
          | cons b r₁ =>
            unfold termsLt at hlt1 hlt2
            rcases ordExp_trichotomy a.exp b.exp with hab | hab | hab
            · rw [ordExp_lt_asym hab, hab] at hlt2; simp at hlt2
            · rw [hab, ordExp_lt_irrefl] at hlt1 hlt2
              simp only [Bool.false_eq_true, ↓reduceIte] at hlt1 hlt2
              rcases Nat.lt_trichotomy a.coeff b.coeff with hc | hc | hc
              · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt2
              · rw [hc] at hlt1 hlt2; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt1 hlt2
                exact ih r₁ (fun s hs => h1 s (List.mem_cons_of_mem b hs)) hlt1 hlt2
              · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt1
            · rw [ordExp_lt_asym hab, hab] at hlt1; simp at hlt1
        · simp only [ha, ↓reduceIte] at hlt1
          cases l₁ with
          | nil => cases hlt1
          | cons b r₁ =>
            have hb := h1 b (List.mem_cons_self ..)
            have hab : OrdExp.lt a.exp b.exp = true := by
              rw [ordExp_not_lt_iff] at hb
              rcases hb with hb | hb
              · rw [hb]; exact ha
              · exact ordExp_lt_trans ha hb
            unfold termsLt at hlt2
            rw [ordExp_lt_asym hab, hab] at hlt2; simp at hlt2
    exact imp w.terms η.terms hwdiv.2 hδw hwη
  | true =>
    have hall_ge : ∀ s ∈ η.terms, OrdExp.lt s.exp ⟨0, n⟩ = false := (allGeExp_iff ⟨0, n⟩ _).1 hlow
    have hlow1 : allGeExp ⟨0, n + 1⟩ η.terms = false := by
      cases hc : allGeExp ⟨0, n + 1⟩ η.terms with
      | false => rfl
      | true =>
        exact False.elim (hndiv ⟨(ord_zero_lt_iff η).1 hpos, (allGeExp_iff ⟨0, n + 1⟩ _).1 hc⟩)
    have hex_eq : ∃ s ∈ η.terms, s.exp = ⟨0, n⟩ := by
      have aux : ∀ l, allGeExp ⟨0, n + 1⟩ l = false →
          (∀ s ∈ l, OrdExp.lt s.exp ⟨0, n⟩ = false) →
          ∃ s ∈ l, s.exp = ⟨0, n⟩ := by
        intro l
        induction l with
        | nil => intro h _; cases h
        | cons a r ih =>
          intro h hge; unfold allGeExp at h
          cases ha : OrdExp.lt a.exp ⟨0, n + 1⟩
          · rw [ha] at h; simp only [Bool.not_false, Bool.true_and] at h
            rcases ih h (fun s hs => hge s (List.mem_cons_of_mem a hs)) with ⟨s, hs, hse⟩
            exact ⟨s, List.mem_cons_of_mem a hs, hse⟩
          · refine ⟨a, List.mem_cons_self .., ?_⟩
            have hage := hge a (List.mem_cons_self ..)
            rw [ordExp_lt_iff] at ha
            rw [ordExp_not_lt_iff] at hage
            rcases hage with h1 | h1
            · exact h1
            · rw [ordExp_lt_iff] at h1
              rcases a with ⟨⟨hi, lo⟩, ac⟩
              simp only at ha h1 ⊢
              rcases ha with c1 | ⟨c1, c2⟩
              · exact False.elim (Nat.not_lt_zero _ c1)
              · subst c1
                rcases h1 with c3 | ⟨_, c4⟩
                · exact False.elim (Nat.not_lt_zero _ c3)
                · exact False.elim (Nat.not_lt.2 (Nat.le_of_lt_succ c2) c4)
      exact aux η.terms hlow1 hall_ge
    let δ : Ord := ⟨decLast ⟨0, n⟩ η.terms, decLast_valid ⟨0, n⟩ η.terms η.valid⟩
    have hδ_lt : δ.lt η := by
      unfold Ord.lt
      have aux : ∀ l, IsCNF l → (∃ s ∈ l, s.exp = ⟨0, n⟩) →
          (∀ s ∈ l, OrdExp.lt s.exp ⟨0, n⟩ = false) →
          termsLt (decLast ⟨0, n⟩ l) l = true := by
        intro l hl hex hge
        induction l with
        | nil => rcases hex with ⟨_, h, _⟩; cases h
        | cons a r ih =>
          cases r with
          | nil =>
            rcases hex with ⟨s, hs, hse⟩
            simp only [List.mem_singleton] at hs; subst hs
            unfold decLast
            simp only [hse, beq_self_eq_true, ↓reduceIte]
            by_cases hc : s.coeff > 1
            · simp only [hc, ↓reduceIte]; unfold termsLt
              rw [hse, ordExp_lt_irrefl]; simp [Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hc) Nat.zero_lt_one]
            · simp only [hc, ↓reduceIte]; rfl
          | cons b r' =>
            unfold decLast
            unfold termsLt; rw [ordExp_lt_irrefl]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
            apply ih hl.2.2 _ (fun s hs => hge s (List.mem_cons_of_mem a hs))
            rcases hex with ⟨s, hs, hse⟩
            simp only [List.mem_cons] at hs
            rcases hs with hEq | hs
            · subst hEq
              have hb_lt := hl.2.1
              rw [hse] at hb_lt
              have hb_ge := hge b (List.mem_cons_of_mem s (List.mem_cons_self ..))
              rw [hb_lt] at hb_ge; cases hb_ge
            · exact ⟨s, List.mem_cons.2 hs, hse⟩
      exact aux η.terms η.valid hex_eq hall_ge
    refine ⟨δ, hδ_lt, fun w hδw hwη hwdiv => ?_⟩
    have imp : ∀ l₁ l₂, IsCNF l₁ → IsCNF l₂ →
        (∀ s ∈ l₁, OrdExp.lt s.exp ⟨0, n⟩ = false) →
        (∀ s ∈ l₂, OrdExp.lt s.exp ⟨0, n⟩ = false) →
        termsLt (decLast ⟨0, n⟩ l₂) l₁ = true →
        termsLt l₁ l₂ = true → False := by
      intro l₁ l₂
      induction l₂ generalizing l₁ with
      | nil => intro _ _ _ _ _ h2; cases l₁ <;> cases h2
      | cons a r ih =>
        intro hv1 hv2 h1 h2 hlt1 hlt2
        cases r with
        | nil =>
          unfold decLast at hlt1
          by_cases hae : (a.exp == ⟨0, n⟩) = true
          · simp only [hae, ↓reduceIte] at hlt1
            have ha_eq : a.exp = ⟨0, n⟩ := beq_iff_eq.1 hae
            cases l₁ with
            | nil =>
              by_cases hc : a.coeff > 1
              · simp only [hc, ↓reduceIte] at hlt1; cases hlt1
              · simp only [hc, ↓reduceIte] at hlt1; cases hlt1
            | cons b r₁ =>
              have hb_ge := h1 b (List.mem_cons_self ..)
              unfold termsLt at hlt2
              rcases ordExp_trichotomy b.exp a.exp with hba | hba | hba
              · rw [ha_eq] at hba; rw [hba] at hb_ge; cases hb_ge
              · rw [hba, ordExp_lt_irrefl] at hlt2
                simp only [Bool.false_eq_true, ↓reduceIte] at hlt2
                by_cases hbc : b.coeff < a.coeff
                · by_cases hc : a.coeff > 1
                  · simp only [hc, ↓reduceIte] at hlt1
                    unfold termsLt at hlt1
                    rw [hba, ordExp_lt_irrefl] at hlt1
                    simp only [Bool.false_eq_true, ↓reduceIte] at hlt1
                    have hle : b.coeff ≤ a.coeff - 1 := Nat.le_sub_one_of_lt hbc
                    have hnot : ¬ (a.coeff - 1 < b.coeff) := Nat.not_lt.2 hle
                    simp only [hnot, ↓reduceIte] at hlt1
                    by_cases hltb : b.coeff < a.coeff - 1
                    · simp only [hltb, ↓reduceIte] at hlt1; cases hlt1
                    · simp only [hltb, ↓reduceIte] at hlt1
                      cases r₁ with
                      | nil => cases hlt1
                      | cons c r₁' =>
                        have hc_lt : OrdExp.lt c.exp ⟨0, n⟩ = true := by
                          rw [← ha_eq, ← hba]; exact hv1.2.1
                        have hc_ge := h1 c (List.mem_cons_of_mem b (List.mem_cons_self ..))
                        rw [hc_lt] at hc_ge; cases hc_ge
                  · have ha1 : a.coeff = 1 := Nat.le_antisymm (Nat.not_lt.1 hc) hv2
                    rw [ha1] at hbc
                    have hbpos := isCNF_head_pos hv1
                    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hbpos (Nat.le_of_lt_succ hbc))
                · simp only [hbc, ↓reduceIte] at hlt2
                  by_cases habc : a.coeff < b.coeff
                  · simp only [habc, ↓reduceIte] at hlt2; cases hlt2
                  · simp only [habc, ↓reduceIte] at hlt2; cases r₁ <;> cases hlt2
              · rw [ordExp_lt_asym hba, hba] at hlt2; simp at hlt2
          · simp only [hae, Bool.false_eq_true, ↓reduceIte] at hlt1
            exact False.elim (by
              have := termsLt_trans _ _ _ hlt1 hlt2
              rw [termsLt_irrefl] at this; cases this)
        | cons b r' =>
          unfold decLast at hlt1
          cases l₁ with
          | nil => cases hlt1
          | cons c r₁ =>
            unfold termsLt at hlt1 hlt2
            rcases ordExp_trichotomy a.exp c.exp with hac | hac | hac
            · rw [ordExp_lt_asym hac, hac] at hlt2; simp at hlt2
            · rw [hac, ordExp_lt_irrefl] at hlt1 hlt2
              simp only [Bool.false_eq_true, ↓reduceIte] at hlt1 hlt2
              rcases Nat.lt_trichotomy a.coeff c.coeff with hcc | hcc | hcc
              · simp [Nat.not_lt.2 (Nat.le_of_lt hcc), hcc] at hlt2
              · rw [hcc] at hlt1 hlt2; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt1 hlt2
                exact ih r₁ (isCNF_tail hv1) hv2.2.2
                  (fun s hs => h1 s (List.mem_cons_of_mem c hs))
                  (fun s hs => h2 s (List.mem_cons_of_mem a hs))
                  hlt1 hlt2
              · simp [Nat.not_lt.2 (Nat.le_of_lt hcc), hcc] at hlt1
            · rw [ordExp_lt_asym hac, hac] at hlt1; simp at hlt1
    exact imp w.terms η.terms w.valid η.valid hwdiv.2 hall_ge hδw hwη

private def limFormula : Nat → Delta0
  | 0 => .bEx 0 (.eq 0 0)
  | m + 1 =>
      .and (.bEx 0 (.eq 0 0))
        (.not (.bEx 0 (.not (.bEx 1 (.and (.mem 1 0) (limFormula m))))))

private theorem limFormula_fvBound : ∀ m, (limFormula m).fvBound ≤ 1
  | 0 => by simp [limFormula, Delta0.fvBound]
  | m + 1 => by
      have ih := limFormula_fvBound m
      simp only [limFormula, Delta0.fvBound]
      omega

private theorem satD0_limFormula (α : Ord) :
    ∀ (m : Nat) (env : Nat → Ord),
      satD0 ordHierarchy α (limFormula m) env ↔ DividesOmegaPow m (env 0)
  | 0, env => by
      simp only [limFormula, satD0, ordHierarchy, dividesOmegaPow_zero_iff]
      constructor
      · rintro ⟨x, hx, _⟩
        rcases ord_trichotomy Ord.zero x with h | h | h
        · exact ord_lt_trans h hx
        · rw [← h] at hx; exact hx
        · exact False.elim (ord_not_lt_zero x h)
      · intro hpos
        exact ⟨Ord.zero, hpos, trivial⟩
  | m + 1, env => by
      simp only [limFormula, satD0, ordHierarchy, consEnv]
      constructor
      · rintro ⟨⟨x0, hx0, _⟩, hnot⟩
        have hpos : Ord.zero.lt (env 0) := by
          rcases ord_trichotomy Ord.zero x0 with h | h | h
          · exact ord_lt_trans h hx0
          · rw [← h] at hx0; exact hx0
          · exact False.elim (ord_not_lt_zero x0 h)
        rcases dividesOmegaPow_dec (m + 1) (env 0) with hdiv | hndiv
        · exact hdiv
        · exfalso
          rcases not_dividesOmegaPow_exists_gap m hpos hndiv with ⟨δ, hδlt, hgap⟩
          apply hnot
          refine ⟨δ, hδlt, ?_⟩
          rintro ⟨w, hwlt, hδw, hsat⟩
          exact hgap w hδw hwlt ((satD0_limFormula α m (consEnv w (consEnv δ env))).1 hsat)
      · intro hdiv
        rcases (cofinal_dividesOmegaPow_iff m (env 0)).2 hdiv with ⟨hpos, hcof⟩
        refine ⟨⟨Ord.zero, hpos, trivial⟩, ?_⟩
        rintro ⟨z, hzlt, hnotw⟩
        rcases hcof z hzlt with ⟨w, hzw, hwlt, hwdiv⟩
        exact hnotw ⟨w, hwlt, hzw, (satD0_limFormula α m (consEnv w (consEnv z env))).2 hwdiv⟩

private def maxLoExp : List OrdTerm → Nat
  | [] => 0
  | t :: r => max t.exp.lo (maxLoExp r)

private theorem maxLoExp_ge : ∀ l, ∀ t ∈ l, t.exp.lo ≤ maxLoExp l
  | [], _, h => by cases h
  | a :: r, t, ht => by
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (maxLoExp_ge r t ht) (Nat.le_max_right ..)

private theorem not_sigma1Elem_of_has_hi_zero {β θ : Ord} (hβθ : β.lt (Ord.mulOmegaOmega θ))
    (hzero : ∃ t ∈ β.terms, t.exp.hi = 0) :
    ¬ Sigma1Elem ordHierarchy β (Ord.mulOmegaOmega θ) := by
  intro helem
  let p : Ord := ⟨hiPrefix β.terms, hiPrefix_valid β.terms β.valid⟩
  have hp_lt_β : p.lt β := hiPrefix_lt_of_has_zero β.terms hzero
  have hp_lt_α : p.lt (Ord.mulOmegaOmega θ) := ord_lt_trans hp_lt_β hβθ
  let m : Nat := maxLoExp β.terms + 1
  -- Consider the Σ₁ formula: ∃ y, p < y ∧ limFormula m y
  let φ : Sigma1 := ⟨1, .and (.mem 1 0) (limFormula m)⟩
  have hfv : φ.fvBound ≤ 1 := by
    have h1 := limFormula_fvBound m
    simp only [φ, Sigma1.fvBound, Delta0.fvBound]
    omega
  have hp_in : ParamsIn (ordHierarchy.dom β) φ.fvBound (fun _ => p) := fun _ _ => hp_lt_β
  -- Witness in mulOmegaOmega θ: y = ordAdd p (Ord.omegaPow m)
  have hsat_α : satS1 ordHierarchy (Ord.mulOmegaOmega θ) φ (fun _ => p) := by
    let y := ordAdd p (Ord.omegaPow m)
    have hy_lt : y.lt (Ord.mulOmegaOmega θ) :=
      ordAdd_lt_mulOmegaOmega hp_lt_α (omegaPow_lt_omegaPow (Nat.lt_succ_self m))
    have hp_lt_y : p.lt y := by
      have h1 := ordAdd_lt_add_left p ((ord_zero_lt_iff (Ord.omegaPow m)).2 (by simp [Ord.omegaPow]))
      rwa [ordAdd_zero] at h1
    have hy_div : DividesOmegaPow m y := by
      refine ⟨(ord_zero_lt_iff y).1 (by
        rcases ord_trichotomy Ord.zero p with h | h | h
        · exact ord_lt_trans h hp_lt_y
        · rw [← h] at hp_lt_y; exact hp_lt_y
        · exact False.elim (ord_not_lt_zero p h)), ?_⟩
      -- Every term of p has hi > 0 (hence ≥ (0, m)), and Ord.omegaPow m has exp (0, m)
      have aux : ∀ l₁ l₂,
          (∀ t ∈ l₁, OrdExp.lt t.exp ⟨0, m⟩ = false) →
          (∀ t ∈ l₂, OrdExp.lt t.exp ⟨0, m⟩ = false) →
          ∀ t ∈ termsAdd l₁ l₂, OrdExp.lt t.exp ⟨0, m⟩ = false := by
        intro l₁ l₂ h1 h2
        induction l₁ with
        | nil => exact h2
        | cons t₁ r₁ ih =>
          cases l₂ with
          | nil => rw [termsAdd_nil_right]; exact h1
          | cons t₂ r₂ =>
            intro t ht; unfold termsAdd at ht
            rcases ordExp_trichotomy t₁.exp t₂.exp with he | he | he
            · rw [he] at ht; simp only [↓reduceIte] at ht; exact h2 t ht
            · rw [he, ordExp_lt_irrefl] at ht; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ht
              rcases ht with rfl | ht
              · exact he ▸ h1 t₁ (List.mem_cons_self ..)
              · exact h2 t (List.mem_cons_of_mem t₂ ht)
            · rw [ordExp_lt_asym he, he] at ht; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ht
              rcases ht with rfl | ht
              · exact h1 t (List.mem_cons_self ..)
              · exact ih (fun s hs => h1 s (List.mem_cons_of_mem t₁ hs)) t ht
      apply aux p.terms (Ord.omegaPow m).terms
      · intro t ht
        have hhi : 0 < t.exp.hi := hiPrefix_all_pos β.terms t ht
        cases hc : OrdExp.lt t.exp ⟨0, m⟩ with
        | false => rfl
        | true =>
          rw [ordExp_lt_iff] at hc
          rcases hc with c | ⟨c, _⟩
          · exact False.elim (Nat.not_lt_zero _ c)
          · rw [c] at hhi; exact False.elim (Nat.lt_irrefl 0 hhi)
      · intro t ht; simp only [Ord.omegaPow, List.mem_singleton] at ht; subst ht
        exact ordExp_lt_irrefl _
    refine ⟨y, hy_lt, hp_lt_y, (satD0_limFormula (Ord.mulOmegaOmega θ) m (consEnv y (fun _ => p))).2 hy_div⟩
  -- Pull back to β via Sigma1Elem!
  rcases (helem.2 φ (fun _ => p) hp_in).2 hsat_α with ⟨y, hy_lt_β, hp_lt_y, hsat_y⟩
  have hy_div : DividesOmegaPow m y :=
    (satD0_limFormula β m (consEnv y (fun _ => p))).1 hsat_y
  -- Contradiction: p < y < β with DividesOmegaPow m y is impossible because every term of β after p
  -- has hi = 0 and lo < m!
  have imp : ∀ l₁ l₂,
      (∀ t ∈ l₁, OrdExp.lt t.exp ⟨0, m⟩ = false) →
      (∀ t ∈ l₂, t.exp.hi = 0 → t.exp.lo < m) →
      termsLt (hiPrefix l₂) l₁ = true →
      termsLt l₁ l₂ = true → False := by
    intro l₁ l₂
    induction l₂ generalizing l₁ with
    | nil => intro _ _ _ h2; cases l₁ <;> cases h2
    | cons a r ih =>
      intro h1 h2 hlt1 hlt2
      unfold hiPrefix at hlt1
      cases ha : (a.exp.hi == 0)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hlt1
        cases l₁ with
        | nil => cases hlt1
        | cons b r₁ =>
          unfold termsLt at hlt1 hlt2
          rcases ordExp_trichotomy a.exp b.exp with hab | hab | hab
          · rw [ordExp_lt_asym hab, hab] at hlt2; simp at hlt2
          · rw [hab, ordExp_lt_irrefl] at hlt1 hlt2
            simp only [Bool.false_eq_true, ↓reduceIte] at hlt1 hlt2
            rcases Nat.lt_trichotomy a.coeff b.coeff with hc | hc | hc
            · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt2
            · rw [hc] at hlt1 hlt2; simp only [Nat.lt_irrefl, ↓reduceIte] at hlt1 hlt2
              exact ih r₁ (fun s hs => h1 s (List.mem_cons_of_mem b hs))
                (fun s hs => h2 s (List.mem_cons_of_mem a hs)) hlt1 hlt2
            · simp [Nat.not_lt.2 (Nat.le_of_lt hc), hc] at hlt1
          · rw [ordExp_lt_asym hab, hab] at hlt1; simp at hlt1
      · simp only [ha, ↓reduceIte] at hlt1
        cases l₁ with
        | nil => cases hlt1
        | cons b r₁ =>
          have ha0 : a.exp.hi = 0 := beq_iff_eq.1 ha
          have halo : a.exp.lo < m := h2 a (List.mem_cons_self ..) ha0
          have ha_lt_m : OrdExp.lt a.exp ⟨0, m⟩ = true :=
            (ordExp_lt_iff _ _).2 (Or.inr ⟨ha0, halo⟩)
          have hb_ge := h1 b (List.mem_cons_self ..)
          have hab : OrdExp.lt a.exp b.exp = true := by
            rw [ordExp_not_lt_iff] at hb_ge
            rcases hb_ge with hb | hb
            · rw [hb]; exact ha_lt_m
            · exact ordExp_lt_trans ha_lt_m hb
          unfold termsLt at hlt2
          rw [ordExp_lt_asym hab, hab] at hlt2; simp at hlt2
  exact imp y.terms β.terms hy_div.2
    (fun t ht _ => Nat.lt_succ_of_le (maxLoExp_ge β.terms t ht)) hp_lt_y hy_lt_β

private theorem sigma1Elem_mulOmegaOmega_iff {θ : Ord} (hθ : Ord.zero.lt θ) (β : Ord) :
    Sigma1Elem ordHierarchy β (Ord.mulOmegaOmega θ) ↔
      ∃ ξ : Ord, Ord.zero.lt ξ ∧ ξ.lt θ ∧ β = Ord.mulOmegaOmega ξ := by
  constructor
  · intro helem
    have hβθ : β.lt (Ord.mulOmegaOmega θ) := helem.1
    -- β > 0 (using ∃ y, y = y)
    have hβpos : Ord.zero.lt β := by
      let φ : Sigma1 := ⟨1, .eq 0 0⟩
      have hsat_α : satS1 ordHierarchy (Ord.mulOmegaOmega θ) φ (fun _ => Ord.zero) :=
        ⟨Ord.zero, mulOmegaOmega_strictMono hθ, rfl⟩
      have hp : ParamsIn (ordHierarchy.dom β) φ.fvBound (fun _ => Ord.zero) := by
        intro i hi; simp [φ, Sigma1.fvBound, Delta0.fvBound] at hi
      rcases (helem.2 φ (fun _ => Ord.zero) hp).2 hsat_α with ⟨y, hyβ, _⟩
      rcases ord_trichotomy Ord.zero y with h | h | h
      · exact ord_lt_trans h hyβ
      · rw [← h] at hyβ; exact hyβ
      · exact False.elim (ord_not_lt_zero y h)
    -- Every term of β has hi > 0
    have hall : ∀ t ∈ β.terms, 0 < t.exp.hi := by
      intro t ht
      by_cases h0 : t.exp.hi = 0
      · exact False.elim (not_sigma1Elem_of_has_hi_zero hβθ ⟨t, ht, h0⟩ helem)
      · exact Nat.pos_of_ne_zero h0
    let ξ : Ord := ⟨unshiftTerms β.terms, unshiftTerms_valid β.terms β.valid hall⟩
    have hξeq : Ord.mulOmegaOmega ξ = β := ord_ext (shift_unshift β.terms hall)
    have hξpos : Ord.zero.lt ξ := by
      have h1 : (Ord.mulOmegaOmega Ord.zero).lt (Ord.mulOmegaOmega ξ) := hξeq.symm ▸ hβpos
      unfold Ord.lt Ord.mulOmegaOmega at h1; rwa [shiftTerms_lt_iff] at h1
    have hξθ : ξ.lt θ := by
      have h1 : (Ord.mulOmegaOmega ξ).lt (Ord.mulOmegaOmega θ) := hξeq.symm ▸ hβθ
      unfold Ord.lt Ord.mulOmegaOmega at h1; rwa [shiftTerms_lt_iff] at h1
    exact ⟨ξ, hξpos, hξθ, hξeq.symm⟩
  · rintro ⟨ξ, hξpos, hξθ, rfl⟩
    exact mulOmegaOmega_sigma1Elem hξpos hξθ

/-- Part 5 of main: constructive witness hierarchy realizing arbitrary finite
    iteration depth n ≥ 1 before Π₁-reflection fails while Π₂-reflection holds. -/
private theorem part5_witness_hierarchy :
    ∃ H : CumHierarchy,
      (∀ (θ : Ord), Ord.zero.lt θ →
        ∀ (β : Ord), Sigma1Elem H β (Ord.mulOmegaOmega θ) ↔
          ∃ (ξ : Ord), Ord.zero.lt ξ ∧ ξ.lt θ ∧ β = Ord.mulOmegaOmega ξ) ∧
      (∀ (n : Nat) (θ : Ord), 0 < n →
        DividesOmegaPow n θ → ¬ DividesOmegaPow (n + 1) θ →
        let α := Ord.mulOmegaOmega θ
        Pi2Reflecting H α (Sigma1Sub H α) ∧
        IterPi1Reflecting H n α (Sigma1Sub H α) ∧
        ¬ IterPi1Reflecting H (n + 1) α (Sigma1Sub H α)) ∧
      (∀ n : Nat, 0 < n →
        let α := Ord.mulOmegaOmega (Ord.omegaPow n)
        Pi2Reflecting H α (Sigma1Sub H α) ∧
        IterPi1Reflecting H n α (Sigma1Sub H α) ∧
        ¬ IterPi1Reflecting H (n + 1) α (Sigma1Sub H α)) := by
  refine ⟨ordHierarchy, fun θ hθ β => sigma1Elem_mulOmegaOmega_iff hθ β, ?_, ?_⟩
  · intro n θ hn hdiv hndiv
    have hθpos : Ord.zero.lt θ := (ord_zero_lt_iff θ).2 hdiv.1
    have hsub_eq : ∀ β, Sigma1Sub ordHierarchy (Ord.mulOmegaOmega θ) β ↔
        ∃ ξ : Ord, Ord.zero.lt ξ ∧ ξ.lt θ ∧ β = mulOmegaOmegaEnum.fn ξ :=
      fun β => sigma1Elem_mulOmegaOmega_iff hθpos β
    have h4 := part4_topographical ordHierarchy mulOmegaOmegaEnum θ n hθpos hn
    have hiter_eq : ∀ k (X Y : Ord → Prop), (∀ β, X β ↔ Y β) →
        ∀ α, IterPi1Reflecting ordHierarchy k α X ↔ IterPi1Reflecting ordHierarchy k α Y := by
      intro k
      induction k with
      | zero => intro X Y hXY α; exact hXY α
      | succ k ih =>
        intro X Y hXY α
        constructor
        · intro h φ env hp hsat
          rcases h φ env hp hsat with ⟨β, hβα, hXβ, hpβ, hsatβ⟩
          exact ⟨β, hβα, (ih X Y hXY β).1 hXβ, hpβ, hsatβ⟩
        · intro h φ env hp hsat
          rcases h φ env hp hsat with ⟨β, hβα, hYβ, hpβ, hsatβ⟩
          exact ⟨β, hβα, (ih X Y hXY β).2 hYβ, hpβ, hsatβ⟩
    have hpi1_n : IterPi1Reflecting ordHierarchy n (Ord.mulOmegaOmega θ)
        (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega θ)) :=
      (hiter_eq n _ _ hsub_eq _).2 (h4.1.2 hdiv)
    have hpi1_n1 : ¬ IterPi1Reflecting ordHierarchy (n + 1) (Ord.mulOmegaOmega θ)
        (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega θ)) := by
      intro hcontra
      have h1 := (hiter_eq (n + 1) _ _ hsub_eq _).1 hcontra
      exact hndiv ((h4.2.1 ⟨h4.1.2 hdiv, fun h => hndiv ((part4_topographical ordHierarchy mulOmegaOmegaEnum θ (n + 1) hθpos (Nat.succ_pos n)).1.1 h)⟩).2 |> fun _ =>
        (part4_topographical ordHierarchy mulOmegaOmegaEnum θ (n + 1) hθpos (Nat.succ_pos n)).1.1 h1)
    have hpi1_1 : IterPi1Reflecting ordHierarchy 1 (Ord.mulOmegaOmega θ)
        (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega θ)) :=
      (hiter_eq 1 _ _ hsub_eq _).2
        ((part4_topographical ordHierarchy mulOmegaOmegaEnum θ 1 hθpos Nat.zero_lt_one).1.2
          (dividesOmegaPow_mono hn hdiv))
    have hder1 : DerivedSet (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega θ)) (Ord.mulOmegaOmega θ) :=
      (pi1Reflecting_iff_derived_of_pos ordHierarchy (mulOmegaOmega_strictMono hθpos) _).1 hpi1_1
    have hpi2 : Pi2Reflecting ordHierarchy (Ord.mulOmegaOmega θ)
        (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega θ)) :=
      part2_pi2_from_sigma1_cofinal ordHierarchy (Ord.mulOmegaOmega θ) hder1.1 hder1.2
    exact ⟨hpi2, hpi1_n, hpi1_n1⟩
  · intro n hn
    have hdiv : DividesOmegaPow n (Ord.omegaPow n) := by
      refine ⟨by simp [Ord.omegaPow], fun t ht => ?_⟩
      simp only [Ord.omegaPow, List.mem_singleton] at ht; subst ht
      exact ordExp_lt_irrefl _
    have hndiv : ¬ DividesOmegaPow (n + 1) (Ord.omegaPow n) := by
      intro h
      have h1 := h.2 ⟨⟨0, n⟩, 1⟩ (by simp [Ord.omegaPow])
      have h2 : OrdExp.lt ⟨0, n⟩ ⟨0, n + 1⟩ = true :=
        (ordExp_lt_iff _ _).2 (Or.inr ⟨rfl, Nat.lt_succ_self n⟩)
      rw [h2] at h1; cases h1
    have hθpos : Ord.zero.lt (Ord.omegaPow n) := (ord_zero_lt_iff _).2 hdiv.1
    have hsub_eq : ∀ β, Sigma1Sub ordHierarchy (Ord.mulOmegaOmega (Ord.omegaPow n)) β ↔
        ∃ ξ : Ord, Ord.zero.lt ξ ∧ ξ.lt (Ord.omegaPow n) ∧ β = mulOmegaOmegaEnum.fn ξ :=
      fun β => sigma1Elem_mulOmegaOmega_iff hθpos β
    have h4 := part4_topographical ordHierarchy mulOmegaOmegaEnum (Ord.omegaPow n) n hθpos hn
    have hiter_eq : ∀ k (X Y : Ord → Prop), (∀ β, X β ↔ Y β) →
        ∀ α, IterPi1Reflecting ordHierarchy k α X ↔ IterPi1Reflecting ordHierarchy k α Y := by
      intro k
      induction k with
      | zero => intro X Y hXY α; exact hXY α
      | succ k ih =>
        intro X Y hXY α
        constructor
        · intro h φ env hp hsat
          rcases h φ env hp hsat with ⟨β, hβα, hXβ, hpβ, hsatβ⟩
          exact ⟨β, hβα, (ih X Y hXY β).1 hXβ, hpβ, hsatβ⟩
        · intro h φ env hp hsat
          rcases h φ env hp hsat with ⟨β, hβα, hYβ, hpβ, hsatβ⟩
          exact ⟨β, hβα, (ih X Y hXY β).2 hYβ, hpβ, hsatβ⟩
    have hpi1_n : IterPi1Reflecting ordHierarchy n (Ord.mulOmegaOmega (Ord.omegaPow n))
        (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega (Ord.omegaPow n))) :=
      (hiter_eq n _ _ hsub_eq _).2 (h4.1.2 hdiv)
    have hpi1_n1 : ¬ IterPi1Reflecting ordHierarchy (n + 1) (Ord.mulOmegaOmega (Ord.omegaPow n))
        (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega (Ord.omegaPow n))) := by
      intro hcontra
      have h1 := (hiter_eq (n + 1) _ _ hsub_eq _).1 hcontra
      exact hndiv ((part4_topographical ordHierarchy mulOmegaOmegaEnum (Ord.omegaPow n)
        (n + 1) hθpos (Nat.succ_pos n)).1.1 h1)
    have hpi1_1 : IterPi1Reflecting ordHierarchy 1 (Ord.mulOmegaOmega (Ord.omegaPow n))
        (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega (Ord.omegaPow n))) :=
      (hiter_eq 1 _ _ hsub_eq _).2
        ((part4_topographical ordHierarchy mulOmegaOmegaEnum (Ord.omegaPow n) 1 hθpos Nat.zero_lt_one).1.2
          (dividesOmegaPow_mono hn hdiv))
    have hder1 : DerivedSet (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega (Ord.omegaPow n)))
        (Ord.mulOmegaOmega (Ord.omegaPow n)) :=
      (pi1Reflecting_iff_derived_of_pos ordHierarchy (mulOmegaOmega_strictMono hθpos) _).1 hpi1_1
    have hpi2 : Pi2Reflecting ordHierarchy (Ord.mulOmegaOmega (Ord.omegaPow n))
        (Sigma1Sub ordHierarchy (Ord.mulOmegaOmega (Ord.omegaPow n))) :=
      part2_pi2_from_sigma1_cofinal ordHierarchy (Ord.mulOmegaOmega (Ord.omegaPow n)) hder1.1 hder1.2
    exact ⟨hpi2, hpi1_n, hpi1_n1⟩

end OMA.P_mo_419900

theorem OMA.solution : type_of% @OMA.S_mo_419900.main :=
  ⟨OMA.P_mo_419900.part1_richter_aczel,
   OMA.P_mo_419900.part2_pi2_from_sigma1_cofinal,
   OMA.P_mo_419900.part3_stationary_iterPi1,
   OMA.P_mo_419900.part4_topographical,
   OMA.P_mo_419900.part5_witness_hierarchy⟩
